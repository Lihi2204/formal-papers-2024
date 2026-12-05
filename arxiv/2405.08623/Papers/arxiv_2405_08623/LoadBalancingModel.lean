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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2405_08623.DriftDifference
public import Papers.arxiv_2405_08623.GraphonSampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Load Balancing JSQ(2) Graphon Model and Chernoff Degree Concentration

Formalization of the Section 5.1 JSQ(2) load balancing model from Allmeier and Gast
(`arXiv:2405.08623v1`), including the kernel `lbGraphon`, its exact continuum degree `lbDegree`,
the degree-normalized discrete and continuum kernels `lbTildeMatrix` and `lbTildeGraphon`, exact
transition rate and drift correspondences, multiplicative Chernoff degree concentration, and the
high-probability `O(√(log N / N))` kernel operator-norm bound `‖|lbTildeGraphon - tildeG^N|‖`,
proved under standard Lean axioms.

## Main declarations

- **JSQ(2) kernel and degree**: `lbGraphon`, `isGraphon_lbGraphon`, `isWeightGraphon_lbGraphon`,
  `isSymmKernelOnIoc_lbGraphon`, `isPiecewiseLipschitzOn_lbGraphon`, `lbDegree`,
  `lbDegree_eq_integral`, `lbDegree_mem_Icc`, `isPiecewiseLipschitz1D_lbDegree`,
  `isPiecewiseLipschitz1D_inv_lbDegree`.
- **Degree-normalized kernels and JSQ(2) rates**: `lbDiscreteDegree`, `lbTildeMatrix`,
  `lbTildeGraphon`, `isWeightGraphon_lbTildeGraphon`, `isSymmKernelOnIoc_lbTildeGraphon`,
  `lbPairRate`, `lbUniRate`, `isPiecewiseLipschitzRates_lb`, `lb_discreteDrift_eq`,
  `lb_coeFn_graphonDrift_eq`.
- **Multiplicative Chernoff degree concentration and `‖|tildeG^N - tildeG‖|` bound**:
  `measureReal_lbDiscreteDegree_concentration`, `lbTilde_kernelL2OpNorm_le_of_degree_good`,
  `one_sub_four_div_le_measureReal_lbTilde_kernelL2OpNorm_le`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 3.1 and Section 5.1: `lbGraphon`, `lbDegree`, `lbDiscreteDegree`,
  `lbTildeMatrix`, `lbTildeGraphon`, `lbPairRate`, `lbUniRate`, `lb_discreteDrift_eq`,
  `lb_coeFn_graphonDrift_eq`.
- `arXiv:2405.08623v1`, Section 5.1 (derivation of accuracy bounds):
  `measureReal_lbDiscreteDegree_concentration`, `lbTilde_kernelL2OpNorm_le_of_degree_good`,
  `one_sub_four_div_le_measureReal_lbTilde_kernelL2OpNorm_le`.

## Formalization Notes

- None for Section 5.1 kernel/degree concentration; as noted in the module docs of
  `Papers.arxiv_2405_08623.MeanFieldODE`, the continuum drift display in Section 5.1 writes
  the inflow contribution for `s` without explicitly subtracting the outflow to `s + 1` and
  `s - 1`, whereas `lb_coeFn_graphonDrift_eq` establishes the exact conservative
  inflow-minus-outflow drift identity from `graphonDrift`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. JSQ(2) Graphon and Continuum Degree Profile -/

/-- Load-balancing JSQ(2) graphon `G(u, v) = (1 - |u - v|) / 2`. -/
def lbGraphon (u v : ℝ) : ℝ := (1 - |u - v|) / 2

/-- Unapplied definitional equality for `lbGraphon`. -/
theorem lbGraphon_def : lbGraphon = fun u v ↦ (1 - |u - v|) / 2 := by rfl

/-- Pointwise evaluation of `lbGraphon`. -/
@[simp, grind =]
theorem lbGraphon_apply (u v : ℝ) : lbGraphon u v = (1 - |u - v|) / 2 := by rfl

/-- On `ℝ²`, `lbGraphon` is jointly continuous and hence Borel measurable. -/
lemma measurable_uncurry_lbGraphon : Measurable (Function.uncurry lbGraphon) := by
  have hc : Continuous (Function.uncurry lbGraphon) := by
    change Continuous fun p : ℝ × ℝ ↦ (1 - |p.1 - p.2|) / 2
    fun_prop
  exact hc.measurable

private lemma continuous_lbGraphon_left (u : ℝ) : Continuous (fun v : ℝ ↦ lbGraphon u v) := by
  change Continuous fun v : ℝ ↦ (1 - |u - v|) / 2
  fun_prop

private lemma integrable_lbGraphon (u : ℝ) :
    Integrable (fun v ↦ lbGraphon u v) unitIocMeasure := by
  refine Integrable.of_bound (continuous_lbGraphon_left u).aestronglyMeasurable (1 + |u|) ?_
  filter_upwards [ae_mem_Ioc_unitIocMeasure] with v hv
  rw [lbGraphon_apply, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsub : |1 - (|u - v|)| ≤ 1 + |u - v| :=
    abs_le.mpr ⟨by linarith [abs_nonneg (u - v)], by linarith [abs_nonneg (u - v)]⟩
  have huv : |u - v| ≤ |u| + 1 :=
    (abs_sub u v).trans (add_le_add_right (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) |u|)
  linarith [abs_nonneg u]

/-- `lbGraphon` takes values in `(0, 1]` on `(0, 1]²` and thus satisfies `IsGraphon`. -/
theorem isGraphon_lbGraphon : IsGraphon lbGraphon := by
  rw [isGraphon_def]
  refine ⟨measurable_uncurry_lbGraphon.aestronglyMeasurable, fun u hu v hv ↦ ?_⟩
  have hlt : |u - v| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hv.2, hu.1]⟩
  have hnn : 0 ≤ |u - v| := abs_nonneg (u - v)
  rw [lbGraphon_apply]
  exact ⟨by linarith, by linarith⟩

/-- `lbGraphon` satisfies `IsWeightGraphon`. -/
theorem isWeightGraphon_lbGraphon : IsWeightGraphon lbGraphon :=
  isGraphon_lbGraphon.isWeightGraphon

/-- `lbGraphon` is symmetric on `(0, 1]²`. -/
theorem isSymmKernelOnIoc_lbGraphon : IsSymmKernelOnIoc lbGraphon := fun u _ v _ ↦ by
  rw [lbGraphon_apply, lbGraphon_apply, abs_sub_comm]

/-- `lbGraphon` is globally Lipschitz with constant `1 / 2` on the trivial `(0, 1]` partition. -/
theorem isPiecewiseLipschitzOn_lbGraphon :
    IsPiecewiseLipschitzOn trivialIocPartition (1 / 2) lbGraphon := by
  rw [isPiecewiseLipschitzOn_def]
  refine ⟨by norm_num, fun _ _ u _ u' _ v _ v' _ ↦ ?_⟩
  rw [lbGraphon_apply, lbGraphon_apply]
  have hsub : |(1 - |u - v|) / 2 - (1 - |u' - v'|) / 2| =
      |(|u' - v'| - |u - v|)| / 2 := by
    rw [show (1 - |u - v|) / 2 - (1 - |u' - v'|) / 2 = (|u' - v'| - |u - v|) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(|u' - v'| - |u - v|)| ≤ |(u' - v') - (u - v)| := abs_abs_sub_abs_le _ _
  have hsplit : |(u' - v') - (u - v)| ≤ |u - u'| + |v - v'| := by
    calc |(u' - v') - (u - v)| = |(u' - u) + (v - v')| := by ring_nf
      _ ≤ |u' - u| + |v - v'| := abs_add_le _ _
      _ = |u - u'| + |v - v'| := by rw [abs_sub_comm u' u]
  linarith

/-- Exact continuum degree `d(u) = (2 u - 2 u² + 1) / 4 = ∫₀¹ (1 - |u - v|) / 2 dv` of
`lbGraphon` on `(0, 1]`. -/
def lbDegree (u : ℝ) : ℝ := (2 * u - 2 * u ^ 2 + 1) / 4

/-- Unapplied definitional equality for `lbDegree`. -/
theorem lbDegree_def : lbDegree = fun u ↦ (2 * u - 2 * u ^ 2 + 1) / 4 := by rfl

/-- Pointwise evaluation of `lbDegree`. -/
@[simp, grind =]
theorem lbDegree_apply (u : ℝ) : lbDegree u = (2 * u - 2 * u ^ 2 + 1) / 4 := by rfl

/-- Exact integral formula `∫ v, lbGraphon u v ∂unitIocMeasure = lbDegree u` for `u ∈ (0, 1]`. -/
theorem lbDegree_eq_integral {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ v, lbGraphon u v ∂unitIocMeasure = lbDegree u := by
  rw [← setIntegral_Ioc_eq_integral_unitIocMeasure,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_fn := continuous_lbGraphon_left u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_fn.intervalIntegrable 0 u) (hint_fn.intervalIntegrable u 1)]
  have h1 : ∫ v in (0 : ℝ)..u, lbGraphon u v = u ^ 2 / 4 + (1 - u) * u / 2 := by
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun x : ℝ ↦ ((1 - u) * x + x ^ 2 / 2) / 2) ((1 - (u - v)) / 2) v := by
      intro v _
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - u) * x) (1 - u) v := by
        simpa using (hasDerivAt_id v).const_mul (1 - u)
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) v v := by
        simpa using (hasDerivAt_pow 2 v).div_const 2
      convert (hd1.add hd2).div_const 2 using 1
      ring
    have heq : ∫ v in (0 : ℝ)..u, lbGraphon u v = ∫ v in (0 : ℝ)..u, (1 - (u - v)) / 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hu.1.le] at hv
      rw [lbGraphon_apply, abs_of_nonneg (sub_nonneg.mpr hv.2)]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun v : ℝ ↦ (1 - (u - v)) / 2).intervalIntegrable 0 u)]
    ring
  have h2 : ∫ v in u..1, lbGraphon u v = (1 - u ^ 2) / 4 := by
    have hderiv : ∀ v ∈ Set.uIcc u 1,
        HasDerivAt (fun x : ℝ ↦ ((1 + u) * x - x ^ 2 / 2) / 2) ((1 - (v - u)) / 2) v := by
      intro v _
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + u) * x) (1 + u) v := by
        simpa using (hasDerivAt_id v).const_mul (1 + u)
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) v v := by
        simpa using (hasDerivAt_pow 2 v).div_const 2
      convert (hd1.sub hd2).div_const 2 using 1
      ring
    have heq : ∫ v in u..1, lbGraphon u v = ∫ v in u..1, (1 - (v - u)) / 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hu.2] at hv
      rw [lbGraphon_apply, abs_of_nonpos (sub_nonpos.mpr hv.1), neg_sub]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun v : ℝ ↦ (1 - (v - u)) / 2).intervalIntegrable u 1)]
    ring
  rw [h1, h2, lbDegree_apply]
  ring

/-- On `(0, 1]`, `lbDegree u` lies in `[1 / 4, 3 / 8]`. -/
theorem lbDegree_mem_Icc {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    lbDegree u ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
  rw [lbDegree_apply]
  have h1 : 0 ≤ u * (1 - u) := mul_nonneg hu.1.le (sub_nonneg.mpr hu.2)
  have h2 : 0 ≤ (u - 1 / 2) ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Positive lower bound `1 / 4 ≤ lbDegree u` on `(0, 1]`. -/
lemma lbDegree_ge_quarter {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) : (1 / 4 : ℝ) ≤ lbDegree u :=
  (lbDegree_mem_Icc hu).1

/-- `lbDegree` is globally `1 / 2`-Lipschitz on `(0, 1]`. -/
theorem isPiecewiseLipschitz1D_lbDegree :
    IsPiecewiseLipschitz1D trivialIocPartition (1 / 2) lbDegree := by
  rw [isPiecewiseLipschitz1D_def]
  refine ⟨by norm_num, fun i u hu u' hu' ↦ ?_⟩
  rw [Fin.eq_zero i, trivialIocPartition_cell] at hu hu'
  have hdiff : lbDegree u - lbDegree u' = (1 - (u + u')) / 2 * (u - u') := by
    rw [lbDegree_apply, lbDegree_apply]; ring
  rw [hdiff, abs_mul]
  have hbd : |(1 - (u + u')) / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |1 - (u + u')| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hu.2, hu'.2], by linarith [hu.1, hu'.1]⟩
    linarith
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-- `u ↦ (lbDegree u)⁻¹` is globally `8`-Lipschitz on `(0, 1]`. -/
theorem isPiecewiseLipschitz1D_inv_lbDegree :
    IsPiecewiseLipschitz1D trivialIocPartition 8 (fun u ↦ (lbDegree u)⁻¹) := by
  rw [isPiecewiseLipschitz1D_def]
  refine ⟨by norm_num, fun i u hu u' hu' ↦ ?_⟩
  rw [Fin.eq_zero i, trivialIocPartition_cell] at hu hu'
  have hdu : (1 / 4 : ℝ) ≤ lbDegree u := lbDegree_ge_quarter hu
  have hdu' : (1 / 4 : ℝ) ≤ lbDegree u' := lbDegree_ge_quarter hu'
  have hprod : (1 / 16 : ℝ) ≤ lbDegree u * lbDegree u' := by nlinarith
  have heq : (lbDegree u)⁻¹ - (lbDegree u')⁻¹ =
      (lbDegree u' - lbDegree u) / (lbDegree u * lbDegree u') := by
    have hne : lbDegree u ≠ 0 := by linarith
    have hne' : lbDegree u' ≠ 0 := by linarith
    field_simp
  have hlip : |lbDegree u' - lbDegree u| ≤ (1 / 2) * |u - u'| := by
    rw [abs_sub_comm]
    exact ((isPiecewiseLipschitz1D_def _ _ _).mp isPiecewiseLipschitz1D_lbDegree).2 0
      u hu u' hu'
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < lbDegree u * lbDegree u')]
  calc |lbDegree u' - lbDegree u| / (lbDegree u * lbDegree u')
      ≤ ((1 / 2) * |u - u'|) / (1 / 16) :=
        div_le_div₀ (by positivity) hlip (by norm_num) hprod
    _ = 8 * |u - u'| := by ring

/-! ### 2. Degree-Normalized Kernels and Exact JSQ(2) Rate Correspondences -/

/-- Discrete node degree `d^N(k) = ∑ l, A k l` of node `k` in adjacency matrix `A`. -/
@[expose] def lbDiscreteDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) : ℝ :=
  ∑ l : Fin N, A k l

/-- Unapplied definitional equality for `lbDiscreteDegree`. -/
theorem lbDiscreteDegree_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    lbDiscreteDegree A = fun k ↦ ∑ l : Fin N, A k l := by rfl

/-- Pointwise evaluation of `lbDiscreteDegree`. -/
@[simp, grind =]
theorem lbDiscreteDegree_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    lbDiscreteDegree A k = ∑ l : Fin N, A k l := by rfl

/-- Degree-normalized discrete interaction matrix `\tilde G^N_{kl}` for JSQ(2), setting
isolated-node terms `A k l / d^N(k)` to `0` when `d^N(k) = 0`. -/
@[expose] def lbTildeMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun k l ↦
    (N : ℝ) / 16 * (if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
      (N : ℝ) / 16 * (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)

/-- Unapplied definitional equality for `lbTildeMatrix`. -/
theorem lbTildeMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    lbTildeMatrix A = fun k l ↦
      (N : ℝ) / 16 * (if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
        (N : ℝ) / 16 * (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l) := by
  rfl

/-- Pointwise evaluation of `lbTildeMatrix`. -/
@[simp, grind =]
theorem lbTildeMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) :
    lbTildeMatrix A k l =
      (N : ℝ) / 16 * (if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
        (N : ℝ) / 16 * (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l) := by
  rfl

/-- Symmetry of `lbTildeMatrix A` when `A` is symmetric. -/
lemma lbTildeMatrix_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : ∀ k l, A l k = A k l) (k l : Fin N) :
    lbTildeMatrix A l k = lbTildeMatrix A k l := by
  simp only [lbTildeMatrix_apply, hSymm k l]
  ring

/-- Degree-normalized continuum kernel `\tilde G(u, v) = (G(u, v)/d(u) + G(u, v)/d(v)) / 16`
for JSQ(2) load balancing. -/
def lbTildeGraphon (u v : ℝ) : ℝ :=
  (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) / 16

/-- Unapplied definitional equality for `lbTildeGraphon`. -/
theorem lbTildeGraphon_def :
    lbTildeGraphon = fun u v ↦
      (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) / 16 := by rfl

/-- Pointwise evaluation of `lbTildeGraphon`. -/
@[simp, grind =]
theorem lbTildeGraphon_apply (u v : ℝ) :
    lbTildeGraphon u v = (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) / 16 := by rfl

/-- On `(0, 1]²`, `lbTildeGraphon` is bounded in `[0, 1 / 4] ⊆ [0, 1]` and satisfies
`IsWeightGraphon`. -/
theorem isWeightGraphon_lbTildeGraphon : IsWeightGraphon lbTildeGraphon := by
  rw [isWeightGraphon_def]
  refine ⟨?_, fun u hu v hv ↦ ?_⟩
  · have hc : ContinuousOn (Function.uncurry lbTildeGraphon)
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc 0 1) := by
      have hG : Continuous (fun p : ℝ × ℝ ↦ (1 - |p.1 - p.2|) / 2) := by fun_prop
      have hd1 : Continuous (fun p : ℝ × ℝ ↦ (2 * p.1 - 2 * p.1 ^ 2 + 1) / 4) := by fun_prop
      have hd2 : Continuous (fun p : ℝ × ℝ ↦ (2 * p.2 - 2 * p.2 ^ 2 + 1) / 4) := by fun_prop
      have hsub : ContinuousOn (fun p : ℝ × ℝ ↦
          ((1 - |p.1 - p.2|) / 2 / ((2 * p.1 - 2 * p.1 ^ 2 + 1) / 4) +
            (1 - |p.1 - p.2|) / 2 / ((2 * p.2 - 2 * p.2 ^ 2 + 1) / 4)) / 16)
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc 0 1) :=
        ((hG.continuousOn.div hd1.continuousOn fun p hp ↦ by
            have := lbDegree_ge_quarter hp.1; rw [lbDegree_apply] at this; linarith).add
          (hG.continuousOn.div hd2.continuousOn fun p hp ↦ by
            have := lbDegree_ge_quarter hp.2; rw [lbDegree_apply] at this; linarith)).div_const 16
      exact hsub
    have hm : MeasurableSet (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hae : AEStronglyMeasurable
        ((Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1).indicator (Function.uncurry lbTildeGraphon))
        (unitIocMeasure.prod unitIocMeasure) :=
      (aestronglyMeasurable_indicator_iff hm).mpr (hc.aestronglyMeasurable hm)
    refine hae.congr ?_
    have hprod : ∀ᵐ p ∂(unitIocMeasure.prod unitIocMeasure),
        p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae hm).mpr
        (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
          ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
    exact hprod.mono fun p hp ↦ Set.indicator_of_mem hp _
  · have hG_mem := ((isGraphon_def lbGraphon).mp isGraphon_lbGraphon).2 u hu v hv
    have hG_le : lbGraphon u v ≤ 1 / 2 := by
      rw [lbGraphon_apply]; linarith [abs_nonneg (u - v)]
    have hdu := lbDegree_ge_quarter hu
    have hdv := lbDegree_ge_quarter hv
    have h1 : lbGraphon u v / lbDegree u ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2 : lbGraphon u v / lbDegree v ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hnn1 : 0 ≤ lbGraphon u v / lbDegree u := div_nonneg hG_mem.1.le (by linarith)
    have hnn2 : 0 ≤ lbGraphon u v / lbDegree v := div_nonneg hG_mem.1.le (by linarith)
    rw [lbTildeGraphon_apply]
    exact ⟨by linarith, by linarith⟩

/-- `lbTildeGraphon` is symmetric on `(0, 1]²`. -/
theorem isSymmKernelOnIoc_lbTildeGraphon : IsSymmKernelOnIoc lbTildeGraphon := fun u hu v hv ↦ by
  have hsym := isSymmKernelOnIoc_lbGraphon u hu v hv
  simp only [lbTildeGraphon_apply, hsym]
  ring

/-- `lbTildeGraphon` is globally Lipschitz on `(0, 1]²` with constant `6`. -/
theorem isPiecewiseLipschitzOn_lbTildeGraphon :
    IsPiecewiseLipschitzOn trivialIocPartition 6 lbTildeGraphon := by
  rw [isPiecewiseLipschitzOn_def]
  refine ⟨by norm_num, fun i j u hu u' hu' v hv v' hv' ↦ ?_⟩
  rw [Fin.eq_zero i, trivialIocPartition_cell] at hu hu'
  rw [Fin.eq_zero j, trivialIocPartition_cell] at hv hv'
  have hG_lip : |lbGraphon u v - lbGraphon u' v'| ≤ (1 / 2) * (|u - u'| + |v - v'|) :=
    ((isPiecewiseLipschitzOn_def _ _ _).mp isPiecewiseLipschitzOn_lbGraphon).2 0 0
      u hu u' hu' v hv v' hv'
  have hinv_u : |(lbDegree u)⁻¹ - (lbDegree u')⁻¹| ≤ 8 * |u - u'| :=
    ((isPiecewiseLipschitz1D_def _ _ _).mp isPiecewiseLipschitz1D_inv_lbDegree).2 0 u hu u' hu'
  have hinv_v : |(lbDegree v)⁻¹ - (lbDegree v')⁻¹| ≤ 8 * |v - v'| :=
    ((isPiecewiseLipschitz1D_def _ _ _).mp isPiecewiseLipschitz1D_inv_lbDegree).2 0 v hv v' hv'
  have hG_bdd : |lbGraphon u' v'| ≤ 1 / 2 := by
    have hm := ((isGraphon_def lbGraphon).mp isGraphon_lbGraphon).2 u' hu' v' hv'
    rw [lbGraphon_apply, abs_of_nonneg (by rw [← lbGraphon_apply]; exact hm.1.le)]
    linarith [abs_nonneg (u' - v')]
  have hinv_le : ∀ w ∈ Set.Ioc (0 : ℝ) 1, |(lbDegree w)⁻¹| ≤ 4 := fun w hw ↦ by
    have hd := lbDegree_ge_quarter hw
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hterm (x x' : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
      |lbGraphon u v / lbDegree x - lbGraphon u' v' / lbDegree x'| ≤
        (1 / 2 * (|u - u'| + |v - v'|)) * 4 + 1 / 2 * |(lbDegree x)⁻¹ - (lbDegree x')⁻¹| := by
    have heq : lbGraphon u v / lbDegree x - lbGraphon u' v' / lbDegree x' =
        (lbGraphon u v - lbGraphon u' v') * (lbDegree x)⁻¹ +
          lbGraphon u' v' * ((lbDegree x)⁻¹ - (lbDegree x')⁻¹) := by ring
    rw [heq]
    calc |(lbGraphon u v - lbGraphon u' v') * (lbDegree x)⁻¹ +
            lbGraphon u' v' * ((lbDegree x)⁻¹ - (lbDegree x')⁻¹)|
        ≤ |lbGraphon u v - lbGraphon u' v'| * |(lbDegree x)⁻¹| +
            |lbGraphon u' v'| * |(lbDegree x)⁻¹ - (lbDegree x')⁻¹| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (1 / 2 * (|u - u'| + |v - v'|)) * 4 + 1 / 2 * |(lbDegree x)⁻¹ - (lbDegree x')⁻¹| :=
          add_le_add (mul_le_mul hG_lip (hinv_le x hx) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right hG_bdd (abs_nonneg _))
  have hterm1 : |lbGraphon u v / lbDegree u - lbGraphon u' v' / lbDegree u'| ≤
      2 * (|u - u'| + |v - v'|) + 4 * |u - u'| :=
    (hterm u u' hu).trans (by linarith [hinv_u])
  have hterm2 : |lbGraphon u v / lbDegree v - lbGraphon u' v' / lbDegree v'| ≤
      2 * (|u - u'| + |v - v'|) + 4 * |v - v'| :=
    (hterm v v' hv).trans (by linarith [hinv_v])
  rw [lbTildeGraphon_apply, lbTildeGraphon_apply,
    show (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) / 16 -
        (lbGraphon u' v' / lbDegree u' + lbGraphon u' v' / lbDegree v') / 16 =
      ((lbGraphon u v / lbDegree u - lbGraphon u' v' / lbDegree u') +
        (lbGraphon u v / lbDegree v - lbGraphon u' v' / lbDegree v')) / 16 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  linarith [abs_nonneg (u - u'), abs_nonneg (v - v')]

/-- Rescaled JSQ(2) pairwise transition rate
`16 * λ * (1/2 * 1_{sl = s} + 1_{s < sl}) * 1_{s < K_L}` on queue states `Fin (K_L + 1)` paired with
the normalized interaction kernel `lbTildeGraphon = (G / d) / 16`. -/
def lbPairRate (K_L : ℕ) (lam : ℝ) (_u _v : ℝ) (s s' sl : Fin (K_L + 1)) : ℝ :=
  if s.1 + 1 = s'.1 ∧ s.1 < K_L then
    16 * lam * (if sl = s then 1 / 2 else if s.1 < sl.1 then 1 else 0)
  else 0

/-- Unapplied definitional equality for `lbPairRate`. -/
theorem lbPairRate_def (K_L : ℕ) (lam : ℝ) :
    lbPairRate K_L lam = fun _ _ s s' sl ↦
      if s.1 + 1 = s'.1 ∧ s.1 < K_L then
        16 * lam * (if sl = s then 1 / 2 else if s.1 < sl.1 then 1 else 0)
      else 0 := by rfl

/-- Pointwise evaluation of `lbPairRate`. -/
@[simp, grind =]
theorem lbPairRate_apply (K_L : ℕ) (lam u v : ℝ) (s s' sl : Fin (K_L + 1)) :
    lbPairRate K_L lam u v s s' sl =
      if s.1 + 1 = s'.1 ∧ s.1 < K_L then
        16 * lam * (if sl = s then 1 / 2 else if s.1 < sl.1 then 1 else 0)
      else 0 := by rfl

/-- JSQ(2) unilateral service rate `μ * 1_{s' + 1 = s ∧ 0 < s}` on queue states `Fin (K_L + 1)`. -/
def lbUniRate (K_L : ℕ) (mu : ℝ) (_u : ℝ) (s s' : Fin (K_L + 1)) : ℝ :=
  if s'.1 + 1 = s.1 ∧ 0 < s.1 then mu else 0

/-- Unapplied definitional equality for `lbUniRate`. -/
theorem lbUniRate_def (K_L : ℕ) (mu : ℝ) :
    lbUniRate K_L mu = fun _ s s' ↦ if s'.1 + 1 = s.1 ∧ 0 < s.1 then mu else 0 := by rfl

/-- Pointwise evaluation of `lbUniRate`. -/
@[simp, grind =]
theorem lbUniRate_apply (K_L : ℕ) (mu u : ℝ) (s s' : Fin (K_L + 1)) :
    lbUniRate K_L mu u s s' = if s'.1 + 1 = s.1 ∧ 0 < s.1 then mu else 0 := by rfl

/-- JSQ(2) transition rates satisfy `IsPiecewiseLipschitzRates` on `trivialIocPartition` with
`L_R = 0` and `C_R = max (16 * lam) mu`. -/
theorem isPiecewiseLipschitzRates_lb (K_L : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    IsPiecewiseLipschitzRates trivialIocPartition (max (16 * lam) mu) 0
      (lbUniRate K_L mu) (lbPairRate K_L lam) := by
  rw [isPiecewiseLipschitzRates_iff, isNonnegRates_iff]
  refine ⟨le_max_of_le_right hmu, ⟨fun s s' _ _ _ ↦ ?_, fun s s' sl _ _ _ _ _ ↦ ?_⟩,
    fun s s' u _ ↦ ?_, fun s s' sl u _ v _ ↦ ?_,
    fun s s' ↦ ⟨le_rfl, fun _ u _ u' _ ↦ by simp⟩,
    fun s s' sl ↦ ⟨le_rfl, fun _ _ u _ u' _ v _ v' _ ↦ by simp⟩⟩
  · rw [lbUniRate_apply]; split_ifs <;> [exact hmu; exact le_rfl]
  · rw [lbPairRate_apply]; split_ifs <;> positivity
  · rw [lbUniRate_apply]; split_ifs
    · rw [abs_of_nonneg hmu]; exact le_max_right _ _
    · rw [abs_zero]; exact le_max_of_le_right hmu
  · rw [lbPairRate_apply]; split_ifs
    · rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
      exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans (le_max_left _ _)
    · rw [abs_mul, abs_one, mul_one, abs_of_nonneg (by positivity)]; exact le_max_left _ _
    · rw [mul_zero, abs_zero]; exact le_max_of_le_right hmu
    · rw [abs_zero]; exact le_max_of_le_right hmu

private lemma sum_ite_half_add_gt {K_L : ℕ} (a : Fin (K_L + 1)) (w : Fin (K_L + 1) → ℝ) :
    (∑ sl : Fin (K_L + 1), if sl = a then 1 / 2 * w a else if a.1 < sl.1 then w sl else 0) =
      1 / 2 * w a + ∑ sl : Fin (K_L + 1), if a.1 < sl.1 then w sl else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]; congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun sl hsl ↦
    by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hsl)]

/-- Exact finite-`N` JSQ(2) drift identity showing `discreteDrift` on
`(lbUniRate, lbPairRate, lbTildeMatrix A)` matches the conservative JSQ(2) arrival and service
transitions. -/
theorem lb_discreteDrift_eq {K_L N : ℕ} (hN : 0 < N) (lam mu : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → Fin (K_L + 1) → ℝ)
    (k : Fin N) (s : Fin (K_L + 1)) :
    discreteDrift (sampleUniRates (lbUniRate K_L mu) N)
        (samplePairRates (lbPairRate K_L lam) N) (lbTildeMatrix A) X k s =
      (if 0 < s.1 then
        let sp : Fin (K_L + 1) := ⟨s.1 - 1, by omega⟩
        X k sp * lam * ∑ l : Fin N,
          ((if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
            (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)) *
          (1 / 2 * X l sp + ∑ sl : Fin (K_L + 1), if sp.1 < sl.1 then X l sl else 0)
      else 0) -
      (if s.1 < K_L then
        X k s * lam * ∑ l : Fin N,
          ((if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
            (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)) *
          (1 / 2 * X l s + ∑ sl : Fin (K_L + 1), if s.1 < sl.1 then X l sl else 0)
      else 0) +
      (if hsn : s.1 < K_L then mu * X k ⟨s.1 + 1, by omega⟩ else 0) -
      (if 0 < s.1 then mu * X k s else 0) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discreteDrift_eq_inflow_sub_outflow]
  simp_rw [discreteTransitionRate_def, sampleUniRates_apply, samplePairRates_apply]
  have hfactor (a b : Fin (K_L + 1)) (hab : a.1 + 1 = b.1 ∧ a.1 < K_L) :
      X k a * ∑ l : Fin N, ∑ sl : Fin (K_L + 1),
        lbPairRate K_L lam (gridPoint N k) (gridPoint N l) a b sl *
          (lbTildeMatrix A k l / (N : ℝ)) * X l sl =
      X k a * lam * ∑ l : Fin N,
        ((if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
          (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)) *
        (1 / 2 * X l a + ∑ sl : Fin (K_L + 1), if a.1 < sl.1 then X l sl else 0) := by
    have htilde (l : Fin N) : lbTildeMatrix A k l / (N : ℝ) =
        ((if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
          (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)) / 16 := by
      rw [lbTildeMatrix_apply]; field_simp [hNr]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    set degSum : ℝ :=
      (if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
        (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)
    have hterm (sl : Fin (K_L + 1)) :
        lbPairRate K_L lam (gridPoint N k) (gridPoint N l) a b sl *
          (lbTildeMatrix A k l / (N : ℝ)) * X l sl =
        lam * degSum * (if sl = a then 1 / 2 * X l a else if a.1 < sl.1 then X l sl else 0) := by
      rw [lbPairRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hab h, htilde l]
      change 16 * lam * (if sl = a then 1 / 2 else if a.1 < sl.1 then 1 else 0) *
          (degSum / 16) * X l sl =
        lam * degSum * (if sl = a then 1 / 2 * X l a else if a.1 < sl.1 then X l sl else 0)
      by_cases h1 : sl = a
      · subst h1; simp only [↓reduceIte]; ring
      · simp only [h1, ↓reduceIte]; split_ifs <;> ring
    have hinner : (∑ sl : Fin (K_L + 1),
          lbPairRate K_L lam (gridPoint N k) (gridPoint N l) a b sl *
            (lbTildeMatrix A k l / (N : ℝ)) * X l sl) =
        lam * degSum *
          (1 / 2 * X l a + ∑ sl : Fin (K_L + 1), if a.1 < sl.1 then X l sl else 0) := by
      simp_rw [hterm, ← Finset.mul_sum, sum_ite_half_add_gt a (X l)]
    rw [hinner]; ring
  have huni_in : (∑ s' : Fin (K_L + 1), X k s' * lbUniRate K_L mu (gridPoint N k) s' s) =
      if hsn : s.1 < K_L then mu * X k ⟨s.1 + 1, by omega⟩ else 0 := by
    by_cases hsn : s.1 < K_L
    · simp only [hsn, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
      · rw [lbUniRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, Nat.succ_pos _⟩ h]; ring
      · intro s' _ hs'
        have hne : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ hs' (Fin.ext h1.symm)
        rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hsn, ↓reduceDIte]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hne : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ by omega
      rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have huni_out : (∑ s' : Fin (K_L + 1), X k s * lbUniRate K_L mu (gridPoint N k) s s') =
      if 0 < s.1 then mu * X k s else 0 := by
    by_cases hs0 : 0 < s.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
      · simp only [lbUniRate_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hs0⟩ h]; ring
      · intro s' _ hs'
        have hne : ¬ (s'.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨h1, _⟩ ↦ by
          apply hs'; ext; dsimp only; omega
        rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hne : ¬ (s'.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨_, h2⟩ ↦ hs0 h2
      rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have hpair_in : (∑ s' : Fin (K_L + 1), X k s' * ∑ l : Fin N, ∑ sl : Fin (K_L + 1),
        lbPairRate K_L lam (gridPoint N k) (gridPoint N l) s' s sl *
          (lbTildeMatrix A k l / (N : ℝ)) * X l sl) =
      if 0 < s.1 then
        let sp : Fin (K_L + 1) := ⟨s.1 - 1, by omega⟩
        X k sp * lam * ∑ l : Fin N,
          ((if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
            (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)) *
          (1 / 2 * X l sp + ∑ sl : Fin (K_L + 1), if sp.1 < sl.1 then X l sl else 0)
      else 0 := by
    by_cases hs0 : 0 < s.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
      · exact hfactor ⟨s.1 - 1, by omega⟩ s ⟨by dsimp only; omega, by dsimp only; omega⟩
      · intro s' _ hs'
        have hne : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_L) := fun ⟨h1, _⟩ ↦ by
          apply hs'; ext; dsimp only; omega
        simp [lbPairRate_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hne : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_L) := fun ⟨h1, _⟩ ↦ by omega
      simp [lbPairRate_apply, hne]
  have hpair_out : (∑ s' : Fin (K_L + 1), X k s * ∑ l : Fin N, ∑ sl : Fin (K_L + 1),
        lbPairRate K_L lam (gridPoint N k) (gridPoint N l) s s' sl *
          (lbTildeMatrix A k l / (N : ℝ)) * X l sl) =
      if s.1 < K_L then
        X k s * lam * ∑ l : Fin N,
          ((if lbDiscreteDegree A k = 0 then 0 else A k l / lbDiscreteDegree A k) +
            (if lbDiscreteDegree A l = 0 then 0 else A k l / lbDiscreteDegree A l)) *
          (1 / 2 * X l s + ∑ sl : Fin (K_L + 1), if s.1 < sl.1 then X l sl else 0)
      else 0 := by
    by_cases hsn : s.1 < K_L
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsn h, Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
      · exact hfactor s ⟨s.1 + 1, by omega⟩ ⟨rfl, hsn⟩
      · intro s' _ hs'
        have hne : ¬ (s.1 + 1 = s'.1 ∧ s.1 < K_L) := fun ⟨h1, _⟩ ↦ hs' (Fin.ext h1.symm)
        simp [lbPairRate_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsn]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      simp [lbPairRate_apply, hsn]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    huni_in, huni_out, hpair_in, hpair_out]
  ring

/-- Almost-everywhere continuum JSQ(2) drift identity identifying `graphonDrift` on
`(lbUniRate, lbPairRate, lbTildeGraphon)` with the conservative inflow-minus-outflow integral
equation. -/
theorem lb_coeFn_graphonDrift_eq {K_L : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (x : GraphonStateL2 (Fin (K_L + 1))) (s : Fin (K_L + 1)) :
    (graphonDrift (lbUniRate K_L mu) (lbPairRate K_L lam) lbTildeGraphon x s : ℝ → ℝ)
      =ᵐ[unitIocMeasure] fun u ↦
        (if 0 < s.1 then
          let sp : Fin (K_L + 1) := ⟨s.1 - 1, by omega⟩
          x sp u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
            (1 / 2 * x sp v + ∑ sl : Fin (K_L + 1), if sp.1 < sl.1 then x sl v else 0)
            ∂unitIocMeasure
        else 0) -
        (if s.1 < K_L then
          x s u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
            (1 / 2 * x s v + ∑ sl : Fin (K_L + 1), if s.1 < sl.1 then x sl v else 0)
            ∂unitIocMeasure
        else 0) +
        (if hsn : s.1 < K_L then mu * x ⟨s.1 + 1, by omega⟩ u else 0) -
        (if 0 < s.1 then mu * x s u else 0) := by
  have hR := (isPiecewiseLipschitzRates_lb K_L hlam hmu).isBoundedRates
  have hG := isWeightGraphon_lbTildeGraphon.isBoundedKernelOnIoc
  filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_graphonDrift hR hG x s] with u _ hdrift
  rw [hdrift]
  have huni_eq : (∑ s' : Fin (K_L + 1), continuumUniMatrix (lbUniRate K_L mu) u s s' * x s' u) =
      (if hsn : s.1 < K_L then mu * x ⟨s.1 + 1, by omega⟩ u else 0) -
        (if 0 < s.1 then mu * x s u else 0) := by
    have hout : (∑ st ∈ Finset.univ.erase s, lbUniRate K_L mu u s st) =
        if 0 < s.1 then mu else 0 := by
      by_cases hs0 : 0 < s.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
        · simp only [lbUniRate_apply]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hs0⟩ h]
        · intro st _ hne
          have hfalse : ¬ (st.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨h1, _⟩ ↦ by
            apply hne; ext; dsimp only; omega
          rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
        · intro hmem; exfalso; apply hmem
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
        refine Finset.sum_eq_zero fun st _ ↦ ?_
        have hfalse : ¬ (st.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨_, h2⟩ ↦ hs0 h2
        rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
    have hin_sum : (∑ s' ∈ Finset.univ.erase s, lbUniRate K_L mu u s' s * x s' u) =
        if hsn : s.1 < K_L then mu * x ⟨s.1 + 1, by omega⟩ u else 0 := by
      by_cases hsn : s.1 < K_L
      · simp only [hsn, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
        · rw [lbUniRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, Nat.succ_pos _⟩ h]
        · intro s' _ hne
          have hfalse : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ hne (Fin.ext h1.symm)
          rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul]
        · intro hmem; exfalso; apply hmem
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩
      · simp only [hsn, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        have hfalse : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ by omega
        rw [lbUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), continuumUniMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hout]
    have hrest : (∑ s' ∈ Finset.univ.erase s,
          continuumUniMatrix (lbUniRate K_L mu) u s s' * x s' u) =
        ∑ s' ∈ Finset.univ.erase s, lbUniRate K_L mu u s' s * x s' u :=
      Finset.sum_congr rfl fun s' hs' ↦ by
        rw [continuumUniMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')]
    rw [hrest, hin_sum]
    split_ifs <;> ring
  have hpair_term (a b : Fin (K_L + 1)) (hab : b.1 + 1 = a.1 ∧ b.1 < K_L) :
      x b u * ∫ v, (∑ sl : Fin (K_L + 1),
        lbPairRate K_L lam u v b a sl * lbTildeGraphon u v * x sl v) ∂unitIocMeasure =
      x b u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
        (1 / 2 * x b v + ∑ sl : Fin (K_L + 1), if b.1 < sl.1 then x sl v else 0)
        ∂unitIocMeasure := by
    have hsum_fn : (fun v ↦ ∑ sl : Fin (K_L + 1),
          lbPairRate K_L lam u v b a sl * lbTildeGraphon u v * x sl v) =
        fun v ↦ lam * ((lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
          (1 / 2 * x b v + ∑ sl : Fin (K_L + 1), if b.1 < sl.1 then x sl v else 0)) := by
      ext v
      have hterm (sl : Fin (K_L + 1)) :
          lbPairRate K_L lam u v b a sl * lbTildeGraphon u v * x sl v =
          lam * ((lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
            (if sl = b then 1 / 2 * x b v else if b.1 < sl.1 then x sl v else 0)) := by
        rw [lbPairRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hab h, lbTildeGraphon_apply]
        by_cases h1 : sl = b
        · subst h1; simp only [↓reduceIte]; ring
        · simp only [h1, ↓reduceIte]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, sum_ite_half_add_gt b (fun sl ↦ x sl v)]
    rw [hsum_fn, integral_const_mul]
    ring
  have hpair_eq : (∑ s' : Fin (K_L + 1), x s' u * ∫ v, (∑ sl : Fin (K_L + 1),
        continuumPairMatrix (lbPairRate K_L lam) u v s s' sl * lbTildeGraphon u v * x sl v)
        ∂unitIocMeasure) =
      (if 0 < s.1 then
        let sp : Fin (K_L + 1) := ⟨s.1 - 1, by omega⟩
        x sp u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
          (1 / 2 * x sp v + ∑ sl : Fin (K_L + 1), if sp.1 < sl.1 then x sl v else 0)
          ∂unitIocMeasure
      else 0) -
      (if s.1 < K_L then
        x s u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
          (1 / 2 * x s v + ∑ sl : Fin (K_L + 1), if s.1 < sl.1 then x sl v else 0)
          ∂unitIocMeasure
      else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hdiag : x s u * ∫ v, (∑ sl : Fin (K_L + 1),
          continuumPairMatrix (lbPairRate K_L lam) u v s s sl * lbTildeGraphon u v * x sl v)
          ∂unitIocMeasure =
        -(if s.1 < K_L then
          x s u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
            (1 / 2 * x s v + ∑ sl : Fin (K_L + 1), if s.1 < sl.1 then x sl v else 0)
            ∂unitIocMeasure
        else 0) := by
      by_cases hsn : s.1 < K_L
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsn h]
        have hneg_eq : (fun v ↦ ∑ sl : Fin (K_L + 1),
              continuumPairMatrix (lbPairRate K_L lam) u v s s sl * lbTildeGraphon u v * x sl v) =
            fun v ↦ -(∑ sl : Fin (K_L + 1),
              lbPairRate K_L lam u v s ⟨s.1 + 1, by omega⟩ sl * lbTildeGraphon u v * x sl v) := by
          ext v; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun sl _ ↦ ?_
          rw [continuumPairMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            neg_mul, neg_mul]
          congr 1
          rw [Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
          · intro st _ hne
            have hfalse : ¬ (s.1 + 1 = st.1 ∧ s.1 < K_L) := fun ⟨h1, _⟩ ↦ hne (Fin.ext h1.symm)
            rw [lbPairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
          · intro hmem; exfalso; apply hmem
            exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩
        rw [hneg_eq, integral_neg, mul_neg, hpair_term ⟨s.1 + 1, by omega⟩ s ⟨rfl, hsn⟩]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsn, neg_zero]
        have hzero_fn : (fun v ↦ ∑ sl : Fin (K_L + 1),
              continuumPairMatrix (lbPairRate K_L lam) u v s s sl * lbTildeGraphon u v * x sl v) =
            0 := by
          ext v; refine Finset.sum_eq_zero fun sl _ ↦ ?_
          rw [continuumPairMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hsum0 : ∑ st ∈ Finset.univ.erase s, lbPairRate K_L lam u v s st sl = 0 :=
            Finset.sum_eq_zero fun st _ ↦ by
              rw [lbPairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsn]
          rw [hsum0, neg_zero, zero_mul, zero_mul]
        rw [hzero_fn]; simp
    have hoff : (∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v, (∑ sl : Fin (K_L + 1),
          continuumPairMatrix (lbPairRate K_L lam) u v s s' sl * lbTildeGraphon u v * x sl v)
          ∂unitIocMeasure) =
        if 0 < s.1 then
          let sp : Fin (K_L + 1) := ⟨s.1 - 1, by omega⟩
          x sp u * lam * ∫ v, (lbGraphon u v / lbDegree u + lbGraphon u v / lbDegree v) *
            (1 / 2 * x sp v + ∑ sl : Fin (K_L + 1), if sp.1 < sl.1 then x sl v else 0)
            ∂unitIocMeasure
        else 0 := by
      have hcongr : (∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v, (∑ sl : Fin (K_L + 1),
            continuumPairMatrix (lbPairRate K_L lam) u v s s' sl * lbTildeGraphon u v * x sl v)
            ∂unitIocMeasure) =
          ∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v, (∑ sl : Fin (K_L + 1),
            lbPairRate K_L lam u v s' s sl * lbTildeGraphon u v * x sl v) ∂unitIocMeasure :=
        Finset.sum_congr rfl fun s' hs' ↦ by
          congr 2; ext v; refine Finset.sum_congr rfl fun sl _ ↦ ?_
          rw [continuumPairMatrix_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')]
      rw [hcongr]
      by_cases hs0 : 0 < s.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
        · exact hpair_term s ⟨s.1 - 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
        · intro s' _ hne
          have hfalse : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_L) := fun ⟨h1, _⟩ ↦ by
            apply hne; ext; dsimp only; omega
          have h0 : (fun v ↦ ∑ sl : Fin (K_L + 1),
                lbPairRate K_L lam u v s' s sl * lbTildeGraphon u v * x sl v) = 0 := by
            ext v; refine Finset.sum_eq_zero fun sl _ ↦ ?_
            rw [lbPairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul, zero_mul]
          rw [h0]; simp
        · intro hmem; exfalso; apply hmem
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        have hfalse : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_L) := fun ⟨h1, _⟩ ↦ by omega
        have h0 : (fun v ↦ ∑ sl : Fin (K_L + 1),
              lbPairRate K_L lam u v s' s sl * lbTildeGraphon u v * x sl v) = 0 := by
          ext v; refine Finset.sum_eq_zero fun sl _ ↦ ?_
          rw [lbPairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul, zero_mul]
        rw [h0]; simp
    rw [hdiag, hoff]; ring
  rw [huni_eq, hpair_eq]
  ring

/-! ### 3. Multiplicative Chernoff Degree Concentration and `‖|tildeG^N - tildeG‖|` Bound -/

/-- Exact discrete-vs-continuum Riemann error for `lbGraphon` on a uniform grid: for all `0 < N`
and `k : Fin N`, `|∑ l ≠ k, lbGraphon (k/N) (l/N) - N * lbDegree (k/N)| ≤ 1`. -/
lemma abs_sum_ne_lbGraphon_sub_mul_lbDegree_le {N : ℕ} (hN : 0 < N) (k : Fin N) :
    |(∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l)) -
        (N : ℝ) * lbDegree (gridPoint N k)| ≤ 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let u : ℝ := gridPoint N k
  have hu : u ∈ Set.Ioc (0 : ℝ) 1 := gridPoint_mem_Ioc k
  have hd_eq : (N : ℝ) * lbDegree u =
      (N : ℝ) * ∫ v, lbGraphon u v ∂unitIocMeasure := by rw [lbDegree_eq_integral hu]
  have hint := integrable_lbGraphon u
  have hsum_int : (N : ℝ) * ∫ v, lbGraphon u v ∂unitIocMeasure =
      ∑ l : Fin N, (N : ℝ) * ∫ v in iocCell N l, lbGraphon u v ∂unitIocMeasure := by
    have hsum_res : ∫ v, lbGraphon u v ∂unitIocMeasure =
        ∑ l : Fin N, ∫ v in iocCell N l, lbGraphon u v ∂unitIocMeasure := by
      have hres : ∫ v, lbGraphon u v ∂unitIocMeasure =
          ∫ v in ⋃ l : Fin N, iocCell N l, lbGraphon u v ∂unitIocMeasure := by
        rw [iUnion_iocCell hN, Measure.restrict_eq_self_of_ae_mem ae_mem_Ioc_unitIocMeasure]
      rw [hres, integral_iUnion_fintype (fun l ↦ measurableSet_iocCell N l)
        (fun _ _ h ↦ disjoint_iocCell h) (fun _ ↦ hint.integrableOn)]
    rw [hsum_res, Finset.mul_sum]
  have hcell_err (l : Fin N) :
      |lbGraphon u (gridPoint N l) -
          (N : ℝ) * ∫ v in iocCell N l, lbGraphon u v ∂unitIocMeasure| ≤ 1 / (2 * (N : ℝ)) := by
    have hconst : lbGraphon u (gridPoint N l) =
        (N : ℝ) * ∫ _v in iocCell N l, lbGraphon u (gridPoint N l) ∂unitIocMeasure := by
      simp [measureReal_iocCell, hNr.ne']
    rw [hconst, ← mul_sub, ← integral_sub (integrable_const _) hint.integrableOn]
    rw [abs_mul, abs_of_pos hNr]
    have hint_c : ∫ _v in iocCell N l, (1 / (2 * (N : ℝ))) ∂unitIocMeasure =
        (N : ℝ)⁻¹ * (1 / (2 * (N : ℝ))) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_iocCell]
    have hle : |∫ v in iocCell N l, (lbGraphon u (gridPoint N l) - lbGraphon u v) ∂unitIocMeasure| ≤
        (N : ℝ)⁻¹ * (1 / (2 * (N : ℝ))) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_ae ((integrable_const _).sub hint.integrableOn).abs
        (integrable_const _) ?_).trans_eq hint_c
      filter_upwards [ae_restrict_mem (measurableSet_iocCell N l)] with v hv
      have hlip := ((isPiecewiseLipschitzOn_def _ _ _).mp isPiecewiseLipschitzOn_lbGraphon).2 0 0
        u hu u hu (gridPoint N l) (gridPoint_mem_Ioc l) v (iocCell_subset_Ioc l hv)
      rw [sub_self, abs_zero, zero_add] at hlip
      calc |lbGraphon u (gridPoint N l) - lbGraphon u v|
          ≤ 1 / 2 * |gridPoint N l - v| := hlip
        _ ≤ 1 / 2 * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (by rw [abs_sub_comm]; exact abs_sub_gridPoint_le_of_mem_iocCell hv) (by norm_num)
        _ = 1 / (2 * (N : ℝ)) := by ring
    calc (N : ℝ) * |∫ v in iocCell N l, _ ∂unitIocMeasure|
        ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (1 / (2 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hle hNr.le
      _ = 1 / (2 * (N : ℝ)) := by field_simp [hNr.ne']
  have hdiff_all :
      |(∑ l : Fin N, lbGraphon u (gridPoint N l)) - (N : ℝ) * lbDegree u| ≤ 1 / 2 := by
    rw [hd_eq, hsum_int, ← Finset.sum_sub_distrib]
    calc |∑ l : Fin N, (lbGraphon u (gridPoint N l) -
            (N : ℝ) * ∫ v in iocCell N l, lbGraphon u v ∂unitIocMeasure)|
        ≤ ∑ l : Fin N, |lbGraphon u (gridPoint N l) -
            (N : ℝ) * ∫ v in iocCell N l, lbGraphon u v ∂unitIocMeasure| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin N, (1 / (2 * (N : ℝ))) := Finset.sum_le_sum fun l _ ↦ hcell_err l
      _ = (N : ℝ) * (1 / (2 * (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / 2 := by field_simp [hNr.ne']
  have hdiag_le : |lbGraphon u u| ≤ 1 / 2 := by
    rw [lbGraphon_apply, sub_self, abs_zero, sub_zero]; norm_num
  have herase : (∑ l ∈ Finset.univ.erase k, lbGraphon u (gridPoint N l)) - (N : ℝ) * lbDegree u =
      ((∑ l : Fin N, lbGraphon u (gridPoint N l)) - (N : ℝ) * lbDegree u) - lbGraphon u u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
  rw [herase]
  exact (abs_sub _ _).trans (by linarith)

/-- Row-wise independent edge extractor for a loopless stochastic graph sample `A` around node `k`:
indexes `l ∈ Finset.univ.erase k` onto `UpperTriIdx N`. -/
private def rowEdgeIdx {N : ℕ} (k l : Fin N) (hlk : l ≠ k) : UpperTriIdx N :=
  if h : k < l then ⟨(k, l), h⟩ else ⟨(l, k), lt_of_le_of_ne (not_lt.mp h) hlk⟩

private lemma rowEdgeIdx_injective {N : ℕ} (k : Fin N) :
    ∀ l₁ (hl₁ : l₁ ∈ Finset.univ.erase k) l₂ (hl₂ : l₂ ∈ Finset.univ.erase k),
      rowEdgeIdx k l₁ (Finset.ne_of_mem_erase hl₁) =
        rowEdgeIdx k l₂ (Finset.ne_of_mem_erase hl₂) → l₁ = l₂ := by
  intro l₁ hl₁ l₂ hl₂ heq
  have h1 : l₁ ≠ k := Finset.ne_of_mem_erase hl₁
  have h2 : l₂ ≠ k := Finset.ne_of_mem_erase hl₂
  dsimp [rowEdgeIdx] at heq
  split_ifs at heq with hk1 hk2 hk2
  · exact congrArg (fun p : UpperTriIdx N ↦ p.1.2) heq
  · exfalso; exact h2 (congrArg (fun p : UpperTriIdx N ↦ p.1.1) heq).symm
  · exfalso; exact h1 (congrArg (fun p : UpperTriIdx N ↦ p.1.1) heq)
  · exact congrArg (fun p : UpperTriIdx N ↦ p.1.1) heq

private lemma log_le_div_144_add_four {N : ℕ} (hN : 360 ≤ N) :
    Real.log (N : ℝ) ≤ (N : ℝ) / 144 + 4 := by
  have hNr : (360 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < (N : ℝ) / 144)
  rw [Real.log_div hNpos.ne' (by norm_num)] at h
  have h144 : Real.log 144 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have h271 : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h271; linarith
  linarith

/-- Multiplicative Chernoff concentration for all discrete node degrees `lbDiscreteDegree (A ω) k`
simultaneously: for `N ≥ 360`, with probability at least `1 - 2 / N`, every node `k` satisfies
`N / 20 ≤ d^N(k)` and
`|N / d^N(k) - 1 / lbDegree (gridPoint N k)| ≤ 240 √(6 log N / N) + 80 / N`. -/
theorem measureReal_lbDiscreteDegree_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 360 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hSample : IsLooplessStochasticGraphSample lbGraphon N A P) :
    1 - 2 / (N : ℝ) ≤
      P.real {ω | ∀ k : Fin N,
        (N : ℝ) / 20 ≤ lbDiscreteDegree (A ω) k ∧
        |(N : ℝ) / lbDiscreteDegree (A ω) k - 1 / lbDegree (gridPoint N k)| ≤
          240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ)} := by
  have hNr : (360 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_lin := log_le_div_144_add_four hN
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rcases (isLooplessStochasticGraphSample_iff lbGraphon N A P).mp hSample with
    ⟨hSample_s, hDiag⟩
  rcases (isStochasticGraphSample_iff lbGraphon N A P).mp hSample_s with
    ⟨hSymm, hMeas, _, hBin, hIndep, hInt⟩
  let γ (k : Fin N) : ℝ :=
    Real.sqrt (3 * Real.log ((N : ℝ) ^ 2) /
      ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l))
  have hmu_bounds (k : Fin N) :
      (N : ℝ) / 5 ≤ ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l) ∧
        ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l) ≤ (N : ℝ) := by
    have herr := abs_sum_ne_lbGraphon_sub_mul_lbDegree_le (by omega : 0 < N) k
    have hd_mem := lbDegree_mem_Icc (gridPoint_mem_Ioc k)
    have h1 : (N : ℝ) / 4 ≤ (N : ℝ) * lbDegree (gridPoint N k) := by nlinarith [hd_mem.1]
    have h2 : (N : ℝ) * lbDegree (gridPoint N k) ≤ 3 * (N : ℝ) / 8 := by nlinarith [hd_mem.2]
    rw [abs_sub_le_iff] at herr
    exact ⟨by linarith, by linarith⟩
  have hγ_bounds (k : Fin N) : 0 ≤ γ k ∧ γ k ≤ 3 / 4 := by
    have hmu := hmu_bounds k
    have hmu_pos : 0 < ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l) := by
      linarith
    have hlog2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
      rw [Real.log_pow]; push_cast; ring
    have hlog_bd : 3 * (2 * Real.log (N : ℝ)) ≤ 9 / 16 * ((N : ℝ) / 5) := by linarith
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc γ k ≤ Real.sqrt (9 / 16) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_iff₀ hmu_pos, hlog2]
          linarith [hmu.1]
      _ = 3 / 4 := by rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let badUp (k : Fin N) : Set Ω :=
    {ω | (1 + γ k) * ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l) ≤
      lbDiscreteDegree (A ω) k}
  let badDn (k : Fin N) : Set Ω :=
    {ω | lbDiscreteDegree (A ω) k ≤
      (1 - γ k) * ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l)}
  have hdeg_meas (k : Fin N) : Measurable (fun ω ↦ lbDiscreteDegree (A ω) k) :=
    Finset.measurable_sum Finset.univ fun l _ ↦ hMeas k l
  have hrow_indep (k : Fin N) :
      ProbabilityTheory.iIndepFun (fun (l : {l : Fin N // l ∈ Finset.univ.erase k}) ω ↦
        A ω k l.1) P := by
    let g : {l : Fin N // l ∈ Finset.univ.erase k} → UpperTriIdx N := fun l ↦
      rowEdgeIdx k l.1 (Finset.ne_of_mem_erase l.2)
    have hg_inj : Function.Injective g := fun l₁ l₂ heq ↦ Subtype.ext <|
      rowEdgeIdx_injective k l₁.1 l₁.2 l₂.1 l₂.2 heq
    have hpre := hIndep.precomp hg_inj
    have hfun : (fun (l : {l : Fin N // l ∈ Finset.univ.erase k}) ω ↦ A ω k l.1) =
        fun l ω ↦ A ω (g l).1.1 (g l).1.2 := by
      ext l ω; dsimp only [g, rowEdgeIdx]
      split_ifs with hk
      · rfl
      · exact hSymm ω l.1 k
    rwa [hfun]
  have hrow_bounds (k : Fin N) :
      P.real (badUp k) ≤ 1 / (N : ℝ) ^ 2 ∧ P.real (badDn k) ≤ 1 / (N : ℝ) ^ 2 := by
    have hX_meas : ∀ l ∈ (Finset.univ : Finset {l : Fin N // l ∈ Finset.univ.erase k}),
        AEMeasurable (fun ω ↦ A ω k l.1) P := fun l _ ↦ (hMeas k l.1).aemeasurable
    have hX_01 : ∀ l ∈ (Finset.univ : Finset {l : Fin N // l ∈ Finset.univ.erase k}),
        ∀ᵐ ω ∂P, A ω k l.1 ∈ Set.Icc (0 : ℝ) 1 := fun l _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase l.2) with hlk | hkl
      · have hb := hBin ω ⟨(l.1, k), hlk⟩
        rw [hSymm ω l.1 k]; rcases hb with h | h <;> simp [h]
      · rcases hBin ω ⟨(k, l.1), hkl⟩ with h | h <;> simp [h]
    have hX_int_eq (l : {l : Fin N // l ∈ Finset.univ.erase k}) :
        ∫ ω, A ω k l.1 ∂P = lbGraphon (gridPoint N k) (gridPoint N l.1) := by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase l.2) with hlk | hkl
      · have heq : (fun ω ↦ A ω k l.1) = fun ω ↦ A ω l.1 k := funext fun ω ↦ hSymm ω l.1 k
        rw [heq, hInt ⟨(l.1, k), hlk⟩]
        exact isSymmKernelOnIoc_lbGraphon _ (gridPoint_mem_Ioc l.1) _ (gridPoint_mem_Ioc k)
      · exact hInt ⟨(k, l.1), hkl⟩
    have hsum_X (ω : Ω) : (∑ l : {l : Fin N // l ∈ Finset.univ.erase k}, A ω k l.1) =
        lbDiscreteDegree (A ω) k := by
      rw [lbDiscreteDegree_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hDiag ω k,
        zero_add]
      exact (Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ Iff.rfl) (fun l ↦ A ω k l)).symm
    have hsum_int :
        (∑ l : {l : Fin N // l ∈ Finset.univ.erase k}, ∫ ω, A ω k l.1 ∂P) =
          ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l) := by
      simp_rw [hX_int_eq]
      exact (Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ Iff.rfl)
        (fun l ↦ lbGraphon (gridPoint N k) (gridPoint N l))).symm
    have hup_raw := (hrow_indep k).measureReal_sum_ge_one_add_mul_le_exp_div_three
      hX_meas hX_01 (hγ_bounds k).1 ((hγ_bounds k).2.trans (by norm_num))
    have hdn_raw := (hrow_indep k).measureReal_sum_le_one_sub_mul_le_exp
      hX_meas hX_01 (hγ_bounds k).1
    simp_rw [hsum_X, hsum_int] at hup_raw hdn_raw
    set μk : ℝ := ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l)
    have hμk_pos : 0 < μk := by linarith [(hmu_bounds k).1]
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) ^ 2) :=
      Real.log_nonneg (by norm_cast; nlinarith : (1 : ℝ) ≤ (N : ℝ) ^ 2)
    have hsq : γ k ^ 2 = 3 * Real.log ((N : ℝ) ^ 2) / μk := by
      change (Real.sqrt (3 * Real.log ((N : ℝ) ^ 2) / μk)) ^ 2 = _
      exact Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hlog_nn) hμk_pos.le)
    have hexp_up : Real.exp (-μk * γ k ^ 2 / 3) = 1 / (N : ℝ) ^ 2 := by
      have harg : -μk * γ k ^ 2 / 3 = -Real.log ((N : ℝ) ^ 2) := by
        rw [hsq]; field_simp [hμk_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hexp_dn : Real.exp (-μk * γ k ^ 2 / 2) ≤ 1 / (N : ℝ) ^ 2 := by
      rw [← hexp_up]; refine Real.exp_le_exp.mpr ?_
      linarith [mul_nonneg hμk_pos.le (sq_nonneg (γ k))]
    exact ⟨hup_raw.trans_eq hexp_up, hdn_raw.trans hexp_dn⟩
  let E_bad : Set Ω := (⋃ k : Fin N, badUp k) ∪ (⋃ k : Fin N, badDn k)
  have hE_meas : MeasurableSet E_bad :=
    (MeasurableSet.iUnion fun k ↦ (hdeg_meas k) measurableSet_Ici).union
      (MeasurableSet.iUnion fun k ↦ (hdeg_meas k) measurableSet_Iic)
  have hE_prob : P.real E_bad ≤ 2 / (N : ℝ) := by
    have hsum_card : (Finset.sum Finset.univ fun _ : Fin N ↦ 1 / (N : ℝ) ^ 2) = 1 / (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    have h1 : P.real (⋃ k : Fin N, badUp k) ≤ 1 / (N : ℝ) :=
      (measureReal_iUnion_fintype_le badUp).trans
        ((Finset.sum_le_sum fun k _ ↦ (hrow_bounds k).1).trans_eq hsum_card)
    have h2 : P.real (⋃ k : Fin N, badDn k) ≤ 1 / (N : ℝ) :=
      (measureReal_iUnion_fintype_le badDn).trans
        ((Finset.sum_le_sum fun k _ ↦ (hrow_bounds k).2).trans_eq hsum_card)
    exact (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hcompl : P.real E_badᶜ = 1 - P.real E_bad := by rw [measureReal_compl hE_meas, probReal_univ]
  refine (sub_le_sub_left hE_prob 1).trans
    (hcompl.symm.trans_le <| measureReal_mono fun ω hω k ↦ ?_)
  have hnotUp : ω ∉ badUp k := fun h ↦ hω (Or.inl (Set.mem_iUnion.mpr ⟨k, h⟩))
  have hnotDn : ω ∉ badDn k := fun h ↦ hω (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
  rw [Set.mem_ofPred_eq, not_le] at hnotUp hnotDn
  set μk : ℝ := ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l)
  set dk : ℝ := lbDiscreteDegree (A ω) k
  have hmu := hmu_bounds k
  have hγ := hγ_bounds k
  have h20 : (N : ℝ) / 20 ≤ dk := by nlinarith [hnotDn, hmu.1, hγ.2]
  have herr := abs_sum_ne_lbGraphon_sub_mul_lbDegree_le (by omega : 0 < N) k
  have hd_ge : (1 / 4 : ℝ) ≤ lbDegree (gridPoint N k) := lbDegree_ge_quarter (gridPoint_mem_Ioc k)
  have hγ_le_sqrt : γ k ≤ 3 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) := by
    have hlog2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
      rw [Real.log_pow]; push_cast; ring
    have hγ1 : γ k ≤ Real.sqrt (30 * Real.log (N : ℝ) / (N : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hlog2, div_le_div_iff₀ (by linarith) hNpos]
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      nlinarith [hmu.1]
    have h5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    calc γ k ≤ Real.sqrt (5 * (6 * Real.log (N : ℝ) / (N : ℝ))) := by
          simpa only [show 5 * (6 * Real.log (N : ℝ) / (N : ℝ)) =
            30 * Real.log (N : ℝ) / (N : ℝ) by ring] using hγ1
      _ = Real.sqrt 5 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 3 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
  have hdiff_dk_mu : |dk - μk| ≤ γ k * μk :=
    abs_le.mpr ⟨by linarith [hnotDn], by linarith [hnotUp]⟩
  have hdiff_muN : |μk / (N : ℝ) - lbDegree (gridPoint N k)| ≤ 1 / (N : ℝ) := by
    rw [show μk / (N : ℝ) - lbDegree (gridPoint N k) =
        (μk - (N : ℝ) * lbDegree (gridPoint N k)) / (N : ℝ) by field_simp [hNpos.ne'],
      abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right herr hNpos.le
  have hdiff_dkN : |dk / (N : ℝ) - μk / (N : ℝ)| ≤ γ k := by
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    calc |dk - μk| / (N : ℝ) ≤ (γ k * μk) / (N : ℝ) :=
          div_le_div_of_nonneg_right hdiff_dk_mu hNpos.le
      _ ≤ (γ k * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmu.2 hγ.1) hNpos.le
      _ = γ k := by field_simp [hNpos.ne']
  have hprod_ge : (1 / 80 : ℝ) ≤ (dk / (N : ℝ)) * lbDegree (gridPoint N k) := by
    have hdn_div : (1 / 20 : ℝ) ≤ dk / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by linarith)
    nlinarith
  have heq_inv : (N : ℝ) / dk - 1 / lbDegree (gridPoint N k) =
      (lbDegree (gridPoint N k) - dk / (N : ℝ)) / ((dk / (N : ℝ)) * lbDegree (gridPoint N k)) := by
    have hdk_ne : dk ≠ 0 := by linarith
    have hd_ne : lbDegree (gridPoint N k) ≠ 0 := by linarith
    field_simp [hNpos.ne', hdk_ne, hd_ne]
  have hnum_le : |lbDegree (gridPoint N k) - dk / (N : ℝ)| ≤ γ k + 1 / (N : ℝ) := by
    calc |lbDegree (gridPoint N k) - dk / (N : ℝ)|
        = |(lbDegree (gridPoint N k) - μk / (N : ℝ)) + (μk / (N : ℝ) - dk / (N : ℝ))| := by
          ring_nf
      _ ≤ |lbDegree (gridPoint N k) - μk / (N : ℝ)| + |μk / (N : ℝ) - dk / (N : ℝ)| :=
          abs_add_le _ _
      _ = |μk / (N : ℝ) - lbDegree (gridPoint N k)| + |dk / (N : ℝ) - μk / (N : ℝ)| := by
          rw [abs_sub_comm (lbDegree (gridPoint N k)) (μk / (N : ℝ)),
            abs_sub_comm (μk / (N : ℝ)) (dk / (N : ℝ))]
      _ ≤ 1 / (N : ℝ) + γ k := add_le_add hdiff_muN hdiff_dkN
      _ = γ k + 1 / (N : ℝ) := add_comm _ _
  have hprod_pos : 0 < (dk / (N : ℝ)) * lbDegree (gridPoint N k) := by linarith
  refine ⟨h20, ?_⟩
  rw [heq_inv, abs_div, abs_of_pos hprod_pos]
  calc |lbDegree (gridPoint N k) - dk / (N : ℝ)| / ((dk / (N : ℝ)) * lbDegree (gridPoint N k))
      ≤ (γ k + 1 / (N : ℝ)) / (1 / 80) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hprod_ge
    _ = 80 * γ k + 80 / (N : ℝ) := by ring
    _ ≤ 80 * (3 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ))) + 80 / (N : ℝ) := by gcongr
    _ = 240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ) := by ring

private lemma kernelL2OpNorm_leftMul_le {m : ℝ → ℝ}
    (hm_meas : AEStronglyMeasurable m unitIocMeasure)
    {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |m u| ≤ M)
    {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    IsBoundedKernelOnIoc (fun u v ↦ m u * K u v) ∧
      kernelL2OpNorm (fun u v ↦ m u * K u v) ≤ M * kernelL2OpNorm K := by
  rcases (isBoundedKernelOnIoc_def K).mp hK with ⟨hKm, C_K, hCK, hKb⟩
  have hm_prod : AEStronglyMeasurable (Function.uncurry fun u _v : ℝ ↦ m u)
      (unitIocMeasure.prod unitIocMeasure) :=
    hm_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmK : IsBoundedKernelOnIoc (fun u v ↦ m u * K u v) :=
    ⟨hm_prod.mul hKm, M * C_K, mul_nonneg hM hCK, fun u hu v hv ↦ by
      rw [abs_mul]; exact mul_le_mul (hm_bdd u hu) (hKb u hu v hv) (abs_nonneg _) hM⟩
  refine ⟨hmK, kernelL2OpNorm_le_of_bound hmK (mul_nonneg hM (kernelL2OpNorm_nonneg K)) fun f ↦ ?_⟩
  have hsq : ‖kernelIntegralCLM (fun u v ↦ m u * K u v) hmK f‖ ^ 2 ≤
      (M * kernelL2OpNorm K * ‖f‖) ^ 2 := by
    rw [norm_sq_unitIocL2]
    have hae : ∀ᵐ u ∂unitIocMeasure,
        (kernelIntegralCLM (fun u v ↦ m u * K u v) hmK f u) ^ 2 ≤
          M ^ 2 * (kernelIntegralCLM K hK f u) ^ 2 := by
      filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_kernelIntegralCLM _ hmK f,
        coeFn_kernelIntegralCLM K hK f] with u hu hmKf hKf
      rw [hmKf, hKf]
      have hint_eq : ∫ v, (m u * K u v) * f v ∂unitIocMeasure =
          m u * ∫ v, K u v * f v ∂unitIocMeasure := by
        simp_rw [mul_assoc]; exact integral_const_mul (m u) _
      rw [hint_eq, mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_abs (m u)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hm_bdd u hu) 2))
        (sq_nonneg _)
    calc ∫ u, (kernelIntegralCLM (fun u v ↦ m u * K u v) hmK f u) ^ 2 ∂unitIocMeasure
        ≤ ∫ u, M ^ 2 * (kernelIntegralCLM K hK f u) ^ 2 ∂unitIocMeasure :=
          integral_mono_ae ((Lp.memLp _).integrable_sq)
            (((Lp.memLp _).integrable_sq).const_mul (M ^ 2)) hae
      _ = M ^ 2 * ‖kernelIntegralCLM K hK f‖ ^ 2 := by
          rw [integral_const_mul, ← norm_sq_unitIocL2]
      _ ≤ M ^ 2 * (kernelL2OpNorm K * ‖f‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_kernelIntegralCLM_apply_le hK f) 2)
            (sq_nonneg M)
      _ = (M * kernelL2OpNorm K * ‖f‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hM (kernelL2OpNorm_nonneg K)) (norm_nonneg f))

private lemma kernelL2OpNorm_rightMul_le {m : ℝ → ℝ}
    (hm_meas : AEStronglyMeasurable m unitIocMeasure)
    {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ v ∈ Set.Ioc (0 : ℝ) 1, |m v| ≤ M)
    {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    IsBoundedKernelOnIoc (fun u v ↦ K u v * m v) ∧
      kernelL2OpNorm (fun u v ↦ K u v * m v) ≤ M * kernelL2OpNorm K := by
  rcases (isBoundedKernelOnIoc_def K).mp hK with ⟨hKm, C_K, hCK, hKb⟩
  have hm_prod : AEStronglyMeasurable (Function.uncurry fun _u v : ℝ ↦ m v)
      (unitIocMeasure.prod unitIocMeasure) :=
    hm_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hKm' : IsBoundedKernelOnIoc (fun u v ↦ K u v * m v) :=
    ⟨hKm.mul hm_prod, C_K * M, mul_nonneg hCK hM, fun u hu v hv ↦ by
      rw [abs_mul]; exact mul_le_mul (hKb u hu v hv) (hm_bdd v hv) (abs_nonneg _) hCK⟩
  refine ⟨hKm', kernelL2OpNorm_le_of_bound hKm'
    (mul_nonneg hM (kernelL2OpNorm_nonneg K)) fun f ↦ ?_⟩
  have hmf : MemLp (fun v ↦ m v * f v) 2 unitIocMeasure := by
    have hmeas : AEStronglyMeasurable (fun v ↦ m v * f v) unitIocMeasure :=
      hm_meas.mul (Lp.aestronglyMeasurable f)
    rw [memLp_two_iff_integrable_sq hmeas]
    refine (((Lp.memLp f).integrable_sq).const_mul (M ^ 2)).mono' (hmeas.pow 2) ?_
    filter_upwards [ae_mem_Ioc_unitIocMeasure] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_abs (m v)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hm_bdd v hv) 2))
      (sq_nonneg _)
  let mf : UnitIocL2 := hmf.toLp (fun v ↦ m v * f v)
  have hmf_norm : ‖mf‖ ≤ M * ‖f‖ := by
    have hsq : ‖mf‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
      rw [norm_sq_unitIocL2, mul_pow, norm_sq_unitIocL2, ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp _).integrable_sq)
        (((Lp.memLp f).integrable_sq).const_mul (M ^ 2)) ?_
      filter_upwards [ae_mem_Ioc_unitIocMeasure, hmf.coeFn_toLp] with v hv hcoe
      rw [hcoe, mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_abs (m v)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hm_bdd v hv) 2))
        (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg f))
  have hact : kernelIntegralCLM (fun u v ↦ K u v * m v) hKm' f = kernelIntegralCLM K hK mf := by
    rw [kernelIntegralCLM_eq_iff]
    filter_upwards [coeFn_kernelIntegralCLM K hK mf] with u hKu
    rw [hKu]
    refine integral_congr_ae (hmf.coeFn_toLp.mono fun v hv ↦ ?_)
    dsimp only; rw [hv]; ring
  rw [hact]
  calc ‖kernelIntegralCLM K hK mf‖
      ≤ kernelL2OpNorm K * ‖mf‖ := norm_kernelIntegralCLM_apply_le hK mf
    _ ≤ kernelL2OpNorm K * (M * ‖f‖) :=
        mul_le_mul_of_nonneg_left hmf_norm (kernelL2OpNorm_nonneg K)
    _ = M * kernelL2OpNorm K * ‖f‖ := by ring

private lemma kernelL2OpNorm_le_one_of_unit_bounded {K : ℝ → ℝ → ℝ}
    (hK : IsBoundedKernelOnIoc K)
    (h01 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, K u v ∈ Set.Icc (0 : ℝ) 1) :
    kernelL2OpNorm K ≤ 1 := by
  have hhs : ∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤ 1 := by
    have hint_sq := integrable_sq_prod_of_isBoundedKernelOnIoc hK
    have hprod : ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure),
        z.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
          ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
    rw [← integral_prod _ hint_sq]
    refine (integral_mono_ae hint_sq (integrable_const (1 : ℝ))
      (hprod.mono fun z hz ↦ ?_)).trans_eq (by simp)
    have hm := h01 z.1 hz.1 z.2 hz.2
    dsimp only; nlinarith [hm.1, hm.2]
  exact (kernelL2OpNorm_le_sqrt_integral_sq hK).trans
    ((Real.sqrt_le_sqrt hhs).trans_eq Real.sqrt_one)

/-- Deterministic degree-normalized kernel estimate: if `0 < N`, `0 ≤ A k l ≤ 1`, and for every
`k : Fin N`, `d_min * N ≤ lbDiscreteDegree A k` (`0 < d_min`) and
`|N / lbDiscreteDegree A k - 1 / lbDegree (gridPoint N k)| ≤ ε`, then
`‖|lbTildeGraphon - matrixStepKernel (lbTildeMatrix A)|‖ ≤
  (‖|lbGraphon - matrixStepKernel A|‖ / d_min + ε + 8 / N) / 8`. -/
theorem lbTilde_kernelL2OpNorm_le_of_degree_good {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (_hA01 : ∀ k l, A k l ∈ Set.Icc (0 : ℝ) 1)
    {d_min ε : ℝ} (hd_pos : 0 < d_min) (_hε : 0 ≤ ε)
    (hdeg_lb : ∀ k : Fin N, d_min * (N : ℝ) ≤ lbDiscreteDegree A k)
    (hdeg_err : ∀ k : Fin N,
      |(N : ℝ) / lbDiscreteDegree A k - 1 / lbDegree (gridPoint N k)| ≤ ε) :
    kernelL2OpNorm (fun u v ↦ lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix A) u v) ≤
      (kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel A u v) / d_min +
        ε + 8 / (N : ℝ)) / 8 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let wN_vec : Fin N → ℝ := fun k ↦ (N : ℝ) / lbDiscreteDegree A k
  let wN : ℝ → ℝ := vecStepFun wN_vec
  let w_inv : ℝ → ℝ := fun u ↦ (lbDegree u)⁻¹
  have hwN_meas : AEStronglyMeasurable wN unitIocMeasure :=
    (measurable_vecStepFun wN_vec).aestronglyMeasurable
  have hw_inv_meas : AEStronglyMeasurable w_inv unitIocMeasure :=
    isPiecewiseLipschitz1D_inv_lbDegree.aestronglyMeasurable
  have hdiff_meas : AEStronglyMeasurable (fun u ↦ w_inv u - wN u) unitIocMeasure :=
    hw_inv_meas.sub hwN_meas
  have hwN_bdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |wN u| ≤ d_min⁻¹ := fun u hu ↦ by
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    rw [show wN u = wN_vec k from vecStepFun_apply_of_mem wN_vec hk]
    dsimp only [wN_vec]
    have hdk_pos : 0 < lbDiscreteDegree A k := by linarith [mul_pos hd_pos hNpos, hdeg_lb k]
    rw [abs_of_nonneg (div_nonneg hNpos.le hdk_pos.le), div_le_iff₀ hdk_pos]
    calc (N : ℝ) = d_min⁻¹ * (d_min * (N : ℝ)) := by field_simp [hd_pos.ne']
      _ ≤ d_min⁻¹ * lbDiscreteDegree A k := mul_le_mul_of_nonneg_left (hdeg_lb k) (by positivity)
  have hdiff_w_bdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |w_inv u - wN u| ≤ ε + 8 / (N : ℝ) := fun u hu ↦ by
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    rw [show wN u = wN_vec k from vecStepFun_apply_of_mem wN_vec hk]
    have h1 : |w_inv u - w_inv (gridPoint N k)| ≤ 8 / (N : ℝ) := by
      have hlip := ((isPiecewiseLipschitz1D_def _ _ _).mp
        isPiecewiseLipschitz1D_inv_lbDegree).2 0 u hu (gridPoint N k) (gridPoint_mem_Ioc k)
      exact hlip.trans <| (mul_le_mul_of_nonneg_left (abs_sub_gridPoint_le_of_mem_iocCell hk)
        (by norm_num)).trans_eq (by ring)
    have h2 : |w_inv (gridPoint N k) - wN_vec k| ≤ ε := by
      rw [abs_sub_comm]
      simpa only [w_inv, wN_vec, one_div] using hdeg_err k
    calc |w_inv u - wN_vec k|
        = |(w_inv u - w_inv (gridPoint N k)) + (w_inv (gridPoint N k) - wN_vec k)| := by ring_nf
      _ ≤ |w_inv u - w_inv (gridPoint N k)| + |w_inv (gridPoint N k) - wN_vec k| :=
          abs_add_le _ _
      _ ≤ 8 / (N : ℝ) + ε := add_le_add h1 h2
      _ = ε + 8 / (N : ℝ) := add_comm _ _
  have hG_op : kernelL2OpNorm lbGraphon ≤ 1 :=
    kernelL2OpNorm_le_one_of_unit_bounded isWeightGraphon_lbGraphon.isBoundedKernelOnIoc
      ((isWeightGraphon_def lbGraphon).mp isWeightGraphon_lbGraphon).2
  have hD_ker : IsBoundedKernelOnIoc (fun u v ↦ lbGraphon u v - matrixStepKernel A u v) :=
    isWeightGraphon_lbGraphon.isBoundedKernelOnIoc.sub (isBoundedKernelOnIoc_matrixStepKernel A)
  have hG_ker : IsBoundedKernelOnIoc lbGraphon := isWeightGraphon_lbGraphon.isBoundedKernelOnIoc
  have hL1 := kernelL2OpNorm_leftMul_le hwN_meas (inv_nonneg.mpr hd_pos.le) hwN_bdd hD_ker
  have hL2 := kernelL2OpNorm_leftMul_le hdiff_meas (by positivity) hdiff_w_bdd hG_ker
  have hR1 := kernelL2OpNorm_rightMul_le hwN_meas (inv_nonneg.mpr hd_pos.le) hwN_bdd hD_ker
  have hR2 := kernelL2OpNorm_rightMul_le hdiff_meas (by positivity) hdiff_w_bdd hG_ker
  have hsplitL : (fun u v ↦ w_inv u * lbGraphon u v - wN u * matrixStepKernel A u v) =
      fun u v ↦ wN u * (lbGraphon u v - matrixStepKernel A u v) +
        (w_inv u - wN u) * lbGraphon u v := by ext u v; ring
  have hsplitR : (fun u v ↦ lbGraphon u v * w_inv v - matrixStepKernel A u v * wN v) =
      fun u v ↦ (lbGraphon u v - matrixStepKernel A u v) * wN v +
        lbGraphon u v * (w_inv v - wN v) := by ext u v; ring
  have hbdL : IsBoundedKernelOnIoc
      (fun u v ↦ w_inv u * lbGraphon u v - wN u * matrixStepKernel A u v) := by
    rw [hsplitL]; exact hL1.1.add hL2.1
  have hbdR : IsBoundedKernelOnIoc
      (fun u v ↦ lbGraphon u v * w_inv v - matrixStepKernel A u v * wN v) := by
    rw [hsplitR]; exact hR1.1.add hR2.1
  have hsumL_le :
      kernelL2OpNorm (fun u v ↦ w_inv u * lbGraphon u v - wN u * matrixStepKernel A u v) ≤
        d_min⁻¹ * kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel A u v) +
          (ε + 8 / (N : ℝ)) := by
    rw [hsplitL]
    have hadd := kernelL2OpNorm_add_le hL1.1 hL2.1
    have h2 : kernelL2OpNorm (fun u v ↦ (w_inv u - wN u) * lbGraphon u v) ≤ ε + 8 / (N : ℝ) :=
      hL2.2.trans ((mul_le_mul_of_nonneg_left hG_op (by positivity)).trans_eq (mul_one _))
    linarith [hadd, hL1.2, h2]
  have hsumR_le :
      kernelL2OpNorm (fun u v ↦ lbGraphon u v * w_inv v - matrixStepKernel A u v * wN v) ≤
        d_min⁻¹ * kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel A u v) +
          (ε + 8 / (N : ℝ)) := by
    rw [hsplitR]
    have hadd := kernelL2OpNorm_add_le hR1.1 hR2.1
    have h2 : kernelL2OpNorm (fun u v ↦ lbGraphon u v * (w_inv v - wN v)) ≤ ε + 8 / (N : ℝ) :=
      hR2.2.trans ((mul_le_mul_of_nonneg_left hG_op (by positivity)).trans_eq (mul_one _))
    linarith [hadd, hR1.2, h2]
  have hker_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix A) u v =
        (1 / 16 : ℝ) *
          ((w_inv u * lbGraphon u v - wN u * matrixStepKernel A u v) +
            (lbGraphon u v * w_inv v - matrixStepKernel A u v * wN v)) := by
    intro u hu v hv
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    rcases exists_mem_iocCell hN hv with ⟨l, hl⟩
    rw [matrixStepKernel_apply_of_mem (lbTildeMatrix A) hk hl,
      matrixStepKernel_apply_of_mem A hk hl,
      show wN u = wN_vec k from vecStepFun_apply_of_mem wN_vec hk,
      show wN v = wN_vec l from vecStepFun_apply_of_mem wN_vec hl]
    have hdk_ne : lbDiscreteDegree A k ≠ 0 := by linarith [mul_pos hd_pos hNpos, hdeg_lb k]
    have hdl_ne : lbDiscreteDegree A l ≠ 0 := by linarith [mul_pos hd_pos hNpos, hdeg_lb l]
    simp only [lbTildeGraphon_apply, lbTildeMatrix_apply, hdk_ne, hdl_ne, ↓reduceIte, w_inv, wN_vec]
    ring
  have hK_eq_ae :
      kernelL2OpNorm (fun u v ↦ lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix A) u v) =
        kernelL2OpNorm (fun u v ↦ (1 / 16 : ℝ) *
          ((w_inv u * lbGraphon u v - wN u * matrixStepKernel A u v) +
            (lbGraphon u v * w_inv v - matrixStepKernel A u v * wN v))) := by
    have hbd_lhs := isWeightGraphon_lbTildeGraphon.isBoundedKernelOnIoc.sub
      (isBoundedKernelOnIoc_matrixStepKernel (lbTildeMatrix A))
    have hbd_rhs := (hbdL.add hbdR).smul (1 / 16 : ℝ)
    rw [kernelL2OpNorm_eq_opNorm hbd_lhs, kernelL2OpNorm_eq_opNorm hbd_rhs]
    congr 1; refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [kernelIntegralCLM_eq_iff]
    filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_kernelIntegralCLM _ hbd_rhs f] with u hu hf
    rw [hf]
    refine integral_congr_ae (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ?_)
    dsimp only; rw [hker_eq u hu v hv]
  rw [hK_eq_ae, kernelL2OpNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  have htri := kernelL2OpNorm_add_le hbdL hbdR
  have hcombine : (1 / 16 : ℝ) *
      (2 * (d_min⁻¹ * kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel A u v) +
        (ε + 8 / (N : ℝ)))) =
      (kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel A u v) / d_min +
        ε + 8 / (N : ℝ)) / 8 := by
    rw [div_eq_mul_inv]; ring
  linarith [htri, hsumL_le, hsumR_le, hcombine]

/-- **High-probability `O(√(log N / N))` bound for `‖|lbTildeGraphon - tildeG^N(ω)|‖`**:
for `N ≥ 360` and any loopless stochastic graph sample `(A, P)` of `lbGraphon`, with probability at
least `1 - 4 / N`,
`‖|lbTildeGraphon - matrixStepKernel (lbTildeMatrix (A ω))|‖ ≤
  (20 * graphonPsiHighProb 0 (1 / 2) N + 240 * √(6 log N / N) + 88 / N) / 8`. -/
theorem one_sub_four_div_le_measureReal_lbTilde_kernelL2OpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 360 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hSample : IsLooplessStochasticGraphSample lbGraphon N A P) :
    1 - 4 / (N : ℝ) ≤
      P.real {ω |
        kernelL2OpNorm (fun u v ↦ lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix (A ω)) u v) ≤
          (20 * graphonPsiHighProb 0 (1 / 2) N +
            240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 88 / (N : ℝ)) / 8} := by
  have hNr : (360 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_lin := log_le_div_144_add_four hN
  have hLarge : IsLargeEnoughN trivialIocPartition (1 / 2) lbGraphon (2 / (N : ℝ)) N := by
    rw [isLargeEnoughN_def]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · have hexp : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ hNpos (Real.exp_pos 1)]
      linarith
    · rw [trivialIocPartition_minWidth]; exact (div_lt_one hNpos).mpr (by linarith)
    · have hsSup : 1 / 4 ≤ sSup ((fun u ↦ ∫ v, lbGraphon u v ∂unitIocMeasure) '' Set.Ioc 0 1) := by
        have hmem : (1 / 4 : ℝ) = ∫ v, lbGraphon 1 v ∂unitIocMeasure := by
          rw [lbDegree_eq_integral ⟨zero_lt_one, le_rfl⟩, lbDegree_apply]; norm_num
        rw [hmem]
        refine le_csSup ⟨1, ?_⟩ (Set.mem_image_of_mem _ ⟨zero_lt_one, le_rfl⟩)
        rintro _ ⟨u, hu, rfl⟩
        have hIcc := ((isWeightGraphon_def lbGraphon).mp isWeightGraphon_lbGraphon).2
        exact (integral_mono_ae (integrable_lbGraphon u) (integrable_const (1 : ℝ))
          (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ (hIcc u hu v hv).2)).trans_eq (by simp)
      have harg_eq : 2 * (N : ℝ) / (2 / (N : ℝ)) = (N : ℝ) ^ 2 := by
        field_simp [hNpos.ne']
      have hlog2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
        rw [Real.log_pow]; push_cast; ring
      rw [harg_eq, hlog2]
      have hdiv1 : 2 * Real.log (N : ℝ) / (N : ℝ) ≤ 1 / 10 := by
        rw [div_le_iff₀ hNpos]; linarith
      have hdiv2 : (2 * ((0 : ℕ) : ℝ) + 3 * (1 / 2 : ℝ)) / (N : ℝ) ≤ 3 / 2 / 360 := by
        simp only [Nat.cast_zero, mul_zero, zero_add]
        exact (div_le_div_iff₀ hNpos (by norm_num)).mpr (by linarith)
      linarith
    · rw [lt_div_iff₀ hNpos]
      have hexp_ge : (N : ℝ) ^ 2 < Real.exp ((N : ℝ) / 5) := by
        have hpow := Real.pow_div_factorial_le_exp (x := (N : ℝ) / 5) (by positivity) 4
        have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
        rw [hfac] at hpow
        have hN72 : (72 : ℝ) ≤ (N : ℝ) / 5 := by linarith
        have hsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
        have hN4 : (N : ℝ) ^ 2 < ((N : ℝ) / 5) ^ 4 / 24 := by
          calc (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ < (N : ℝ) ^ 2 * (72 ^ 2 / 600) := mul_lt_mul_of_pos_left (by norm_num) hsq_pos
            _ ≤ (N : ℝ) ^ 2 * (((N : ℝ) / 5) ^ 2 / 600) := by gcongr
            _ = ((N : ℝ) / 5) ^ 4 / 24 := by ring
        linarith
      calc (N : ℝ) * Real.exp (-(N : ℝ) / 5) * (N : ℝ)
          = (N : ℝ) ^ 2 / Real.exp ((N : ℝ) / 5) := by
            rw [show -(N : ℝ) / 5 = -((N : ℝ) / 5) by ring, Real.exp_neg]; ring
        _ < 1 := (div_lt_one (Real.exp_pos _)).mpr hexp_ge
        _ < 2 := by norm_num
  have h1 := measureReal_kernelL2OpNorm_gt_graphonPsiHighProb_le
    isWeightGraphon_lbGraphon isSymmKernelOnIoc_lbGraphon isPiecewiseLipschitzOn_lbGraphon hLarge
    hSample.isStochasticGraphSample
  have h2 := measureReal_lbDiscreteDegree_concentration hN hSample
  let S₁ : Set Ω :=
    {ω | kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel (A ω) u v) ≤
      graphonPsiHighProb 0 (1 / 2) N}
  let S₂ : Set Ω :=
    {ω | ∀ k : Fin N, (N : ℝ) / 20 ≤ lbDiscreteDegree (A ω) k ∧
      |(N : ℝ) / lbDiscreteDegree (A ω) k - 1 / lbDegree (gridPoint N k)| ≤
        240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ)}
  rcases (isStochasticGraphSample_iff lbGraphon N A P).mp hSample.isStochasticGraphSample with
    ⟨hSymm, hMeas, hDiag, hBin, _, _⟩
  have hS₂_meas : MeasurableSet S₂ := by
    have hdeg_meas (k : Fin N) : Measurable (fun ω ↦ lbDiscreteDegree (A ω) k) :=
      Finset.measurable_sum Finset.univ fun l _ ↦ hMeas k l
    have hinv_meas (k : Fin N) :
        Measurable (fun ω ↦ |(N : ℝ) / lbDiscreteDegree (A ω) k - 1 / lbDegree (gridPoint N k)|) :=
      continuous_abs.measurable.comp ((measurable_const.div (hdeg_meas k)).sub measurable_const)
    rw [show S₂ = ⋂ k : Fin N,
        {ω | (N : ℝ) / 20 ≤ lbDiscreteDegree (A ω) k ∧
          |(N : ℝ) / lbDiscreteDegree (A ω) k - 1 / lbDegree (gridPoint N k)| ≤
            240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ)} by
      ext ω; simp [S₂]]
    exact MeasurableSet.iInter fun k ↦
      ((hdeg_meas k) measurableSet_Ici).inter ((hinv_meas k) measurableSet_Iic)
  have hS₂_compl_prob : P.real S₂ᶜ ≤ 2 / (N : ℝ) := by
    rw [measureReal_compl hS₂_meas, probReal_univ]; linarith
  let E_good : Set Ω :=
    {ω |
      kernelL2OpNorm (fun u v ↦ lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix (A ω)) u v) ≤
        (20 * graphonPsiHighProb 0 (1 / 2) N +
          240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 88 / (N : ℝ)) / 8}
  have hsub : S₁ ∩ S₂ ⊆ E_good := by
    intro ω ⟨hω1, hω2⟩
    have hA01 : ∀ k l : Fin N, A ω k l ∈ Set.Icc (0 : ℝ) 1 := fun k l ↦ by
      rcases lt_trichotomy k l with hkl | rfl | hlk
      · rcases hBin ω ⟨(k, l), hkl⟩ with h | h <;> simp [h]
      · exact hDiag ω k
      · rw [hSymm ω l k]; rcases hBin ω ⟨(l, k), hlk⟩ with h | h <;> simp [h]
    have hdeg_lb : ∀ k : Fin N, (1 / 20 : ℝ) * (N : ℝ) ≤ lbDiscreteDegree (A ω) k := fun k ↦
      by linarith [(hω2 k).1]
    have hdet := lbTilde_kernelL2OpNorm_le_of_degree_good (by omega : 0 < N) hA01
      (d_min := 1 / 20)
      (ε := 240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ))
      (by norm_num) (by positivity) hdeg_lb (fun k ↦ (hω2 k).2)
    dsimp only [E_good]
    calc kernelL2OpNorm
          (fun u v ↦ lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix (A ω)) u v)
        ≤ (kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel (A ω) u v) / (1 / 20) +
            (240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ)) +
            8 / (N : ℝ)) / 8 := hdet
      _ ≤ (graphonPsiHighProb 0 (1 / 2) N / (1 / 20) +
            (240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 80 / (N : ℝ)) +
            8 / (N : ℝ)) / 8 := by gcongr; exact hω1
      _ = (20 * graphonPsiHighProb 0 (1 / 2) N +
            240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 88 / (N : ℝ)) / 8 := by ring
  have hS₁c_prob : P.real S₁ᶜ ≤ 2 / (N : ℝ) := by
    rwa [show S₁ᶜ = {ω | graphonPsiHighProb 0 (1 / 2) N <
      kernelL2OpNorm (fun u v ↦ lbGraphon u v - matrixStepKernel (A ω) u v)} by ext ω; simp [S₁]]
  have hcompl_sub : E_goodᶜ ⊆ S₁ᶜ ∪ S₂ᶜ := fun ω hω ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not, Set.mem_compl_iff, not_not] at hnot
    exact hω (hsub hnot)
  have hE_compl_le : P.real E_goodᶜ ≤ 4 / (N : ℝ) :=
    (measureReal_mono hcompl_sub (measure_ne_top P _)).trans <|
      (measureReal_union_le S₁ᶜ S₂ᶜ).trans
        ((add_le_add hS₁c_prob hS₂_compl_prob).trans_eq (by ring))
  have huniv : 1 ≤ P.real E_good + P.real E_goodᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real (E_good ∪ E_goodᶜ) :=
        measureReal_mono (fun ω _ ↦ em (ω ∈ E_good)) (measure_ne_top P _)
      _ ≤ P.real E_good + P.real E_goodᶜ := measureReal_union_le E_good E_goodᶜ
  linarith

end Papers.arxiv_2405_08623
