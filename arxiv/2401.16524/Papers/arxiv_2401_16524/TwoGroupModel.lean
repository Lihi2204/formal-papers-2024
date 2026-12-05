module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Helder Rojas and Artem Logachov,
"Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence",
arXiv:2401.16524 (v1), https://arxiv.org/abs/2401.16524v1.
Original paper copyright (c) 2024 Helder Rojas and Artem Logachov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2401_16524.Basic

import Mathlib.Probability.Moments.SubGaussian

/-!
# Symmetric-Bound Hoeffding Inequalities and Canonical Two-Group Product Model

This module establishes the reusable symmetric-bound Hoeffding concentration inequalities on
`Finset.range n` used throughout Section 2 and Section 3 of `arXiv:2401.16524v1`, together with the
canonical infinite product probability space (`MeasureTheory.Measure.infinitePi`) realizing any
prescribed two-group finite-alphabet law $(p, \mathbf{p}, \mathbf{q})$.

## Main declarations

- **Symmetric-bound Hoeffding inequalities**:
  `Papers.arxiv_2401_16524.measureReal_sum_range_ge_le_exp`,
  `Papers.arxiv_2401_16524.measureReal_sum_range_gt_le_exp`,
  `Papers.arxiv_2401_16524.measureReal_mean_range_ge_le_exp`,
  `Papers.arxiv_2401_16524.measureReal_mean_range_gt_le_exp`,
  `Papers.arxiv_2401_16524.measureReal_abs_mean_range_ge_le_two_mul_exp`,
  `Papers.arxiv_2401_16524.measureReal_abs_mean_range_gt_le_two_mul_exp`.
- **Canonical two-group i.i.d. product space**:
  `Papers.arxiv_2401_16524.twoGroupPMF`, `Papers.arxiv_2401_16524.twoGroupMeasure`,
  `Papers.arxiv_2401_16524.instIsProbabilityMeasureTwoGroupMeasure`,
  `Papers.arxiv_2401_16524.twoGroupX`, `Papers.arxiv_2401_16524.twoGroupY`,
  `Papers.arxiv_2401_16524.iIndepFun_twoGroup`, `Papers.arxiv_2401_16524.identDistrib_twoGroup`,
  `Papers.arxiv_2401_16524.probOne_twoGroup`, `Papers.arxiv_2401_16524.probZero_twoGroup`,
  `Papers.arxiv_2401_16524.jointProbOne_twoGroup`,
  `Papers.arxiv_2401_16524.jointProbZero_twoGroup`,
  `Papers.arxiv_2401_16524.condProbOne_twoGroup`,
  `Papers.arxiv_2401_16524.condProbZero_twoGroup`.

## Source correspondence

- Section 1 of `arXiv:2401.16524v1`, canonical i.i.d. sequence $(X_1, Y_1), \dots, (X_n, Y_n)$ with
  group-$1$ law $\mathbf{p}$ and group-$0$ law $\mathbf{q}$:
  `Papers.arxiv_2401_16524.twoGroupPMF`, `Papers.arxiv_2401_16524.twoGroupMeasure`,
  `Papers.arxiv_2401_16524.iIndepFun_twoGroup`,
  `Papers.arxiv_2401_16524.identDistrib_twoGroup`,
  `Papers.arxiv_2401_16524.condProbOne_twoGroup`,
  `Papers.arxiv_2401_16524.condProbZero_twoGroup`.
- Section 3 of `arXiv:2401.16524v1`, symmetric-interval Hoeffding tail bounds:
  `Papers.arxiv_2401_16524.measureReal_mean_range_gt_le_exp`,
  `Papers.arxiv_2401_16524.measureReal_abs_mean_range_gt_le_two_mul_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_16524

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Reusable symmetric-bound Hoeffding inequalities on `Finset.range n` -/

section HoeffdingRange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **One-sided Hoeffding inequality (non-strict upper tail)** for independent zero-mean random
variables `Z i` almost surely bounded by `|Z i| ≤ M` (`0 < M`) on `Finset.range n`. -/
theorem measureReal_sum_range_ge_le_exp {Z : ℕ → Ω → ℝ} {n : ℕ} {M t : ℝ}
    (hindep : iIndepFun Z P) (hm : ∀ i < n, AEMeasurable (Z i) P)
    (hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M) (hM : 0 < M) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 2)) := by
  have hsubG : ∀ i < n, HasSubgaussianMGF (Z i) ((‖M - -M‖₊ / 2) ^ 2) P := fun i hi ↦ by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm i hi) ?_ (hmean i hi)
    filter_upwards [hbound i hi] with ω hω using abs_le.1 hω
  have hparam : (((‖M - -M‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = M ^ 2 := by
    have h2M : 0 ≤ M - -M := by linarith
    push_cast
    rw [Real.norm_of_nonneg h2M]
    ring
  refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep hsubG ht).trans_eq ?_
  rw [hparam]

/-- **One-sided Hoeffding inequality (strict upper tail)** for independent zero-mean random
variables `Z i` almost surely bounded by `|Z i| ≤ M` (`0 < M`) on `Finset.range n`. -/
theorem measureReal_sum_range_gt_le_exp {Z : ℕ → Ω → ℝ} {n : ℕ} {M t : ℝ}
    (hindep : iIndepFun Z P) (hm : ∀ i < n, AEMeasurable (Z i) P)
    (hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M) (hM : 0 < M) (ht : 0 ≤ t) :
    P.real {ω | t < ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 2)) := by
  refine (measureReal_mono ?_).trans
    (measureReal_sum_range_ge_le_exp hindep hm hmean hbound hM ht)
  intro ω h
  simp only [Set.mem_ofPred_eq] at h ⊢
  exact le_of_lt h

/-- **Mean-scaled one-sided Hoeffding inequality (non-strict upper tail)** for `0 < g` and all
`n : ℕ`. -/
theorem measureReal_mean_range_ge_le_exp {Z : ℕ → Ω → ℝ} {n : ℕ} {M g : ℝ}
    (hindep : iIndepFun Z P) (hm : ∀ i < n, AEMeasurable (Z i) P)
    (hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M) (hM : 0 < M) (hg : 0 < g) :
    P.real {ω | g ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty : {ω : Ω | g ≤ ((0 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range 0, Z i ω} = ∅ := by
      ext ω; simp [not_le_of_gt hg]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hset : {ω : Ω | g ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω} =
        {ω : Ω | (n : ℝ) * g ≤ ∑ i ∈ Finset.range n, Z i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h
      · have h' := mul_le_mul_of_nonneg_left h hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h'
      · have h' := mul_le_mul_of_nonneg_left h (inv_pos.2 hn_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h'
    rw [hset]
    refine (measureReal_sum_range_ge_le_exp hindep hm hmean hbound hM
      (mul_nonneg hn_pos.le hg.le)).trans_eq ?_
    congr 1
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hMne : M ≠ 0 := hM.ne'
    field_simp

/-- **Mean-scaled one-sided Hoeffding inequality (strict upper tail)** for `0 < g` and all
`n : ℕ`. -/
theorem measureReal_mean_range_gt_le_exp {Z : ℕ → Ω → ℝ} {n : ℕ} {M g : ℝ}
    (hindep : iIndepFun Z P) (hm : ∀ i < n, AEMeasurable (Z i) P)
    (hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M) (hM : 0 < M) (hg : 0 < g) :
    P.real {ω | g < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  refine (measureReal_mono ?_).trans
    (measureReal_mean_range_ge_le_exp hindep hm hmean hbound hM hg)
  intro ω h
  simp only [Set.mem_ofPred_eq] at h ⊢
  exact le_of_lt h

/-- **Mean-scaled two-sided Hoeffding inequality (non-strict tail)** for `0 < g` and all
`n : ℕ`. -/
theorem measureReal_abs_mean_range_ge_le_two_mul_exp {Z : ℕ → Ω → ℝ} {n : ℕ} {M g : ℝ}
    (hindep : iIndepFun Z P) (hm : ∀ i < n, AEMeasurable (Z i) P)
    (hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M) (hM : 0 < M) (hg : 0 < g) :
    P.real {ω | g ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  have hset : {ω : Ω | g ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω|} =
      {ω : Ω | g ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω} ∪
        {ω : Ω | g ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, -Z i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_union, le_abs, Finset.sum_neg_distrib, mul_neg]
  have hindep_neg : iIndepFun (fun i ω ↦ -Z i ω) P :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hm_neg : ∀ i < n, AEMeasurable (fun ω ↦ -Z i ω) P :=
    fun i hi ↦ (hm i hi).neg
  have hmean_neg : ∀ i < n, ∫ ω, -Z i ω ∂P = 0 := fun i hi ↦ by
    rw [integral_neg, hmean i hi, neg_zero]
  have hbound_neg : ∀ i < n, ∀ᵐ ω ∂P, |-Z i ω| ≤ M := fun i hi ↦ by
    filter_upwards [hbound i hi] with ω hω
    rwa [abs_neg]
  rw [hset, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (measureReal_mean_range_ge_le_exp hindep hm hmean hbound hM hg)
    (measureReal_mean_range_ge_le_exp hindep_neg hm_neg hmean_neg hbound_neg hM hg))

/-- **Mean-scaled two-sided Hoeffding inequality (strict tail)** for `0 < g` and all `n : ℕ`. -/
theorem measureReal_abs_mean_range_gt_le_two_mul_exp {Z : ℕ → Ω → ℝ} {n : ℕ} {M g : ℝ}
    (hindep : iIndepFun Z P) (hm : ∀ i < n, AEMeasurable (Z i) P)
    (hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M) (hM : 0 < M) (hg : 0 < g) :
    P.real {ω | g < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  refine (measureReal_mono ?_).trans
    (measureReal_abs_mean_range_ge_le_two_mul_exp hindep hm hmean hbound hM hg)
  intro ω h
  simp only [Set.mem_ofPred_eq] at h ⊢
  exact le_of_lt h

end HoeffdingRange

/-! ### 2. Canonical two-group i.i.d. product probability space -/

section CanonicalTwoGroup

section Coords

variable {α : Type*}

/-- Coordinate projection `X_i(ω) = (ω i).1` on the canonical infinite sample space
`ℕ → α × Fin 2`. -/
def twoGroupX (i : ℕ) (ω : ℕ → α × Fin 2) : α :=
  (ω i).1

/-- Definitional unfolding of `twoGroupX`. -/
theorem twoGroupX_def (i : ℕ) (ω : ℕ → α × Fin 2) : twoGroupX i ω = (ω i).1 := by
  rfl

@[simp, grind =]
theorem twoGroupX_apply (i : ℕ) (ω : ℕ → α × Fin 2) : twoGroupX i ω = (ω i).1 := by
  rfl

/-- Group-indicator projection `Y_i(ω) = (ω i).2` on the canonical infinite sample space
`ℕ → α × Fin 2`. -/
def twoGroupY (i : ℕ) (ω : ℕ → α × Fin 2) : Fin 2 :=
  (ω i).2

/-- Definitional unfolding of `twoGroupY`. -/
theorem twoGroupY_def (i : ℕ) (ω : ℕ → α × Fin 2) : twoGroupY i ω = (ω i).2 := by
  rfl

@[simp, grind =]
theorem twoGroupY_apply (i : ℕ) (ω : ℕ → α × Fin 2) : twoGroupY i ω = (ω i).2 := by
  rfl

/-- Measurability of `twoGroupX i`. -/
theorem measurable_twoGroupX [MeasurableSpace α] (i : ℕ) :
    Measurable (twoGroupX (α := α) i) :=
  measurable_fst.comp (measurable_pi_apply i)

/-- Measurability of `twoGroupY i`. -/
theorem measurable_twoGroupY [MeasurableSpace α] (i : ℕ) :
    Measurable (twoGroupY (α := α) i) :=
  measurable_snd.comp (measurable_pi_apply i)

private lemma measurableSet_pair_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (y : Fin 2) :
    MeasurableSet ({(a, y)} : Set (α × Fin 2)) := by
  have heq : ({(a, y)} : Set (α × Fin 2)) = ({a} : Set α) ×ˢ ({y} : Set (Fin 2)) := by
    ext ⟨x, z⟩; simp [Prod.ext_iff]
  rw [heq]
  exact (measurableSet_singleton a).prod (measurableSet_singleton y)

end Coords

section PMFDef

variable {α : Type*} [Fintype α]

private lemma sum_twoGroup_mass {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    (∑ z : α × Fin 2,
      if z.2 = 1 then ENNReal.ofReal (p * pVec z.1)
      else ENNReal.ofReal ((1 - p) * qVec z.1)) = 1 := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.2 hp1
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, Finset.sum_add_distrib]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg h1mp (hqVec0 a),
    ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg hp0 (hpVec0 a),
    ← Finset.mul_sum, ← Finset.mul_sum, hqVec1, hpVec1, mul_one, mul_one,
    ← ENNReal.ofReal_add h1mp hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- Single-observation probability mass function on `α × Fin 2` assigning mass `p * pVec a` to
`(a, 1)` and `(1 - p) * qVec a` to `(a, 0)`. -/
noncomputable def twoGroupPMF {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) : PMF (α × Fin 2) :=
  PMF.ofFintype
    (fun z ↦
      if z.2 = 1 then ENNReal.ofReal (p * pVec z.1)
      else ENNReal.ofReal ((1 - p) * qVec z.1))
    (sum_twoGroup_mass hp0.le hp1.le hpVec0 hpVec1 hqVec0 hqVec1)

/-- Definitional unfolding of `twoGroupPMF` on a pair `z : α × Fin 2`. -/
theorem twoGroupPMF_def {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (z : α × Fin 2) :
    twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1 z =
      if z.2 = 1 then ENNReal.ofReal (p * pVec z.1)
      else ENNReal.ofReal ((1 - p) * qVec z.1) := by
  rfl

@[simp, grind =]
theorem twoGroupPMF_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (z : α × Fin 2) :
    twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1 z =
      if z.2 = 1 then ENNReal.ofReal (p * pVec z.1)
      else ENNReal.ofReal ((1 - p) * qVec z.1) := by
  rfl

end PMFDef

section ProductLaw

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- Infinite product probability measure on `ℕ → α × Fin 2` realizing an i.i.d. sequence from
`twoGroupPMF`. -/
noncomputable def twoGroupMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) : Measure (ℕ → α × Fin 2) :=
  Measure.infinitePi (fun _ : ℕ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure)

/-- Definitional unfolding of `twoGroupMeasure`. -/
theorem twoGroupMeasure_def {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1 =
      Measure.infinitePi
        (fun _ : ℕ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure) := by
  rfl

/-- `twoGroupMeasure` is a probability measure on `ℕ → α × Fin 2`. -/
instance instIsProbabilityMeasureTwoGroupMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {pVec qVec : α → ℝ} (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    IsProbabilityMeasure (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) := by
  unfold twoGroupMeasure
  infer_instance

/-- Mutual independence of the sequence of observation pairs `(twoGroupX i, twoGroupY i)` under
`twoGroupMeasure`. -/
theorem iIndepFun_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    iIndepFun (fun i ω ↦ (twoGroupX i ω, twoGroupY i ω))
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) :=
  iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure)
    (X := fun _ z ↦ z) (fun _ ↦ measurable_id)

/-- Identical distribution of `(twoGroupX i, twoGroupY i)` and `(twoGroupX 0, twoGroupY 0)` under
`twoGroupMeasure` for every index `i : ℕ`. -/
theorem identDistrib_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (i : ℕ) :
    IdentDistrib (fun ω ↦ (twoGroupX i ω, twoGroupY i ω))
      (fun ω ↦ (twoGroupX 0 ω, twoGroupY 0 ω))
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1)
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) where
  aemeasurable_fst := (measurable_pi_apply i).aemeasurable
  aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
  map_eq := by
    let μ : ℕ → Measure (α × Fin 2) :=
      fun _ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure
    change (Measure.infinitePi μ).map (fun ω ↦ ω i) = (Measure.infinitePi μ).map (fun ω ↦ ω 0)
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- Under `twoGroupMeasure`, `probOne twoGroupY` equals `p`. -/
@[simp, grind =]
theorem probOne_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    probOne twoGroupY (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) = p := by
  let μ : ℕ → Measure (α × Fin 2) :=
    fun _ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure
  have hm : MeasurableSet (Set.univ ×ˢ ({1} : Set (Fin 2)) : Set (α × Fin 2)) :=
    MeasurableSet.univ.prod (measurableSet_singleton 1)
  have hpre : {ω : ℕ → α × Fin 2 | twoGroupY 0 ω = 1} =
      (fun ω : ℕ → α × Fin 2 ↦ ω 0) ⁻¹' (Set.univ ×ˢ ({1} : Set (Fin 2))) := by
    ext ω; simp [twoGroupY]
  have hval : (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1)
      {ω | twoGroupY 0 ω = 1} =
      (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure
        (Set.univ ×ˢ ({1} : Set (Fin 2))) := by
    rw [hpre, twoGroupMeasure_def, ← Measure.map_apply (μ := Measure.infinitePi μ)
      (measurable_pi_apply 0) hm, Measure.infinitePi_map_eval]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [probOne_def, Measure.real, hval, PMF.toMeasure_apply _ hm, tsum_fintype,
    Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, h01, not_false_eq_true,
    indicator_of_notMem, indicator_of_mem, zero_add, twoGroupPMF_apply, ↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg hp0.le (hpVec0 a),
    ← Finset.mul_sum, hpVec1, mul_one, ENNReal.toReal_ofReal hp0.le]

/-- Under `twoGroupMeasure`, `probZero twoGroupY` equals `1 - p`. -/
@[simp, grind =]
theorem probZero_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    probZero twoGroupY (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) = 1 - p := by
  have hsum := probOne_add_probZero
    (P := twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) (measurable_twoGroupY 0)
  rw [probOne_twoGroup] at hsum
  linarith

section SingletonMasses

variable [MeasurableSingletonClass α]

/-- Under `twoGroupMeasure`, the joint probability of `{twoGroupX 0 = a ∧ twoGroupY 0 = 1}` equals
`p * pVec a`. -/
theorem jointProbOne_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (a : α) :
    (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).real
      {ω | twoGroupX 0 ω = a ∧ twoGroupY 0 ω = 1} = p * pVec a := by
  let μ : ℕ → Measure (α × Fin 2) :=
    fun _ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure
  have hm := measurableSet_pair_singleton a 1
  have hpre : {ω : ℕ → α × Fin 2 | twoGroupX 0 ω = a ∧ twoGroupY 0 ω = 1} =
      (fun ω : ℕ → α × Fin 2 ↦ ω 0) ⁻¹' {(a, 1)} := by
    ext ω; simp [twoGroupX, twoGroupY, Prod.ext_iff]
  have hval : (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1)
      {ω | twoGroupX 0 ω = a ∧ twoGroupY 0 ω = 1} =
      (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure {(a, 1)} := by
    rw [hpre, twoGroupMeasure_def, ← Measure.map_apply (μ := Measure.infinitePi μ)
      (measurable_pi_apply 0) hm, Measure.infinitePi_map_eval]
  rw [Measure.real, hval, PMF.toMeasure_apply_singleton _ (a, 1) hm,
    twoGroupPMF_apply, ite_eq_left rfl, ENNReal.toReal_ofReal (mul_nonneg hp0.le (hpVec0 a))]

/-- Under `twoGroupMeasure`, the joint probability of `{twoGroupX 0 = a ∧ twoGroupY 0 = 0}` equals
`(1 - p) * qVec a`. -/
theorem jointProbZero_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (a : α) :
    (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).real
      {ω | twoGroupX 0 ω = a ∧ twoGroupY 0 ω = 0} = (1 - p) * qVec a := by
  let μ : ℕ → Measure (α × Fin 2) :=
    fun _ ↦ (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure
  have hm := measurableSet_pair_singleton a 0
  have hpre : {ω : ℕ → α × Fin 2 | twoGroupX 0 ω = a ∧ twoGroupY 0 ω = 0} =
      (fun ω : ℕ → α × Fin 2 ↦ ω 0) ⁻¹' {(a, 0)} := by
    ext ω; simp [twoGroupX, twoGroupY, Prod.ext_iff]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hval : (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1)
      {ω | twoGroupX 0 ω = a ∧ twoGroupY 0 ω = 0} =
      (twoGroupPMF hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1).toMeasure {(a, 0)} := by
    rw [hpre, twoGroupMeasure_def, ← Measure.map_apply (μ := Measure.infinitePi μ)
      (measurable_pi_apply 0) hm, Measure.infinitePi_map_eval]
  rw [Measure.real, hval, PMF.toMeasure_apply_singleton _ (a, 0) hm,
    twoGroupPMF_apply, ite_eq_right h01,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hp1.le) (hqVec0 a))]

/-- Under `twoGroupMeasure`, `condProbOne twoGroupX twoGroupY` recovers `pVec`. -/
@[simp, grind =]
theorem condProbOne_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (a : α) :
    condProbOne twoGroupX twoGroupY
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) a = pVec a := by
  rw [condProbOne_eq_div (measurable_twoGroupY 0), jointProbOne_twoGroup,
    probOne_twoGroup, mul_div_cancel_left₀ _ hp0.ne']

/-- Under `twoGroupMeasure`, `condProbZero twoGroupX twoGroupY` recovers `qVec`. -/
@[simp, grind =]
theorem condProbZero_twoGroup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {pVec qVec : α → ℝ}
    (hpVec0 : ∀ a, 0 ≤ pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 ≤ qVec a) (hqVec1 : ∑ a, qVec a = 1) (a : α) :
    condProbZero twoGroupX twoGroupY
      (twoGroupMeasure hp0 hp1 hpVec0 hpVec1 hqVec0 hqVec1) a = qVec a := by
  rw [condProbZero_eq_div (measurable_twoGroupY 0), jointProbZero_twoGroup,
    probZero_twoGroup, mul_div_cancel_left₀ _ (sub_pos.2 hp1).ne']

end SingletonMasses

end ProductLaw

end CanonicalTwoGroup

end Papers.arxiv_2401_16524
