module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import Papers.arxiv_2405_10580.EnergySingle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Multi-Trial Energy Consumption Measures for Kinetic Proofreading

This module formalizes Section 6.2 and Appendix A.2 of Eugenia Franco and Juan J. L. Velázquez,
"A stochastic version of the Hopfield-Ninio kinetic proofreading model" (`arXiv:2405.10580`,
DOI `10.1137/24m1664861`), building on `Papers.arxiv_2405_10580.EnergySingle`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Multi-trial ATP consumption and `M`-fold limit (Sec 6.2, Theorem 6.3, App A.2)**: law of
   the independent sum `∑ i : Fin M, X i` as the `M`-fold convolution power `Q_k`, discrete
   convolution recursion, elementary identification of the `M`-fold limit measure `ν` via
   iterated unit-interval convolutions and polynomial finite differences, and convergence in
   distribution of `ν_N` to `ν`.
2. **Source erratum for `\label{nu_N}`**: counterexample showing that the literal upper bound
   `k ≤ N` in `\eqref{nu_N}` (instead of `k ≤ M * N`) gives total mass `< 1` for `N ≥ 1` and
   fails weak convergence to `ν` at `M = 2, x = 1`.

## Main declarations

* `Papers.arxiv_2405_10580.multiTrialAtpMeasure`,
  `Papers.arxiv_2405_10580.hasLaw_sum_of_iIndepFun_singleTrialAtpMeasure`,
  `Papers.arxiv_2405_10580.multiTrialAtpProb`,
  `Papers.arxiv_2405_10580.multiTrialAtpProb_succ`: multi-trial ATP convolution law and
  discrete convolution recursion.
* `Papers.arxiv_2405_10580.multiTrialAtpScaledMeasure`,
  `Papers.arxiv_2405_10580.multiTrialAtpScaledMeasure_eq_sum_dirac`,
  `Papers.arxiv_2405_10580.multiTrialAtpScaledMeasure_support`,
  `Papers.arxiv_2405_10580.multiTrialAtpLimitDensity`,
  `Papers.arxiv_2405_10580.multiTrialAtpLimitMeasure`,
  `Papers.arxiv_2405_10580.multiTrialAtpLimitMeasure_eq_convolutionPower`,
  `Papers.arxiv_2405_10580.tendsto_multiTrialAtpScaledProbMeasure`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_multiTrialAtpScaled`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_sum_of_iIndepFun`: multi-trial scaled energy
  measures, density formula, and weak convergence (`M > 1`).
* `Papers.arxiv_2405_10580.multiTrialAtpScaledLiteralMeasure`,
  `Papers.arxiv_2405_10580.multiTrialAtpScaledLiteralMeasure_erratum`: formal verification of
  the summation-bound erratum in `\label{nu_N}`.

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{Q_k}` (Sec 6.2): `multiTrialAtpMeasure`,
  `hasLaw_sum_of_iIndepFun_singleTrialAtpMeasure`, `multiTrialAtpProb_succ`.
* `\label{thm:energy M>1}` (Theorem 6.3 & App A.2): `multiTrialAtpScaledMeasure`,
  `multiTrialAtpLimitMeasure`, `multiTrialAtpLimitMeasure_eq_convolutionPower`,
  `tendsto_multiTrialAtpScaledProbMeasure`, `tendstoInDistribution_multiTrialAtpScaled`.
* `\label{nu_N}` erratum: `multiTrialAtpScaledLiteralMeasure_erratum`.

## Formalization Notes

* In `\label{nu_N}` (`arXiv:2405.10580` / `main.tex` line 1219), the summation index runs
  `k = 0..N` instead of `k = 0..MN` (contrast line 1192 `{Q_k}_{k=0}^{NM}`). At `M = 2, x = 1`,
  this truncated measure has total mass strictly less than `1` for every `N ≥ 1`, puts zero
  mass on `(1, ∞)` while the limit `ν` has strictly positive mass on `(1, ∞)`, and fails
  weak convergence to `ν`; see `multiTrialAtpScaledLiteralMeasure_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal MeasureTheory

/-! ### Private measure, convolution, and polynomial-difference helpers -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma isFiniteMeasure_finset_sum_smul_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ) (p : ι → α) :
    IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma sfinite_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) [∀ i, SFinite (μ i)] :
    SFinite (∑ i ∈ s, μ i) := by
  rw [← Measure.sum_coe_finset]
  infer_instance

private lemma finset_sum_conv {α ι : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]
    (s : Finset ι) (μ : ι → Measure α) (ν : Measure α) [∀ i, SFinite (μ i)] [SFinite ν] :
    (∑ i ∈ s, μ i) ∗ ν = ∑ i ∈ s, μ i ∗ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have : SFinite (∑ j ∈ s, μ j) := sfinite_finset_sum s μ
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv, ih]

private lemma convolutionPower_smul_dirac_one (c : ℝ≥0∞) (n : ℕ) :
    (c • Measure.dirac (1 : ℝ)).convolutionPower n = c ^ n • Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, Measure.conv_smul_left, Measure.conv_smul_right,
      smul_smul, Measure.dirac_conv_dirac, pow_succ, mul_comm, Nat.cast_succ,
      add_comm (n : ℝ) 1]

private lemma convolutionPower_binomial (a b : Measure ℝ) [SFinite a] [SFinite b] (M : ℕ) :
    (a + b).convolutionPower M =
      ∑ k ∈ Finset.range (M + 1),
        (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have : SFinite (∑ k ∈ Finset.range (M + 1),
        (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower k)) :=
      sfinite_finset_sum _ _
    rw [Measure.convolutionPower_succ, ih, Measure.conv_add, finset_sum_conv, finset_sum_conv]
    simp_rw [Measure.conv_smul_left, Measure.conv_assoc]
    have hA : ∑ k ∈ Finset.range (M + 1),
        (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ (b.convolutionPower k ∗ a)) =
        ∑ k ∈ Finset.range (M + 1),
          (M.choose k : ℝ≥0∞) • (a.convolutionPower (M + 1 - k) ∗ b.convolutionPower k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Measure.conv_comm (b.convolutionPower k) a, ← Measure.conv_assoc,
        ← Measure.convolutionPower_succ, Nat.sub_add_comm hkM]
    have hB : ∑ k ∈ Finset.range (M + 1),
        (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ (b.convolutionPower k ∗ b)) =
        ∑ k ∈ Finset.range (M + 1),
          (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Measure.convolutionPower_succ]
    rw [hA, hB]
    rw [Finset.sum_range_succ'
      (fun k ↦ (M.choose k : ℝ≥0∞) • (a.convolutionPower (M + 1 - k) ∗ b.convolutionPower k)) M]
    rw [Finset.sum_range_succ
      (fun k ↦ (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower (k + 1))) M]
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_smul]
    have hmid : (∑ k ∈ Finset.range M,
          (M.choose (k + 1) : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower (k + 1))) +
        ∑ k ∈ Finset.range M,
          (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower (k + 1)) =
        ∑ k ∈ Finset.range M,
          ((M + 1).choose (k + 1) : ℝ≥0∞) •
            (a.convolutionPower (M - k) ∗ b.convolutionPower (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, Nat.choose_succ_succ, add_comm (M.choose k), Nat.cast_add]
    rw [← hmid]
    abel

private lemma dirac_conv_withDensity (c : ℝ) (φ : ℝ → ℝ≥0∞) :
    Measure.dirac c ∗ volume.withDensity φ = volume.withDensity (fun ℓ ↦ φ (ℓ - c)) := by
  rw [Measure.dirac_conv]
  ext s hs
  rw [Measure.map_apply (measurable_const_add c) hs,
    withDensity_apply _ ((measurable_const_add c) hs), withDensity_apply _ hs]
  have hind : ∀ t : ℝ,
      ((c + ·) ⁻¹' s).indicator φ t = s.indicator (fun ℓ ↦ φ (ℓ - c)) (c + t) := fun t ↦ by
    by_cases ht : c + t ∈ s <;> simp [Set.indicator, ht, add_sub_cancel_left]
  rw [← lintegral_indicator ((measurable_const_add c) hs), ← lintegral_indicator hs]
  simp_rw [hind]
  exact lintegral_add_left_eq_self (s.indicator (fun ℓ ↦ φ (ℓ - c))) c

private lemma withDensity_conv_withDensity {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t)
    (hint : ∀ ℓ, Integrable (fun t ↦ f t * g (ℓ - t)) volume)
    (hh : ∀ ℓ, ∫ t, f t * g (ℓ - t) = h ℓ) :
    volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∗
      volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) =
        volume.withDensity (fun ℓ ↦ ENNReal.ofReal (h ℓ)) := by
  rw [conv_withDensity_eq_lconvolution hf.ennreal_ofReal hg.ennreal_ofReal]
  congr 1
  ext ℓ
  simp only [lconvolution_def]
  have hprod : ∀ t : ℝ,
      ENNReal.ofReal (f t) * ENNReal.ofReal (g (-t + ℓ)) =
        ENNReal.ofReal (f t * g (ℓ - t)) := fun t ↦ by
    rw [← ENNReal.ofReal_mul (hf0 t), neg_add_eq_sub]
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint ℓ)
    (ae_of_all _ fun t ↦ mul_nonneg (hf0 t) (hg0 (ℓ - t))), hh ℓ]

private lemma finset_sum_withDensity_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i)) (hf0 : ∀ i ∈ s, ∀ ℓ, 0 ≤ f i ℓ) :
    ∑ i ∈ s, volume.withDensity (fun ℓ ↦ ENNReal.ofReal (f i ℓ)) =
      volume.withDensity (fun ℓ ↦ ENNReal.ofReal (∑ i ∈ s, f i ℓ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have his : ∀ j ∈ s, Measurable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have his0 : ∀ j ∈ s, ∀ ℓ, 0 ≤ f j ℓ := fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj)
    have hsum_nn : ∀ ℓ, 0 ≤ ∑ j ∈ s, f j ℓ := fun ℓ ↦
      Finset.sum_nonneg fun j hj ↦ his0 j hj ℓ
    rw [Finset.sum_insert hi, ih his his0,
      ← withDensity_add_left (hf i (Finset.mem_insert_self i s)).ennreal_ofReal]
    congr 1
    ext ℓ
    simp only [Pi.add_apply, Finset.sum_insert hi]
    rw [← ENNReal.ofReal_add (hf0 i (Finset.mem_insert_self i s) ℓ) (hsum_nn ℓ)]

private lemma poly_finite_diff_eq_zero (k : ℕ) :
    ∀ m < k, ∀ y : ℝ,
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ m = 0 := by
  induction k with
  | zero => intro m hm; omega
  | @succ k ih =>
    intro m hm y
    cases m with
    | zero =>
      have hbin := add_pow (-1 : ℝ) 1 (k + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero k), one_pow, mul_one] at hbin
      simp only [pow_zero, mul_one]
      rw [hbin]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    | @succ d =>
      have hd : d < k := Nat.lt_of_succ_lt_succ hm
      have hstep : ∀ g : ℝ → ℝ,
          ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ r * g (y - r) =
            ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * (-1 : ℝ) ^ r * (g (y - r) - g (y - 1 - r)) := fun g ↦ by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.cast_zero,
          sub_zero]
        have hsplit : ∑ s ∈ Finset.range (k + 1),
            ((k + 1).choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * g (y - ((s + 1 : ℕ) : ℝ)) =
            ∑ s ∈ Finset.range (k + 1),
              (k.choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * g (y - ((s + 1 : ℕ) : ℝ)) -
              ∑ s ∈ Finset.range (k + 1),
                (k.choose s : ℝ) * (-1 : ℝ) ^ s * g (y - 1 - s) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Nat.choose_succ_succ, Nat.cast_add, add_comm (k.choose s : ℝ)]
          push_cast
          have harg : y - ((s : ℝ) + 1) = y - 1 - s := by ring
          rw [pow_succ, harg]
          ring
        rw [hsplit]
        have hshift : g y + ∑ s ∈ Finset.range (k + 1),
            (k.choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * g (y - ((s + 1 : ℕ) : ℝ)) =
            ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (-1 : ℝ) ^ r * g (y - r) := by
          have htop : (k.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) *
              g (y - ((k + 1 : ℕ) : ℝ)) = 0 := by simp
          have h1 := Finset.sum_range_succ (fun s ↦
            (k.choose s : ℝ) * (-1 : ℝ) ^ s * g (y - s)) (k + 1)
          have h2 := Finset.sum_range_succ' (fun s ↦
            (k.choose s : ℝ) * (-1 : ℝ) ^ s * g (y - s)) (k + 1)
          rw [htop, add_zero] at h1
          simp only [Nat.cast_zero, sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one,
            one_mul, mul_one] at h2
          linarith [h1, h2]
        rw [sub_add_eq_add_sub, add_comm _ (g y), hshift, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hstep (fun z ↦ z ^ (d + 1))]
      have harg2 : ∀ r : ℕ, y - 1 - (r : ℝ) = (y - r) - 1 := fun r ↦ by ring
      simp_rw [harg2]
      have hdiff : ∀ z : ℝ, z ^ (d + 1) - (z - 1) ^ (d + 1) =
          -∑ i ∈ Finset.range (d + 1),
            ((d + 1).choose i : ℝ) * (-1 : ℝ) ^ (d + 1 - i) * z ^ i := by
        intro z
        have hb := add_pow z (-1 : ℝ) (d + 1)
        rw [sub_eq_add_neg z 1, hb, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
        rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hdiff]
      have hterm : ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (-1 : ℝ) ^ r *
            (-∑ i ∈ Finset.range (d + 1),
              ((d + 1).choose i : ℝ) * (-1 : ℝ) ^ (d + 1 - i) * (y - r) ^ i) =
          -∑ i ∈ Finset.range (d + 1), ((d + 1).choose i : ℝ) * (-1 : ℝ) ^ (d + 1 - i) *
            ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ i := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hzero_i : ∀ i ∈ Finset.range (d + 1),
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ i = 0 :=
        fun i hi ↦ ih i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hd) y
      rw [hterm]
      simpa using Finset.sum_eq_zero fun i hi ↦ by rw [hzero_i i hi, mul_zero]

private noncomputable def unitConvDensity (k : ℕ) (y : ℝ) : ℝ :=
  if k = 0 then 0
  else ((k - 1).factorial : ℝ)⁻¹ *
    ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
        (if (r : ℝ) < y then 1 else 0)

private lemma measurable_unitConvDensity (k : ℕ) : Measurable (unitConvDensity k) := by
  unfold unitConvDensity
  split_ifs with hk
  · exact measurable_const
  · refine Measurable.const_mul (Finset.measurable_sum _ fun r _ ↦ ?_) _
    refine ((measurable_id.sub_const _).pow_const _ |>.const_mul _).mul ?_
    exact Measurable.ite (measurableSet_Ioi (a := (r : ℝ))) measurable_const measurable_const

private lemma unitConvDensity_one (y : ℝ) :
    unitConvDensity 1 y = if y ∈ Set.Ioc 0 1 then 1 else 0 := by
  unfold unitConvDensity
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, pow_zero, Nat.cast_zero, mul_one, Nat.choose_self, pow_one,
    Set.mem_Ioc]
  by_cases h0 : (0 : ℝ) < y <;> by_cases h1 : y ≤ 1
  · have hy1 : ¬ (1 : ℝ) < y := not_lt.mpr h1
    simp [h0, h1, hy1]
  · have hy1 : (1 : ℝ) < y := not_le.mp h1
    simp [h0, h1, hy1]
  · have hy1 : ¬ (1 : ℝ) < y := not_lt.mpr (le_trans (not_lt.mp h0) zero_le_one)
    simp [h0, h1, hy1]
  · exfalso; linarith

private lemma integral_sub_pos_pow (k : ℕ) (hk : 1 ≤ k) (a : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (a - t) ^ (k - 1) * (if 0 < a - t then (1 : ℝ) else 0))
      volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (a - t) ^ (k - 1) * (if 0 < a - t then (1 : ℝ) else 0) =
        ((if 0 < a then a ^ k else 0) - (if 0 < a - 1 then (a - 1) ^ k else 0)) / k := by
  let f : ℝ → ℝ := fun t ↦ (a - t) ^ (k - 1) * (if 0 < a - t then 1 else 0)
  have hf_meas : Measurable f := by
    refine ((measurable_const.sub measurable_id).pow_const _).mul ?_
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      measurable_const measurable_const
  have hf_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f t‖ ≤ (|a| + 1) ^ (k - 1) := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hnorm : ‖a - t‖ ≤ |a| + 1 := by
      rw [Real.norm_eq_abs]
      calc |a - t| ≤ |a| + |t| := abs_sub a t
        _ ≤ |a| + 1 := by linarith [abs_of_pos ht.1, ht.2]
    dsimp only [f]
    rw [norm_mul, norm_pow]
    split_ifs with hpos
    · simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm (k - 1)
    · simp only [norm_zero, mul_zero]; positivity
  have hint : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.aestronglyMeasurable
      ((|a| + 1) ^ (k - 1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hf_bound t (by rwa [Set.uIoc_of_le zero_le_one])
  have hk_real : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    exact_mod_cast Nat.sub_add_cancel hk
  refine ⟨hint, ?_⟩
  rcases le_or_gt a 0 with ha | ha
  · have hzero : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t = 0 := fun t ht ↦ by
      have ht' : ¬ t < a := by linarith [ht.1]
      simp [f, ht']
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_eq_zero_of_forall_eq_zero hzero]
    have hna : ¬ (0 < a) := not_lt.mpr ha
    have hna1 : ¬ (0 < a - 1) := by linarith
    simp [hna, hna1]
  · rcases le_or_gt a 1 with ha1 | ha1
    · have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le ha.le ha1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (Set.uIcc_subset_uIcc_left ha_mem))
        (hint.mono_set (Set.uIcc_subset_uIcc_right ha_mem))
      have h1 : ∫ t in (0 : ℝ)..a, f t = a ^ k / k := by
        have hcongr : ∫ t in (0 : ℝ)..a, f t = ∫ t in (0 : ℝ)..a, (a - t) ^ (k - 1) := by
          rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [(volume : Measure ℝ).ae_ne a] with t hne ht
          have hpos : t < a := lt_of_le_of_ne ht.2 hne
          simp [f, hpos]
        rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (k - 1)) a, sub_self,
          sub_zero, integral_pow, Nat.sub_add_cancel hk, zero_pow (Nat.ne_of_gt hk), sub_zero,
          hk_real]
      have h2 : ∫ t in a..1, f t = 0 := by
        rw [intervalIntegral.integral_of_le ha1]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have ht' : ¬ t < a := by linarith [ht.1]
        simp [f, ht']
      have hna1 : ¬ (0 < a - 1) := by linarith
      rw [← hsplit, h1, h2, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hna1, sub_zero]
    · have hcongr : ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, (a - t) ^ (k - 1) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : t < a := by linarith [ht.2]
        simp [f, hpos]
      rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (k - 1)) a, integral_pow,
        sub_zero, Nat.sub_add_cancel hk, hk_real,
        ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr ha1) h]

private lemma unitConvDensity_succ_eq_integral {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    unitConvDensity (k + 1) y = ∫ t in (0 : ℝ)..1, unitConvDensity k (y - t) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hint_r : ∀ r : ℕ, IntervalIntegrable
      (fun t : ℝ ↦ (k.choose r : ℝ) * (-1 : ℝ) ^ r *
        ((y - r - t) ^ (k - 1) * (if 0 < y - r - t then 1 else 0))) volume 0 1 := fun r ↦
    (integral_sub_pos_pow k hk (y - r)).1.const_mul _
  have hfun : (fun t : ℝ ↦ unitConvDensity k (y - t)) =
      fun t : ℝ ↦ ((k - 1).factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (-1 : ℝ) ^ r *
          ((y - r - t) ^ (k - 1) * (if 0 < y - r - t then 1 else 0)) := by
    ext t
    simp only [unitConvDensity, hk0, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub : y - t - r = y - r - t := by ring
    have hlt : ((r : ℝ) < y - t) ↔ (0 < y - r - t) := by constructor <;> intro h <;> linarith
    have hind : (if (r : ℝ) < y - t then (1 : ℝ) else 0) = if 0 < y - r - t then 1 else 0 :=
      if_congr hlt rfl rfl
    rw [hsub, hind]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun r _ ↦ hint_r r]
  have heval : ∑ r ∈ Finset.range (k + 1), ∫ t in (0 : ℝ)..1,
      (k.choose r : ℝ) * (-1 : ℝ) ^ r *
        ((y - r - t) ^ (k - 1) * (if 0 < y - r - t then 1 else 0)) =
      (k : ℝ)⁻¹ * ∑ r ∈ Finset.range (k + 2),
        ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ k *
          (if (r : ℝ) < y then 1 else 0) := by
    have hterm : ∀ r : ℕ, ∫ t in (0 : ℝ)..1,
        (k.choose r : ℝ) * (-1 : ℝ) ^ r *
          ((y - r - t) ^ (k - 1) * (if 0 < y - r - t then 1 else 0)) =
        (k : ℝ)⁻¹ * ((k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ k *
            (if (r : ℝ) < y then 1 else 0) +
          (k.choose r : ℝ) * (-1 : ℝ) ^ (r + 1) * (y - (r + 1 : ℕ)) ^ k *
            (if ((r + 1 : ℕ) : ℝ) < y then 1 else 0)) := fun r ↦ by
      rw [intervalIntegral.integral_const_mul, (integral_sub_pos_pow k hk (y - r)).2]
      have h1 : (0 < y - r) ↔ ((r : ℝ) < y) := sub_pos
      have h2 : (0 < y - r - 1) ↔ (((r + 1 : ℕ) : ℝ) < y) := by
        push_cast; constructor <;> intro h <;> linarith
      have hsub : y - r - 1 = y - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      have hind1 : (if 0 < y - r then (y - r) ^ k else 0) =
          (y - r) ^ k * (if (r : ℝ) < y then 1 else 0) := by
        rw [if_congr h1 rfl rfl]; split_ifs <;> ring
      have hind2 : (if 0 < y - r - 1 then (y - r - 1) ^ k else 0) =
          (y - ((r + 1 : ℕ) : ℝ)) ^ k * (if ((r + 1 : ℕ) : ℝ) < y then 1 else 0) := by
        rw [if_congr h2 rfl rfl, hsub]; split_ifs <;> ring
      rw [hind1, hind2, pow_succ (-1 : ℝ) r]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    let g : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * (y - r) ^ k * (if (r : ℝ) < y then 1 else 0)
    have hs1 : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ k *
        (if (r : ℝ) < y then 1 else 0) =
        (k.choose 0 : ℝ) * g 0 +
          ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) * g (r + 1) := by
      have h := Finset.sum_range_succ' (fun r ↦ (k.choose r : ℝ) * g r) k
      rw [add_comm (∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) * g (r + 1))] at h
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans h
      simp only [g]; ring
    have hs2 : ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (-1 : ℝ) ^ (r + 1) * (y - ((r + 1 : ℕ) : ℝ)) ^ k *
          (if ((r + 1 : ℕ) : ℝ) < y then 1 else 0) =
        ∑ r ∈ Finset.range k, (k.choose r : ℝ) * g (r + 1) +
          (k.choose k : ℝ) * g (k + 1) := by
      rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_ <;>
        · simp only [g]; ring
    have hs3 : ∑ r ∈ Finset.range (k + 2),
        ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ k *
          (if (r : ℝ) < y then 1 else 0) =
        ((k + 1).choose 0 : ℝ) * g 0 +
          ∑ r ∈ Finset.range k, ((k + 1).choose (r + 1) : ℝ) * g (r + 1) +
          ((k + 1).choose (k + 1) : ℝ) * g (k + 1) := by
      have hs3_lhs : ∑ r ∈ Finset.range (k + 2),
          ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ k *
            (if (r : ℝ) < y then 1 else 0) =
          ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * g r :=
        Finset.sum_congr rfl fun r _ ↦ by simp only [g]; ring
      rw [hs3_lhs, Finset.sum_range_succ, Finset.sum_range_succ',
        add_comm (∑ r ∈ Finset.range k, ((k + 1).choose (r + 1) : ℝ) * g (r + 1))]
    rw [hs1, hs2, hs3]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    have hmid : ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) * g (r + 1) +
        ∑ r ∈ Finset.range k, (k.choose r : ℝ) * g (r + 1) =
        ∑ r ∈ Finset.range k, ((k + 1).choose (r + 1) : ℝ) * g (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith [hmid]
  rw [heval, unitConvDensity]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hfac : ((k.factorial : ℝ))⁻¹ = ((k - 1).factorial : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    ring
  rw [hfac]
  ring

private lemma unitConvDensity_nonneg (k : ℕ) (y : ℝ) : 0 ≤ unitConvDensity k y := by
  induction k generalizing y with
  | zero => simp [unitConvDensity]
  | @succ k ih =>
    cases k with
    | zero =>
      rw [unitConvDensity_one]
      split_ifs <;> norm_num
    | @succ k =>
      rw [unitConvDensity_succ_eq_integral (Nat.succ_pos k)]
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ih (y - t)

private lemma unitConvDensity_eq_zero_of_nonpos {k : ℕ} {y : ℝ} (hy : y ≤ 0) :
    unitConvDensity k y = 0 := by
  unfold unitConvDensity
  split_ifs with hk
  · rfl
  · have hzero : ∀ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
          (if (r : ℝ) < y then 1 else 0) = 0 := fun r _ ↦ by
      have hnot : ¬ ((r : ℝ) < y) := not_lt.mpr (le_trans hy (Nat.cast_nonneg r))
      simp [hnot]
    rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma unitConvDensity_bound (k : ℕ) (y : ℝ) :
    unitConvDensity k y ≤
      ((k - 1).factorial : ℝ)⁻¹ *
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (|y| + k) ^ (k - 1) := by
  unfold unitConvDensity
  split_ifs with hk
  · positivity
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (by positivity)
    have hrk : (r : ℝ) ≤ k := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have hnorm : |y - r| ≤ |y| + k := calc
      |y - r| ≤ |y| + |(r : ℝ)| := abs_sub y r
      _ = |y| + r := by rw [abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
      _ ≤ |y| + k := by linarith
    have hpow : (-1 : ℝ) ^ r * (y - r) ^ (k - 1) * (if (r : ℝ) < y then 1 else 0) ≤
        (|y| + k) ^ (k - 1) := by
      calc (-1 : ℝ) ^ r * (y - r) ^ (k - 1) * (if (r : ℝ) < y then 1 else 0)
          ≤ |(-1 : ℝ) ^ r * (y - r) ^ (k - 1) * (if (r : ℝ) < y then 1 else 0)| := le_abs_self _
        _ = |(y - r) ^ (k - 1)| * |if (r : ℝ) < y then (1 : ℝ) else 0| := by
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ (|y| + k) ^ (k - 1) * 1 := by
            refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
            · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm (k - 1)
            · split_ifs <;> norm_num
        _ = (|y| + k) ^ (k - 1) := mul_one _
    calc (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
          (if (r : ℝ) < y then 1 else 0)
        = (k.choose r : ℝ) *
            ((-1 : ℝ) ^ r * (y - r) ^ (k - 1) * (if (r : ℝ) < y then 1 else 0)) := by ring
      _ ≤ (k.choose r : ℝ) * (|y| + k) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

private lemma multiTrialAtpLimitDensity_term_eq {x : ℝ} {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M) (ℓ : ℝ) :
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) / ((k - 1).factorial : ℝ) *
        ((ℓ - M + j) / x) ^ (k - 1) * (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0) =
      x⁻¹ ^ (k - 1) * unitConvDensity k (ℓ - M + k) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
  rcases lt_or_ge ℓ 0 with hℓ | hℓ
  · have hzero1 : ∀ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) / ((k - 1).factorial : ℝ) *
          ((ℓ - M + j) / x) ^ (k - 1) *
            (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0) = 0 := fun j _ ↦ by
      have hnot : ℓ ∉ Set.Icc 0 ((M : ℝ) - j) := fun h ↦ not_le.mpr hℓ h.1
      simp [hnot]
    have hy : ℓ - M + k ≤ 0 := by
      have hkM' : (k : ℝ) ≤ M := Nat.cast_le.mpr hkM
      linarith
    rw [Finset.sum_eq_zero hzero1, unitConvDensity_eq_zero_of_nonpos hy, mul_zero]
  · let y : ℝ := ℓ - M + k
    have hsplit : ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) =
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
            (if (r : ℝ) < y then 1 else 0) +
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
            (if y ≤ r then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : (r : ℝ) < y
      · simp [hr, not_le.mpr hr]
      · simp [hr, not_lt.mp hr]
    have hzero := poly_finite_diff_eq_zero k (k - 1) (Nat.sub_lt hk1 Nat.zero_lt_one) y
    have hflip : ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
          (if (r : ℝ) < y then 1 else 0) =
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (-1 : ℝ) ^ (r + 1) * (y - r) ^ (k - 1) *
            (if y ≤ r then 1 else 0) := by
      have hneg : ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (-1 : ℝ) ^ (r + 1) * (y - r) ^ (k - 1) *
            (if y ≤ r then 1 else 0) =
          -(∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
              (if y ≤ r then 1 else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_succ]; ring
      rw [hneg]
      linarith [hsplit, hzero]
    have hrefl : ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) * (ℓ - M + j) ^ (k - 1) *
          (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0) =
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * (-1 : ℝ) ^ (r + 1) * (y - r) ^ (k - 1) *
            (if y ≤ r then 1 else 0) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkj : k + 1 - 1 - j = k - j := by omega
      simp_rw [hkj]
      have hle : (ℓ ∈ Set.Icc 0 ((M : ℝ) - ((k - j : ℕ) : ℝ))) ↔ (y ≤ j) := by
        simp only [Set.mem_Icc, hℓ, true_and, y]
        rw [Nat.cast_sub hj_le]
        constructor <;> intro h <;> linarith
      have harg : ℓ - M + ((k - j : ℕ) : ℝ) = y - j := by
        rw [Nat.cast_sub hj_le]; dsimp only [y]; ring
      rw [Nat.sub_sub_self hj_le, Nat.choose_symm hj_le, harg]
      exact congrArg _ (if_congr hle rfl rfl)
    calc
      ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) / ((k - 1).factorial : ℝ) *
            ((ℓ - M + j) / x) ^ (k - 1) * (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0)
          = x⁻¹ ^ (k - 1) * ((k - 1).factorial : ℝ)⁻¹ *
              ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) * (ℓ - M + j) ^ (k - 1) *
                  (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [div_eq_mul_inv, mul_pow]
            ring
      _ = x⁻¹ ^ (k - 1) * ((k - 1).factorial : ℝ)⁻¹ *
            ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * (-1 : ℝ) ^ r * (y - r) ^ (k - 1) *
                (if (r : ℝ) < y then 1 else 0) := by rw [hrefl, ← hflip]
      _ = x⁻¹ ^ (k - 1) * unitConvDensity k (ℓ - M + k) := by
            simp only [unitConvDensity, hk0, ↓reduceIte, y]; ring

private lemma conv_apply_singleton_nat (μ ν : Measure ℕ) [SFinite ν] (n : ℕ) :
    (μ ∗ ν) {n} = ∑ j ∈ Finset.range (n + 1), μ {j} * ν {n - j} := by
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton n),
    Measure.prod_apply (by measurability), lintegral_countable']
  have hterm : ∀ j : ℕ,
      ν (Prod.mk j ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n})) =
        if j ≤ n then ν {n - j} else 0 := fun j ↦ by
    split_ifs with hj
    · congr 1; ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    · have he : Prod.mk j ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}) = ∅ := by
        ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; omega
      simp [he]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦ by
    have : ¬ j ≤ n := by simpa using hj
    simp [this]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj), mul_comm]

/-! ### Section 6.2 & Appendix A.2: Multi-Trial Energy Measure & Theorem 6.3 (`M > 1`) -/

/-- Probability distribution of total ATP consumption in `M` independent KPR trials, defined as
the `M`-fold convolution power of `singleTrialAtpMeasure τ N`. -/
noncomputable def multiTrialAtpMeasure (τ : ℝ) (N M : ℕ) : Measure ℕ :=
  (singleTrialAtpMeasure τ N).convolutionPower M

/-- Definitional unfolding of `multiTrialAtpMeasure`. -/
theorem multiTrialAtpMeasure_def (τ : ℝ) (N M : ℕ) :
    multiTrialAtpMeasure τ N M = (singleTrialAtpMeasure τ N).convolutionPower M := rfl

/-- `multiTrialAtpMeasure τ N M` is a finite measure for every `τ : ℝ` and `N M : ℕ`. -/
instance isFiniteMeasure_multiTrialAtpMeasure (τ : ℝ) (N M : ℕ) :
    IsFiniteMeasure (multiTrialAtpMeasure τ N M) := by
  rw [multiTrialAtpMeasure_def]
  infer_instance

/-- `multiTrialAtpMeasure τ N M` is a probability measure whenever `0 ≤ τ`. -/
theorem isProbabilityMeasure_multiTrialAtpMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) :
    IsProbabilityMeasure (multiTrialAtpMeasure τ N M) := by
  have := isProbabilityMeasure_singleTrialAtpMeasure hτ N
  rw [multiTrialAtpMeasure_def]
  infer_instance

/-- Typeclass instance for `IsProbabilityMeasure (multiTrialAtpMeasure τ N M)` under
`Fact (0 ≤ τ)`. -/
instance instIsProbabilityMeasureMultiTrialAtpMeasure (τ : ℝ) [Fact (0 ≤ τ)] (N M : ℕ) :
    IsProbabilityMeasure (multiTrialAtpMeasure τ N M) :=
  isProbabilityMeasure_multiTrialAtpMeasure Fact.out N M

/-- The total ATP consumption `\mathcal{E}_N = ∑ i : Fin M, X i` of `M` independent trials
each with law `singleTrialAtpMeasure τ N` has law `multiTrialAtpMeasure τ N M`
(`\eqref{random variable ATP consumption}`). -/
theorem hasLaw_sum_of_iIndepFun_singleTrialAtpMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {τ : ℝ} {N M : ℕ} {X : Fin M → Ω → ℕ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (singleTrialAtpMeasure τ N) P) :
    HasLaw (∑ i, X i) (multiTrialAtpMeasure τ N M) P := by
  simpa only [Fintype.card_fin, multiTrialAtpMeasure_def] using
    hindep.hasLaw_sum_convolutionPower hX

/-- Multi-trial ATP probability `Q_k` (`\eqref{Q_k}`) of consuming `k` ATP molecules in `M`
independent KPR trials of `N` steps. -/
noncomputable def multiTrialAtpProb (τ : ℝ) (N M k : ℕ) : ℝ :=
  (multiTrialAtpMeasure τ N M).real {k}

/-- Definitional unfolding of `multiTrialAtpProb`. -/
theorem multiTrialAtpProb_def (τ : ℝ) (N M k : ℕ) :
    multiTrialAtpProb τ N M k = (multiTrialAtpMeasure τ N M).real {k} := rfl

/-- Nonnegativity of `multiTrialAtpProb τ N M k`. -/
theorem multiTrialAtpProb_nonneg (τ : ℝ) (N M k : ℕ) : 0 ≤ multiTrialAtpProb τ N M k :=
  measureReal_nonneg

/-- Base case `M = 0`: `Q_k = 1` for `k = 0` and `0` otherwise. -/
@[simp]
theorem multiTrialAtpProb_zero (τ : ℝ) (N k : ℕ) :
    multiTrialAtpProb τ N 0 k = if k = 0 then 1 else 0 := by
  rw [multiTrialAtpProb_def, multiTrialAtpMeasure_def, Measure.convolutionPower_zero,
    Measure.real, Measure.dirac_apply' _ (measurableSet_singleton k)]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- Single-trial case `M = 1`: `Q_k = m_k(∞)` whenever `0 ≤ τ`. -/
@[simp]
theorem multiTrialAtpProb_one {τ : ℝ} (hτ : 0 ≤ τ) (N k : ℕ) :
    multiTrialAtpProb τ N 1 k = atpStepProb τ N k := by
  rw [multiTrialAtpProb_def, multiTrialAtpMeasure_def, Measure.convolutionPower_one,
    Measure.real, singleTrialAtpMeasure_apply_singleton,
    ENNReal.toReal_ofReal (atpStepProb_nonneg hτ N k)]

/-- Discrete convolution recursion (`\eqref{Q_k}`):
`Q_k^{(M+1)} = ∑ j ∈ Finset.range (k + 1), Q_j^{(M)} * m_{k - j}(∞)` for `0 ≤ τ`. -/
theorem multiTrialAtpProb_succ {τ : ℝ} (hτ : 0 ≤ τ) (N M k : ℕ) :
    multiTrialAtpProb τ N (M + 1) k =
      ∑ j ∈ Finset.range (k + 1), multiTrialAtpProb τ N M j * atpStepProb τ N (k - j) := by
  rw [multiTrialAtpProb_def, multiTrialAtpMeasure_def, Measure.convolutionPower_succ,
    Measure.real, conv_apply_singleton_nat,
    ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, singleTrialAtpMeasure_apply_singleton,
    ENNReal.toReal_ofReal (atpStepProb_nonneg hτ N (k - j))]
  rfl

/-- Rescaled multi-trial ATP measure `ν_N` on `ℝ` obtained by pushing
`multiTrialAtpMeasure (N * x) N M` forward along `k ↦ k / N`. -/
noncomputable def multiTrialAtpScaledMeasure (x : ℝ) (N M : ℕ) : Measure ℝ :=
  (multiTrialAtpMeasure ((N : ℝ) * x) N M).map (fun k : ℕ ↦ (k : ℝ) / N)

/-- Definitional unfolding of `multiTrialAtpScaledMeasure`. -/
theorem multiTrialAtpScaledMeasure_def (x : ℝ) (N M : ℕ) :
    multiTrialAtpScaledMeasure x N M =
      (multiTrialAtpMeasure ((N : ℝ) * x) N M).map (fun k : ℕ ↦ (k : ℝ) / N) := rfl

/-- Exact convolution-power identity `ν_N = μ_N^{∗ M}` (`\eqref{convolution nu}` precursor). -/
theorem multiTrialAtpScaledMeasure_eq_convolutionPower (x : ℝ) (N M : ℕ) :
    multiTrialAtpScaledMeasure x N M = (singleTrialAtpScaledMeasure x N).convolutionPower M := by
  let f : ℕ →+ ℝ :=
    { toFun := fun k ↦ (k : ℝ) / N
      map_zero' := by simp
      map_add' := fun a b ↦ by push_cast; ring }
  have hf : Measurable (f : ℕ → ℝ) := measurable_of_countable _
  simpa [multiTrialAtpScaledMeasure_def, multiTrialAtpMeasure_def, singleTrialAtpScaledMeasure_def,
    f] using Measure.map_convolutionPower (singleTrialAtpMeasure ((N : ℝ) * x) N) f hf M

/-- `multiTrialAtpScaledMeasure x N M` is a finite measure for all `x : ℝ` and `N M : ℕ`. -/
instance isFiniteMeasure_multiTrialAtpScaledMeasure (x : ℝ) (N M : ℕ) :
    IsFiniteMeasure (multiTrialAtpScaledMeasure x N M) := by
  rw [multiTrialAtpScaledMeasure_def]
  infer_instance

/-- `multiTrialAtpScaledMeasure x N M` is a probability measure whenever `0 ≤ x`. -/
theorem isProbabilityMeasure_multiTrialAtpScaledMeasure {x : ℝ} (hx : 0 ≤ x) (N M : ℕ) :
    IsProbabilityMeasure (multiTrialAtpScaledMeasure x N M) := by
  have := isProbabilityMeasure_singleTrialAtpScaledMeasure hx N
  rw [multiTrialAtpScaledMeasure_eq_convolutionPower]
  infer_instance

/-- Typeclass instance for `IsProbabilityMeasure (multiTrialAtpScaledMeasure x N M)` under
`Fact (0 ≤ x)`. -/
instance instIsProbabilityMeasureMultiTrialAtpScaledMeasure (x : ℝ) [Fact (0 ≤ x)] (N M : ℕ) :
    IsProbabilityMeasure (multiTrialAtpScaledMeasure x N M) :=
  isProbabilityMeasure_multiTrialAtpScaledMeasure Fact.out N M

/-- Safe totalized `ProbabilityMeasure ℝ` version of `multiTrialAtpScaledMeasure`, defaulting to
`Measure.dirac 0` when `x < 0`. -/
noncomputable def multiTrialAtpScaledProbMeasure (x : ℝ) (N M : ℕ) : ProbabilityMeasure ℝ :=
  if hx : 0 ≤ x then
    have := isProbabilityMeasure_multiTrialAtpScaledMeasure hx N M
    ⟨multiTrialAtpScaledMeasure x N M, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Underlying measure of `multiTrialAtpScaledProbMeasure x N M` when `0 ≤ x`. -/
@[simp]
theorem coe_multiTrialAtpScaledProbMeasure {x : ℝ} (hx : 0 ≤ x) (N M : ℕ) :
    (multiTrialAtpScaledProbMeasure x N M : Measure ℝ) = multiTrialAtpScaledMeasure x N M := by
  simp [multiTrialAtpScaledProbMeasure, hx]

private lemma multiTrialAtpMeasure_singleton_of_gt (τ : ℝ) (N M k : ℕ) (hk : M * N < k) :
    multiTrialAtpMeasure τ N M {k} = 0 := by
  induction M generalizing k with
  | zero =>
    rw [multiTrialAtpMeasure_def, Measure.convolutionPower_zero,
      Measure.dirac_apply' _ (measurableSet_singleton k)]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  | succ M ih =>
    rw [multiTrialAtpMeasure_def, Measure.convolutionPower_succ, conv_apply_singleton_nat]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases hjMN : M * N < j
    · rw [← multiTrialAtpMeasure_def, ih j hjMN, zero_mul]
    · have hkj : N < k - j := by
        have : (M + 1) * N = M * N + N := Nat.succ_mul M N
        omega
      rw [singleTrialAtpMeasure_apply_singleton, atpStepProb_of_gt τ hkj,
        ENNReal.ofReal_zero, mul_zero]

/-- Explicit finite-sum Dirac expansion of `multiTrialAtpScaledMeasure x N M` over
`k ∈ {0, ..., M * N}`, repairing the upper summation index of `\eqref{nu_N}`. -/
theorem multiTrialAtpScaledMeasure_eq_sum_dirac (x : ℝ) (N M : ℕ) :
    multiTrialAtpScaledMeasure x N M =
      ∑ k ∈ Finset.range (M * N + 1),
        ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * x) N M k) • Measure.dirac ((k : ℝ) / N) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have hf : Measurable f := measurable_of_countable _
  have hsum_nat :
      multiTrialAtpMeasure ((N : ℝ) * x) N M =
        ∑ k ∈ Finset.range (M * N + 1),
          ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * x) N M k) • Measure.dirac k := by
    ext s hs
    rw [← (multiTrialAtpMeasure ((N : ℝ) * x) N M).sum_smul_dirac,
      Measure.sum_apply _ hs, finset_sum_measure_apply, tsum_eq_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multiTrialAtpProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · intro k hk
      have hgt : M * N < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      rw [multiTrialAtpMeasure_singleton_of_gt _ N M k hgt, zero_smul, FunLike.coe_zero,
        Pi.zero_apply]
  ext s hs
  rw [multiTrialAtpScaledMeasure_def, Measure.map_apply hf hs, hsum_nat,
    finset_sum_measure_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs]
  by_cases hk : (k : ℝ) / N ∈ s <;> simp [f, hk]

/-- `multiTrialAtpScaledMeasure x N M` is supported on `[0, M]` whenever `0 ≤ x`. -/
theorem multiTrialAtpScaledMeasure_support {x : ℝ} (hx : 0 ≤ x) (N M : ℕ) :
    multiTrialAtpScaledMeasure x N M (Set.Icc (0 : ℝ) (M : ℝ))ᶜ = 0 := by
  have := isProbabilityMeasure_multiTrialAtpScaledMeasure hx N M
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ]
  have h1 : multiTrialAtpScaledMeasure x N M (Set.Icc (0 : ℝ) (M : ℝ)) = 1 := by
    rw [← measure_univ (μ := multiTrialAtpScaledMeasure x N M),
      multiTrialAtpScaledMeasure_eq_sum_dirac, finset_sum_measure_apply,
      finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkMN : k ≤ M * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_le : (k : ℝ) / N ≤ (M : ℝ) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
        exact_mod_cast hkMN
    have hk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨by positivity, hk_le⟩
    simp [hk_mem]
  rw [h1, tsub_self]

/-- Continuous density part of the `M`-trial limiting distribution `ν`
(`\eqref{eq:mixed density M >1}`). -/
noncomputable def multiTrialAtpLimitDensity (x : ℝ) (M : ℕ) (ℓ : ℝ) : ℝ :=
  x⁻¹ * Real.exp (-ℓ / x) *
    ∑ k ∈ Finset.Icc 1 M, (M.choose k : ℝ) *
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) / ((k - 1).factorial : ℝ) *
          ((ℓ - M + j) / x) ^ (k - 1) * (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0)

/-- Definitional unfolding of `multiTrialAtpLimitDensity`. -/
theorem multiTrialAtpLimitDensity_def (x : ℝ) (M : ℕ) (ℓ : ℝ) :
    multiTrialAtpLimitDensity x M ℓ =
      x⁻¹ * Real.exp (-ℓ / x) *
        ∑ k ∈ Finset.Icc 1 M, (M.choose k : ℝ) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) / ((k - 1).factorial : ℝ) *
              ((ℓ - M + j) / x) ^ (k - 1) *
                (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0) := rfl

/-- Nonnegativity of `multiTrialAtpLimitDensity x M ℓ` whenever `0 < x`. -/
theorem multiTrialAtpLimitDensity_nonneg {x : ℝ} (hx : 0 < x) (M : ℕ) (ℓ : ℝ) :
    0 ≤ multiTrialAtpLimitDensity x M ℓ := by
  rw [multiTrialAtpLimitDensity_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  rw [multiTrialAtpLimitDensity_term_eq hk.1 hk.2 ℓ]
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _) (unitConvDensity_nonneg _ _))

/-- Measurability of `multiTrialAtpLimitDensity x M`. -/
@[fun_prop]
theorem measurable_multiTrialAtpLimitDensity (x : ℝ) (M : ℕ) :
    Measurable (multiTrialAtpLimitDensity x M) := by
  unfold multiTrialAtpLimitDensity
  refine (measurable_const.mul (measurable_id.neg.div_const x).exp).mul ?_
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  refine ((((measurable_id.sub_const _).add_const _).div_const _).pow_const _ |>.const_mul _).mul
    ?_
  exact Measurable.ite measurableSet_Icc measurable_const measurable_const

/-- Limiting `M`-trial scaled energy measure `ν` (`\eqref{eq:mixed density M >1}`) consisting of
a Dirac atom `exp (-M / x) δ(ℓ - M)` and the mixed continuous density
`multiTrialAtpLimitDensity`. -/
noncomputable def multiTrialAtpLimitMeasure (x : ℝ) (M : ℕ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-(M : ℝ) / x)) • Measure.dirac (M : ℝ) +
    volume.withDensity (fun ℓ ↦ ENNReal.ofReal (multiTrialAtpLimitDensity x M ℓ))

/-- Definitional unfolding of `multiTrialAtpLimitMeasure`. -/
theorem multiTrialAtpLimitMeasure_def (x : ℝ) (M : ℕ) :
    multiTrialAtpLimitMeasure x M =
      ENNReal.ofReal (Real.exp (-(M : ℝ) / x)) • Measure.dirac (M : ℝ) +
        volume.withDensity (fun ℓ ↦ ENNReal.ofReal (multiTrialAtpLimitDensity x M ℓ)) := rfl

/-- Elementary identification
`multiTrialAtpLimitMeasure x M = (singleTrialAtpLimitMeasure x).convolutionPower M` for all
`x > 0` and `M : ℕ`, proved via `unitConvDensity` convolution induction and
`poly_finite_diff_eq_zero` without contour integration. -/
theorem multiTrialAtpLimitMeasure_eq_convolutionPower {x : ℝ} (hx : 0 < x) (M : ℕ) :
    multiTrialAtpLimitMeasure x M = (singleTrialAtpLimitMeasure x).convolutionPower M := by
  let a : Measure ℝ := ENNReal.ofReal (Real.exp (-x⁻¹)) • Measure.dirac (1 : ℝ)
  let b : Measure ℝ := volume.withDensity (fun ℓ ↦ ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ))
  let f : ℕ → ℝ → ℝ := fun k ℓ ↦ x⁻¹ ^ k * Real.exp (-ℓ / x) * unitConvDensity k ℓ
  let ρ : ℕ → Measure ℝ := fun k ↦ volume.withDensity (fun ℓ ↦ ENNReal.ofReal (f k ℓ))
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    ((measurable_const.mul (measurable_id.neg.div_const x).exp).mul
      (measurable_unitConvDensity k))
  have hf_nn : ∀ k ℓ, 0 ≤ f k ℓ := fun k ℓ ↦
    mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) k) (Real.exp_pos _).le)
      (unitConvDensity_nonneg k ℓ)
  have hb_eq : b = ρ 1 := by
    dsimp only [b, ρ]
    refine withDensity_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1]
      with ℓ h0 h1
    have hmem : (ℓ ∈ Set.Ico (0 : ℝ) 1) ↔ (ℓ ∈ Set.Ioc (0 : ℝ) 1) := by
      simp only [Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro h
      · exact ⟨lt_of_le_of_ne h.1 h0.symm, h.2.le⟩
      · exact ⟨h.1.le, lt_of_le_of_ne h.2 h1⟩
    have hd_eq : singleTrialAtpLimitDensity x ℓ = f 1 ℓ := by
      dsimp only [f]
      rw [pow_one, singleTrialAtpLimitDensity_def, unitConvDensity_one]
      by_cases hA : ℓ ∈ Set.Ico (0 : ℝ) 1
      · have hB : ℓ ∈ Set.Ioc (0 : ℝ) 1 := hmem.mp hA
        simp [hA, hB]
      · have hB : ℓ ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hA (hmem.mpr h)
        simp [hA, hB]
    rw [hd_eq]
  have hint_step : ∀ k, 1 ≤ k → ∀ ℓ : ℝ, Integrable (fun t ↦ f 1 t * f k (ℓ - t)) volume := by
    intro k hk ℓ
    have hsupp : ∀ t ∉ Set.Ioc (0 : ℝ) 1, f 1 t * f k (ℓ - t) = 0 := fun t ht ↦ by
      simp [f, unitConvDensity_one, ht]
    rw [← integrableOn_iff_integrable_of_support_subset (s := Set.Ioc 0 1) fun t ht ↦ by
      by_contra hnot
      exact ht (hsupp t hnot)]
    let C : ℝ := x⁻¹ * 1 *
      (x⁻¹ ^ k * Real.exp (-ℓ / x + 1 / x) *
        (((k - 1).factorial : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((|ℓ| + 1) + k) ^ (k - 1)))
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hf_meas 1).mul ((hf_meas k).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hnn : 0 ≤ f 1 t * f k (ℓ - t) := mul_nonneg (hf_nn 1 t) (hf_nn k (ℓ - t))
    rw [Real.norm_of_nonneg hnn]
    have h1 : f 1 t ≤ x⁻¹ * 1 := by
      dsimp only [f]
      rw [pow_one, unitConvDensity_one, ite_eq_left_iff.mpr fun h ↦ absurd ht h, mul_one,
        mul_one]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hx.le)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) hx.le))
    have hexp : Real.exp (-(ℓ - t) / x) ≤ Real.exp (-ℓ / x + 1 / x) := by
      refine Real.exp_le_exp.mpr ?_
      calc -(ℓ - t) / x = -ℓ / x + t / x := by ring
        _ ≤ -ℓ / x + 1 / x := add_le_add le_rfl (div_le_div_of_nonneg_right ht1 hx.le)
    have hbd : unitConvDensity k (ℓ - t) ≤
        ((k - 1).factorial : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((|ℓ| + 1) + k) ^ (k - 1) := by
      refine (unitConvDensity_bound k (ℓ - t)).trans ?_
      gcongr with r _
      calc |ℓ - t| ≤ |ℓ| + |t| := abs_sub ℓ t
        _ ≤ |ℓ| + 1 := by linarith [abs_of_nonneg ht0, ht1]
    have hk_le : f k (ℓ - t) ≤ x⁻¹ ^ k * Real.exp (-ℓ / x + 1 / x) *
        (((k - 1).factorial : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((|ℓ| + 1) + k) ^ (k - 1)) := by
      dsimp only [f]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (pow_nonneg (inv_nonneg.mpr hx.le) k))
        hbd (unitConvDensity_nonneg k (ℓ - t)) (by positivity)
    exact mul_le_mul h1 hk_le (hf_nn k (ℓ - t)) (by positivity)
  have hconv_step : ∀ k, 1 ≤ k → ρ 1 ∗ ρ k = ρ (k + 1) := fun k hk ↦ by
    refine withDensity_conv_withDensity (hf_meas 1) (hf_meas k) (hf_nn 1) (hf_nn k)
      (hint_step k hk) fun ℓ ↦ ?_
    have hcompl : ∀ t ∉ Set.Ioc (0 : ℝ) 1, f 1 t * f k (ℓ - t) = 0 := fun t ht ↦ by
      simp [f, unitConvDensity_one, ht]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
        f 1 t * f k (ℓ - t) =
          (x⁻¹ ^ (k + 1) * Real.exp (-ℓ / x)) * unitConvDensity k (ℓ - t) := by
      filter_upwards with t ht
      simp only [f, pow_one, unitConvDensity_one, ht, ↓reduceIte, mul_one]
      have hexp : Real.exp (-t / x) * Real.exp (-(ℓ - t) / x) = Real.exp (-ℓ / x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [pow_succ']
      calc x⁻¹ * Real.exp (-t / x) * (x⁻¹ ^ k * Real.exp (-(ℓ - t) / x) * unitConvDensity k (ℓ - t))
          = x⁻¹ * x⁻¹ ^ k * (Real.exp (-t / x) * Real.exp (-(ℓ - t) / x)) *
              unitConvDensity k (ℓ - t) := by ring
        _ = (x⁻¹ * x⁻¹ ^ k * Real.exp (-ℓ / x)) * unitConvDensity k (ℓ - t) := by rw [hexp]
    rw [setIntegral_congr_ae measurableSet_Ioc hae, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, ← unitConvDensity_succ_eq_integral hk ℓ]
  have hb_pow : ∀ k, 1 ≤ k → b.convolutionPower k = ρ k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa [Measure.convolutionPower_one] using hb_eq
    | @succ m ih =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [Measure.convolutionPower_succ, ih hm, hb_eq, Measure.conv_comm]
      exact hconv_step (m + 1) hm
  have : IsFiniteMeasure a :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure b := by
    have : IsFiniteMeasure (singleTrialAtpLimitMeasure x) := inferInstance
    have hle : b ≤ singleTrialAtpLimitMeasure x := by
      rw [singleTrialAtpLimitMeasure_def]
      exact Measure.le_add_left le_rfl
    exact isFiniteMeasure_of_le _ hle
  rw [singleTrialAtpLimitMeasure_def, convolutionPower_binomial a b M]
  cases M with
  | zero =>
    have hdens : multiTrialAtpLimitDensity x 0 = 0 := by
      ext ℓ; simp [multiTrialAtpLimitDensity_def]
    simp [multiTrialAtpLimitMeasure_def, hdens]
  | @succ M' =>
    let M : ℕ := M' + 1
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), Nat.choose_zero_right, Nat.cast_one,
      one_smul, Nat.sub_zero, Measure.convolutionPower_zero, Measure.conv_dirac_zero]
    have ha_pow : ∀ n : ℕ, a.convolutionPower n =
        ENNReal.ofReal (Real.exp (-(n : ℝ) / x)) • Measure.dirac (n : ℝ) := fun n ↦ by
      dsimp only [a]
      rw [convolutionPower_smul_dirac_one, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (n : ℝ) * (-x⁻¹) = -(n : ℝ) / x from by ring]
    rw [ha_pow M, multiTrialAtpLimitMeasure_def]
    congr 1
    have hterms : ∑ k ∈ Finset.Ico 1 (M + 1),
        (M.choose k : ℝ≥0∞) • (a.convolutionPower (M - k) ∗ b.convolutionPower k) =
        ∑ k ∈ Finset.Icc 1 M, volume.withDensity (fun ℓ ↦ ENNReal.ofReal
          (x⁻¹ * Real.exp (-ℓ / x) * ((M.choose k : ℝ) *
            ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j + 1) / ((k - 1).factorial : ℝ) *
                ((ℓ - M + j) / x) ^ (k - 1) *
                  (if ℓ ∈ Set.Icc 0 ((M : ℝ) - j) then 1 else 0)))) := by
      rw [show Finset.Ico 1 (M + 1) = Finset.Icc 1 M from by ext; simp]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ha_pow (M - k), hb_pow k hk.1, Measure.conv_smul_left, dirac_conv_withDensity,
        smul_smul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← withDensity_smul']
      · congr 1
        ext ℓ
        rw [Pi.smul_apply, smul_eq_mul,
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le),
          multiTrialAtpLimitDensity_term_eq hk.1 hk.2 ℓ]
        congr 1
        have hsub : ℓ - ((M - k : ℕ) : ℝ) = ℓ - M + k := by
          rw [Nat.cast_sub hk.2]; ring
        have hexp :
            Real.exp (-((M - k : ℕ) : ℝ) / x) * Real.exp (-(ℓ - M + k) / x) =
              Real.exp (-ℓ / x) := by
          rw [← Real.exp_add]
          congr 1
          rw [Nat.cast_sub hk.2]
          ring
        have hpow : x⁻¹ ^ k = x⁻¹ * x⁻¹ ^ (k - 1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
          rw [hm, pow_succ', Nat.succ_sub_one]
        dsimp only [f]
        rw [hsub, hpow]
        calc (M.choose k : ℝ) * Real.exp (-((M - k : ℕ) : ℝ) / x) *
              (x⁻¹ * x⁻¹ ^ (k - 1) * Real.exp (-(ℓ - M + k) / x) *
                unitConvDensity k (ℓ - M + k))
            = x⁻¹ * (Real.exp (-((M - k : ℕ) : ℝ) / x) * Real.exp (-(ℓ - M + k) / x)) *
                ((M.choose k : ℝ) * (x⁻¹ ^ (k - 1) * unitConvDensity k (ℓ - M + k))) := by ring
          _ = x⁻¹ * Real.exp (-ℓ / x) *
                ((M.choose k : ℝ) * (x⁻¹ ^ (k - 1) * unitConvDensity k (ℓ - M + k))) := by
              rw [hexp]
      · exact ENNReal.ofReal_ne_top
    rw [hterms, finset_sum_withDensity_ofReal]
    · congr 1
      ext ℓ
      rw [multiTrialAtpLimitDensity_def, Finset.mul_sum]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine (measurable_const.mul (measurable_id.neg.div_const x).exp).mul ?_
      refine Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ ?_) _
      refine ((((measurable_id.sub_const _).add_const _).div_const _).pow_const _ |>.const_mul
        _).mul ?_
      exact Measurable.ite measurableSet_Icc measurable_const measurable_const
    · intro k hk ℓ
      rw [Finset.mem_Icc] at hk
      rw [multiTrialAtpLimitDensity_term_eq hk.1 hk.2 ℓ]
      exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _) (unitConvDensity_nonneg _ _)))

/-- `multiTrialAtpLimitMeasure x M` is a probability measure whenever `0 < x`. -/
theorem isProbabilityMeasure_multiTrialAtpLimitMeasure {x : ℝ} (hx : 0 < x) (M : ℕ) :
    IsProbabilityMeasure (multiTrialAtpLimitMeasure x M) := by
  have := isProbabilityMeasure_singleTrialAtpLimitMeasure hx
  rw [multiTrialAtpLimitMeasure_eq_convolutionPower hx M]
  infer_instance

/-- Typeclass instance for `IsProbabilityMeasure (multiTrialAtpLimitMeasure x M)` under
`Fact (0 < x)`. -/
instance instIsProbabilityMeasureMultiTrialAtpLimitMeasure (x : ℝ) [Fact (0 < x)] (M : ℕ) :
    IsProbabilityMeasure (multiTrialAtpLimitMeasure x M) :=
  isProbabilityMeasure_multiTrialAtpLimitMeasure Fact.out M

/-- Safe totalized `ProbabilityMeasure ℝ` version of `multiTrialAtpLimitMeasure`, defaulting to
`Measure.dirac 0` when `x ≤ 0`. -/
noncomputable def multiTrialAtpLimitProbMeasure (x : ℝ) (M : ℕ) : ProbabilityMeasure ℝ :=
  if hx : 0 < x then
    have := isProbabilityMeasure_multiTrialAtpLimitMeasure hx M
    ⟨multiTrialAtpLimitMeasure x M, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Underlying measure of `multiTrialAtpLimitProbMeasure x M` when `0 < x`. -/
@[simp]
theorem coe_multiTrialAtpLimitProbMeasure {x : ℝ} (hx : 0 < x) (M : ℕ) :
    (multiTrialAtpLimitProbMeasure x M : Measure ℝ) = multiTrialAtpLimitMeasure x M := by
  simp [multiTrialAtpLimitProbMeasure, hx]

/-- Characteristic function factorization `charFun ν_N t = (charFun μ_N t) ^ M`
(`\eqref{convolution nu}`). -/
theorem charFun_multiTrialAtpScaledMeasure (x : ℝ) (N M : ℕ) (t : ℝ) :
    charFun (multiTrialAtpScaledMeasure x N M) t =
      (charFun (singleTrialAtpScaledMeasure x N) t) ^ M := by
  rw [multiTrialAtpScaledMeasure_eq_convolutionPower, Measure.charFun_convolutionPower]

/-- Characteristic function factorization `charFun ν t = (charFun μ t) ^ M` for `0 < x`. -/
theorem charFun_multiTrialAtpLimitMeasure {x : ℝ} (hx : 0 < x) (M : ℕ) (t : ℝ) :
    charFun (multiTrialAtpLimitMeasure x M) t =
      (charFun (singleTrialAtpLimitMeasure x) t) ^ M := by
  rw [multiTrialAtpLimitMeasure_eq_convolutionPower hx M, Measure.charFun_convolutionPower]

/-- **Theorem 6.3** (`\label{thm:energy M>1}`, probability-measure form): for `x > 0` and fixed
`M : ℕ`, `multiTrialAtpScaledProbMeasure x N M` converges weakly as `N → ∞` to
`multiTrialAtpLimitProbMeasure x M`. -/
theorem tendsto_multiTrialAtpScaledProbMeasure {x : ℝ} (hx : 0 < x) (M : ℕ) :
    Tendsto (fun N : ℕ ↦ multiTrialAtpScaledProbMeasure x N M) atTop
      (𝓝 (multiTrialAtpLimitProbMeasure x M)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [coe_multiTrialAtpScaledProbMeasure hx.le, coe_multiTrialAtpLimitProbMeasure hx,
    charFun_multiTrialAtpScaledMeasure, charFun_multiTrialAtpLimitMeasure hx]
  exact (tendsto_charFun_singleTrialAtpScaledMeasure hx t).pow M

/-- **Theorem 6.3** (`\label{thm:energy M>1}`, random-variable convergence in distribution):
if `E N` has law `multiTrialAtpMeasure (N * x) N M` and `Z` has law
`multiTrialAtpLimitMeasure x M`, then `E N / N` converges in distribution to `Z` as `N → ∞`. -/
theorem tendstoInDistribution_multiTrialAtpScaled
    {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : (N : ℕ) → Ω N → ℕ} {Z : Ω' → ℝ} {x : ℝ} (hx : 0 < x) (M : ℕ)
    (hE : ∀ N, HasLaw (E N) (multiTrialAtpMeasure ((N : ℝ) * x) N M) (P N))
    (hZ : HasLaw Z (multiTrialAtpLimitMeasure x M) P') :
    TendstoInDistribution (fun N ω ↦ (E N ω : ℝ) / N) atTop Z P P' where
  forall_aemeasurable N :=
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ) / N)).comp_aemeasurable
      (hE N).aemeasurable)
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have h1 : (fun N : ℕ ↦ (⟨(P N).map (fun ω ↦ (E N ω : ℝ) / N), inferInstance⟩ :
        ProbabilityMeasure ℝ)) = fun N ↦ multiTrialAtpScaledProbMeasure x N M := by
      ext1 N
      apply ProbabilityMeasure.toMeasure_injective
      change (P N).map (fun ω ↦ (E N ω : ℝ) / N) =
        (multiTrialAtpScaledProbMeasure x N M : Measure ℝ)
      rw [coe_multiTrialAtpScaledProbMeasure hx.le, multiTrialAtpScaledMeasure_def,
        ← (hE N).map_eq,
        AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
          (hE N).aemeasurable]
      rfl
    have h2 : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        multiTrialAtpLimitProbMeasure x M := by
      apply ProbabilityMeasure.toMeasure_injective
      change P'.map Z = (multiTrialAtpLimitProbMeasure x M : Measure ℝ)
      rw [coe_multiTrialAtpLimitProbMeasure hx, hZ.map_eq]
    rw [h1, h2]
    exact tendsto_multiTrialAtpScaledProbMeasure hx M

/-- **Theorem 6.3** for independent sums (`\eqref{random variable ATP consumption}`): if
`K N : Fin M → Ω N → ℕ` are i.i.d. with law `singleTrialAtpMeasure (N * x) N`, then
`(∑ i, K N i) / N` converges in distribution to `Z` with law `multiTrialAtpLimitMeasure x M`. -/
theorem tendstoInDistribution_sum_of_iIndepFun
    {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M : ℕ) {K : (N : ℕ) → Fin M → Ω N → ℕ} {Z : Ω' → ℝ} {x : ℝ} (hx : 0 < x)
    (hindep : ∀ N, iIndepFun (K N) (P N))
    (hK : ∀ N i, HasLaw (K N i) (singleTrialAtpMeasure ((N : ℝ) * x) N) (P N))
    (hZ : HasLaw Z (multiTrialAtpLimitMeasure x M) P') :
    TendstoInDistribution (fun N ω ↦ (∑ i, K N i ω : ℝ) / N) atTop Z P P' := by
  have hE : ∀ N, HasLaw (fun ω ↦ ∑ i, K N i ω) (multiTrialAtpMeasure ((N : ℝ) * x) N M) (P N) :=
    fun N ↦ by
      have hsum : (fun ω ↦ ∑ i, K N i ω) = ∑ i, K N i := by ext ω; simp
      rw [hsum]
      exact hasLaw_sum_of_iIndepFun_singleTrialAtpMeasure (hindep N) (hK N)
  simpa only [Nat.cast_sum] using tendstoInDistribution_multiTrialAtpScaled hx M hE hZ

/-! ### Source erratum for `\label{nu_N}` -/

/-- Literal formula `\eqref{nu_N}` (`main.tex` line 1219), where the sum stops at `k = N`
instead of `k = M * N`. -/
noncomputable def multiTrialAtpScaledLiteralMeasure (x : ℝ) (N M : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * x) N M k) • Measure.dirac ((k : ℝ) / N)

/-- Definitional unfolding of `multiTrialAtpScaledLiteralMeasure`. -/
theorem multiTrialAtpScaledLiteralMeasure_def (x : ℝ) (N M : ℕ) :
    multiTrialAtpScaledLiteralMeasure x N M =
      ∑ k ∈ Finset.range (N + 1),
        ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * x) N M k) •
          Measure.dirac ((k : ℝ) / N) := rfl

/-- `multiTrialAtpScaledLiteralMeasure x N M` is a finite measure for all `x : ℝ`, `N M : ℕ`. -/
instance isFiniteMeasure_multiTrialAtpScaledLiteralMeasure (x : ℝ) (N M : ℕ) :
    IsFiniteMeasure (multiTrialAtpScaledLiteralMeasure x N M) :=
  isFiniteMeasure_finset_sum_smul_dirac _ _ _

/-- **Source erratum**: at `M = 2` and `x = 1`, the literal formula
`\eqref{nu_N}` with upper limit `N` (instead of `M * N`) fails every requirement of Theorem 6.3:
1. For every `N ≥ 1`, its total mass is strictly less than `1`, so it is not a probability measure.
2. It assigns zero mass to the open set `(1, ∞)`, whereas `ν(1, ∞) ≥ exp (-2) > 0`; by
   `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`, neither the literal finite measures nor
   their probability normalizations converge weakly to `multiTrialAtpLimitProbMeasure 1 2`. -/
theorem multiTrialAtpScaledLiteralMeasure_erratum :
    (∀ N : ℕ, 1 ≤ N → multiTrialAtpScaledLiteralMeasure 1 N 2 Set.univ < 1) ∧
    (∀ N : ℕ, 1 ≤ N → ¬ IsProbabilityMeasure (multiTrialAtpScaledLiteralMeasure 1 N 2)) ∧
    ¬ Tendsto
        (fun N ↦ show FiniteMeasure ℝ from ⟨multiTrialAtpScaledLiteralMeasure 1 N 2, inferInstance⟩)
        atTop (𝓝 (multiTrialAtpLimitProbMeasure 1 2).toFiniteMeasure) ∧
    ¬ Tendsto
        (fun N ↦
          (show FiniteMeasure ℝ from
            ⟨multiTrialAtpScaledLiteralMeasure 1 N 2, inferInstance⟩).normalize)
        atTop (𝓝 (multiTrialAtpLimitProbMeasure 1 2)) := by
  let litFin : ℕ → FiniteMeasure ℝ := fun N ↦
    ⟨multiTrialAtpScaledLiteralMeasure 1 N 2, inferInstance⟩
  have hQ_pos : ∀ {N : ℕ} (hN : 1 ≤ N), 0 < multiTrialAtpProb ((N : ℝ) * 1) N 2 (N + 1) := by
    intro N hN
    have hN0 : 0 ≤ (N : ℝ) * 1 := by positivity
    have hNpos : 0 < (N : ℝ) * 1 := by positivity
    rw [multiTrialAtpProb_succ hN0 N 1 (N + 1)]
    have hmem : 1 ∈ Finset.range (N + 2) := Finset.mem_range.mpr (by omega)
    have hterm : 0 < multiTrialAtpProb ((N : ℝ) * 1) N 1 1 *
        atpStepProb ((N : ℝ) * 1) N (N + 1 - 1) := by
      rw [multiTrialAtpProb_one hN0, Nat.add_sub_cancel]
      exact mul_pos (atpStepProb_pos hNpos hN) (atpStepProb_pos hNpos le_rfl)
    refine lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun j ↦
        multiTrialAtpProb ((N : ℝ) * 1) N 1 j * atpStepProb ((N : ℝ) * 1) N (N + 1 - j))
      (fun j _ ↦ ?_) hmem)
    exact mul_nonneg (multiTrialAtpProb_nonneg _ _ _ _) (atpStepProb_nonneg hN0 _ _)
  have hmass : ∀ N : ℕ, 1 ≤ N → multiTrialAtpScaledLiteralMeasure 1 N 2 Set.univ < 1 := by
    intro N hN
    have hN0 : 0 ≤ (N : ℝ) * 1 := by positivity
    have : IsProbabilityMeasure (multiTrialAtpMeasure (N : ℝ) N 2) :=
      isProbabilityMeasure_multiTrialAtpMeasure (Nat.cast_nonneg N) N 2
    rw [multiTrialAtpScaledLiteralMeasure_def, finset_sum_measure_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hterm_eq : ∀ k : ℕ,
        ENNReal.ofReal (multiTrialAtpProb (N : ℝ) N 2 k) =
          multiTrialAtpMeasure (N : ℝ) N 2 {k} := fun k ↦ by
      rw [multiTrialAtpProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hterm_eq]
    have hset : ∑ k ∈ Finset.range (N + 1), multiTrialAtpMeasure (N : ℝ) N 2 {k} =
        multiTrialAtpMeasure (N : ℝ) N 2 (Finset.range (N + 1) : Set ℕ) := by
      have hbi : (Finset.range (N + 1) : Set ℕ) = ⋃ k ∈ Finset.range (N + 1), ({k} : Set ℕ) := by
        ext k; simp
      rw [hbi, measure_biUnion_finset]
      · intro i _ j _ hij; exact Set.disjoint_singleton.mpr hij
      · intro _ _; exact measurableSet_singleton _
    have hdisj : Disjoint (Finset.range (N + 1) : Set ℕ) {N + 1} := by
      rw [Set.disjoint_singleton_right]
      simp
    have hle : multiTrialAtpMeasure (N : ℝ) N 2 (Finset.range (N + 1) : Set ℕ) +
        multiTrialAtpMeasure (N : ℝ) N 2 {N + 1} ≤ 1 := by
      rw [← measure_union hdisj (measurableSet_singleton _)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hpos_m : 0 < multiTrialAtpMeasure (N : ℝ) N 2 {N + 1} := by
      rw [← hterm_eq (N + 1), ENNReal.ofReal_pos]
      simpa using hQ_pos hN
    have hadd : multiTrialAtpMeasure (N : ℝ) N 2 (Finset.range (N + 1) : Set ℕ) < 1 := by
      by_contra! hge
      have h1lt : 1 < multiTrialAtpMeasure (N : ℝ) N 2 (Finset.range (N + 1) : Set ℕ) +
          multiTrialAtpMeasure (N : ℝ) N 2 {N + 1} :=
        lt_of_le_of_lt hge (ENNReal.lt_add_right (measure_ne_top _ _) hpos_m.ne')
      exact not_lt.mpr hle h1lt
    exact hset ▸ hadd
  have hnot_prob : ∀ N : ℕ, 1 ≤ N →
      ¬ IsProbabilityMeasure (multiTrialAtpScaledLiteralMeasure 1 N 2) :=
    fun N hN hp ↦ (hmass N hN).ne hp.measure_univ
  have hnot_norm :
      ¬ Tendsto (fun N ↦ (litFin N).normalize) atTop (𝓝 (multiTrialAtpLimitProbMeasure 1 2)) := by
    intro hlim
    have hopen :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_Ioi (G := Set.Ioi 1)
    have hlimit_pos : 0 < (multiTrialAtpLimitProbMeasure 1 2 : Measure ℝ) (Set.Ioi 1) := by
      rw [coe_multiTrialAtpLimitProbMeasure zero_lt_one, multiTrialAtpLimitMeasure_def,
        add_apply]
      refine lt_of_lt_of_le ?_ le_self_add
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_mem (by norm_num : ((2 : ℕ) : ℝ) ∈ Set.Ioi 1), Pi.one_apply,
        smul_eq_mul, mul_one, ENNReal.ofReal_pos]
      exact Real.exp_pos _
    have hlit_zero : ∀ N : ℕ, 1 ≤ N →
        ((litFin N).normalize : Measure ℝ) (Set.Ioi 1) = 0 := by
      intro N hN
      have hne0 : litFin N ≠ 0 := by
        intro hz
        have huniv0 : multiTrialAtpScaledLiteralMeasure 1 N 2 Set.univ = 0 := by
          have := congrArg (fun (μ : FiniteMeasure ℝ) ↦ (μ : Measure ℝ) Set.univ) hz
          simpa [litFin] using this
        have hpos0 : 0 < multiTrialAtpScaledLiteralMeasure 1 N 2 {0} := by
          rw [multiTrialAtpScaledLiteralMeasure_def, finset_sum_measure_apply]
          have hmem0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
          have h0 : 0 < ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * 1) N 2 0) := by
            rw [ENNReal.ofReal_pos]
            have hN0 : 0 ≤ (N : ℝ) * 1 := by positivity
            have hNpos : 0 < (N : ℝ) * 1 := by positivity
            rw [multiTrialAtpProb_succ hN0 N 1 0, Finset.range_one, Finset.sum_singleton,
              multiTrialAtpProb_one hN0, Nat.sub_zero]
            exact mul_pos (atpStepProb_pos hNpos (Nat.zero_le N))
              (atpStepProb_pos hNpos (Nat.zero_le N))
          have hterm0 : (ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * 1) N 2 0) •
              Measure.dirac (((0 : ℕ) : ℝ) / N)) {0} =
              ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * 1) N 2 0) := by
            simp
          have hsingle := Finset.single_le_sum (f := fun k ↦
              (ENNReal.ofReal (multiTrialAtpProb ((N : ℝ) * 1) N 2 k) •
                Measure.dirac ((k : ℝ) / N)) {0}) (fun _ _ ↦ bot_le) hmem0
          rw [hterm0] at hsingle
          exact lt_of_lt_of_le h0 hsingle
        have hpos_univ : 0 < multiTrialAtpScaledLiteralMeasure 1 N 2 Set.univ :=
          lt_of_lt_of_le hpos0 (measure_mono (Set.subset_univ _))
        exact lt_irrefl (0 : ℝ≥0∞) (huniv0 ▸ hpos_univ)
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (litFin N) hne0, smul_apply]
      have hIoi0 : (litFin N : Measure ℝ) (Set.Ioi 1) = 0 := by
        change multiTrialAtpScaledLiteralMeasure 1 N 2 (Set.Ioi 1) = 0
        rw [multiTrialAtpScaledLiteralMeasure_def, finset_sum_measure_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkN : (k : ℝ) / N ≤ 1 := by
          have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          rw [div_le_one hNpos]
          exact Nat.cast_le.mpr hk'
        have hnot : (k : ℝ) / N ∉ Set.Ioi 1 := not_lt.mpr hkN
        simp [Measure.dirac_apply' _ measurableSet_Ioi, hnot]
      rw [hIoi0, smul_zero]
    have hliminf0 : atTop.liminf (fun N : ℕ ↦
        ((litFin N).normalize : Measure ℝ) (Set.Ioi 1)) = 0 := by
      have hev : (fun N : ℕ ↦ ((litFin N).normalize : Measure ℝ) (Set.Ioi 1)) =ᶠ[atTop]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        exact hlit_zero N hN
      rw [Filter.liminf_congr hev, Filter.liminf_const]
    rw [hliminf0] at hopen
    exact not_le.mpr hlimit_pos hopen
  have hnot_fin : ¬ Tendsto litFin atTop (𝓝 (multiTrialAtpLimitProbMeasure 1 2).toFiniteMeasure) :=
    fun hfin ↦ hnot_norm <| by
      simpa using FiniteMeasure.tendsto_normalize_of_tendsto hfin
        (multiTrialAtpLimitProbMeasure 1 2).toFiniteMeasure_ne_zero
  exact ⟨hmass, hnot_prob, hnot_fin, hnot_norm⟩

end Papers.arxiv_2405_10580
