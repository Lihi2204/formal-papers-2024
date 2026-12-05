module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_22703.Defs

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2410_22703.RenyiOrderStats
import Papers.arxiv_2410_22703.SecondOrderRV
import Papers.arxiv_2410_22703.WeightHillCLT
import Papers.arxiv_2410_22703.WeightPwmUniformCLT
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Bivariate Asymptotic Normality of Weight Probability-Weighted Moments

Proves the joint bivariate central limit theorem `\eqref{eq:pwms:norm}` for normalized weight-based
probability-weighted moments `(I^{(1)}_W(n), I^{(2)}_W(n))` under second-order regular variation
of the tail quantile function and `k(n) A(n / k(n)) → 0` (`α > 2`), building on the uniform
U-statistic + score joint CLT in `WeightPwmUniformCLT.lean` via Rényi's split representation,
joint delta method, and second-order Potter bounds.

## Main declarations

* `Papers.«arxiv-2410.22703».tendstoInDistribution_weightPwm`: joint bivariate asymptotic normality
  of `(I^{(1)}_W(n) / a(n / k(n)), I^{(2)}_W(n) / a(n / k(n)))` to
  `multivariateGaussian 0 (pwmCovMatrix α⁻¹)`.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 4.2 `\eqref{eq:pwms:norm}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22703

/-! ### 1. Rényi Split, Independent Threshold CLT, and Joint Delta Method -/

section RenyiSplitAndJointCLT

private lemma map_neg_exp_expMeasure :
    (expMeasure 1).map (fun x : ℝ ↦ Real.exp (-x)) = uniformMeasure 0 1 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let _ := isProbabilityMeasure_uniformMeasure_zero_one
  have hm : Measurable (fun y : ℝ ↦ Real.exp (-y)) := Real.measurable_exp.comp measurable_neg
  let _ : IsProbabilityMeasure ((expMeasure 1).map fun y : ℝ ↦ Real.exp (-y)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ ?_; ext x
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, cdf_uniformMeasure zero_lt_one]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left hx0,
      show (fun y : ℝ ↦ Real.exp (-y)) ⁻¹' Set.Iic x = ∅ from Set.eq_empty_of_forall_notMem
        fun y hy ↦ not_le.mpr (hx0.trans_lt (Real.exp_pos (-y))) hy, measureReal_empty]
  · have hxp : 0 < x := lt_of_not_ge hx0
    rw [ite_eq_right hx0]
    by_cases hx1 : 1 ≤ x
    · have hsub : Set.Ioi (0 : ℝ) ⊆ (fun y : ℝ ↦ Real.exp (-y)) ⁻¹' Set.Iic x := fun y hy ↦
        (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hy])).trans hx1
      have h1 : (expMeasure 1).real (Set.Ioi (0 : ℝ)) = 1 := by
        rw [measureReal_Ioi_expMeasure one_pos 0]; simp
      rw [ite_eq_left hx1]
      exact le_antisymm measureReal_le_one
        (h1.symm.trans_le (measureReal_mono (h₂ := measure_ne_top _ _) hsub))
    · rw [ite_eq_right hx1, sub_zero, sub_zero, div_one,
        show (fun y : ℝ ↦ Real.exp (-y)) ⁻¹' Set.Iic x = Set.Ici (-Real.log x) from
          Set.ext fun y ↦ by
            simp only [mem_preimage, mem_Iic, mem_Ici, ← Real.le_log_iff_exp_le hxp]
            constructor <;> intro h <;> linarith]
      have hioi : (expMeasure 1).real (Set.Ioi (-Real.log x)) = x := by
        rw [measureReal_Ioi_expMeasure one_pos (-Real.log x),
          ite_eq_left (neg_nonneg.mpr (Real.log_nonpos hxp.le (lt_of_not_ge hx1).le)),
          one_mul, neg_neg, Real.exp_log hxp]
      have hs0 : (expMeasure 1).real {-Real.log x} = 0 := by
        rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
      have hsub : Set.Ici (-Real.log x) ⊆ Set.Ioi (-Real.log x) ∪ {-Real.log x} := fun y hy ↦
        (lt_or_eq_of_le (mem_Ici.mp hy)).imp id Eq.symm
      exact le_antisymm (by linarith [measureReal_mono (μ := expMeasure 1) hsub,
          measureReal_union_le (μ := expMeasure 1) (Set.Ioi (-Real.log x)) {-Real.log x}])
        (hioi.symm.trans_le (measureReal_mono (h₂ := measure_ne_top _ _) Set.Ioi_subset_Ici_self))

private lemma orderStatistic_comp_antitone {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} (f : α → β) (hf : Antitone f) (i : Fin n) (e : Fin n → α) :
    TauCeti.orderStatistic i (f ∘ e) = f (TauCeti.orderStatistic i.rev e) := by
  simp only [TauCeti.orderStatistic_def]
  let τ : Equiv.Perm (Fin n) := Tuple.sort e * Fin.revPerm
  have hmono : Monotone ((f ∘ e) ∘ τ) := fun _ _ hab ↦
    hf (Tuple.monotone_sort e (Fin.rev_le_rev.mpr hab))
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort (f ∘ e)) hmono) i

private lemma map_exp_neg_renyiExpOrderStat (h_exp : IsProbabilityMeasure (expMeasure 1))
    (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).map
        (fun e i ↦ Real.exp (-renyiExpOrderStat m e i)) =
      (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map
        (fun u i ↦ TauCeti.orderStatistic i u) := by
  let _ := h_exp; let _ := isProbabilityMeasure_uniformMeasure_zero_one
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hfm : Measurable f := Real.measurable_exp.comp measurable_neg
  let φ : (Fin m → ℝ) → (Fin m → ℝ) := fun y i ↦ f (y i)
  have hφm : Measurable φ := measurable_pi_iff.mpr fun i ↦ hfm.comp (measurable_pi_apply i)
  have hdm : Measurable (decreasingOrderStat m) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decreasingOrderStat m i
  have hord_m : Measurable (fun u : Fin m → ℝ ↦ fun i : Fin m ↦ TauCeti.orderStatistic i u) :=
    measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i
  have hanti : Antitone f := fun _ _ h ↦ Real.exp_le_exp.mpr (neg_le_neg h)
  have hcomp : φ ∘ decreasingOrderStat m =
      (fun u i ↦ TauCeti.orderStatistic i u) ∘ (fun e j ↦ f (e j)) := by
    ext e i; simp only [Function.comp_apply, φ, decreasingOrderStat_apply]
    exact (orderStatistic_comp_antitone f hanti i e).symm
  have hpi : (Measure.pi fun _ : Fin m ↦ expMeasure 1).map (fun e j ↦ f (e j)) =
      Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1 := by
    rw [Measure.pi_map_pi fun _ ↦ hfm.aemeasurable]; congr 1; funext _; exact map_neg_exp_expMeasure
  calc (Measure.pi fun _ : Fin m ↦ expMeasure 1).map (fun e i ↦ f (renyiExpOrderStat m e i))
      = ((Measure.pi fun _ : Fin m ↦ expMeasure 1).map (renyiExpOrderStat m)).map φ :=
        (Measure.map_map hφm (measurable_renyiExpOrderStat m)).symm
    _ = ((Measure.pi fun _ : Fin m ↦ expMeasure 1).map (decreasingOrderStat m)).map φ := by
        rw [← thm_renyi m]
    _ = (Measure.pi fun _ : Fin m ↦ expMeasure 1).map (φ ∘ decreasingOrderStat m) :=
        Measure.map_map hφm hdm
    _ = ((Measure.pi fun _ : Fin m ↦ expMeasure 1).map (fun e j ↦ f (e j))).map
          (fun u i ↦ TauCeti.orderStatistic i u) := by
        rw [hcomp, ← Measure.map_map hord_m hφm]
    _ = (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map
          (fun u i ↦ TauCeti.orderStatistic i u) := by rw [hpi]

private def splitFinEquiv {m n : ℕ} (hmn : m ≤ n) :
    (Fin n → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin (n - m) → ℝ) where
  toFun e := (fun i ↦ e ⟨i.val, by omega⟩, fun j ↦ e ⟨m + j.val, by omega⟩)
  invFun p k := if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m, by omega⟩
  left_inv e := funext fun ⟨k, hklt⟩ ↦ by
    by_cases hk : k < m
    · simp [hk]
    · simp [hk, show m + (k - m) = k by omega]
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.isLt])
    (funext fun j ↦ by simp [show ¬ m + j.val < m by omega])
  measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
      if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m, by omega⟩
    by_cases hk : k.val < m
    · rw [show (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
          if hk' : k.val < m then p.1 ⟨k.val, hk'⟩ else p.2 ⟨k.val - m, by omega⟩) =
          fun p ↦ p.1 ⟨k.val, hk⟩ from funext fun _ ↦ by simp only [hk, ↓reduceDIte]]
      exact (measurable_pi_apply (⟨k.val, hk⟩ : Fin m)).comp measurable_fst
    · rw [show (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
          if hk' : k.val < m then p.1 ⟨k.val, hk'⟩ else p.2 ⟨k.val - m, by omega⟩) =
          fun p ↦ p.2 ⟨k.val - m, by omega⟩ from funext fun _ ↦ by simp only [hk, ↓reduceDIte]]
      exact (measurable_pi_apply (⟨k.val - m, by omega⟩ : Fin (n - m))).comp measurable_snd

private lemma measurePreserving_splitFinEquiv (h_exp : IsProbabilityMeasure (expMeasure 1))
    {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (splitFinEquiv hmn)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin (n - m) ↦ expMeasure 1)) := by
  let _ := h_exp
  refine MeasurePreserving.symm _
    ⟨(splitFinEquiv hmn).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have heval (p : (Fin m → ℝ) × (Fin (n - m) → ℝ)) (k : Fin n) :
      (splitFinEquiv hmn).symm p k =
        if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m, by omega⟩ := rfl
  have hpre : (splitFinEquiv hmn).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin m ↦ s ⟨i.val, by omega⟩) ×ˢ
        (Set.univ.pi fun j : Fin (n - m) ↦ s ⟨m + j.val, by omega⟩) := by
    ext ⟨p₁, p₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, heval]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa [i.isLt] using h ⟨i.val, by omega⟩,
        fun j ↦ by simpa [show ¬ m + j.val < m by omega] using h ⟨m + j.val, by omega⟩⟩,
      fun ⟨h₁, h₂⟩ k ↦ ?_⟩
    have hkn := k.isLt
    by_cases hk : k.val < m
    · simpa [hk] using h₁ ⟨k.val, hk⟩
    · have hfin : (⟨m + (k.val - m), by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
      simpa [hk, hfin] using h₂ ⟨k.val - m, by omega⟩
  rw [Measure.map_apply (splitFinEquiv hmn).symm.measurable (MeasurableSet.univ_pi hs),
    hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let eFin : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hmn))
  have hprod : ∏ x : Fin m ⊕ Fin (n - m), expMeasure 1 (s (eFin x)) =
      ∏ k : Fin n, expMeasure 1 (s k) := Fintype.prod_equiv eFin _ _ fun _ ↦ rfl
  rw [← hprod, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ congrArg (fun idx ↦ expMeasure 1 (s idx))
      (Fin.ext (by simp [eFin, finSumFinEquiv_apply_left])))
    (Finset.prod_congr rfl fun j _ ↦ congrArg (fun idx ↦ expMeasure 1 (s idx))
      (Fin.ext (by simp [eFin, finSumFinEquiv_apply_right])))

private noncomputable def thrSum (m n : ℕ) (e₂ : Fin (n - m) → ℝ) : ℝ :=
  ∑ r : Fin (n - m), e₂ r / ((m + r.val + 1 : ℕ) : ℝ)

@[fun_prop]
private lemma measurable_thrSum (m n : ℕ) : Measurable (thrSum m n) :=
  Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_pi_apply r).div_const _

private lemma renyiExpOrderStat_split {m n : ℕ} (hmn : m < n) (e : Fin n → ℝ) :
    renyiExpOrderStat n e ⟨m, hmn⟩ = thrSum m n (splitFinEquiv hmn.le e).2 ∧
      ∀ i : Fin m, renyiExpOrderStat n e ⟨i.val, by omega⟩ =
        renyiExpOrderStat m (splitFinEquiv hmn.le e).1 i +
          thrSum m n (splitFinEquiv hmn.le e).2 := by
  have htail : ∑ j ∈ Finset.Icc m (n - 1),
      (if hj : j < n then e ⟨j, hj⟩ else 0) / ((j + 1 : ℕ) : ℝ) =
      thrSum m n (splitFinEquiv hmn.le e).2 := by
    rw [thrSum]
    refine (Finset.sum_bij (fun (r : Fin (n - m)) _ ↦ m + r.val)
      (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - m, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _, by
        dsimp; have := Finset.mem_Icc.mp hj; omega⟩)
      fun r _ ↦ by
        have hrn : m + r.val < n := by omega
        rw [dite_eq_left hrn]; rfl).symm
  refine ⟨by simpa [renyiExpOrderStat_apply] using htail, fun i ↦ ?_⟩
  simp only [renyiExpOrderStat_apply]
  have hsplit : Finset.Icc i.val (n - 1) = Finset.Icc i.val (m - 1) ∪ Finset.Icc m (n - 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega), htail]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := by have := Finset.mem_Icc.mp hj; omega
  have hjn : j < n := hjm.trans hmn
  rw [dite_eq_left hjn, dite_eq_left hjm]; rfl

private lemma tendsto_sub_one_atTop {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ k n - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk (b + 1)
    ⟨N, fun n hn ↦ by have := hN n hn; omega⟩

private lemma tendsto_mul_sum_Ioc_inv_sq {m n : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    (hmn_zero : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) atTop (𝓝 0))
    (h_le : ∀ᶠ i in atTop, 1 ≤ m i ∧ m i < n i) :
    Tendsto (fun i ↦ (m i : ℝ) * ∑ r : Fin (n i - m i), ((m i + r.val + 1 : ℕ) : ℝ)⁻¹ ^ 2)
      atTop (𝓝 1) := by
  have hm_r : Tendsto (fun i ↦ (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm_top
  have hlo : Tendsto (fun i ↦ (m i : ℝ) / ((m i : ℝ) + 1) - (m i : ℝ) / ((n i : ℝ) + 1))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ (m i : ℝ) / ((m i : ℝ) + 1)) atTop (𝓝 1) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        hm_r)).inv₀ (by norm_num)).congr' (hm_top.eventually_ge_atTop 1 |>.mono fun i hi ↦ by
          have hm0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (1 : ℝ) + 1 / (m i : ℝ) = ((m i : ℝ) + 1) / (m i : ℝ) by field_simp [hm0],
            inv_div]) |>.trans_eq (by simp)
    have h2 : Tendsto (fun i ↦ (m i : ℝ) / ((n i : ℝ) + 1)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (h_le.mono fun i hi ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (Nat.cast_pos.mpr (by omega)) (by linarith)) hmn_zero
    simpa using h1.sub h2
  have hhi : Tendsto (fun i ↦ (1 : ℝ) - (m i : ℝ) / (n i : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmn_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [h_le] with i hi
    have htel : ∑ r ∈ Finset.range (n i - m i),
        (((m i : ℝ) + r + 1)⁻¹ - ((m i : ℝ) + (r + 1 : ℕ) + 1)⁻¹) =
        ((m i : ℝ) + 1)⁻¹ - ((n i : ℝ) + 1)⁻¹ := by
      have h := Finset.sum_range_sub' (fun r ↦ ((m i : ℝ) + (r : ℝ) + 1)⁻¹) (n i - m i)
      simp only [Nat.cast_zero, add_zero, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le] at h
      simpa only [← Nat.cast_add] using h
    have hle : ((m i : ℝ) + 1)⁻¹ - ((n i : ℝ) + 1)⁻¹ ≤
        ∑ r : Fin (n i - m i), ((m i + r.val + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((m i + r + 1 : ℕ) : ℝ)⁻¹ ^ 2), ← htel]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hd1 : (0 : ℝ) < (m i : ℝ) + r + 1 := by positivity
      have hd2 : (0 : ℝ) < (m i : ℝ) + r + 2 := by positivity
      rw [show ((m i : ℝ) + (r + 1 : ℕ) + 1) = (m i : ℝ) + r + 2 by push_cast; ring,
        show ((m i : ℝ) + r + 1)⁻¹ - ((m i : ℝ) + r + 2)⁻¹ =
          (((m i : ℝ) + r + 1) * ((m i : ℝ) + r + 2))⁻¹ by field_simp [hd1.ne', hd2.ne']; ring,
        show ((m i + r + 1 : ℕ) : ℝ)⁻¹ ^ 2 = (((m i : ℝ) + r + 1) ^ 2)⁻¹ by push_cast; rw [inv_pow]]
      exact inv_anti₀ (sq_pos_of_pos hd1) (by nlinarith)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  · filter_upwards [h_le] with i hi
    have htel : ∑ r ∈ Finset.range (n i - m i),
        (((m i : ℝ) + r)⁻¹ - ((m i : ℝ) + (r + 1 : ℕ))⁻¹) = (m i : ℝ)⁻¹ - (n i : ℝ)⁻¹ := by
      have h := Finset.sum_range_sub' (fun r ↦ ((m i : ℝ) + (r : ℝ))⁻¹) (n i - m i)
      simp only [Nat.cast_zero, add_zero, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le] at h
      simpa only [← Nat.cast_add] using h
    have hle : ∑ r : Fin (n i - m i), ((m i + r.val + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
        (m i : ℝ)⁻¹ - (n i : ℝ)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((m i + r + 1 : ℕ) : ℝ)⁻¹ ^ 2), ← htel]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hd0 : (0 : ℝ) < (m i : ℝ) + r :=
        lt_of_lt_of_le (Nat.cast_pos.mpr hi.1) (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hd1 : (0 : ℝ) < (m i : ℝ) + r + 1 := by positivity
      rw [show ((m i : ℝ) + (r + 1 : ℕ)) = (m i : ℝ) + r + 1 by push_cast; ring,
        show ((m i : ℝ) + r)⁻¹ - ((m i : ℝ) + r + 1)⁻¹ =
          (((m i : ℝ) + r) * ((m i : ℝ) + r + 1))⁻¹ by field_simp [hd0.ne', hd1.ne']; ring,
        show ((m i + r + 1 : ℕ) : ℝ)⁻¹ ^ 2 = (((m i : ℝ) + r + 1) ^ 2)⁻¹ by push_cast; rw [inv_pow]]
      exact inv_anti₀ (mul_pos hd0 hd1) (by nlinarith)
    have hm0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans_eq
      (by rw [mul_sub, mul_inv_cancel₀ hm0, div_eq_mul_inv])

private lemma abs_sum_inv_sub_log_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    |∑ r : Fin (n - (k - 1)), (((k - 1 + r.val + 1 : ℕ) : ℝ)⁻¹) -
        Real.log ((n : ℝ) / (k : ℝ))| ≤ (k : ℝ)⁻¹ := by
  have hk_p : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hsum_eq : ∑ r : Fin (n - (k - 1)), (((k - 1 + r.val + 1 : ℕ) : ℝ)⁻¹) =
      (k : ℝ)⁻¹ + ∑ j ∈ Finset.range (n - k), ((k : ℝ) + j + 1)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((k - 1 + r + 1 : ℕ) : ℝ)⁻¹) (n - (k - 1)),
      show n - (k - 1) = (n - k) + 1 by omega, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
    · rw [add_zero, show k - 1 + 1 = k by omega]
    · rw [show k - 1 + (j + 1) + 1 = k + j + 1 by omega]; push_cast; ring
  have htel : ∑ j ∈ Finset.range (n - k),
      (Real.log ((k : ℝ) + j + 1) - Real.log ((k : ℝ) + j)) = Real.log ((n : ℝ) / (k : ℝ)) := by
    have h := Finset.sum_range_sub (fun j ↦ Real.log ((k : ℝ) + j)) (n - k)
    simp only [Nat.cast_zero, add_zero] at h
    rw [show (k : ℝ) + ((n - k : ℕ) : ℝ) = n by rw [← Nat.cast_add, Nat.add_sub_cancel' hkn],
      ← Real.log_div hn_p.ne' hk_p.ne'] at h
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h
  have htail : ∑ j ∈ Finset.range (n - k), ((k : ℝ) + j + 1)⁻¹ ≤
      Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [← htel]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hd0 : (0 : ℝ) < (k : ℝ) + j := by positivity
    have hd1 : (0 : ℝ) < (k : ℝ) + j + 1 := by positivity
    have hneg := Real.log_le_sub_one_of_pos (div_pos hd0 hd1)
    rw [Real.log_div hd0.ne' hd1.ne', show ((k : ℝ) + j) / ((k : ℝ) + j + 1) - 1 =
      -((k : ℝ) + j + 1)⁻¹ by field_simp [hd1.ne']; ring] at hneg
    linarith
  have hlog_le : Real.log ((n : ℝ) / (k : ℝ)) ≤
      ∑ j ∈ Finset.range (n - k), ((k : ℝ) + j)⁻¹ := by
    rw [← htel]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hd0 : (0 : ℝ) < (k : ℝ) + j := by positivity
    have hd1 : (0 : ℝ) < (k : ℝ) + j + 1 := by positivity
    rw [← Real.log_div hd1.ne' hd0.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hd1 hd0)).trans_eq
      (by field_simp [hd0.ne']; ring)
  have hsum_hi : ∑ j ∈ Finset.range (n - k), ((k : ℝ) + j)⁻¹ ≤
      (k : ℝ)⁻¹ + ∑ j ∈ Finset.range (n - k), ((k : ℝ) + j + 1)⁻¹ := by
    rcases eq_or_ne (n - k) 0 with h0 | hpos
    · simp [h0]
    · have hsucc : n - k = (n - k - 1) + 1 := by omega
      conv_lhs => rw [hsucc, Finset.sum_range_succ']
      rw [Nat.cast_zero, add_zero, add_comm]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : ℕ ↦ ((k : ℝ) + ((j + 1 : ℕ) : ℝ))⁻¹)
        (Finset.range_mono (Nat.sub_le (n - k) 1)) fun _ _ _ ↦ by positivity
      refine add_le_add le_rfl (hle.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      push_cast; ring
  rw [hsum_eq, abs_le]; constructor <;> linarith

private lemma tendstoInDistribution_exp_sum_lyapunov
    (h_exp : IsProbabilityMeasure (expMeasure 1)) {len : ℕ → ℕ}
    {c : ℕ → ℕ → ℝ} {v : ℝ≥0}
    (hc_sq : Tendsto (fun n ↦ ∑ r : Fin (len n), c n r.val ^ 2) atTop (𝓝 (v : ℝ)))
    (hc_fourth : Tendsto (fun n ↦ ∑ r : Fin (len n), c n r.val ^ 4) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (e₂ : Fin (len n) → ℝ) ↦ ∑ r : Fin (len n), c n r.val * (e₂ r - 1))
      atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (len n) ↦ expMeasure 1)
      (gaussianReal 0 v) := by
  let _ := h_exp
  let P (n : ℕ) : Measure (Fin (len n) → ℝ) := Measure.pi fun _ : Fin (len n) ↦ expMeasure 1
  let X (n r : ℕ) (e₂ : Fin (len n) → ℝ) : ℝ :=
    if hr : r < len n then c n r * (e₂ ⟨r, hr⟩ - 1) else 0
  have hint_eval {n : ℕ} (r : Fin (len n)) {f : ℝ → ℝ} (hf : Continuous f) :
      ∫ e₂ : Fin (len n) → ℝ, f (e₂ r) ∂P n = ∫ x : ℝ, f x ∂expMeasure 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin (len n) ↦ expMeasure 1) r
    exact (integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ hf.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
  have hx1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
    (integrable_pow_expMeasure one_pos 1).congr (Eventually.of_forall fun _ ↦ pow_one _)
  have hint4 : Integrable (fun x : ℝ ↦ (x - 1) ^ 4) (expMeasure 1) :=
    ((((integrable_pow_expMeasure one_pos 4).sub
      ((integrable_pow_expMeasure one_pos 3).const_mul 4)).add
      ((integrable_pow_expMeasure one_pos 2).const_mul 6)).sub
      (hx1.const_mul 4)).add (integrable_const 1) |>.congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hmean1 : ∫ x : ℝ, (x - 1) ∂expMeasure 1 = 0 := by
    rw [integral_sub hx1 (integrable_const 1), integral_id_expMeasure one_pos, integral_const,
      probReal_univ, one_smul, inv_one, sub_self]
  have hvar1 : ∫ x : ℝ, (x - 1) ^ 2 ∂expMeasure 1 = 1 := by
    have hx2m2x : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * x) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 2).sub (hx1.const_mul 2)
    have heq : (fun x : ℝ ↦ (x - 1) ^ 2) = fun x ↦ (x ^ 2 - 2 * x) + 1 := funext fun _ ↦ by ring
    have hs : ∫ x : ℝ, (x ^ 2 - 2 * x) ∂expMeasure 1 = 0 := by
      rw [integral_sub (integrable_pow_expMeasure one_pos 2) (hx1.const_mul 2),
        integral_const_mul, integral_sq_expMeasure one_pos, integral_id_expMeasure one_pos]
      norm_num
    rw [heq, integral_add hx2m2x (integrable_const 1), hs, zero_add, integral_const,
      probReal_univ, one_smul]
  have hX_meas (n r : ℕ) (hr : r < len n) : AEStronglyMeasurable (X n r) (P n) := by
    rw [show X n r = fun e₂ ↦ c n r * (e₂ ⟨r, hr⟩ - 1) from funext fun _ ↦ by simp [X, hr]]
    exact (measurable_const.mul ((measurable_pi_apply _).sub measurable_const)).aestronglyMeasurable
  have hpow4 (n r : ℕ) (hr : r < len n) :
      (fun e₂ : Fin (len n) → ℝ ↦ |X n r e₂| ^ (2 + (2 : ℝ))) =
        fun e₂ ↦ c n r ^ 4 * (e₂ ⟨r, hr⟩ - 1) ^ 4 := funext fun e₂ ↦ by
    simp only [X, hr, ↓reduceDIte, show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      abs_mul, mul_pow]
    congr 1 <;> rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have hX_int (n r : ℕ) (hr : r < len n) :
      Integrable (fun e₂ ↦ |X n r e₂| ^ (2 + (2 : ℝ))) (P n) :=
    (hpow4 n r hr).symm ▸ ((measurePreserving_eval (fun _ : Fin (len n) ↦ expMeasure 1)
      ⟨r, hr⟩).integrable_comp_of_integrable hint4).const_mul _
  have hlyap : Tendsto (fun n ↦ ∑ r ∈ Finset.range (len n),
      ∫ e₂, |X n r e₂| ^ (2 + (2 : ℝ)) ∂P n) atTop (𝓝 0) := by
    have heq (n : ℕ) : ∑ r ∈ Finset.range (len n), ∫ e₂, |X n r e₂| ^ (2 + (2 : ℝ)) ∂P n =
        (∫ x : ℝ, (x - 1) ^ 4 ∂expMeasure 1) * ∑ r : Fin (len n), c n r.val ^ 4 := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [hpow4 n r.val r.isLt, integral_const_mul,
          hint_eval r (by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ 4), mul_comm]
    simpa [heq] using hc_fourth.const_mul (∫ x : ℝ, (x - 1) ^ 4 ∂expMeasure 1)
  have hindep (n : ℕ) : iIndepFun ((Finset.range (len n)).restrict (X n)) (P n) := by
    let g : ↥(Finset.range (len n)) → Fin (len n) := fun r ↦ ⟨r.1, Finset.mem_range.mp r.2⟩
    have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    have hbase := (iIndepFun_pi (μ := fun _ : Fin (len n) ↦ expMeasure 1)
      fun _ ↦ measurable_id.aemeasurable).comp (fun j x ↦ c n j.val * (x - 1))
      (fun _ ↦ by fun_prop)
    exact (hbase.precomp hg).congr fun r ↦ Eventually.of_forall fun e₂ ↦ by
      simp [Finset.restrict, X, (g r).isLt, g]
  have hmean (n r : ℕ) (hr : r < len n) : ∫ e₂, X n r e₂ ∂P n = 0 := by
    rw [show X n r = fun e₂ ↦ c n r * (e₂ ⟨r, hr⟩ - 1) from funext fun _ ↦ by simp [X, hr],
      integral_const_mul, hint_eval ⟨r, hr⟩ (by fun_prop : Continuous fun x : ℝ ↦ x - 1),
      hmean1, mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ r ∈ Finset.range (len n), ∫ e₂, X n r e₂ ^ 2 ∂P n)
      atTop (𝓝 (v : ℝ)) := hc_sq.congr fun n ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [show (fun e₂ ↦ X n r.val e₂ ^ 2) = fun e₂ ↦ c n r.val ^ 2 * (e₂ r - 1) ^ 2 from
        funext fun _ ↦ by simp [X, r.isLt, mul_pow], integral_const_mul,
        hint_eval r (by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ 2), hvar1, mul_one]
  refine (tendstoInDistribution_sum_of_lyapunov (P := P) (k := len) (δ := 2) (by norm_num)
    hX_meas hX_int hlyap hindep hmean hvar (HasLaw.id (μ := gaussianReal 0 v))).congr
    (fun n ↦ Eventually.of_forall fun e₂ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ by simp [X, r.isLt]

private lemma tendstoInDistribution_exp_thrSum (h_exp : IsProbabilityMeasure (expMeasure 1))
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (e₂ : Fin (n - (k n - 1)) → ℝ) ↦
        √((k n - 1 : ℕ) : ℝ) *
          (Real.exp (thrSum (k n - 1) n e₂) / ((n : ℝ) / (k n : ℝ)) - 1))
      atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (n - (k n - 1)) ↦ expMeasure 1)
      (gaussianReal 0 1) := by
  let _ := h_exp
  let m : ℕ → ℕ := fun n ↦ k n - 1
  have hm_top := tendsto_sub_one_atTop hk_top
  have hk_good : ∀ᶠ n in atTop, 2 ≤ k n ∧ k n ≤ n := by
    filter_upwards [eventually_ge_atTop 1, hk_top.eventually_ge_atTop 2,
      hkn_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hk2 hlt
    refine ⟨hk2, ?_⟩
    have : (k n : ℝ) < (n : ℝ) / 2 := by
      have := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hlt; linarith
    exact_mod_cast (by linarith : (k n : ℝ) ≤ n)
  have hm_lt : ∀ᶠ n in atTop, 1 ≤ m n ∧ m n < n := hk_good.mono fun n hn ↦ by dsimp [m]; omega
  have hmn_zero : Tendsto (fun n ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le (k n) 1)) (Nat.cast_nonneg _)) hkn_zero
  let c (n r : ℕ) : ℝ := √(m n : ℝ) / ((m n + r + 1 : ℕ) : ℝ)
  have hc_sq : Tendsto (fun n ↦ ∑ r : Fin (n - m n), c n r.val ^ 2) atTop
      (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    (tendsto_mul_sum_Ioc_inv_sq hm_top hmn_zero hm_lt).congr fun n ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [c, m]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, inv_pow]
  have hc_fourth : Tendsto (fun n ↦ ∑ r : Fin (n - m n), c n r.val ^ 4) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ (m n : ℝ)⁻¹ * ∑ r : Fin (n - m n), c n r.val ^ 2)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hm_top)).mul hc_sq
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      ?_ hbd
    filter_upwards [hm_lt] with n hmlt
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hmlt.1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [show c n r.val ^ 4 = c n r.val ^ 2 * c n r.val ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [show c n r.val ^ 2 = (m n : ℝ) * ((m n + r.val + 1 : ℕ) : ℝ)⁻¹ ^ 2 by
      dsimp only [c]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, inv_pow]]
    have hinv_le : ((m n + r.val + 1 : ℕ) : ℝ)⁻¹ ≤ (m n : ℝ)⁻¹ :=
      inv_anti₀ hm_pos (by exact_mod_cast (by omega : m n ≤ m n + r.val + 1))
    calc (m n : ℝ) * ((m n + r.val + 1 : ℕ) : ℝ)⁻¹ ^ 2
        ≤ (m n : ℝ) * (m n : ℝ)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le 2) hm_pos.le
      _ = (m n : ℝ)⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hclt_sum := tendstoInDistribution_exp_sum_lyapunov h_exp hc_sq hc_fourth
  have hlog_clt : TendstoInDistribution
      (fun (n : ℕ) (e₂ : Fin (n - m n) → ℝ) ↦
        √(m n : ℝ) • ((thrSum (m n) n e₂ - Real.log ((n : ℝ) / (k n : ℝ))) - 0))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1)
      (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_sum (fun n ↦
      ((((measurable_thrSum (m n) n).sub measurable_const).sub
        (measurable_const (a := (0 : ℝ)))).const_smul (√(m n : ℝ))).aemeasurable)
      fun ε hε ↦ tendsto_const_nhds.congr' ?_
    have hsqrt_inv : Tendsto (fun n ↦ (√(m n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top))
    filter_upwards [hk_good, hm_lt, hsqrt_inv.eventually_lt_const hε] with n hn hmlt hltε
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hmlt.1
    have hempty : {e₂ : Fin (n - m n) → ℝ |
        ε ≤ dist (√(m n : ℝ) • ((thrSum (m n) n e₂ - Real.log ((n : ℝ) / (k n : ℝ))) - 0))
          (∑ r : Fin (n - m n), c n r.val * (e₂ r - 1))} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e₂ hge ↦ ?_
      have hdiff : √(m n : ℝ) • ((thrSum (m n) n e₂ - Real.log ((n : ℝ) / (k n : ℝ))) - 0) -
          ∑ r : Fin (n - m n), c n r.val * (e₂ r - 1) =
          √(m n : ℝ) * (∑ r : Fin (n - m n), ((m n + r.val + 1 : ℕ) : ℝ)⁻¹ -
            Real.log ((n : ℝ) / (k n : ℝ))) := by
        rw [thrSum]; simp only [c, smul_eq_mul, sub_zero]
        rw [mul_sub, Finset.mul_sum, sub_right_comm, ← Finset.sum_sub_distrib, mul_sub,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Set.mem_ofPred_eq, Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        at hge
      have hinv_le : (k n : ℝ)⁻¹ ≤ (m n : ℝ)⁻¹ :=
        inv_anti₀ hm_pos (by exact_mod_cast Nat.sub_le (k n) 1)
      have hsqrt_le : √(m n : ℝ) * (m n : ℝ)⁻¹ = (√(m n : ℝ))⁻¹ := by
        nth_rw 2 [← Real.sq_sqrt hm_pos.le]; field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      linarith [mul_le_mul_of_nonneg_left (abs_sum_inv_sub_log_le (by omega) hn.2)
        (Real.sqrt_nonneg (m n : ℝ)),
        mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg (m n : ℝ))]
    rw [hempty, measureReal_empty]
  have hderiv : HasFDerivAt Real.exp (ContinuousLinearMap.id ℝ ℝ) 0 := by
    convert (Real.hasDerivAt_exp 0).hasFDerivAt using 1; ext; simp
  have hdelta := hlog_clt.smul_sub_of_measurable_of_hasFDerivAt (g := Real.exp)
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top))
    (fun n ↦ ((measurable_thrSum (m n) n).sub measurable_const).aemeasurable)
    Real.measurable_exp hderiv
  refine hdelta.congr' (fun n ↦ ((((Real.measurable_exp.comp
    (measurable_thrSum (m n) n)).div_const _).sub measurable_const).const_mul _).aemeasurable)
    ?_ EventuallyEq.rfl
  filter_upwards [hk_good] with n hn
  refine Eventually.of_forall fun e₂ ↦ ?_
  have ht_pos : 0 < (n : ℝ) / (k n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  dsimp only [m]
  simp only [smul_eq_mul, Real.exp_zero, Real.exp_sub, Real.exp_log ht_pos]

private lemma tendstoInDistribution_joint3_unif_exp
    (h_exp : IsProbabilityMeasure (expMeasure 1)) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ k n - 1
    let Q (n : ℕ) : Measure ((Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :=
      (Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1)
    let Y3 (n : ℕ) (p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![pwmI2Ord γ (m n) p.1, pwmI1Ord γ (m n) p.1,
        Real.exp (thrSum (m n) n p.2) / ((n : ℝ) / (k n : ℝ))]
    let θ3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(2 * (2 - γ))⁻¹, (1 - γ)⁻¹, 1]
    TendstoInDistribution (fun n p ↦ √(m n : ℝ) • (Y3 n p - θ3)) atTop
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) Q
      (multivariateGaussian 0 (pwmS3Mat γ)) := by
  intro m Q Y3 θ3
  let _ := h_exp; let _ := isProbabilityMeasure_uniformMeasure_zero_one
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := inferInstance
  have hm_top := tendsto_sub_one_atTop hk_top
  have h12 := tendstoInDistribution_pwmI21_uniform hγ0 hγ hm_top
  have h3 := tendstoInDistribution_exp_thrSum h_exp hk_top hkn_zero
  have hX_meas (n : ℕ) : AEMeasurable (fun p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) ↦
      √(m n : ℝ) • (Y3 n p - θ3)) (Q n) := by
    have hY3_m : Measurable (Y3 n) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun j ↦ by
          fin_cases j
          · exact (measurable_pwmI2Ord γ (m n)).comp measurable_fst
          · exact (measurable_pwmI1Ord γ (m n)).comp measurable_fst
          · exact ((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).comp
              measurable_snd)
    exact ((hY3_m.sub measurable_const).const_smul (√(m n : ℝ))).aemeasurable
  have hS3 := posSemidef_pwmS3Mat hγ0 hγ
  rw [tendstoInDistribution_multivariateGaussian_iff hS3 hX_meas HasLaw.id]
  intro c
  let c12 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c 0, c 1]
  let V12 (n : ℕ) (u : Fin (m n) → ℝ) : ℝ :=
    ⟪WithLp.toLp 2 ![√(m n : ℝ) * (pwmI2Ord γ (m n) u - (2 * (2 - γ))⁻¹),
      √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)], c12⟫
  let V3 (n : ℕ) (e₂ : Fin (n - m n) → ℝ) : ℝ :=
    c 2 * (√(m n : ℝ) * (Real.exp (thrSum (m n) n e₂) / ((n : ℝ) / (k n : ℝ)) - 1))
  have hV12_meas (n : ℕ) : Measurable (V12 n) :=
    (continuous_id.inner continuous_const).measurable.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun j ↦ by
          fin_cases j
          · exact ((measurable_pwmI2Ord γ (m n)).sub measurable_const).const_mul _
          · exact ((measurable_pwmI1Ord γ (m n)).sub measurable_const).const_mul _))
  have hV3_meas (n : ℕ) : Measurable (V3 n) :=
    (((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).sub
      measurable_const).const_mul _ |>.const_mul _
  have hS0 := posSemidef_pwmS0Mat hγ0 hγ
  let v12 : ℝ≥0 := NNReal.mk (c12.ofLp ⬝ᵥ (pwmS0Mat γ).mulVec c12.ofLp)
    (hS0.dotProduct_mulVec_nonneg c12.ofLp)
  let v3 : ℝ≥0 := NNReal.mk ((c 2) ^ 2) (sq_nonneg _)
  let vTot : ℝ≥0 := NNReal.mk (c.ofLp ⬝ᵥ (pwmS3Mat γ).mulVec c.ofLp)
    (hS3.dotProduct_mulVec_nonneg c.ofLp)
  have hv_eq : (v12 : ℝ) + (v3 : ℝ) = (vTot : ℝ) := by
    change (c12.ofLp ⬝ᵥ (pwmS0Mat γ).mulVec c12.ofLp) + (c 2) ^ 2 =
      c.ofLp ⬝ᵥ (pwmS3Mat γ).mulVec c.ofLp
    simpa only [star_trivial, c12] using (dotProduct_mulVec_pwmS3Mat γ c.ofLp).symm
  have hV12_clt : TendstoInDistribution V12 atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1) (gaussianReal 0 v12) := by
    simpa only [inner_zero_left] using
      (tendstoInDistribution_multivariateGaussian_iff hS0 h12.forall_aemeasurable HasLaw.id).mp
        h12 c12
  have hV3_clt : TendstoInDistribution V3 atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1) (gaussianReal 0 v3) := by
    have hmul := h3.continuous_comp (g := fun x : ℝ ↦ c 2 * x) (continuous_const.mul continuous_id)
    have hlaw : (gaussianReal 0 1).map (fun x : ℝ ↦ c 2 * x) = gaussianReal 0 v3 := by
      have hv : NNReal.mk ((c 2) ^ 2) (sq_nonneg _) * 1 = v3 := by ext; simp [v3]
      change (gaussianReal 0 1).map (fun ω ↦ c 2 * id ω) = gaussianReal 0 v3
      simpa only [mul_zero, hv] using (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1))
        (c 2)).map_eq
    have hpm : (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ c 2 * x), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 v3).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hlaw.trans Measure.map_id.symm)
    exact ⟨hmul.forall_aemeasurable, aemeasurable_id, hpm ▸ hmul.tendsto⟩
  have hsum_eq (n : ℕ) (p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :
      ⟪√(m n : ℝ) • (Y3 n p - θ3), c⟫ = V12 n p.1 + V3 n p.2 := by
    have hy0 : Y3 n p 0 = pwmI2Ord γ (m n) p.1 := rfl
    have hy1 : Y3 n p 1 = pwmI1Ord γ (m n) p.1 := rfl
    have hy2 : Y3 n p 2 = Real.exp (thrSum (m n) n p.2) / ((n : ℝ) / (k n : ℝ)) := rfl
    have ht0 : θ3 0 = (2 * (2 - γ))⁻¹ := rfl
    have ht1 : θ3 1 = (1 - γ)⁻¹ := rfl
    have ht2 : θ3 2 = 1 := rfl
    have hc0 : c12 0 = c 0 := rfl
    have hc1 : c12 1 = c 1 := rfl
    simp only [V12, V3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Fin.sum_univ_two, PiLp.smul_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      hy0, hy1, hy2, ht0, ht1, ht2, hc0, hc1]
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ (continuous_id.inner
    continuous_const).measurable.comp_aemeasurable (hX_meas n)) aemeasurable_id fun t ↦ ?_
  have hchar_split (n : ℕ) :
      charFun ((Q n).map (fun p ↦ ⟪√(m n : ℝ) • (Y3 n p - θ3), c⟫)) t =
        charFun ((Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1).map (V12 n)) t *
          charFun ((Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1).map (V3 n)) t := by
    have hind := indepFun_prod (μ := Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1)
      (ν := Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1) (hV12_meas n) (hV3_meas n)
    have hadd := hind.charFun_map_fun_add_eq_mul
      ((hV12_meas n).comp measurable_fst).aemeasurable
      ((hV3_meas n).comp measurable_snd).aemeasurable
    rw [show (fun p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) ↦
        ⟪√(m n : ℝ) • (Y3 n p - θ3), c⟫) =
        fun p ↦ (V12 n ∘ Prod.fst) p + (V3 n ∘ Prod.snd) p from funext (hsum_eq n),
      congrFun hadd t]
    simp only [Pi.mul_apply]; congr 2
    · rw [← Measure.map_map (hV12_meas n) measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    · rw [← Measure.map_map (hV3_meas n) measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
  simp_rw [hchar_split]
  have hc1 := hV12_clt.tendsto_charFun t
  have hc2 := hV3_clt.tendsto_charFun t
  simp only [Measure.map_id, inner_zero_left] at hc1 hc2 ⊢
  refine (hc1.mul hc2).trans_eq ?_
  simp only [charFun_gaussianReal, Complex.ofReal_zero]
  rw [← Complex.exp_add]; congr 2; rw [← hv_eq]; push_cast; ring

private lemma tendstoInDistribution_delta3_unif_exp
    (h_exp : IsProbabilityMeasure (expMeasure 1)) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ k n - 1
    let Q (n : ℕ) : Measure ((Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :=
      (Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1)
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) ↦
        WithLp.toLp 2 ![√(m n : ℝ) * ((Real.exp (thrSum (m n) n p.2) /
              ((n : ℝ) / (k n : ℝ))) ^ γ * pwmI1Ord γ (m n) p.1 - (1 - γ)⁻¹),
          √(m n : ℝ) * ((Real.exp (thrSum (m n) n p.2) /
              ((n : ℝ) / (k n : ℝ))) ^ γ * pwmI2Ord γ (m n) p.1 - (2 * (2 - γ))⁻¹)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) Q
      (multivariateGaussian 0 (pwmCovMatrix γ)) := by
  intro m Q
  let _ := h_exp; let _ := isProbabilityMeasure_uniformMeasure_zero_one
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := inferInstance
  have hm_top := tendsto_sub_one_atTop hk_top
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 2 ^ γ * z 1, z 2 ^ γ * z 0]
  let θ3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(2 * (2 - γ))⁻¹, (1 - γ)⁻¹, 1]
  have hG_θ : G θ3 = WithLp.toLp 2 ![(1 - γ)⁻¹, (2 * (2 - γ))⁻¹] := by
    ext i; fin_cases i <;> simp [G, θ3]
  have hG_deriv :
      HasFDerivAt G (LinearMap.toContinuousLinearMap (pwmDJac γ).toEuclideanLin) θ3 := by
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    have hp0 (v : EuclideanSpace ℝ (Fin 3)) : p0 v = v 0 := rfl
    have hp1 (v : EuclideanSpace ℝ (Fin 3)) : p1 v = v 1 := rfl
    have hp2 (v : EuclideanSpace ℝ (Fin 3)) : p2 v = v 2 := rfl
    have hrpow : HasFDerivAt (fun z ↦ p2 z ^ γ) (γ • p2) θ3 := by
      have h := (p2.hasFDerivAt (x := θ3)).rpow_const (p := γ) (Or.inl (by simp [hp2, θ3]))
      refine h.congr_fderiv (by ext v; simp [smul_apply, hp2, θ3])
    have hf0 : HasFDerivAt (fun z ↦ p2 z ^ γ * p1 z) (p1 + (γ * (1 - γ)⁻¹) • p2) θ3 :=
      (hrpow.mul (p1.hasFDerivAt (x := θ3))).congr_fderiv
        (by ext v; simp [add_apply, smul_apply, hp1, hp2, θ3]; ring)
    have hf1 : HasFDerivAt (fun z ↦ p2 z ^ γ * p0 z) (p0 + (γ * (2 * (2 - γ))⁻¹) • p2) θ3 :=
      (hrpow.mul (p0.hasFDerivAt (x := θ3))).congr_fderiv
        (by ext v; simp [add_apply, smul_apply, hp0, hp2, θ3]; ring)
    let e2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ![z 2 ^ γ * z 1, z 2 ^ γ * z 0])
        (ContinuousLinearMap.pi ![p1 + (γ * (1 - γ)⁻¹) • p2,
          p0 + (γ * (2 * (2 - γ))⁻¹) • p2]) θ3 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i <;> [exact hf0; exact hf1]
    refine (e2.hasFDerivAt.comp θ3 hpi).congr_fderiv ?_
    ext v i; fin_cases i <;>
      simp [e2, pwmDJac_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hp0, hp1, hp2]
  have hproj (j : Fin 3) : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hG_meas : Measurable G :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j
        · exact ((hproj 2).pow_const γ).mul (hproj 1)
        · exact ((hproj 2).pow_const γ).mul (hproj 0))
  have hY_meas (n : ℕ) : AEMeasurable (fun p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) ↦
      G (WithLp.toLp 2 ![pwmI2Ord γ (m n) p.1, pwmI1Ord γ (m n) p.1,
        Real.exp (thrSum (m n) n p.2) / ((n : ℝ) / (k n : ℝ))])) (Q n) := by
    have hZ_meas : Measurable (fun p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) ↦
        WithLp.toLp 2 ![pwmI2Ord γ (m n) p.1, pwmI1Ord γ (m n) p.1,
          Real.exp (thrSum (m n) n p.2) / ((n : ℝ) / (k n : ℝ))]) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun j ↦ by
          fin_cases j
          · exact (measurable_pwmI2Ord γ (m n)).comp measurable_fst
          · exact (measurable_pwmI1Ord γ (m n)).comp measurable_fst
          · exact ((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).comp
              measurable_snd)
    exact (hG_meas.comp hZ_meas).aemeasurable
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (pwmDJac γ * pwmS3Mat γ * (pwmDJac γ).transpose))
      (multivariateGaussian 0 (pwmCovMatrix γ)) :=
    (pwmCovMatrix_eq_D_mul_S3 hγ0 hγ) ▸ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (posSemidef_pwmS3Mat hγ0 hγ)
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top))
    (tendstoInDistribution_joint3_unif_exp h_exp hγ0 hγ hk_top hkn_zero) HasLaw.id hY_meas
    hG_deriv hW
  refine hdelta.congr' (fun n ↦ ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact ((((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).pow_const
          γ).comp measurable_snd |>.mul ((measurable_pwmI1Ord γ (m n)).comp measurable_fst) |>.sub
          measurable_const).const_mul _
      · exact ((((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).pow_const
          γ).comp measurable_snd |>.mul ((measurable_pwmI2Ord γ (m n)).comp measurable_fst) |>.sub
          measurable_const).const_mul _)).aemeasurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun p ↦ by
      ext i; fin_cases i
      · simp [G, m, Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
      · simp [G, m, Function.comp_apply, PiLp.smul_apply, smul_eq_mul])
    EventuallyEq.rfl

end RenyiSplitAndJointCLT

/-! ### 2. Weight PWM Bivariate Asymptotic Normality (`\eqref{eq:pwms:norm}`) -/

section WeightPWMCLT

private noncomputable def pwmOfOrderStat (n q k : ℕ) (y : Fin n → ℝ) : ℝ :=
  if hk : 1 < k ∧ k ≤ n then
    ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
      (((i.val + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (q - 1) *
        (y ⟨i.val, by omega⟩ - y ⟨k - 1, by omega⟩)
  else 0

@[fun_prop]
private lemma measurable_pwmOfOrderStat (n q k : ℕ) : Measurable (pwmOfOrderStat n q k) := by
  unfold pwmOfOrderStat; split_ifs with hk
  · exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  · exact measurable_const

private noncomputable def pwmVec (α : ℝ) (μ : Measure ℝ) (k : ℕ → ℕ) (n : ℕ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
  WithLp.toLp 2
    ![Real.sqrt (k n : ℝ) * (pwmOfOrderStat n 1 (k n) y / a_n - (1 - α⁻¹)⁻¹),
      Real.sqrt (k n : ℝ) * (pwmOfOrderStat n 2 (k n) y / a_n - (2 * (2 - α⁻¹))⁻¹)]

private lemma measurable_pwmVec (α : ℝ) (μ : Measure ℝ) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (pwmVec α μ k n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact (((measurable_pwmOfOrderStat n 1 (k n)).div_const _).sub
          measurable_const).const_mul _
      · exact (((measurable_pwmOfOrderStat n 2 (k n)).div_const _).sub
          measurable_const).const_mul _)

private noncomputable def pwmUnifExpStat (μ : Measure ℝ) (q n kn : ℕ) (a_n : ℝ)
    (u_ord : Fin (kn - 1) → ℝ) (e₂ : Fin (n - (kn - 1)) → ℝ) : ℝ :=
  if 1 < kn ∧ kn < n then
    ((kn - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (kn - 1),
      (((i.val + 1 : ℕ) : ℝ) / ((kn - 1 : ℕ) : ℝ)) ^ (q - 1) *
        ((tailQuantile μ (Real.exp (thrSum (kn - 1) n e₂) * (u_ord i)⁻¹) -
          tailQuantile μ (Real.exp (thrSum (kn - 1) n e₂))) / a_n)
  else 0

private lemma measurable_pwmUnifExpStat (μ : Measure ℝ) (q n kn : ℕ) (a_n : ℝ) :
    Measurable (fun p : (Fin (kn - 1) → ℝ) × (Fin (n - (kn - 1)) → ℝ) ↦
      pwmUnifExpStat μ q n kn a_n (fun i ↦ TauCeti.orderStatistic i p.1) p.2) := by
  unfold pwmUnifExpStat; split_ifs with hk
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((Measurable.sub ?_ ?_).div_const _))
    · exact (Measure.measurable_quantile μ).comp
        (measurable_const.sub (measurable_const.div ((Real.measurable_exp.comp
          ((measurable_thrSum (kn - 1) n).comp measurable_snd)).mul
          ((TauCeti.measurable_orderStatistic i).comp measurable_fst).inv)))
    · exact (Measure.measurable_quantile μ).comp
        (measurable_const.sub (measurable_const.div (Real.measurable_exp.comp
          ((measurable_thrSum (kn - 1) n).comp measurable_snd))))
  · exact measurable_const

private noncomputable def pwmUnifExpVec (α : ℝ) (μ : Measure ℝ) (k : ℕ → ℕ) (n : ℕ)
    (p : (Fin (k n - 1) → ℝ) × (Fin (n - (k n - 1)) → ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
  let u_ord : Fin (k n - 1) → ℝ := fun i ↦ TauCeti.orderStatistic i p.1
  WithLp.toLp 2
    ![Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 1 n (k n) a_n u_ord p.2 - (1 - α⁻¹)⁻¹),
      Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 2 n (k n) a_n u_ord p.2 - (2 * (2 - α⁻¹))⁻¹)]

private lemma measurable_pwmUnifExpVec (α : ℝ) (μ : Measure ℝ) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (pwmUnifExpVec α μ k n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact (((measurable_pwmUnifExpStat μ 1 n (k n) _).sub measurable_const).const_mul _)
      · exact (((measurable_pwmUnifExpStat μ 2 n (k n) _).sub measurable_const).const_mul _))

private lemma orderStatistic_orderStatistic {n : ℕ} (i : Fin n) (u : Fin n → ℝ) :
    TauCeti.orderStatistic i (fun j ↦ TauCeti.orderStatistic j u) = TauCeti.orderStatistic i u := by
  simp only [TauCeti.orderStatistic_def]
  have hmono : Monotone ((fun j ↦ u (Tuple.sort u j)) ∘ ⇑(Equiv.refl (Fin n))) :=
    Tuple.monotone_sort u
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort _) hmono) i

private lemma map_pwmVec_eq_pwmUnifExpVec (h_exp : IsProbabilityMeasure (expMeasure 1))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) (α : ℝ) (k : ℕ → ℕ) {n : ℕ} (hk1 : 1 < k n) (hkn : k n < n) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun w ↦ pwmVec α μ k n (decreasingOrderStat n w)) =
      ((Measure.pi fun _ : Fin (k n - 1) ↦ uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin (n - (k n - 1)) ↦ expMeasure 1)).map
          (pwmUnifExpVec α μ k n) := by
  let _ := h_exp; let _ := isProbabilityMeasure_uniformMeasure_zero_one
  let m : ℕ := k n - 1
  have hmn : m < n := by omega
  let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
  let ψ : (Fin m → ℝ) × (Fin (n - m) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2
      ![Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 1 n (k n) a_n p.1 p.2 - (1 - α⁻¹)⁻¹),
        Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 2 n (k n) a_n p.1 p.2 - (2 * (2 - α⁻¹))⁻¹)]
  have hψm : Measurable ψ := by
    have hstat_m (q : ℕ) : Measurable (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
        pwmUnifExpStat μ q n (k n) a_n p.1 p.2) := by
      unfold pwmUnifExpStat; split_ifs with hk
      · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul ((Measurable.sub ?_ ?_).div_const _))
        · exact (Measure.measurable_quantile μ).comp
            (measurable_const.sub (measurable_const.div ((Real.measurable_exp.comp
              ((measurable_thrSum m n).comp measurable_snd)).mul
              ((measurable_pi_apply i).comp measurable_fst).inv)))
        · exact (Measure.measurable_quantile μ).comp
            (measurable_const.sub (measurable_const.div (Real.measurable_exp.comp
              ((measurable_thrSum m n).comp measurable_snd))))
      · exact measurable_const
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j
        · exact ((hstat_m 1).sub measurable_const).const_mul _
        · exact ((hstat_m 2).sub measurable_const).const_mul _)
  let L : (Fin m → ℝ) → Fin m → ℝ := fun e₁ i ↦ Real.exp (-renyiExpOrderStat m e₁ i)
  have hLm : Measurable L := measurable_pi_iff.mpr fun i ↦
    (Real.measurable_exp.comp ((measurable_pi_apply i).comp (measurable_renyiExpOrderStat m)).neg)
  let R : (Fin m → ℝ) → Fin m → ℝ := fun u i ↦ TauCeti.orderStatistic i u
  have hRm : Measurable R := measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i
  have hcomp1 : (fun e : Fin n → ℝ ↦
      pwmVec α μ k n fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) =
      (ψ ∘ Prod.map L id) ∘ splitFinEquiv hmn.le := by
    ext e j
    have hsp := renyiExpOrderStat_split hmn e
    have hstat (q : ℕ) :
        pwmOfOrderStat n q (k n)
            (fun i ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) / a_n =
          pwmUnifExpStat μ q n (k n) a_n (L (splitFinEquiv hmn.le e).1)
            (splitFinEquiv hmn.le e).2 := by
      have hpair1 : 1 < k n ∧ k n ≤ n := ⟨hk1, hkn.le⟩
      have hpair2 : 1 < k n ∧ k n < n := ⟨hk1, hkn⟩
      rw [pwmOfOrderStat, dite_eq_left hpair1, pwmUnifExpStat, ite_eq_left hpair2, mul_div_assoc,
        Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_div_assoc]
      congr 2
      rw [hsp.2 i, Real.exp_add, mul_comm, show Real.exp (renyiExpOrderStat m _ i) =
          (L (splitFinEquiv hmn.le e).1 i)⁻¹ from by simp [L, Real.exp_neg], hsp.1]
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    fin_cases j
    · change Real.sqrt (k n : ℝ) * (pwmOfOrderStat n 1 (k n) _ / a_n - (1 - α⁻¹)⁻¹) =
          Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 1 n (k n) a_n _ _ - (1 - α⁻¹)⁻¹)
      rw [hstat 1]; rfl
    · change Real.sqrt (k n : ℝ) * (pwmOfOrderStat n 2 (k n) _ / a_n - (2 * (2 - α⁻¹))⁻¹) =
          Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 2 n (k n) a_n _ _ - (2 * (2 - α⁻¹))⁻¹)
      rw [hstat 2]; rfl
  have hcomp2 : ψ ∘ Prod.map R id = pwmUnifExpVec α μ k n := by
    ext ⟨u, e₂⟩ j
    have hord_eq : (fun i ↦ R (R u) i) = R u := funext fun i ↦ orderStatistic_orderStatistic i u
    fin_cases j
    · change Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 1 n (k n) a_n (R u) e₂ - (1 - α⁻¹)⁻¹) =
          Real.sqrt (k n : ℝ) *
            (pwmUnifExpStat μ 1 n (k n) a_n (fun i ↦ TauCeti.orderStatistic i u) e₂ - (1 - α⁻¹)⁻¹)
      rfl
    · change Real.sqrt (k n : ℝ) * (pwmUnifExpStat μ 2 n (k n) a_n (R u) e₂ - (2 * (2 - α⁻¹))⁻¹) =
          Real.sqrt (k n : ℝ) *
            (pwmUnifExpStat μ 2 n (k n) a_n (fun i ↦ TauCeti.orderStatistic i u) e₂ -
              (2 * (2 - α⁻¹))⁻¹)
      rfl
  have hdm : Measurable (decreasingOrderStat n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decreasingOrderStat n i
  calc (Measure.pi fun _ : Fin n ↦ μ).map (fun w ↦ pwmVec α μ k n (decreasingOrderStat n w))
      = ((Measure.pi fun _ : Fin n ↦ μ).map (decreasingOrderStat n)).map (pwmVec α μ k n) :=
        (Measure.map_map (measurable_pwmVec α μ k n) hdm).symm
    _ = (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
          (fun e ↦ pwmVec α μ k n fun i ↦
            tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) := by
        rw [eq_orddist_law hpos hcont n,
          Measure.map_map (measurable_pwmVec α μ k n) (measurable_tailQuantile_exp_renyi μ n)]; rfl
    _ = (((Measure.pi fun _ : Fin n ↦ expMeasure 1).map (splitFinEquiv hmn.le)).map
          (Prod.map L id)).map ψ := by
        rw [hcomp1, ← Measure.map_map (hψm.comp (hLm.prodMap measurable_id))
          (splitFinEquiv hmn.le).measurable,
          ← Measure.map_map hψm (hLm.prodMap measurable_id)]
    _ = (((Measure.pi fun _ : Fin m ↦ expMeasure 1).map L).prod
          ((Measure.pi fun _ : Fin (n - m) ↦ expMeasure 1).map id)).map ψ := by
        rw [(measurePreserving_splitFinEquiv h_exp hmn.le).map_eq,
          Measure.map_prod_map _ _ hLm measurable_id]
    _ = (((Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map R).prod
          ((Measure.pi fun _ : Fin (n - m) ↦ expMeasure 1).map id)).map ψ := by
        rw [map_exp_neg_renyiExpOrderStat h_exp m]
    _ = ((Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).prod
          (Measure.pi fun _ : Fin (n - m) ↦ expMeasure 1)).map (pwmUnifExpVec α μ k n) := by
        rw [Measure.map_prod_map _ _ hRm measurable_id,
          Measure.map_map hψm (hRm.prodMap measurable_id), hcomp2]

private lemma tendsto_sqrt_div_sqrt_sub_one {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun n : ℕ ↦ √(k n : ℝ) / √((k n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hk2 := hk_top.eventually_ge_atTop 2
  have h1 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / ((k n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hk_top))).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, inv_one] at hlim
    refine hlim.congr' (hk2.mono fun n hn ↦ ?_)
    have hk_pos : (0 : ℝ) < k n := by positivity
    have hsub : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
    have hne : (k n : ℝ) - 1 ≠ 0 := by linarith [(show (2 : ℝ) ≤ k n by exact_mod_cast hn)]
    dsimp only [Function.comp_apply]; rw [hsub]; field_simp [hk_pos.ne', hne]
  have hsq : Tendsto (fun n : ℕ ↦ √((k n : ℝ) / ((k n - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
  exact hsq.congr fun n ↦ Real.sqrt_div (Nat.cast_nonneg _) _

private lemma tendstoInDistribution_delta3_scaled
    (h_exp : IsProbabilityMeasure (expMeasure 1)) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ k n - 1
    let Q (n : ℕ) : Measure ((Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :=
      (Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1)
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) ↦
        WithLp.toLp 2 ![√(k n : ℝ) * ((Real.exp (thrSum (m n) n p.2) /
              ((n : ℝ) / (k n : ℝ))) ^ γ * pwmI1Ord γ (m n) p.1 - (1 - γ)⁻¹),
          √(k n : ℝ) * ((Real.exp (thrSum (m n) n p.2) /
              ((n : ℝ) / (k n : ℝ))) ^ γ * pwmI2Ord γ (m n) p.1 - (2 * (2 - γ))⁻¹)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) Q
      (multivariateGaussian 0 (pwmCovMatrix γ)) := by
  intro m Q
  let _ := h_exp; let _ := isProbabilityMeasure_uniformMeasure_zero_one
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := inferInstance
  have hbase := tendstoInDistribution_delta3_unif_exp h_exp hγ0 hγ hk_top hkn_zero
  let s : ℕ → ℝ := fun n ↦ √(k n : ℝ) / √(m n : ℝ)
  have hs_lim := tendsto_sqrt_div_sqrt_sub_one hk_top
  have hprod := hbase.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n (_ : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) ↦ s n) (c := (1 : ℝ))
    (g := fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2 • q.1)
    (continuous_snd.smul continuous_fst) (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ((hs_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono
        fun n hn ↦ Eq.symm ?_)
      dsimp only
      rw [show {p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) | ε ≤ dist (s n) 1} = ∅ from
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge h hn, measureReal_empty]
  refine hprod.congr' (fun n ↦ ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact ((((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).pow_const
          γ).comp measurable_snd |>.mul ((measurable_pwmI1Ord γ (m n)).comp measurable_fst) |>.sub
          measurable_const).const_mul _
      · exact ((((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _).pow_const
          γ).comp measurable_snd |>.mul ((measurable_pwmI2Ord γ (m n)).comp measurable_fst) |>.sub
          measurable_const).const_mul _)).aemeasurable)
    ?_ (Eventually.of_forall fun _ ↦ one_smul _ _)
  filter_upwards [hk_top.eventually_ge_atTop 2] with n hn
  have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (by dsimp [m]; omega)
  have hsqrt_ne : √(m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  refine Eventually.of_forall fun p ↦ ?_
  have hsqrt_ne' : √((k n - 1 : ℕ) : ℝ) ≠ 0 := hsqrt_ne
  dsimp only [Function.comp_apply, s, m]
  ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [← mul_assoc, div_mul_cancel₀ _ hsqrt_ne']
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← mul_assoc, div_mul_cancel₀ _ hsqrt_ne']

private lemma tendsto_prob_pwm_rem
    (h_exp : IsProbabilityMeasure (expMeasure 1)) {μ : Measure ℝ}
    {α ρ : ℝ} {A : ℝ → ℝ} (hα2 : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let m : ℕ → ℕ := fun n ↦ k n - 1
    let γ : ℝ := α⁻¹
    let Q (n : ℕ) : Measure ((Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :=
      (Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1)
    Tendsto (fun n ↦ (Q n).real {p | ε ≤ dist (pwmUnifExpVec α μ k n p)
      (WithLp.toLp 2 ![√(k n : ℝ) * ((Real.exp (thrSum (m n) n p.2) /
            ((n : ℝ) / (k n : ℝ))) ^ γ * pwmI1Ord γ (m n) p.1 - (1 - γ)⁻¹),
        √(k n : ℝ) * ((Real.exp (thrSum (m n) n p.2) /
            ((n : ℝ) / (k n : ℝ))) ^ γ * pwmI2Ord γ (m n) p.1 - (2 * (2 - γ))⁻¹)])})
      atTop (𝓝 0) := by
  intro m γ Q
  let _ := h_exp; let _ := isProbabilityMeasure_uniformMeasure_zero_one
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := inferInstance
  have hγ0 : 0 < γ := inv_pos.mpr (by linarith)
  have hγ : γ < 1 / 2 := (inv_lt_inv₀ (by linarith) two_pos).mpr hα2 |>.trans_eq (one_div 2).symm
  let δ : ℝ := (1 / 2 - γ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hpow_gt : -1 < -(γ + δ) := by dsimp [δ]; linarith
  obtain ⟨C_p, hCp_pos, T_p, hTp_gt1, _, h_potter⟩ := h2rv.exists_potter_bound_Ici_one hrv hδ
  obtain ⟨T_A, _, hTA_prop, hA_mul⟩ := exists_abs_A_mul_factor_of_2rv hrv h2rv
  let Q_lim := secondOrderLimit γ ρ
  have hQ_cont : ContinuousOn Q_lim (Icc (1 / 2 : ℝ) 2) := by
    rw [show Q_lim = fun x : ℝ ↦ x ^ γ * if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ from
      funext fun x ↦ secondOrderLimit_apply γ ρ x]
    refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (by change x ≠ 0; linarith [hx.1])).mul ?_
    split_ifs
    · exact continuousOn_id.log fun x hx ↦ by change x ≠ 0; linarith [hx.1]
    · exact ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (by change x ≠ 0; linarith [hx.1])).sub continuousOn_const).div_const ρ
  obtain ⟨M_Q, hM_Q⟩ := (isCompact_Icc.image_of_continuousOn hQ_cont.abs).bddAbove
  let M : ℝ := max M_Q 1 + 1
  have hM_pos : 0 < M := by linarith [le_max_right M_Q 1]
  obtain ⟨T_Q, hT_Q⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (h2rv.tendstoUniformlyOn_Icc hrv (a := 1 / 2) (b := 2) (by norm_num)) 1 zero_lt_one)
  obtain ⟨T_div, hT_div⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hrv.tendstoUniformlyOn_div (b := 2) (by norm_num : (0 : ℝ) < 1 / 2)) 1 zero_lt_one)
  let g_bd : ℝ → ℝ := fun u ↦ (if 0 < u then u ^ (-(γ + δ)) else 0) + |pwmG0 γ u|
  have hg_int : Integrable g_bd (uniformMeasure 0 1) := by
    have h1 : Integrable (fun u : ℝ ↦ if 0 < u then u ^ (-(γ + δ)) else 0) (uniformMeasure 0 1) :=
      (integrable_rpow_uniform hpow_gt).congr (ae_mem_Ioc_uniformMeasure.mono fun u hu ↦ by
        simp [hu.1])
    exact h1.add (integrable_pwmG0_uniform hγ).norm
  let C_bd : ℝ := ∫ u, g_bd u ∂uniformMeasure 0 1
  let K₀ : ℝ := (2 ^ γ + 1) * γ⁻¹ * C_p * (2 ^ (-ρ) + 1) + M
  have hK₀_pos : 0 < K₀ := by positivity
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  have h_sqrt_A : Tendsto (fun n ↦ √(k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|) atTop (𝓝 0) := by
    have h_up : Tendsto (fun n ↦ (k n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|)) atTop (𝓝 0) := by
      simpa using (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 2) hk_top).mul
        (tendsto_natCast_mul_abs_zero hkA)
    refine h_up.congr' (hk_top.eventually_ge_atTop 1 |>.mono fun n hk1 ↦ ?_)
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    rw [← mul_assoc, show (k n : ℝ) ^ (-(1 / 2 : ℝ)) * (k n : ℝ) = √(k n : ℝ) by
      nth_rw 2 [← Real.rpow_one (k n : ℝ)]
      rw [← Real.rpow_add hk_pos, Real.sqrt_eq_rpow]; norm_num]
  have hB₁_zero : Tendsto (fun n ↦ (Q n).real {p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) |
      ¬ (0 < k n ∧ k n ≤ n ∧
        (if h : 0 < k n ∧ k n ≤ n then
          Real.exp (thrSum (m n) n p.2) / ((n : ℝ) / (k n : ℝ))
        else 0) ∈ Icc (1 / 2 : ℝ) 2)}) atTop (𝓝 0) := by
    refine (tendsto_prob_renyiExp_div_mem_Icc h_exp hk_top hkn_zero).congr'
      ((hk_top.eventually_ge_atTop 2).and (eventually_mul_le_of_div_tendsto_zero (c := 1) one_pos
        hkn_zero) |>.mono fun n ⟨hk2, hkn⟩ ↦ ?_)
    have hmn : m n < n := by dsimp [m]; omega
    let B_e₂ : Set (Fin (n - m n) → ℝ) := {e₂ | ¬ (0 < k n ∧ k n ≤ n ∧
      (if h : 0 < k n ∧ k n ≤ n then Real.exp (thrSum (m n) n e₂) / ((n : ℝ) / (k n : ℝ))
      else 0) ∈ Icc (1 / 2 : ℝ) 2)}
    have hpair : 0 < k n ∧ k n ≤ n := ⟨by omega, by omega⟩
    have hB_e₂_m : MeasurableSet B_e₂ := by
      simp only [B_e₂, hpair, true_and, dite_eq_left]
      exact (measurableSet_Icc.preimage
        ((Real.measurable_exp.comp (measurable_thrSum (m n) n)).div_const _)).compl
    have hpre_Q : {p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) | ¬ (0 < k n ∧ k n ≤ n ∧
        (if h : 0 < k n ∧ k n ≤ n then
          Real.exp (thrSum (m n) n p.2) / ((n : ℝ) / (k n : ℝ))
        else 0) ∈ Icc (1 / 2 : ℝ) 2)} = Prod.snd ⁻¹' B_e₂ := rfl
    have hpre_P : {e : Fin n → ℝ | ¬ (0 < k n ∧ k n ≤ n ∧
        (if h : 0 < k n ∧ k n ≤ n then
          Real.exp (renyiExpOrderStat n e ⟨k n - 1, by omega⟩) / ((n : ℝ) / (k n : ℝ))
        else 0) ∈ Icc (1 / 2 : ℝ) 2)} =
        (fun e ↦ (splitFinEquiv hmn.le e).2) ⁻¹' B_e₂ := by
      ext e; simp only [Set.mem_preimage, B_e₂, mem_ofPred_eq]
      rw [(renyiExpOrderStat_split hmn e).1]
    have hmp_snd : MeasurePreserving (fun p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) ↦ p.2)
        (Q n) (Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1) := measurePreserving_snd
    have hmp_e₂ : MeasurePreserving (fun e : Fin n → ℝ ↦ (splitFinEquiv hmn.le e).2)
        (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        (Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1) :=
      measurePreserving_snd.comp (measurePreserving_splitFinEquiv h_exp hmn.le)
    dsimp only; rw [hpre_P, hpre_Q, hmp_snd.measureReal_preimage hB_e₂_m.nullMeasurableSet,
      hmp_e₂.measureReal_preimage hB_e₂_m.nullMeasurableSet]
  have hmk_lim : Tendsto (fun n ↦ (2 * K₀ * √(k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|) * C_bd / ε)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      (((h_sqrt_A.const_mul (2 * K₀)).mul_const C_bd).div_const ε).congr fun _ ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hB₁_zero.add hmk_lim)
  filter_upwards [hk_top.eventually_ge_atTop 2,
    eventually_mul_le_of_div_tendsto_zero (by norm_num : 0 < 2) hkn_zero,
    htn_top.eventually_ge_atTop (2 * max (max T_p T_A) (max T_Q T_div))] with n hk2 h2k htn_ge
  have hkn_lt : k n < n := by omega
  have hm_pos : 0 < m n := by dsimp [m]; omega
  let t_n : ℝ := (n : ℝ) / (k n : ℝ)
  have htn_pos : 0 < t_n := div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have ht_Tp : T_p ≤ t_n / 2 := by
    have := le_max_left T_p T_A |>.trans (le_max_left _ (max T_Q T_div)); linarith
  have ht_TA : T_A ≤ t_n / 2 := by
    have := le_max_right T_p T_A |>.trans (le_max_left _ (max T_Q T_div)); linarith
  have ht_TQ : T_Q ≤ t_n := by
    have := le_max_left T_Q T_div |>.trans (le_max_right (max T_p T_A) _); linarith [hTp_gt1]
  have ht_Tdiv : T_div ≤ t_n := by
    have := le_max_right T_Q T_div |>.trans (le_max_right (max T_p T_A) _); linarith [hTp_gt1]
  have hTA_tn : T_A ≤ t_n := by linarith [hTp_gt1]
  have hUt_pos : 0 < tailQuantile μ t_n := (hTA_prop t_n hTA_tn).1
  let B₁ : Set ((Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :=
    {p | ¬ (0 < k n ∧ k n ≤ n ∧
      (if _ : 0 < k n ∧ k n ≤ n then
        Real.exp (thrSum (m n) n p.2) / t_n
      else 0) ∈ Icc (1 / 2 : ℝ) 2)}
  let avg (u : Fin (m n) → ℝ) : ℝ := (m n : ℝ)⁻¹ * ∑ j : Fin (m n), g_bd (u j)
  let B₂ : Set ((Fin (m n) → ℝ) × (Fin (n - m n) → ℝ)) :=
    {p | ε ≤ 2 * K₀ * √(k n : ℝ) * |A t_n| * avg p.1}
  have hB₂_le : (Q n).real B₂ ≤ (2 * K₀ * √(k n : ℝ) * |A t_n|) * C_bd / ε := by
    let Punif := Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1
    have hpre : B₂ = Prod.fst ⁻¹' {u : Fin (m n) → ℝ |
        ε ≤ (2 * K₀ * √(k n : ℝ) * |A t_n|) * avg u} := by
      ext p; simp only [B₂, Set.mem_preimage, Set.mem_ofPred_eq, mul_assoc]
    have hmeas_E : NullMeasurableSet {u : Fin (m n) → ℝ |
        ε ≤ (2 * K₀ * √(k n : ℝ) * |A t_n|) * avg u} Punif := by
      refine (measurableSet_le measurable_const (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ ?_)))).nullMeasurableSet
      have hm0 : Measurable g_bd :=
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (measurable_id.pow_const _) measurable_const).add
          (continuous_abs.measurable.comp (measurable_pwmG0 γ))
      exact hm0.comp (measurable_pi_apply j)
    rw [hpre, (measurePreserving_fst (μ := Punif) (ν := Measure.pi fun _ : Fin (n - m n) ↦
      expMeasure 1)).measureReal_preimage hmeas_E]
    have hsum_int : ∀ j : Fin (m n),
        Integrable (fun a : Fin (m n) → ℝ ↦ g_bd (a j)) Punif := fun j ↦ by
      simpa [Function.comp_def] using
        (measurePreserving_eval _ j).integrable_comp_of_integrable hg_int
    have havg_int : Integrable avg Punif :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hsum_int j).const_mul _
    have havg_eq : ∫ u, avg u ∂Punif = C_bd := by
      simp only [avg, integral_const_mul]
      rw [integral_finsetSum Finset.univ fun j _ ↦ hsum_int j]
      have hterm : ∀ j : Fin (m n), ∫ a : Fin (m n) → ℝ, g_bd (a j) ∂Punif = C_bd := fun j ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin (m n) ↦ uniformMeasure 0 1) j
        exact (integral_map hmp.measurable.aemeasurable
          (hmp.map_eq ▸ hg_int.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hm_pos).ne', one_mul]
    have hg_nn : ∀ u : Fin (m n) → ℝ, 0 ≤ avg u := fun u ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (by split_ifs <;> positivity) (abs_nonneg _))
    refine (le_div_iff₀' hε).mpr ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Punif)
      (f := fun u ↦ (2 * K₀ * √(k n : ℝ) * |A t_n|) * avg u)
      (Eventually.of_forall fun u ↦ mul_nonneg (by positivity) (hg_nn u))
      (havg_int.const_mul _) ε
    rwa [integral_const_mul, havg_eq] at hmk
  have hae_unif : ∀ᵐ p : (Fin (m n) → ℝ) × (Fin (n - m n) → ℝ) ∂Q n,
      ∀ i : Fin (m n), TauCeti.orderStatistic i p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hae_u : ∀ᵐ u : Fin (m n) → ℝ ∂(Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1),
        ∀ j : Fin (m n), u j ∈ Set.Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun j ↦
      (measurePreserving_eval _ j).quasiMeasurePreserving.ae <| by
        have hioc := ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)
        have hne1 : ∀ᵐ x : ℝ ∂uniformMeasure 0 1, x ≠ 1 := by
          rw [ae_iff]; simp [uniformMeasure_eq_smul]
        exact (hioc.and hne1).mono fun x ⟨hx, h1⟩ ↦ ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
    have hq := (measurePreserving_fst (μ := Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1)
      (ν := Measure.pi fun _ : Fin (n - m n) ↦ expMeasure 1)).quasiMeasurePreserving.ae hae_u
    exact hq.mono fun p hp i ↦ by rw [TauCeti.orderStatistic_def]; exact hp (Tuple.sort p.1 i)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le B₁ B₂).trans (add_le_add le_rfl hB₂_le))
  filter_upwards [hae_unif] with p hu_ioo hp
  by_contra hnot; simp only [Set.mem_union, not_or] at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  have hT_mem : Real.exp (thrSum (m n) n p.2) / t_n ∈ Icc (1 / 2 : ℝ) 2 := by
    rcases not_not.mp hnot1 with ⟨h1, h2, h3⟩
    rwa [dite_eq_left ⟨h1, h2⟩] at h3
  let T_n : ℝ := Real.exp (thrSum (m n) n p.2)
  have hTn_ge_Tp : T_p ≤ T_n := by
    have h := hT_mem.1; rw [le_div_iff₀ htn_pos] at h; linarith
  have hTn_ge_TA : T_A ≤ T_n := by
    have h := hT_mem.1; rw [le_div_iff₀ htn_pos] at h; linarith
  have hAT_le : |A T_n| ≤ (2 ^ (-ρ) + 1) * |A t_n| := by
    rw [show T_n = (T_n / t_n) * t_n by field_simp [htn_pos.ne']]
    exact hA_mul t_n hTA_tn (T_n / t_n) hT_mem
  have hUT_ratio_bd : |tailQuantile μ T_n / tailQuantile μ t_n| ≤ 2 ^ γ + 1 := by
    have h1 := hT_div t_n ht_Tdiv (T_n / t_n) hT_mem
    rw [show (T_n / t_n) * t_n = T_n by field_simp [htn_pos.ne'], Real.dist_eq, abs_sub_comm] at h1
    have hrpow : |(T_n / t_n) ^ γ| ≤ 2 ^ γ := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith [hT_mem.1]) γ)]
      exact Real.rpow_le_rpow (by linarith [hT_mem.1]) hT_mem.2 hγ0.le
    linarith [abs_sub_abs_le_abs_sub (tailQuantile μ T_n / tailQuantile μ t_n) ((T_n / t_n) ^ γ)]
  have hUT_diff_bd : |tailQuantile μ T_n / tailQuantile μ t_n - (T_n / t_n) ^ γ| ≤ M * |A t_n| := by
    have hdist := hT_Q t_n ht_TQ (T_n / t_n) hT_mem
    rw [show t_n * (T_n / t_n) = T_n by field_simp [htn_pos.ne'], Real.dist_eq,
      abs_sub_comm] at hdist
    have hQ_bd : |Q_lim (T_n / t_n)| ≤ max M_Q 1 :=
      (hM_Q (Set.mem_image_of_mem _ hT_mem)).trans (le_max_left _ _)
    have hdiv_le : |(tailQuantile μ T_n / tailQuantile μ t_n - (T_n / t_n) ^ γ) / A t_n| ≤ M := by
      linarith [abs_sub_abs_le_abs_sub
        ((tailQuantile μ T_n / tailQuantile μ t_n - (T_n / t_n) ^ γ) / A t_n) (Q_lim (T_n / t_n))]
    rw [abs_div] at hdiv_le
    exact (div_le_iff₀ (abs_pos.mpr (hTA_prop t_n hTA_tn).2)).mp hdiv_le
  have hterm_bd (i : Fin (m n)) :
      |(tailQuantile μ (T_n * (TauCeti.orderStatistic i p.1)⁻¹) - tailQuantile μ T_n) /
          (γ * tailQuantile μ t_n) -
        (T_n / t_n) ^ γ * pwmG0 γ (TauCeti.orderStatistic i p.1)| ≤
        K₀ * |A t_n| * g_bd (TauCeti.orderStatistic i p.1) := by
    let u_i := TauCeti.orderStatistic i p.1
    have hu_pos : 0 < u_i := (hu_ioo i).1
    have hu_lt1 : u_i < 1 := (hu_ioo i).2
    let x_i := u_i⁻¹
    have hx_ge1 : 1 ≤ x_i := (one_le_inv₀ hu_pos).mpr hu_lt1.le
    have hx_rpow : x_i ^ γ = u_i ^ (-γ) := by
      rw [Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le]
    have hg0_eq : pwmG0 γ u_i = (x_i ^ γ - 1) / γ := by
      rw [pwmG0_apply, ite_eq_left hu_pos, hx_rpow]
    have hUT_pos : 0 < tailQuantile μ T_n := (hTA_prop T_n hTn_ge_TA).1
    have hsplit : (tailQuantile μ (T_n * x_i) - tailQuantile μ T_n) / (γ * tailQuantile μ t_n) -
          (T_n / t_n) ^ γ * ((x_i ^ γ - 1) / γ) =
        (tailQuantile μ T_n / tailQuantile μ t_n) *
          ((tailQuantile μ (T_n * x_i) / tailQuantile μ T_n - x_i ^ γ) / γ) +
        (tailQuantile μ T_n / tailQuantile μ t_n - (T_n / t_n) ^ γ) * ((x_i ^ γ - 1) / γ) := by
      field_simp [hγ0.ne', hUt_pos.ne', hUT_pos.ne']; ring
    rw [hg0_eq, hsplit]
    have hp1 : |(tailQuantile μ T_n / tailQuantile μ t_n) *
          ((tailQuantile μ (T_n * x_i) / tailQuantile μ T_n - x_i ^ γ) / γ)| ≤
        (2 ^ γ + 1) * γ⁻¹ * C_p * (2 ^ (-ρ) + 1) * |A t_n| * (u_i ^ (-(γ + δ))) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos hγ0]
      have hpot := h_potter T_n hTn_ge_Tp x_i hx_ge1
      have hxp : x_i ^ (γ + δ) = u_i ^ (-(γ + δ)) := by
        rw [Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le]
      rw [hxp] at hpot
      calc |tailQuantile μ T_n| / |tailQuantile μ t_n| *
            (|tailQuantile μ (T_n * x_i) / tailQuantile μ T_n - x_i ^ γ| / γ)
          ≤ (2 ^ γ + 1) * ((C_p * ((2 ^ (-ρ) + 1) * |A t_n|) * u_i ^ (-(γ + δ))) / γ) := by
            rw [← abs_div]
            exact mul_le_mul hUT_ratio_bd (div_le_div_of_nonneg_right (hpot.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAT_le hCp_pos.le)
                (Real.rpow_nonneg hu_pos.le _))) hγ0.le) (by positivity) (by positivity)
        _ = (2 ^ γ + 1) * γ⁻¹ * C_p * (2 ^ (-ρ) + 1) * |A t_n| * u_i ^ (-(γ + δ)) := by ring
    have hp2 : |(tailQuantile μ T_n / tailQuantile μ t_n - (T_n / t_n) ^ γ) *
          ((x_i ^ γ - 1) / γ)| ≤ M * |A t_n| * |pwmG0 γ u_i| := by
      rw [abs_mul, ← hg0_eq]
      exact mul_le_mul_of_nonneg_right hUT_diff_bd (abs_nonneg _)
    have hgu_le1 : u_i ^ (-(γ + δ)) ≤ g_bd u_i := by
      simp only [g_bd, hu_pos, ↓reduceIte]; exact le_add_of_nonneg_right (abs_nonneg _)
    have hgu_le2 : |pwmG0 γ u_i| ≤ g_bd u_i := by
      simp only [g_bd, hu_pos, ↓reduceIte]; exact le_add_of_nonneg_left (by positivity)
    refine (abs_add_le _ _).trans ?_
    calc |_ * _| + |_ * _|
        ≤ (2 ^ γ + 1) * γ⁻¹ * C_p * (2 ^ (-ρ) + 1) * |A t_n| * g_bd u_i +
            M * |A t_n| * g_bd u_i :=
          add_le_add (hp1.trans (mul_le_mul_of_nonneg_left hgu_le1 (by positivity)))
            (hp2.trans (mul_le_mul_of_nonneg_left hgu_le2 (by positivity)))
      _ = K₀ * |A t_n| * g_bd u_i := by dsimp [K₀]; ring
  have hcoord_bd (q : ℕ) :
      √(k n : ℝ) * |pwmUnifExpStat μ q n (k n) (γ * tailQuantile μ t_n)
          (fun i ↦ TauCeti.orderStatistic i p.1) p.2 -
          (T_n / t_n) ^ γ *
            ((m n : ℝ)⁻¹ * ∑ i : Fin (m n),
              (((i.val + 1 : ℕ) : ℝ) / (m n : ℝ)) ^ (q - 1) *
                pwmG0 γ (TauCeti.orderStatistic i p.1))| ≤
        K₀ * √(k n : ℝ) * |A t_n| * avg p.1 := by
    have hpair : 1 < k n ∧ k n < n := ⟨hk2, hkn_lt⟩
    rw [pwmUnifExpStat, ite_eq_left hpair]
    change √(k n : ℝ) * |(m n : ℝ)⁻¹ * ∑ i : Fin (m n), _ -
        (T_n / t_n) ^ γ * ((m n : ℝ)⁻¹ * ∑ i : Fin (m n), _)| ≤ _
    rw [mul_left_comm ((T_n / t_n) ^ γ) ((m n : ℝ)⁻¹), ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_bd : |∑ i : Fin (m n), ((((i.val + 1 : ℕ) : ℝ) / (m n : ℝ)) ^ (q - 1) *
          ((tailQuantile μ (T_n * (TauCeti.orderStatistic i p.1)⁻¹) - tailQuantile μ T_n) /
            (γ * tailQuantile μ t_n)) -
          (T_n / t_n) ^ γ * ((((i.val + 1 : ℕ) : ℝ) / (m n : ℝ)) ^ (q - 1) *
            pwmG0 γ (TauCeti.orderStatistic i p.1)))| ≤
        K₀ * |A t_n| * ∑ i : Fin (m n), g_bd (TauCeti.orderStatistic i p.1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm)
      rw [show ((((i.val + 1 : ℕ) : ℝ) / (m n : ℝ)) ^ (q - 1) * _) - _ =
          (((i.val + 1 : ℕ) : ℝ) / (m n : ℝ)) ^ (q - 1) *
            ((tailQuantile μ (T_n * (TauCeti.orderStatistic i p.1)⁻¹) - tailQuantile μ T_n) /
              (γ * tailQuantile μ t_n) -
              (T_n / t_n) ^ γ * pwmG0 γ (TauCeti.orderStatistic i p.1)) by ring, abs_mul]
      have hw_le1 : |(((i.val + 1 : ℕ) : ℝ) / (m n : ℝ)) ^ (q - 1)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity)
          ((div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (by exact_mod_cast i.isLt))
      exact (mul_le_mul hw_le1 (hterm_bd i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hperm_eq : ∑ i : Fin (m n), g_bd (TauCeti.orderStatistic i p.1) =
        ∑ j : Fin (m n), g_bd (p.1 j) := by
      simp only [TauCeti.orderStatistic_def]
      exact Equiv.sum_comp (Tuple.sort p.1) fun j ↦ g_bd (p.1 j)
    rw [hperm_eq] at hsum_bd
    calc √(k n : ℝ) * ((m n : ℝ)⁻¹ * |_|)
        ≤ √(k n : ℝ) * ((m n : ℝ)⁻¹ * (K₀ * |A t_n| * ∑ j : Fin (m n), g_bd (p.1 j))) := by gcongr
      _ = K₀ * √(k n : ℝ) * |A t_n| * avg p.1 := by dsimp [avg]; ring
  have hc1 := hcoord_bd 1
  have hc2 := hcoord_bd 2
  simp only [Nat.sub_self, pow_zero, one_mul, ← pwmI1Ord_apply] at hc1
  simp only [Nat.reduceSub, pow_one, ← pwmI2Ord_apply] at hc2
  have hdist_le : dist (pwmUnifExpVec α μ k n p)
      (WithLp.toLp 2 ![√(k n : ℝ) * ((T_n / t_n) ^ γ * pwmI1Ord γ (m n) p.1 - (1 - γ)⁻¹),
        √(k n : ℝ) * ((T_n / t_n) ^ γ * pwmI2Ord γ (m n) p.1 - (2 * (2 - γ))⁻¹)]) ≤
      2 * K₀ * √(k n : ℝ) * |A t_n| * avg p.1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hdiff1 : (pwmUnifExpVec α μ k n p 0) -
        (√(k n : ℝ) * ((T_n / t_n) ^ γ * pwmI1Ord γ (m n) p.1 - (1 - γ)⁻¹)) =
        √(k n : ℝ) * (pwmUnifExpStat μ 1 n (k n) (γ * tailQuantile μ t_n)
          (fun i ↦ TauCeti.orderStatistic i p.1) p.2 -
          (T_n / t_n) ^ γ * pwmI1Ord γ (m n) p.1) := by
      simp only [pwmUnifExpVec, Matrix.cons_val_zero, γ, t_n]; ring
    have hdiff2 : (pwmUnifExpVec α μ k n p 1) -
        (√(k n : ℝ) * ((T_n / t_n) ^ γ * pwmI2Ord γ (m n) p.1 - (2 * (2 - γ))⁻¹)) =
        √(k n : ℝ) * (pwmUnifExpStat μ 2 n (k n) (γ * tailQuantile μ t_n)
          (fun i ↦ TauCeti.orderStatistic i p.1) p.2 -
          (T_n / t_n) ^ γ * pwmI2Ord γ (m n) p.1) := by
      simp only [pwmUnifExpVec, Matrix.cons_val_one, Matrix.cons_val_zero, γ, t_n]; ring
    set d₁ := dist (pwmUnifExpVec α μ k n p 0)
      (√(k n : ℝ) * ((T_n / t_n) ^ γ * pwmI1Ord γ (m n) p.1 - (1 - γ)⁻¹))
    set d₂ := dist (pwmUnifExpVec α μ k n p 1)
      (√(k n : ℝ) * ((T_n / t_n) ^ γ * pwmI2Ord γ (m n) p.1 - (2 * (2 - γ))⁻¹))
    have hd1 : d₁ ≤ K₀ * √(k n : ℝ) * |A t_n| * avg p.1 := by
      dsimp only [d₁]; rw [Real.dist_eq, hdiff1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hc1
    have hd2 : d₂ ≤ K₀ * √(k n : ℝ) * |A t_n| * avg p.1 := by
      dsimp only [d₂]; rw [Real.dist_eq, hdiff2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hc2
    have hsq : d₁ ^ 2 + d₂ ^ 2 ≤ (d₁ + d₂) ^ 2 := by
      rw [add_sq]; linarith [mul_nonneg (dist_nonneg : 0 ≤ d₁) (dist_nonneg : 0 ≤ d₂)]
    have hsum_le : d₁ + d₂ ≤ 2 * K₀ * √(k n : ℝ) * |A t_n| * avg p.1 := by linarith
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, d₁, d₂] using
      (Real.sqrt_le_sqrt hsq).trans ((Real.sqrt_sq (by positivity)).trans_le hsum_le)
  exact hnot2 (hp.trans hdist_le)

/-- **Bivariate asymptotic normality of weight PWMs (`\eqref{eq:pwms:norm}`)**: under second-order
regular variation (`\eqref{eq:2rv}`) of `U` with `α > 2`, `k(n) → ∞`, `k(n) / n → 0`, and
`k(n) A(n / k(n)) → 0`, the centered and `a(n / k(n)) = α⁻¹ U(n / k(n))`-normalized bivariate
weight-based PWM vector converges in distribution to `multivariateGaussian 0 (pwmCovMatrix α⁻¹)`. -/
theorem tendstoInDistribution_weightPwm {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α ρ : ℝ} {A : ℝ → ℝ}
    (hα2 : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (w : Fin n → ℝ) ↦
        let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
        WithLp.toLp 2
          ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) w / a_n - (1 - α⁻¹)⁻¹),
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) w / a_n - (2 * (2 - α⁻¹))⁻¹)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) := by
  let h_exp := isProbabilityMeasure_expMeasure one_pos
  have hγ0 : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have hγ : α⁻¹ < 1 / 2 := (inv_lt_inv₀ (by linarith) two_pos).mpr hα2 |>.trans_eq (one_div 2).symm
  have hQ_clt := tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_delta3_scaled h_exp hγ0 hγ hk_top hkn_zero)
    (fun n ↦ (measurable_pwmUnifExpVec α μ k n).aemeasurable)
    (fun _ hε ↦ tendsto_prob_pwm_rem h_exp hα2 hrv h2rv hk_top hkn_zero hkA hε)
  have hdm (n : ℕ) : Measurable (decreasingOrderStat n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decreasingOrderStat n i
  refine ⟨fun n ↦ ((measurable_pwmVec α μ k n).comp (hdm n)).aemeasurable, aemeasurable_id, ?_⟩
  refine hQ_clt.tendsto.congr'
    ((hk_top.eventually_ge_atTop 2).and (eventually_mul_le_of_div_tendsto_zero (c := 2)
      (by norm_num) hkn_zero) |>.mono fun n ⟨hk2, h2k⟩ ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.pi fun _ : Fin (k n - 1) ↦ uniformMeasure 0 1).prod
      (Measure.pi fun _ : Fin (n - (k n - 1)) ↦ expMeasure 1)).map (pwmUnifExpVec α μ k n) =
    (Measure.pi fun _ : Fin n ↦ μ).map (fun w ↦ pwmVec α μ k n (decreasingOrderStat n w))
  exact (map_pwmVec_eq_pwmUnifExpVec h_exp hpos hcont α k hk2 (by omega)).symm

end WeightPWMCLT

end Papers.arxiv_2410_22703
