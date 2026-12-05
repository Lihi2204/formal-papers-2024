module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08714.EJP
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_08714.EJPBranch
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Intensity Lemma and Stationary Distribution of `(EJP)` (Section 5.2)

This module proves Lemma `lem:intensity` and Theorem `thm:ejp-stationary` (`main.tex`, lines
266–272 and 684–748) by telescoping the branchwise intensity contributions from `EJPBranch`.

## Main results

* `lem_intensity`: for every `i : Fin n`, `ejpIntensityMeasure σ i = (n : ℝ≥0∞)⁻¹ • π`
  (`main.tex`, Lemma `lem:intensity`, line 685).
* `thm_ejp_stationary`: `ejpStepMeasure σ (ejpStationaryMeasure σ) = ejpStationaryMeasure σ`
  (`main.tex`, Theorem `thm:ejp-stationary`, line 267).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-- **Lemma `lem:intensity`** (`main.tex`, lines 684–687):
Under `(☆)`, for every ball index `i : Fin n`, the transitional-state intensity measure
`ejpIntensityMeasure σ i` equals `(1 / n) • ejpStationaryMeasure σ` (equivalently, its Lebesgue
density is `η(d, i) = (1 / n) · f_π(d)`). -/
theorem lem_intensity {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ) (i : Fin n) :
    ejpIntensityMeasure σ i = (n : ℝ≥0∞)⁻¹ • ejpStationaryMeasure σ := by
  classical
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (ejpStationaryMeasure σ) :=
    isProbabilityMeasure_ejpStationaryMeasure hσ
  ext A hA
  rw [ejpIntensityMeasure_apply σ i hA, smul_apply, smul_eq_mul]
  have hind_eq : ∀ (d₀ : EJPState n) (i₀ : Fin n) (s : ℝ),
      Set.indicator {s : ℝ | billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A}
        (fun _ => (1 : ℝ≥0∞)) s =
      if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0 := by
    intro d₀ i₀ s
    simp only [Set.indicator, Set.mem_ofPred_eq]
  simp_rw [hind_eq]
  -- Expand the product integral `(π × (σ × Exp(1)))` via Tonelli
  have hmeas_b : Measurable (fun p : (EJPState n × Fin n × ℝ) × ℝ =>
      if billiardActive p.1.1 p.1.2.1 p.2 = i ∧ ejpGapStep p.1.1 p.1.2.1 p.2 ∈ A then
        (1 : ℝ≥0∞) else 0) := by
    have hact_m : MeasurableSet {p : (EJPState n × Fin n × ℝ) × ℝ |
        billiardActive p.1.1 p.1.2.1 p.2 = i} := by
      have hset : {p : (EJPState n × Fin n × ℝ) × ℝ | billiardActive p.1.1 p.1.2.1 p.2 = i} =
          ⋃ i₀ : Fin n, ({p : (EJPState n × Fin n × ℝ) × ℝ | p.1.2.1 = i₀} ∩
            ((fun p : (EJPState n × Fin n × ℝ) × ℝ => (p.1.1, p.2)) ⁻¹'
              {q : EJPState n × ℝ | billiardActive q.1 i₀ q.2 = i})) := by
        ext p; simp
      rw [hset]
      exact MeasurableSet.iUnion fun i₀ =>
        (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
          measurable_const).inter
        ((measurableSet_billiardActive_eq i₀ i).preimage
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hstep_m : Measurable (fun p : (EJPState n × Fin n × ℝ) × ℝ =>
        ejpGapStep p.1.1 p.1.2.1 p.2) :=
      (measurable_ejpGapStep n).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    exact Measurable.ite (hact_m.inter (hstep_m hA)) measurable_const measurable_const
  have hmeas_z : Measurable (fun z : EJPState n × Fin n × ℝ =>
      ∫⁻ s in Ico (0 : ℝ) z.2.2,
        (if billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
        ∂volume) := by
    have hrew : (fun z : EJPState n × Fin n × ℝ =>
        ∫⁻ s in Ico (0 : ℝ) z.2.2,
          (if billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
          ∂volume) =
        fun z => ∫⁻ s, (if 0 ≤ s ∧ s < z.2.2 then
          (if billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
          else 0) ∂volume := by
      funext z
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun s => ?_
      by_cases h : 0 ≤ s ∧ s < z.2.2 <;> simp [h]
    rw [hrew]
    exact Measurable.lintegral_prod_right
      (Measurable.ite
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
        hmeas_b measurable_const)
  rw [lintegral_prod _ hmeas_z.aemeasurable]
  have hinner_prod : ∀ d₀ : EJPState n,
      (∫⁻ p : Fin n × ℝ, (∫⁻ s in Ico (0 : ℝ) p.2,
          (if billiardActive d₀ p.1 s = i ∧ ejpGapStep d₀ p.1 s ∈ A then (1 : ℝ≥0∞) else 0)
          ∂volume) ∂(σ.toMeasure.prod (expMeasure 1))) =
        ∑ i₀ : Fin n, σ i₀ * ∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume := by
    intro d₀
    have hmz : Measurable (fun p : Fin n × ℝ => ∫⁻ s in Ico (0 : ℝ) p.2,
        (if billiardActive d₀ p.1 s = i ∧ ejpGapStep d₀ p.1 s ∈ A then (1 : ℝ≥0∞) else 0)
        ∂volume) := hmeas_z.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmz.aemeasurable, lintegral_fintype]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i₀), mul_comm]
    congr 1
    have hF_m : Measurable (fun s : ℝ =>
        if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite
        (((measurableSet_billiardActive_eq i₀ i).preimage
            (measurable_const.prodMk measurable_id)).inter
          (((measurable_ejpGapStep_fixed i₀).comp (measurable_const.prodMk measurable_id)) hA))
        measurable_const measurable_const
    exact lintegral_Ico_expMeasure_one hF_m
  simp_rw [hinner_prod]
  have hterm_m : ∀ i₀ : Fin n, Measurable (fun x : EJPState n =>
      σ i₀ * ∫⁻ s in Ioi (0 : ℝ),
        (if billiardActive x i₀ s = i ∧ ejpGapStep x i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (Real.exp (-s)) ∂volume) := fun i₀ =>
    measurable_const.mul (Measurable.lintegral_prod_right
      ((Measurable.ite ((measurableSet_billiardActive_eq i₀ i).inter
        ((measurable_ejpGapStep_fixed i₀) hA)) measurable_const measurable_const).mul
        ((Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.comp measurable_snd)))
  rw [lintegral_finsetSum _ fun i₀ _ => hterm_m i₀]
  have hpull_σ : ∀ i₀ : Fin n,
      (∫⁻ d₀, σ i₀ * ∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ)) =
        σ i₀ * ∫⁻ d₀, ∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ) := fun i₀ =>
    lintegral_const_mul' _ _ (PMF.apply_ne_top σ i₀)
  simp_rw [hpull_σ]
  -- Drop terms `i₀ > i` (impossible for `d₀ ∈ Pos` and `s > 0`)
  have hzero_gt : ∀ i₀ : Fin n, i.1 < i₀.1 →
      σ i₀ * ∫⁻ d₀, ∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ) = 0 := by
    intro i₀ hgt
    have hae_pos : ∀ᵐ d₀ ∂(ejpStationaryMeasure σ), ∀ j : Fin (n - 1), 0 < d₀ j := by
      rw [ejpStationaryMeasure_eq]
      rw [ae_all_iff]
      intro j
      have heval : MeasurePreserving (Function.eval j)
          (Measure.pi fun k : Fin (n - 1) => expMeasure (ejpRate σ k))
          (expMeasure (ejpRate σ j)) := by
        have : ∀ k : Fin (n - 1), IsProbabilityMeasure (expMeasure (ejpRate σ k)) := fun k =>
          isProbabilityMeasure_expMeasure (ejpRate_pos hσ k)
        exact measurePreserving_eval _ j
      exact heval.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure _)
    have hzero : ∫⁻ d₀, ∫⁻ s in Ioi (0 : ℝ),
        (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ) = 0 := by
      rw [lintegral_eq_zero_iff' (Measurable.lintegral_prod_right
        ((Measurable.ite ((measurableSet_billiardActive_eq i₀ i).inter
          ((measurable_ejpGapStep_fixed i₀) hA)) measurable_const measurable_const).mul
          ((Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.comp
            measurable_snd))).aemeasurable]
      filter_upwards [hae_pos] with d₀ hd₀
      refine setLIntegral_eq_zero measurableSet_Ioi fun s hs => ?_
      have hne : billiardActive d₀ i₀ s ≠ i := fun hact => by
        have hle := ((billiardActive_eq_iff hd₀ i₀ i (le_of_lt hs)).mp hact).1
        omega
      simp [hne]
    rw [hzero, mul_zero]
  have hsum_le :
      (∑ i₀ : Fin n, σ i₀ * ∫⁻ d₀, ∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ)) =
        ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin n => i₀.1 ≤ i.1),
          σ i₀ * ∫⁻ d₀, ∫⁻ s in Ioi (0 : ℝ),
            (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i₀ _ hi₀ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi₀
    exact hzero_gt i₀ hi₀
  rw [hsum_le]
  have hbranches :
      (∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin n => i₀.1 ≤ i.1),
          σ i₀ * ∫⁻ d₀, ∫⁻ s in Ioi (0 : ℝ),
            (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-s)) ∂volume ∂(ejpStationaryMeasure σ)) =
        ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin n => i₀.1 ≤ i.1),
          ∫⁻ d in A,
            (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
              (if h0 : 0 < i₀.1 then
                ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
              else 1) *
              ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
                (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) ∂volume :=
    Finset.sum_congr rfl fun i₀ hi₀ => by
      have hbr := intensity_branch_eq hσ i₀ i (Finset.mem_filter.mp hi₀).2 hA
      simpa [hind_eq] using hbr
  rw [hbranches, ← lintegral_finsetSum _ fun i₀ _ => by
    refine (((measurable_const.mul
      (measurable_ejpDensity σ)).mul ?_).mul ?_)
    · split_ifs
      · exact (measurable_const.sub ((Real.continuous_exp.comp (continuous_neg.comp
          (continuous_const.mul continuous_id))).measurable.comp
            (measurable_pi_apply _))).ennreal_ofReal
      · exact measurable_const
    · exact (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.comp
        (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k))]
  -- Telescope the finite sum over `i₀ ≤ i` for each `d` with `ejpDensity σ d ≠ 0` (i.e. `d ≥ 0`)
  rw [ejpStationaryMeasure_eq_withDensity hσ, withDensity_apply _ hA,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr
      (by have := i.2; omega)))]
  refine setLIntegral_congr_fun hA fun d _ => ?_
  by_cases hd_nn : ∀ j : Fin (n - 1), 0 ≤ d j
  · -- Telescope `∑_{m=0}^{i.1} ... = 1`
    let P : ℕ → ℝ := fun m => Real.exp (- ∑ k ∈ Finset.univ.filter
      (fun k : Fin (n - 1) => m ≤ k.1 ∧ k.1 < i.1),
      (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)
    have hP_pos : ∀ m, 0 < P m := fun _ => Real.exp_pos _
    have hP_step : ∀ m (hm : m < i.1),
        (1 - Real.exp (-((n : ℝ) * (σ ⟨m + 1, by omega⟩).toReal * d ⟨m, by omega⟩))) * P (m + 1) =
          P (m + 1) - P m := by
      intro m hm
      have hsum_step :
          (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => m ≤ k.1 ∧ k.1 < i.1),
            (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k) =
          (n : ℝ) * (σ ⟨m + 1, by omega⟩).toReal * d ⟨m, by omega⟩ +
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => m + 1 ≤ k.1 ∧ k.1 < i.1),
              (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k := by
        have hfs : (Finset.univ.filter fun k : Fin (n - 1) => m ≤ k.1 ∧ k.1 < i.1) =
            insert ⟨m, by omega⟩
              (Finset.univ.filter fun k : Fin (n - 1) => m + 1 ≤ k.1 ∧ k.1 < i.1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨m, by omega⟩ : Fin (n - 1)) ∉
            Finset.univ.filter (fun k : Fin (n - 1) => m + 1 ≤ k.1 ∧ k.1 < i.1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfs, Finset.sum_insert hnot]
      have hPm : P m = Real.exp (-((n : ℝ) * (σ ⟨m + 1, by omega⟩).toReal * d ⟨m, by omega⟩)) *
          P (m + 1) := by
        dsimp only [P]; rw [hsum_step, neg_add, Real.exp_add]
      rw [hPm]; ring
    have hfactor :
        (∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin n => i₀.1 ≤ i.1),
            (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
              (if h0 : 0 < i₀.1 then
                ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
              else 1) *
              ENNReal.ofReal (P i₀.1)) =
        (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
          ∑ m ∈ Finset.range (i.1 + 1),
            (if h0 : 0 < m ∧ m < n then
              ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ ⟨m, h0.2⟩).toReal *
                d ⟨m - 1, by omega⟩)))
            else 1) * ENNReal.ofReal (P m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i₀ _ => i₀.1) ?_ ?_ ?_ ?_
      · intro i₀ hi₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hmlt : m < i.1 + 1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
      · intro i₀ _
        by_cases h0 : 0 < i₀.1
        · have h0' : 0 < i₀.1 ∧ i₀.1 < n := ⟨h0, i₀.2⟩
          rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h0')]
          have h1 : (⟨i₀.1, h0'.2⟩ : Fin n) = i₀ := Fin.ext rfl
          rw [h1]; ring
        · have h0' : ¬ (0 < i₀.1 ∧ i₀.1 < n) := fun h => h0 h.1
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0')]
          ring
    change (∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin n => i₀.1 ≤ i.1),
        (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
          (if h0 : 0 < i₀.1 then
            ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
          else 1) * ENNReal.ofReal (P i₀.1)) = _
    rw [hfactor]
    have htelesc : ∀ r : ℕ, r ≤ i.1 →
        ∑ m ∈ Finset.range (r + 1),
            (if h0 : 0 < m ∧ m < n then
              ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ ⟨m, h0.2⟩).toReal *
                d ⟨m - 1, by omega⟩)))
            else 1) * ENNReal.ofReal (P m) =
          ENNReal.ofReal (P r) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Finset.sum_range_succ, ih (by omega)]
        have hpos_r : 0 < r + 1 ∧ r + 1 < n := ⟨Nat.succ_pos r, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hpos_r)]
        have h1sub_nn : 0 ≤
          1 - Real.exp (-((n : ℝ) * (σ ⟨r + 1, by omega⟩).toReal * d ⟨r, by omega⟩)) := by
          have harg : 0 ≤ (n : ℝ) * (σ ⟨r + 1, by omega⟩).toReal * d ⟨r, by omega⟩ :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (hd_nn _)
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
        have hsub_r : (⟨r + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨r, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hsub_r, ← ENNReal.ofReal_mul h1sub_nn, hP_step r (by omega),
          ← ENNReal.ofReal_add (le_of_lt (hP_pos r))
            (by rw [← hP_step r (by omega)]; exact mul_nonneg h1sub_nn (le_of_lt (hP_pos (r + 1))))]
        congr 1; ring
    rw [htelesc i.1 le_rfl]
    have hPi : P i.1 = 1 := by
      dsimp only [P]
      have hemp : (Finset.univ.filter fun k : Fin (n - 1) => i.1 ≤ k.1 ∧ k.1 < i.1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, neg_zero, Real.exp_zero]
    rw [hPi, ENNReal.ofReal_one, mul_one]
  · push Not at hd_nn
    obtain ⟨j, hj⟩ := hd_nn
    have h0 : ejpDensity σ d = 0 := by
      rw [ejpDensity_eq]; exact Finset.prod_eq_zero (Finset.mem_univ j) (exponentialPDF_of_neg hj)
    simp [h0]

/-- **Theorem `thm:ejp-stationary`** (`main.tex`, lines 266–272, 690–697):
Let `n ∈ ℕ` and let `σ` be a distribution on `Fin n` satisfying `(☆)`. Then
`ejpStationaryMeasure σ = ⨂_{i=0}^{n-2} Exp(n · σ_{≤ i+1} - (i + 1))` is a stationary
distribution for the gap dynamics of the Exponential-Jump Process `(EJP)`. -/
theorem thm_ejp_stationary {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    ejpStepMeasure σ (ejpStationaryMeasure σ) = ejpStationaryMeasure σ := by
  classical
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h1 : ∑ i : Fin 0, σ i = 1 := by simpa [tsum_fintype] using σ.tsum_coe
    simp at h1
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (ejpStationaryMeasure σ) :=
    isProbabilityMeasure_ejpStationaryMeasure hσ
  ext A hA
  -- Express `ejpStepMeasure σ π A` as `∑ i : Fin n, ejpIntensityMeasure σ i A`
  have hsum_int : ejpStepMeasure σ (ejpStationaryMeasure σ) A =
      ∑ i : Fin n, ejpIntensityMeasure σ i A := by
    rw [ejpStepMeasure_eq]
    rw [Measure.map_apply (measurable_ejpGapStep n) hA]
    -- Rewrite LHS as `∫⁻ (d₀, i₀, x), 1_{ejpGapStep d₀ i₀ x ∈ A}`
    have hLHS : ((ejpStationaryMeasure σ).prod (σ.toMeasure.prod (expMeasure 1)))
        ((fun z : EJPState n × Fin n × ℝ => ejpGapStep z.1 z.2.1 z.2.2) ⁻¹' A) =
        ∫⁻ z : EJPState n × Fin n × ℝ,
          (if ejpGapStep z.1 z.2.1 z.2.2 ∈ A then (1 : ℝ≥0∞) else 0)
          ∂((ejpStationaryMeasure σ).prod (σ.toMeasure.prod (expMeasure 1))) := by
      have hrew : (fun z : EJPState n × Fin n × ℝ =>
            if ejpGapStep z.1 z.2.1 z.2.2 ∈ A then (1 : ℝ≥0∞) else 0) =
          Set.indicator ((fun z : EJPState n × Fin n × ℝ => ejpGapStep z.1 z.2.1 z.2.2) ⁻¹' A)
            1 := by
        funext z; by_cases h : ejpGapStep z.1 z.2.1 z.2.2 ∈ A <;> simp [h]
      rw [hrew, lintegral_indicator_one ((measurable_ejpGapStep n) hA)]
    rw [hLHS]
    -- Apply `lintegral_Ico_expMeasure_one_eq_exp` in reverse!
    have hmeas_ind : Measurable (fun z : EJPState n × Fin n × ℝ =>
        if ejpGapStep z.1 z.2.1 z.2.2 ∈ A then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite ((measurable_ejpGapStep n) hA) measurable_const measurable_const
    have hmeas_ico : ∀ i : Fin n, Measurable (fun z : EJPState n × Fin n × ℝ =>
        ∫⁻ s in Ico (0 : ℝ) z.2.2,
          (if billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
          ∂volume) := by
      intro i
      have hact_m : MeasurableSet {p : (EJPState n × Fin n × ℝ) × ℝ |
          billiardActive p.1.1 p.1.2.1 p.2 = i} := by
        have hset : {p : (EJPState n × Fin n × ℝ) × ℝ | billiardActive p.1.1 p.1.2.1 p.2 = i} =
            ⋃ i₀ : Fin n, ({p : (EJPState n × Fin n × ℝ) × ℝ | p.1.2.1 = i₀} ∩
              ((fun p : (EJPState n × Fin n × ℝ) × ℝ => (p.1.1, p.2)) ⁻¹'
                {q : EJPState n × ℝ | billiardActive q.1 i₀ q.2 = i})) := by
          ext p; simp
        rw [hset]
        exact MeasurableSet.iUnion fun i₀ =>
          (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
            measurable_const).inter
          ((measurableSet_billiardActive_eq i₀ i).preimage
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have hstep_m : Measurable (fun p : (EJPState n × Fin n × ℝ) × ℝ =>
          ejpGapStep p.1.1 p.1.2.1 p.2) :=
        (measurable_ejpGapStep n).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
      have hrew : (fun z : EJPState n × Fin n × ℝ =>
          ∫⁻ s in Ico (0 : ℝ) z.2.2,
            (if billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
            ∂volume) =
          fun z => ∫⁻ s, (if 0 ≤ s ∧ s < z.2.2 then
            (if billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
            else 0) ∂volume := by
        funext z
        rw [← lintegral_indicator measurableSet_Ico]
        refine lintegral_congr fun s => ?_
        by_cases h : 0 ≤ s ∧ s < z.2.2 <;> simp [h]
      rw [hrew]
      exact Measurable.lintegral_prod_right
        (Measurable.ite
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))
          (Measurable.ite (hact_m.inter (hstep_m hA)) measurable_const measurable_const)
          measurable_const)
    have hpart : ∀ (d₀ : EJPState n) (i₀ : Fin n) (x : ℝ),
        (∑ i : Fin n, ∫⁻ s in Ico (0 : ℝ) x,
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0)
          ∂volume) =
        ∫⁻ s in Ico (0 : ℝ) x, (if ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) ∂volume := by
      intro d₀ i₀ x
      have hm_s : ∀ i : Fin n, Measurable (fun s : ℝ =>
          if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) :=
        fun i => Measurable.ite
          (((measurableSet_billiardActive_eq i₀ i).preimage
              (measurable_const.prodMk measurable_id)).inter
            (((measurable_ejpGapStep_fixed i₀).comp (measurable_const.prodMk measurable_id)) hA))
          measurable_const measurable_const
      rw [← lintegral_finsetSum _ fun i _ => hm_s i]
      refine setLIntegral_congr_fun measurableSet_Ico fun s _ => ?_
      rw [Finset.sum_eq_single (billiardActive d₀ i₀ s)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRHS_sum : (∑ i : Fin n, ejpIntensityMeasure σ i A) =
        ∫⁻ z : EJPState n × Fin n × ℝ,
          (∫⁻ s in Ico (0 : ℝ) z.2.2,
            (if ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0) ∂volume)
          ∂((ejpStationaryMeasure σ).prod (σ.toMeasure.prod (expMeasure 1))) := by
      have happly : ∀ i : Fin n, ejpIntensityMeasure σ i A =
          ∫⁻ z : EJPState n × Fin n × ℝ,
            (∫⁻ s in Ico (0 : ℝ) z.2.2,
              (if billiardActive z.1 z.2.1 s = i ∧
                ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
              ∂volume)
            ∂((ejpStationaryMeasure σ).prod (σ.toMeasure.prod (expMeasure 1))) := fun i => by
        rw [ejpIntensityMeasure_apply σ i hA]
        refine lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Ico fun s _ => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq]
      simp_rw [happly]
      rw [← lintegral_finsetSum _ fun i _ => hmeas_ico i]
      exact lintegral_congr fun z => hpart z.1 z.2.1 z.2.2
    have hmeas_rhs_z : Measurable (fun z : EJPState n × Fin n × ℝ =>
        ∫⁻ s in Ico (0 : ℝ) z.2.2,
          (if ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0) ∂volume) := by
      have hrew : (fun z : EJPState n × Fin n × ℝ =>
          ∫⁻ s in Ico (0 : ℝ) z.2.2,
            (if ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0) ∂volume) =
          fun z => ∑ i : Fin n, ∫⁻ s in Ico (0 : ℝ) z.2.2,
            (if billiardActive z.1 z.2.1 s = i ∧
              ejpGapStep z.1 z.2.1 s ∈ A then (1 : ℝ≥0∞) else 0)
            ∂volume := funext fun z => (hpart z.1 z.2.1 z.2.2).symm
      rw [hrew]
      exact Finset.measurable_sum _ fun i _ => hmeas_ico i
    rw [hRHS_sum, lintegral_prod _ hmeas_ind.aemeasurable,
      lintegral_prod _ hmeas_rhs_z.aemeasurable]
    refine lintegral_congr fun d₀ => ?_
    dsimp only
    have hmi : Measurable (fun y : Fin n × ℝ =>
        if ejpGapStep d₀ y.1 y.2 ∈ A then (1 : ℝ≥0∞) else 0) :=
      hmeas_ind.comp (measurable_const.prodMk measurable_id)
    have hmr : Measurable (fun y : Fin n × ℝ =>
        ∫⁻ s in Ico (0 : ℝ) y.2,
          (if ejpGapStep d₀ y.1 s ∈ A then (1 : ℝ≥0∞) else 0) ∂volume) :=
      hmeas_rhs_z.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmi.aemeasurable, lintegral_prod _ hmr.aemeasurable]
    refine lintegral_congr fun i₀ => ?_
    exact (lintegral_Ico_expMeasure_one_eq_exp
      (Measurable.ite (((measurable_ejpGapStep_fixed i₀).comp
        (measurable_const.prodMk measurable_id)) hA) measurable_const measurable_const)).symm
  rw [hsum_int]
  simp_rw [lem_intensity hσ, smul_apply, smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top n), one_mul]

end Papers.arxiv_2410_08714
