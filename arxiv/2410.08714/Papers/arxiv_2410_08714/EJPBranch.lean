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
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Branchwise Intensity Computation for the Exponential-Jump Process

This module proves the branchwise intensity identity `intensity_branch_eq` for each starting ball
`i₀ ≤ i` in the billiard-ball semantics of `(EJP)` (`main.tex`, proof of Lemma `lem:intensity`,
lines 699–748), used in `EJPStationary` to deduce `lem_intensity` and `thm_ejp_stationary`.

## Main results

* `intensity_branch_eq`: exact Lebesgue density of the `i₀`-th branch contribution to
  `ejpIntensityMeasure σ i`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-- Contribution of a starting index `i₀ ≤ i` to `ejpIntensityMeasure σ i`:
for `i₀ = 0`, density is `(1/n) · f_π(d) · ∏_{k < i} exp(-n · σ(k+1) · d_k)`;
for `0 < i₀ ≤ i`, density is
`(1/n) · f_π(d) · (1 - exp(-n · σ(i₀) · d_{i₀-1})) · ∏_{i₀ ≤ k < i} exp(-n · σ(k+1) · d_k)`. -/
theorem intensity_branch_eq {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ)
    (i₀ i : Fin n) (hio : i₀.1 ≤ i.1) {A : Set (EJPState n)} (hA : MeasurableSet A) :
    σ i₀ * (∫⁻ d₀, (∫⁻ s in Ioi (0 : ℝ),
        Set.indicator {s : ℝ | billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A}
          (fun _ => (1 : ℝ≥0∞)) s *
          ENNReal.ofReal (Real.exp (-s)) ∂volume) ∂(ejpStationaryMeasure σ)) =
      ∫⁻ d in A,
        (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
          (if h0 : 0 < i₀.1 then
            ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
          else 1) *
          ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
            (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
            (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) ∂volume := by
  classical
  have hind_eq : ∀ (d₀ : EJPState n) (s : ℝ),
      Set.indicator {s : ℝ | billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A}
        (fun _ => (1 : ℝ≥0∞)) s =
      if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0 := by
    intro d₀ s
    simp only [Set.indicator, Set.mem_ofPred_eq]
  simp_rw [hind_eq]
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hσ_eq : σ i₀ = ENNReal.ofReal (σ i₀).toReal :=
    (ENNReal.ofReal_toReal (PMF.apply_ne_top σ i₀)).symm
  let Pos : Set (EJPState n) := {d | ∀ j : Fin (n - 1), 0 < d j}
  have hPos_meas : MeasurableSet Pos := by
    have heq : Pos = ⋂ j : Fin (n - 1), {d : EJPState n | 0 < d j} := by ext d; simp [Pos]
    rw [heq]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  -- Helper: Lebesgue density `ejpDensity σ d * G d` vanishes off `Pos` a.e.
  have hPos_ae_dens : ∀ (S : Set (EJPState n)), MeasurableSet S → ∀ (G : EJPState n → ℝ≥0∞),
      (∫⁻ d in S, ejpDensity σ d * G d ∂volume) =
        ∫⁻ d in Pos ∩ S, ejpDensity σ d * G d ∂volume := by
    intro S hS G
    have hunion : S = (Pos ∩ S) ∪ (S \ Pos) := by
      ext d; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
    have hdisj : Disjoint (Pos ∩ S) (S \ Pos) :=
      Set.disjoint_left.mpr fun d h1 h2 => h2.2 h1.1
    have hzero : ∫⁻ d in S \ Pos, ejpDensity σ d * G d ∂volume = 0 := by
      have hsub : S \ Pos ⊆ {d : EJPState n | ∃ j, d j < 0} ∪ {d : EJPState n | ∃ j, d j = 0} := by
        intro d hd
        simp only [Pos, mem_sdiff, mem_ofPred_eq, not_forall, not_lt] at hd
        obtain ⟨j, hj⟩ := hd.2
        rcases lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl ⟨j, hlt⟩
        · exact Or.inr ⟨j, heq⟩
      have hnull0 : (volume : Measure (EJPState n)) {d : EJPState n | ∃ j, d j = 0} = 0 := by
        have hU : {d : EJPState n | ∃ j, d j = 0} = ⋃ j : Fin (n - 1), {d | d j = 0} := by
          ext d; simp
        rw [hU]
        refine measure_iUnion_null fun j => ?_
        let m := n - 2
        have hm : m + 1 = n - 1 := by have := j.2; omega
        let eFin : Fin (m + 1) ≃ Fin (n - 1) := finCongr hm
        let e0 := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) eFin.symm
        have he0 : MeasurePreserving e0 volume volume :=
          ⟨e0.measurable, Measure.pi_map_piCongrLeft eFin.symm (fun _ => (volume : Measure ℝ))⟩
        let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (eFin.symm j)
        have he1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (eFin.symm j)
        have hpre : {d : EJPState n | d j = 0} = (e1 ∘ e0) ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
          ext d
          simp [e0, e1, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hpre, (he1.comp he0).measure_preimage
          ((MeasurableSet.singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      refine le_antisymm ?_ bot_le
      calc
        ∫⁻ d in S \ Pos, ejpDensity σ d * G d ∂volume
          ≤ ∫⁻ d in {d : EJPState n | ∃ j, d j < 0} ∪ {d : EJPState n | ∃ j, d j = 0},
              ejpDensity σ d * G d ∂volume := lintegral_mono_set hsub
        _ ≤ (∫⁻ d in {d : EJPState n | ∃ j, d j < 0}, ejpDensity σ d * G d ∂volume) +
            (∫⁻ d in {d : EJPState n | ∃ j, d j = 0}, ejpDensity σ d * G d ∂volume) :=
            lintegral_union_le _ _ _
        _ = 0 := by
            rw [setLIntegral_measure_zero _ _ hnull0, add_zero]
            have hneg_eq : {d : EJPState n | ∃ j, d j < 0} =
                ⋃ j : Fin (n - 1), {d : EJPState n | d j < 0} := by ext d; simp
            rw [hneg_eq, ← lintegral_indicator (MeasurableSet.iUnion fun j =>
              measurableSet_lt (measurable_pi_apply j) measurable_const)]
            refine (lintegral_congr fun d => ?_).trans lintegral_zero
            by_cases hd : d ∈ ⋃ j : Fin (n - 1), {d : EJPState n | d j < 0}
            · simp only [Set.indicator_of_mem hd]
              simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hd
              obtain ⟨j, hj⟩ := hd
              have h0 : ejpDensity σ d = 0 := by
                rw [ejpDensity_eq]; exact Finset.prod_eq_zero (Finset.mem_univ j)
                  (exponentialPDF_of_neg hj)
              rw [h0, zero_mul]
            · exact Set.indicator_of_notMem hd _
    conv_lhs => rw [hunion]
    rw [lintegral_union (hS.diff hPos_meas) hdisj, hzero, add_zero]
  have hmeas_dens : Measurable (ejpDensity σ) := measurable_ejpDensity σ
  have hmeas_exp_neg : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hmeas_integrand : Measurable (fun p : EJPState n × ℝ =>
      (if billiardActive p.1 i₀ p.2 = i ∧ ejpGapStep p.1 i₀ p.2 ∈ A then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Real.exp (-p.2))) :=
    (Measurable.ite ((measurableSet_billiardActive_eq i₀ i).inter
      ((measurable_ejpGapStep_fixed i₀) hA)) measurable_const measurable_const).mul
      (hmeas_exp_neg.comp measurable_snd)
  have hmeas_inner : Measurable (fun d₀ : EJPState n => ∫⁻ s in Ioi (0 : ℝ),
      (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Real.exp (-s)) ∂volume) :=
    Measurable.lintegral_prod_right hmeas_integrand
  -- Rewrite LHS as an integral over `Pos` against `volume`
  have hLHS_pos :
      ∫⁻ d₀, (∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume) ∂(ejpStationaryMeasure σ) =
        ∫⁻ d₀ in Pos, ejpDensity σ d₀ * ∫⁻ s in Ioi (0 : ℝ),
          (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (-s)) ∂volume ∂volume := by
    rw [ejpStationaryMeasure_eq_withDensity hσ,
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_dens.aemeasurable hmeas_inner.aemeasurable]
    have h1 := hPos_ae_dens Set.univ MeasurableSet.univ (fun d₀ => ∫⁻ s in Ioi (0 : ℝ),
      (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Real.exp (-s)) ∂volume)
    rw [Measure.restrict_univ, Set.inter_univ] at h1
    exact h1
  -- Rewrite RHS as an integral over `Pos ∩ A`
  have hRHS_pos :
      (∫⁻ d in A,
        (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
          (if h0 : 0 < i₀.1 then
            ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
          else 1) *
          ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
            (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
            (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) ∂volume) =
      ∫⁻ d in Pos ∩ A,
        (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
          (if h0 : 0 < i₀.1 then
            ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
          else 1) *
          ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
            (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
            (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) ∂volume := by
    have h1 := hPos_ae_dens A hA (fun d => (n : ℝ≥0∞)⁻¹ *
      (if h0 : 0 < i₀.1 then
        ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
      else 1) *
      ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
        (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
        (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)))
    have hrw : ∀ d : EJPState n,
        (n : ℝ≥0∞)⁻¹ * ejpDensity σ d *
          (if h0 : 0 < i₀.1 then
            ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
          else 1) *
          ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
            (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
            (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) =
        ejpDensity σ d * ((n : ℝ≥0∞)⁻¹ *
          (if h0 : 0 < i₀.1 then
            ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * (σ i₀).toReal * d ⟨i₀.1 - 1, by omega⟩)))
          else 1) *
          ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
            (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
            (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k))) := fun d => by ring
    simp_rw [hrw]
    exact h1
  rw [hLHS_pos, hRHS_pos]
  -- Helper for ratio of `ejpDensity` on two strictly positive states
  have hdens_pos : ∀ {d : EJPState n}, (∀ j, 0 < d j) →
      ejpDensity σ d =
        (∏ j : Fin (n - 1), ENNReal.ofReal (ejpRate σ j)) *
          ENNReal.ofReal (Real.exp (- ∑ j : Fin (n - 1), ejpRate σ j * d j)) := by
    intro d hd
    rw [ejpDensity_eq]
    have hprod : ∏ j : Fin (n - 1), exponentialPDF (ejpRate σ j) (d j) =
        ∏ j : Fin (n - 1),
          (ENNReal.ofReal (ejpRate σ j) * ENNReal.ofReal (Real.exp (-(ejpRate σ j * d j)))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [exponentialPDF_of_nonneg (le_of_lt (hd j)),
        ENNReal.ofReal_mul (le_of_lt (ejpRate_pos hσ j))]
    rw [hprod, Finset.prod_mul_distrib,
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.exp_nonneg _),
      ← Real.exp_sum, Finset.sum_neg_distrib]
  -- Split into `i₀ = i` vs `i₀.1 < i.1`
  rcases eq_or_lt_of_le hio with hio_eq | hio_lt
  · -- Case 1: `i₀ = i`
    have hio_fin : i₀ = i := Fin.ext hio_eq
    subst i₀
    have hfilt_empty : (Finset.univ.filter fun k : Fin (n - 1) => i.1 ≤ k.1 ∧ k.1 < i.1) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp only [hfilt_empty, Finset.sum_empty, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    -- Pull `ejpDensity σ d₀` inside `s`-integral, convert to product integral, swap `d₀` and `s`
    let F1 : EJPState n → ℝ → ℝ≥0∞ := fun d₀ s =>
      if d₀ ∈ Pos ∧ 0 < s ∧ billiardActive d₀ i s = i ∧ ejpGapStep d₀ i s ∈ A then
        ejpDensity σ d₀ * ENNReal.ofReal (Real.exp (-s))
      else 0
    have hF1_meas : Measurable (Function.uncurry F1) := by
      have hcond : MeasurableSet
          {p : EJPState n × ℝ | p.1 ∈ Pos ∧ 0 < p.2 ∧
            billiardActive p.1 i p.2 = i ∧ ejpGapStep p.1 i p.2 ∈ A} :=
        (hPos_meas.preimage measurable_fst).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            ((measurableSet_billiardActive_eq i i).inter ((measurable_ejpGapStep_fixed i) hA)))
      exact Measurable.ite hcond
        ((hmeas_dens.comp measurable_fst).mul (hmeas_exp_neg.comp measurable_snd)) measurable_const
    have hstep1 :
        (∫⁻ d₀ in Pos, ejpDensity σ d₀ * ∫⁻ s in Ioi (0 : ℝ),
            (if billiardActive d₀ i s = i ∧ ejpGapStep d₀ i s ∈ A then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-s)) ∂volume ∂volume) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ d₀, F1 d₀ s ∂volume ∂volume := by
      have hL : (∫⁻ d₀ in Pos, ejpDensity σ d₀ * ∫⁻ s in Ioi (0 : ℝ),
            (if billiardActive d₀ i s = i ∧ ejpGapStep d₀ i s ∈ A then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-s)) ∂volume ∂volume) =
          ∫⁻ d₀, ∫⁻ s, F1 d₀ s ∂volume ∂volume := by
        rw [← lintegral_indicator hPos_meas]
        refine lintegral_congr fun d₀ => ?_
        by_cases hd₀ : d₀ ∈ Pos
        · simp only [Set.indicator_of_mem hd₀]
          have hm_d0 : Measurable (fun s : ℝ =>
              (if billiardActive d₀ i s = i ∧ ejpGapStep d₀ i s ∈ A then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (Real.exp (-s))) :=
            hmeas_integrand.comp (measurable_const.prodMk measurable_id)
          rw [← lintegral_const_mul _ hm_d0, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun s => ?_
          by_cases hs : 0 < s
          · simp only [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), F1, hd₀, hs, true_and]
            split_ifs <;> simp
          · simp [F1, hs]
        · simp only [Set.indicator_of_notMem hd₀, F1, hd₀, false_and, ↓reduceIte, lintegral_zero]
      rw [hL, lintegral_lintegral_swap hF1_meas.aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases hs : 0 < s
      · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
      · simp [F1, hs]
    rw [hstep1]
    -- For each fixed `s > 0`, translate `d₀ = d + v s`
    let v : ℝ → EJPState n := fun s j =>
      if j.1 + 1 = i.1 then -s else if j.1 = i.1 then s else 0
    have hshift : ∀ s : ℝ, 0 < s →
        ∫⁻ d₀, F1 d₀ s ∂volume =
          ∫⁻ d in Pos ∩ A,
            (if h0 : 0 < i.1 then if s < d ⟨i.1 - 1, by omega⟩ then (1 : ℝ≥0∞) else 0 else 1) *
              (ejpDensity σ d * ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))))
            ∂volume := by
      intro s hs
      have htr : ∫⁻ d₀, F1 d₀ s ∂volume = ∫⁻ d, F1 (d + v s) s ∂volume :=
        (lintegral_add_right_eq_self (fun d => F1 d s) (v s)).symm
      rw [htr, ← lintegral_indicator (hPos_meas.inter hA)]
      refine lintegral_congr fun d => ?_
      -- Analyze when `d + v s ∈ Pos ∧ billiardActive (d + v s) i s = i ∧ ejpGapStep (d + v s) i s ∈
      -- A`
      have hdom : (d + v s ∈ Pos ∧ ∀ h : i.1 + 1 < n, s < (d + v s) ⟨i.1, by omega⟩) ↔
          (d ∈ Pos ∧ ∀ h : 0 < i.1, s < d ⟨i.1 - 1, by omega⟩) := by
        constructor
        · rintro ⟨hdv, hlt⟩
          refine ⟨fun j => ?_, fun h0 => ?_⟩
          · by_cases h1 : j.1 + 1 = i.1
            · have hpos := hdv j
              dsimp only [Pi.add_apply, v] at hpos
              simp only [h1, ↓reduceIte] at hpos
              linarith
            · by_cases h2 : j.1 = i.1
              · have hi1 : i.1 + 1 < n := by omega
                have hs_lt := hlt hi1
                dsimp only [Pi.add_apply, v] at hs_lt
                have hne1 : ¬ i.1 + 1 = i.1 := by omega
                simp only [hne1, ↓reduceIte] at hs_lt
                have hjeq : (⟨i.1, by omega⟩ : Fin (n - 1)) = j := Fin.ext h2.symm
                rw [hjeq] at hs_lt
                linarith
              · have hpos := hdv j
                dsimp only [Pi.add_apply, v] at hpos
                simp only [h1, h2, ↓reduceIte, add_zero] at hpos
                exact hpos
          · have hpos := hdv ⟨i.1 - 1, by omega⟩
            dsimp only [Pi.add_apply, v] at hpos
            have h1 : i.1 - 1 + 1 = i.1 := by omega
            simp only [h1, ↓reduceIte] at hpos
            linarith
        · rintro ⟨hd, hlt⟩
          refine ⟨fun j => ?_, fun hi1 => ?_⟩
          · dsimp only [Pi.add_apply, v]
            by_cases h1 : j.1 + 1 = i.1
            · have h0 : 0 < i.1 := by omega
              have hlt' := hlt h0
              have hjeq : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
              rw [hjeq] at hlt'
              simp only [h1, ↓reduceIte]; linarith
            · by_cases h2 : j.1 = i.1
              · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; linarith [hd j, hs]
              · simp only [h1, h2, ↓reduceIte, add_zero]; exact hd j
          · dsimp only [Pi.add_apply, v]
            have h1 : ¬ i.1 + 1 = i.1 := by omega
            simp only [h1, ↓reduceIte]
            linarith [hd ⟨i.1, by omega⟩]
      by_cases hcond : d ∈ Pos ∧ ∀ h : 0 < i.1, s < d ⟨i.1 - 1, by omega⟩
      · have hdv_dom := hdom.mpr hcond
        have hact : billiardActive (d + v s) i s = i := by
          rw [billiardActive_eq_iff hdv_dom.1 i i (le_of_lt hs)]
          refine ⟨le_rfl, by rw [cumGap_self]; exact le_of_lt hs, fun hi1 => ?_⟩
          rw [cumGap_succ _ le_rfl hi1, cumGap_self, zero_add]
          exact hdv_dom.2 hi1
        have hstep_eq : ejpGapStep (d + v s) i s = d := by
          rw [← billiardState_eq_ejpGapStep hdv_dom.1 i (le_of_lt hs)]
          funext j
          rw [billiardState_apply]
          simp only [hact, cumGap_self, sub_zero, Pi.add_apply, v]
          split_ifs <;> first | omega | ring
        have hdens_rel : ejpDensity σ (d + v s) * ENNReal.ofReal (Real.exp (-s)) =
            ejpDensity σ d * ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))) := by
          rw [hdens_pos hdv_dom.1, hdens_pos hcond.1, mul_assoc, mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_add, ← Real.exp_add]
          congr 2
          have hexp : ∑ j : Fin (n - 1), ejpRate σ j * (d + v s) j =
              (∑ j : Fin (n - 1), ejpRate σ j * d j) +
                (ejpRateCur σ i - ejpRatePrev σ i) * s := by
            have hsplit : ∑ j : Fin (n - 1), ejpRate σ j * (d + v s) j =
                (∑ j : Fin (n - 1), ejpRate σ j * d j) +
                  ∑ j : Fin (n - 1), ejpRate σ j * v s j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [Pi.add_apply]; ring
            rw [hsplit]
            congr 1
            have hcur : ∑ j : Fin (n - 1), (if j.1 = i.1 then ejpRate σ j * s else 0) =
                ejpRateCur σ i * s := by
              rw [ejpRateCur_eq]
              split_ifs with hi_lt
              · rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
                · simp
                · intro j _ hj
                  have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
                  simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [zero_mul]
                refine Finset.sum_eq_zero fun j _ => ?_
                have hne : j.1 ≠ i.1 := by omega
                simp [hne]
            have hprev : ∑ j : Fin (n - 1), (if j.1 + 1 = i.1 then ejpRate σ j * (-s) else 0) =
                -(ejpRatePrev σ i * s) := by
              rw [ejpRatePrev_eq]
              split_ifs with hi_pos
              · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
                · have h1 : i.1 - 1 + 1 = i.1 := by omega
                  simp only [h1, ↓reduceIte]; ring
                · intro j _ hj
                  have hne : j.1 + 1 ≠ i.1 := fun h => hj (Fin.ext (by dsimp only; omega))
                  simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [zero_mul, neg_zero]
                refine Finset.sum_eq_zero fun j _ => ?_
                have hne : j.1 + 1 ≠ i.1 := by omega
                simp [hne]
            have hv_sum : ∑ j : Fin (n - 1), ejpRate σ j * v s j =
                (∑ j : Fin (n - 1), if j.1 = i.1 then ejpRate σ j * s else 0) +
                (∑ j : Fin (n - 1), if j.1 + 1 = i.1 then ejpRate σ j * (-s) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [v]
              by_cases h1 : j.1 + 1 = i.1
              · have h2 : ¬ j.1 = i.1 := by omega
                simp [h1, h2]
              · by_cases h2 : j.1 = i.1 <;> simp [h1, h2]
            rw [hv_sum, hcur, hprev]; ring
          have hrate := ejpRate_diff_add_one σ i
          rw [hexp]; nlinarith
        by_cases hdA : d ∈ A
        · simp only [F1, hdv_dom.1, hs, hact, hstep_eq, hdA, and_self, ↓reduceIte,
            Set.indicator_of_mem (show d ∈ Pos ∩ A from ⟨hcond.1, hdA⟩)]
          rw [hdens_rel]
          split_ifs with h0 hlt
          · rw [one_mul]
          · exact (hlt (hcond.2 h0)).elim
          · rw [one_mul]
        · simp only [F1, hstep_eq, hdA, and_false, ↓reduceIte,
            Set.indicator_of_notMem (show d ∉ Pos ∩ A from fun h => hdA h.2)]
      · have hnot_lhs : ¬ (d + v s ∈ Pos ∧ 0 < s ∧
            billiardActive (d + v s) i s = i ∧ ejpGapStep (d + v s) i s ∈ A) := by
          rintro ⟨hdv, _, hact, _⟩
          have hlt := ((billiardActive_eq_iff hdv i i (le_of_lt hs)).mp hact).2.2
          have hlt' : ∀ h : i.1 + 1 < n, s < (d + v s) ⟨i.1, by omega⟩ := fun h => by
            have := hlt h; rwa [cumGap_succ _ le_rfl h, cumGap_self, zero_add] at this
          exact hcond (hdom.mp ⟨hdv, hlt'⟩)
        simp only [F1, hnot_lhs, ↓reduceIte]
        by_cases hdPA : d ∈ Pos ∩ A
        · simp only [Set.indicator_of_mem hdPA]
          split_ifs with h0 hlt
          · exact (hcond ⟨hdPA.1, fun _ => hlt⟩).elim
          · rw [zero_mul]
          · exact (hcond ⟨hdPA.1, fun h => (h0 h).elim⟩).elim
        · simp [Set.indicator_of_notMem hdPA]
    rw [setLIntegral_congr_fun measurableSet_Ioi hshift]
    -- Swap `s` and `d` back, pull `σ i` inside, and compute the 1D `s`-integral
    have hmeas_swap : Measurable (Function.uncurry fun (s : ℝ) (d : EJPState n) =>
        (if h0 : 0 < i.1 then if s < d ⟨i.1 - 1, by omega⟩ then (1 : ℝ≥0∞) else 0 else 1) *
          (ejpDensity σ d * ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))))) := by
      refine Measurable.mul ?_ ((hmeas_dens.comp measurable_snd).mul
        ((Real.continuous_exp.comp (continuous_neg.comp
          (continuous_const.mul continuous_id))).measurable.ennreal_ofReal.comp measurable_fst))
      split_ifs
      · exact Measurable.ite
          (measurableSet_lt measurable_fst ((measurable_pi_apply _).comp measurable_snd))
          measurable_const measurable_const
      · exact measurable_const
    rw [lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Pos ∩ A)) hmeas_swap.aemeasurable,
      ← lintegral_const_mul' _ _ (PMF.apply_ne_top σ i)]
    refine setLIntegral_congr_fun (hPos_meas.inter hA) fun d hd => ?_
    have hpull :
        ∫⁻ s in Ioi (0 : ℝ),
            (if h0 : 0 < i.1 then if s < d ⟨i.1 - 1, by omega⟩ then (1 : ℝ≥0∞) else 0 else 1) *
              (ejpDensity σ d * ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))))
            ∂volume =
          ejpDensity σ d * ∫⁻ s in Ioi (0 : ℝ),
            (if h0 : 0 < i.1 then if s < d ⟨i.1 - 1, by omega⟩ then (1 : ℝ≥0∞) else 0 else 1) *
              ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))) ∂volume := by
      rw [← lintegral_const_mul _ (by
        refine Measurable.mul ?_ ((Real.continuous_exp.comp (continuous_neg.comp
          (continuous_const.mul continuous_id))).measurable.ennreal_ofReal)
        split_ifs
        · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const
        · exact measurable_const)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
    rw [hpull, ← mul_assoc, mul_comm (σ i), mul_assoc]
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceDIte]
      have hIoo : ∫⁻ s in Ioi (0 : ℝ),
            (if s < d ⟨i.1 - 1, by omega⟩ then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))) ∂volume =
          ∫⁻ s in Ioo (0 : ℝ) (d ⟨i.1 - 1, by omega⟩),
            ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i).toReal * s))) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s => ?_
        by_cases hs0 : 0 < s
        · by_cases hsd : s < d ⟨i.1 - 1, by omega⟩
          · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0),
              Set.indicator_of_mem (show s ∈ Ioo (0 : ℝ) _ from ⟨hs0, hsd⟩), hsd]
          · simp [hsd]
        · simp [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
            Set.indicator_of_notMem (show s ∉ Ioo (0 : ℝ) _ from fun h => hs0 h.1)]
      have hval := lintegral_exp_Ioo_mul_eq hn_pos (c := (σ i).toReal) ENNReal.toReal_nonneg
        (hd.1 ⟨i.1 - 1, by omega⟩)
      rw [← hσ_eq] at hval
      rw [hIoo, hval]
      ring
    · simp only [h0, ↓reduceDIte, one_mul, mul_one]
      have hi0 : i = ⟨0, hn_pos⟩ := Fin.ext (by dsimp only; omega)
      have hσ_pos : 0 < (σ i).toReal := hi0 ▸ pmf_zero_pos_of_satisfiesStar hσ hn_pos
      have hval := lintegral_exp_Ioi_mul_eq hn_pos hσ_pos
      rw [← hσ_eq] at hval
      rw [hval]
      ring
  · -- Case 2: `i₀.1 < i.1`
    -- For each `d₀ ∈ Pos`, shift `s = cumGap d₀ i₀ i + v`
    let G0 : EJPState n × ℝ → ℝ≥0∞ := fun q =>
      if q.1 ∈ Pos ∧ 0 < q.2 ∧ (∀ h : i.1 + 1 < n, q.2 < q.1 ⟨i.1, by omega⟩) ∧
          (fwdMapLt i₀ i hio_lt q).1 ∈ A then
        ejpDensity σ q.1 * ENNReal.ofReal (Real.exp (-(cumGap q.1 i₀ i + q.2)))
      else 0
    have hG0_meas : Measurable G0 := by
      have hcond : MeasurableSet {q : EJPState n × ℝ |
          q.1 ∈ Pos ∧ 0 < q.2 ∧ (∀ h : i.1 + 1 < n, q.2 < q.1 ⟨i.1, by omega⟩) ∧
            (fwdMapLt i₀ i hio_lt q).1 ∈ A} := by
        have h3 : MeasurableSet {q : EJPState n × ℝ |
            ∀ h : i.1 + 1 < n, q.2 < q.1 ⟨i.1, by omega⟩} := by
          by_cases hi1 : i.1 + 1 < n
          · have heq : {q : EJPState n × ℝ | ∀ h : i.1 + 1 < n, q.2 < q.1 ⟨i.1, by omega⟩} =
                {q : EJPState n × ℝ | q.2 < q.1 ⟨i.1, by omega⟩} := by
              ext q; simp [hi1]
            rw [heq]
            exact measurableSet_lt measurable_snd ((measurable_pi_apply _).comp measurable_fst)
          · have heq : {q : EJPState n × ℝ | ∀ h : i.1 + 1 < n, q.2 < q.1 ⟨i.1, by omega⟩} =
                Set.univ := by ext q; simp [hi1]
            rw [heq]; exact MeasurableSet.univ
        exact (hPos_meas.preimage measurable_fst).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            (h3.inter ((measurable_fst.comp (measurable_fwdMapLt i₀ i hio_lt)) hA)))
      have hcum_m : Measurable (fun q : EJPState n × ℝ => cumGap q.1 i₀ i) := by
        simp_rw [cumGap_eq]
        exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst
      exact Measurable.ite hcond
        ((hmeas_dens.comp measurable_fst).mul
          (hmeas_exp_neg.comp (hcum_m.add measurable_snd))) measurable_const
    -- Show LHS integral equals `∫⁻ q, G0 q ∂(volume.prod volume)`
    have hstep_G0 :
        (∫⁻ d₀ in Pos, ejpDensity σ d₀ * ∫⁻ s in Ioi (0 : ℝ),
            (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-s)) ∂volume ∂volume) =
          ∫⁻ q, G0 q ∂((volume : Measure (EJPState n)).prod volume) := by
      rw [lintegral_prod G0 hG0_meas.aemeasurable, ← lintegral_indicator hPos_meas]
      refine lintegral_congr fun d₀ => ?_
      by_cases hd₀ : d₀ ∈ Pos
      · simp only [Set.indicator_of_mem hd₀]
        have hm_d0 : Measurable (fun s : ℝ =>
            (if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-s))) :=
          hmeas_integrand.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul _ hm_d0, ← lintegral_indicator measurableSet_Ioi]
        have hT_pos : 0 < cumGap d₀ i₀ i := by
          rw [cumGap_eq]
          exact Finset.sum_pos (fun j _ => hd₀ j)
            ⟨⟨i₀.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hio_lt⟩⟩
        rw [← lintegral_add_left_eq_self _ (cumGap d₀ i₀ i)]
        have hae : (fun v : ℝ => Set.indicator (Ioi (0 : ℝ))
              (fun s => ejpDensity σ d₀ *
                ((if billiardActive d₀ i₀ s = i ∧ ejpGapStep d₀ i₀ s ∈ A then (1 : ℝ≥0∞) else 0) *
                  ENNReal.ofReal (Real.exp (-s)))) (cumGap d₀ i₀ i + v)) =ᵐ[volume]
            fun v => G0 (d₀, v) := by
          filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with v hv
          have hv0 : v ≠ 0 := hv
          by_cases hv_pos : 0 < v
          · have hs_pos : 0 < cumGap d₀ i₀ i + v := add_pos hT_pos hv_pos
            simp only [Set.indicator_of_mem (show cumGap d₀ i₀ i + v ∈ Ioi (0 : ℝ) from hs_pos)]
            have hact_iff : billiardActive d₀ i₀ (cumGap d₀ i₀ i + v) = i ↔
                ∀ h : i.1 + 1 < n, v < d₀ ⟨i.1, by omega⟩ := by
              rw [billiardActive_eq_iff hd₀ i₀ i (le_of_lt hs_pos)]
              refine ⟨fun ⟨_, _, hhi⟩ hi1 => ?_, fun hhi => ⟨hio, by linarith, fun hi1 => ?_⟩⟩
              · have := hhi hi1; rw [cumGap_succ d₀ hio hi1] at this; linarith
              · rw [cumGap_succ d₀ hio hi1]; linarith [hhi hi1]
            by_cases hhi : ∀ h : i.1 + 1 < n, v < d₀ ⟨i.1, by omega⟩
            · have hact : billiardActive d₀ i₀ (cumGap d₀ i₀ i + v) = i := hact_iff.mpr hhi
              have hstep_fwd : ejpGapStep d₀ i₀ (cumGap d₀ i₀ i + v) =
                  (fwdMapLt i₀ i hio_lt (d₀, v)).1 := by
                rw [← billiardState_eq_ejpGapStep hd₀ i₀ (le_of_lt hs_pos)]
                funext j
                rw [billiardState_apply, fwdMapLt_fst_apply]
                simp only [hact, add_sub_cancel_left]
                split_ifs <;> first | omega | rfl
              dsimp only [G0]
              by_cases hAm : (fwdMapLt i₀ i hio_lt (d₀, v)).1 ∈ A
              · have hG : d₀ ∈ Pos ∧ 0 < v ∧ (∀ h : i.1 + 1 < n, v < d₀ ⟨i.1, by omega⟩) ∧
                    (fwdMapLt i₀ i hio_lt (d₀, v)).1 ∈ A := ⟨hd₀, hv_pos, hhi, hAm⟩
                rw [ite_eq_left_iff.mpr (fun h => absurd hG h)]
                simp [hact, hstep_fwd, hAm]
              · have hG : ¬ (d₀ ∈ Pos ∧ 0 < v ∧ (∀ h : i.1 + 1 < n, v < d₀ ⟨i.1, by omega⟩) ∧
                    (fwdMapLt i₀ i hio_lt (d₀, v)).1 ∈ A) := fun h => hAm h.2.2.2
                rw [ite_eq_right_iff.mpr (fun h => absurd h hG)]
                simp [hact, hstep_fwd, hAm]
            · have hnot_act : billiardActive d₀ i₀ (cumGap d₀ i₀ i + v) ≠ i := mt hact_iff.mp hhi
              simp [G0, hnot_act, hhi]
          · have hv_lt : v < 0 := lt_of_le_of_ne (not_lt.mp hv_pos) hv0
            have hnot_act : ∀ hs : 0 < cumGap d₀ i₀ i + v,
                billiardActive d₀ i₀ (cumGap d₀ i₀ i + v) ≠ i := fun hs hact => by
              have hle := ((billiardActive_eq_iff hd₀ i₀ i (le_of_lt hs)).mp hact).2.1
              linarith
            dsimp only [G0]
            simp only [hv_pos, false_and, and_false, ↓reduceIte]
            by_cases hs : 0 < cumGap d₀ i₀ i + v
            · simp [Set.indicator_of_mem (show cumGap d₀ i₀ i + v ∈ Ioi (0 : ℝ) from hs),
                hnot_act hs]
            · simp [Set.indicator_of_notMem (show cumGap d₀ i₀ i + v ∉ Ioi (0 : ℝ) from hs)]
        exact lintegral_congr_ae hae
      · simp only [Set.indicator_of_notMem hd₀, G0, hd₀, false_and, ↓reduceIte, lintegral_zero]
    rw [hstep_G0]
    -- Change of variables `q = invMapLt i₀ i hio_lt p` using `measurePreserving_invMapLt`
    have hmp := measurePreserving_invMapLt i₀ i hio_lt
    have hchg : ∫⁻ q, G0 q ∂((volume : Measure (EJPState n)).prod volume) =
        ∫⁻ p, G0 (invMapLt i₀ i hio_lt p) ∂((volume : Measure (EJPState n)).prod volume) := by
      have hemb : MeasurableEmbedding (invMapLt i₀ i hio_lt) :=
        MeasurableEquiv.measurableEmbedding
          { toFun := invMapLt i₀ i hio_lt
            invFun := fwdMapLt i₀ i hio_lt
            left_inv := fwdMapLt_invMapLt i₀ i hio_lt
            right_inv := invMapLt_fwdMapLt i₀ i hio_lt
            measurable_toFun := measurable_invMapLt i₀ i hio_lt
            measurable_invFun := measurable_fwdMapLt i₀ i hio_lt }
      exact (hmp.lintegral_comp_emb hemb G0).symm
    have hG0_comp_m : Measurable (fun p : EJPState n × ℝ => G0 (invMapLt i₀ i hio_lt p)) :=
      hG0_meas.comp (measurable_invMapLt i₀ i hio_lt)
    rw [hchg, lintegral_prod _ hG0_comp_m.aemeasurable,
      ← lintegral_const_mul' _ _ (PMF.apply_ne_top σ i₀),
      ← lintegral_indicator (hPos_meas.inter hA)]
    refine lintegral_congr fun d => ?_
    -- Compute `σ i₀ * ∫⁻ u, G0 (invMapLt i₀ i hio_lt (d, u)) ∂volume`
    have hdom_iff : ∀ u : ℝ,
        ((invMapLt i₀ i hio_lt (d, u)).1 ∈ Pos ∧ 0 < (invMapLt i₀ i hio_lt (d, u)).2 ∧
            ∀ h : i.1 + 1 < n, (invMapLt i₀ i hio_lt (d, u)).2 <
              (invMapLt i₀ i hio_lt (d, u)).1 ⟨i.1, by omega⟩) ↔
          (d ∈ Pos ∧ 0 < u ∧ ∀ h : 0 < i₀.1, u < d ⟨i₀.1 - 1, by omega⟩) := by
      intro u
      simp only [Pos, Set.mem_ofPred_eq, invMapLt_fst_apply, invMapLt_snd]
      constructor
      · rintro ⟨hd0, hv, hlt⟩
        have hu : 0 < u := by
          have := hd0 ⟨i₀.1, by omega⟩
          have h1 : ¬ i₀.1 + 1 = i₀.1 := by omega
          simp only [h1, ↓reduceIte] at this
          exact this
        refine ⟨fun j => ?_, hu, fun h0 => ?_⟩
        · by_cases h1 : j.1 + 1 = i₀.1
          · have := hd0 j
            simp only [h1, ↓reduceIte] at this
            linarith
          · by_cases h2 : i₀.1 ≤ j.1 ∧ j.1 + 1 < i.1
            · have := hd0 ⟨j.1 + 1, by omega⟩
              have h3 : ¬ j.1 + 1 + 1 = i₀.1 := by omega
              have h4 : ¬ j.1 + 1 = i₀.1 := by omega
              have h5 : i₀.1 < j.1 + 1 ∧ j.1 + 1 < i.1 := by omega
              simp only [h3, h4, h5, and_self, ↓reduceIte, ↓reduceDIte] at this
              have hjeq : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = j :=
                Fin.ext (by dsimp only; omega)
              rwa [hjeq] at this
            · by_cases h3 : j.1 + 1 = i.1
              · have hjeq : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) = j :=
                  Fin.ext (by dsimp only; omega)
                rwa [hjeq] at hv
              · by_cases h4 : j.1 = i.1
                · have hi1 : i.1 + 1 < n := by omega
                  have := hlt hi1
                  have h5 : ¬ i.1 + 1 = i₀.1 := by omega
                  have h6 : ¬ i.1 = i₀.1 := by omega
                  have h7 : ¬ (i₀.1 < i.1 ∧ i.1 < i.1) := by omega
                  simp only [h5, h6, h7, ↓reduceIte, ↓reduceDIte] at this
                  have hjeq : (⟨i.1, by omega⟩ : Fin (n - 1)) = j := Fin.ext h4.symm
                  rw [hjeq] at this
                  linarith
                · have := hd0 j
                  have h5 : ¬ j.1 = i₀.1 := by omega
                  have h6 : ¬ (i₀.1 < j.1 ∧ j.1 < i.1) := by omega
                  simp only [h1, h5, h6, h4, ↓reduceIte, ↓reduceDIte] at this
                  exact this
        · have := hd0 ⟨i₀.1 - 1, by omega⟩
          have h1 : i₀.1 - 1 + 1 = i₀.1 := by omega
          simp only [h1, ↓reduceIte] at this
          linarith
      · rintro ⟨hd, hu, hlt⟩
        refine ⟨fun j => ?_, hd ⟨i.1 - 1, by omega⟩, fun hi1 => ?_⟩
        · by_cases h1 : j.1 + 1 = i₀.1
          · have h0 : 0 < i₀.1 := by omega
            have hlt' := hlt h0
            have hjeq : (⟨i₀.1 - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
            rw [hjeq] at hlt'
            simp only [h1, ↓reduceIte]; linarith
          · by_cases h2 : j.1 = i₀.1
            · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact hu
            · by_cases h3 : i₀.1 < j.1 ∧ j.1 < i.1
              · simp only [h1, h2, h3, and_self, ↓reduceIte, ↓reduceDIte]; exact hd _
              · by_cases h4 : j.1 = i.1
                · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
                  simp only [h4, ↓reduceIte]
                  exact add_pos (hd j) (hd _)
                · simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]; exact hd j
        · have h5 : ¬ i.1 + 1 = i₀.1 := by omega
          have h6 : ¬ i.1 = i₀.1 := by omega
          have h7 : ¬ (i₀.1 < i.1 ∧ i.1 < i.1) := by omega
          simp only [h5, h6, h7, ↓reduceIte, ↓reduceDIte]
          linarith [hd ⟨i.1, by omega⟩]
    by_cases hdPA : d ∈ Pos ∩ A
    · simp only [Set.indicator_of_mem hdPA]
      have hG0_eval : ∀ u : ℝ,
          G0 (invMapLt i₀ i hio_lt (d, u)) =
            (if 0 < u ∧ ∀ h : 0 < i₀.1, u < d ⟨i₀.1 - 1, by omega⟩ then
              ejpDensity σ d *
                ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i₀).toReal * u))) *
                ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
                  (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                  (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k))
            else 0) := by
        intro u
        dsimp only [G0]
        rw [fwdMapLt_invMapLt]
        dsimp only
        by_cases hu : 0 < u ∧ ∀ h : 0 < i₀.1, u < d ⟨i₀.1 - 1, by omega⟩
        · have hdom := (hdom_iff u).mpr ⟨hdPA.1, hu.1, hu.2⟩
          have hG_cond : (invMapLt i₀ i hio_lt (d, u)).1 ∈ Pos ∧
              0 < (invMapLt i₀ i hio_lt (d, u)).2 ∧
              (∀ h : i.1 + 1 < n, (invMapLt i₀ i hio_lt (d, u)).2 <
                (invMapLt i₀ i hio_lt (d, u)).1 ⟨i.1, by omega⟩) ∧ d ∈ A :=
            ⟨hdom.1, hdom.2.1, hdom.2.2, hdPA.2⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hG_cond h),
            ite_eq_left_iff.mpr (fun h => absurd hu h)]
          -- Compute the exact exponent difference
          rw [hdens_pos hdom.1, hdens_pos hdPA.1, mul_assoc, mul_assoc, mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2
          -- Verify linear identity:
          -- `∑ j, λ_j * d₀ j + (cumGap d₀ i₀ i + v) = ∑ j, λ_j * d j + n*σ_{i₀}*u + ∑_{i₀≤k<i}
          -- n*σ_{k+1}*d_k`
          let d₀ := (invMapLt i₀ i hio_lt (d, u)).1
          have hcum_d0 : cumGap d₀ i₀ i + (invMapLt i₀ i hio_lt (d, u)).2 =
              u + ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧
                k.1 < i.1), d k := by
            rw [cumGap_eq]
            have hsplit : (Finset.univ.filter fun j : Fin (n - 1) => i₀.1 ≤ j.1 ∧ j.1 < i.1) =
                insert ⟨i₀.1, by omega⟩
                  (Finset.univ.filter fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            have hnot : (⟨i₀.1, by omega⟩ : Fin (n - 1)) ∉
                Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1) := by simp
            rw [hsplit, Finset.sum_insert hnot]
            have hd0_i0 : d₀ ⟨i₀.1, by omega⟩ = u := by
              dsimp only [d₀]
              rw [invMapLt_fst_apply]
              simp
            rw [hd0_i0]
            rw [invMapLt_snd]
            have hmid :
                (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1), d₀ j) +
                  d ⟨i.1 - 1, by omega⟩ =
                ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1), d k := by
              have hsplit2 : (Finset.univ.filter fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1) =
                  insert ⟨i.1 - 1, by omega⟩
                    (Finset.univ.filter fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              have hnot2 : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) ∉
                  Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [hsplit2, Finset.sum_insert hnot2, add_comm]
              congr 1
              refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                refine ⟨⟨k.1 + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                dsimp only [d₀]; rw [invMapLt_fst_apply]
                have h1 : ¬ j.1 + 1 = i₀.1 := by omega
                have h2 : ¬ j.1 = i₀.1 := by omega
                simp only [h1, h2, hj, and_self, ↓reduceIte, ↓reduceDIte]
            rw [← hsplit]
            dsimp only
            linarith
          have hsum_d0 :
              ∑ j : Fin (n - 1), ejpRate σ j * d₀ j =
                (∑ j : Fin (n - 1), ejpRate σ j * d j) +
                (ejpRateCur σ i₀ - ejpRatePrev σ i₀) * u +
                ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                  (ejpRateCur σ ⟨k.1 + 1, by omega⟩ - ejpRatePrev σ ⟨k.1 + 1, by omega⟩) * d k := by
            -- Split `Finset.univ` on LHS and RHS by comparing `j` with `i₀` and `i`
            have hdiff : ∑ j : Fin (n - 1), ejpRate σ j * (d₀ j - d j) =
                (ejpRateCur σ i₀ - ejpRatePrev σ i₀) * u +
                ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                  (ejpRateCur σ ⟨k.1 + 1, by omega⟩ - ejpRatePrev σ ⟨k.1 + 1, by omega⟩) * d k := by
              -- Rewrite each summand using the explicit definition of `d₀`
              have hL1 : ∑ j : Fin (n - 1), ejpRate σ j * (d₀ j - d j) =
                  (∑ j : Fin (n - 1), if j.1 + 1 = i₀.1 then ejpRate σ j * (-u) else 0) +
                  (∑ j : Fin (n - 1), if j.1 = i₀.1 then ejpRate σ j * (u - d j) else 0) +
                  (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                    ejpRate σ j * (d ⟨j.1 - 1, by omega⟩ - d j)) +
                  (∑ j : Fin (n - 1), if j.1 =
                    i.1 then ejpRate σ j * d ⟨i.1 - 1, by omega⟩ else 0) := by
                rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                  ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [d₀]; rw [invMapLt_fst_apply]
                split_ifs <;> first | omega | ring
              rw [hL1]
              have hterm1 : (∑ j : Fin (n - 1), if j.1 + 1 = i₀.1 then ejpRate σ j * (-u) else 0) =
                  -(ejpRatePrev σ i₀ * u) := by
                rw [ejpRatePrev_eq]
                split_ifs with h0
                · rw [Finset.sum_eq_single ⟨i₀.1 - 1, by omega⟩]
                  · have h1 : i₀.1 - 1 + 1 = i₀.1 := by omega
                    simp only [h1, ↓reduceIte]; ring
                  · intro j _ hj; have hne : j.1 + 1 ≠ i₀.1 :=
                    fun h => hj (Fin.ext (by dsimp; omega))
                    simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · rw [zero_mul, neg_zero]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have hne : j.1 + 1 ≠ i₀.1 := by omega
                  simp [hne]
              have hterm2 : (∑ j : Fin (n - 1), if j.1 = i₀.1 then ejpRate σ j * (u - d j) else 0) =
                  ejpRateCur σ i₀ * u - ejpRate σ ⟨i₀.1, by omega⟩ * d ⟨i₀.1, by omega⟩ := by
                rw [ejpRateCur_eq]
                have hi0_lt : i₀.1 < n - 1 := by omega
                simp only [hi0_lt, ↓reduceDIte]
                rw [Finset.sum_eq_single ⟨i₀.1, hi0_lt⟩]
                · simp only [↓reduceIte]; ring
                · intro j _ hj; have hne : j.1 ≠ i₀.1 := fun h => hj (Fin.ext h); simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              have hterm4 :
                  (∑ j : Fin (n - 1), if j.1 =
                    i.1 then ejpRate σ j * d ⟨i.1 - 1, by omega⟩ else 0) =
                  ejpRateCur σ i * d ⟨i.1 - 1, by omega⟩ := by
                rw [ejpRateCur_eq]
                split_ifs with hi_lt
                · rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
                  · simp
                  · intro j _ hj; have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h); simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · rw [zero_mul]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have hne : j.1 ≠ i.1 := by omega
                  simp [hne]
              -- Simplify RHS sum over `k ∈ [i₀, i)`
              have hRHS_sum :
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                      (ejpRateCur σ ⟨k.1 + 1, by omega⟩ - ejpRatePrev σ ⟨k.1 + 1, by omega⟩) * d k =
                    (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1),
                      ejpRateCur σ ⟨k.1 + 1, by omega⟩ * d k) +
                    ejpRateCur σ i * d ⟨i.1 - 1, by omega⟩ -
                    (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                      ejpRate σ k * d k) := by
                have hprev_eq : ∀ k : Fin (n - 1),
                    ejpRatePrev σ ⟨k.1 + 1, by omega⟩ = ejpRate σ k := fun k => by
                  rw [ejpRatePrev_eq]
                  have hpos : 0 < k.1 + 1 := Nat.succ_pos k.1
                  simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel]
                have hsplit_cur :
                    ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                        ejpRateCur σ ⟨k.1 + 1, by omega⟩ * d k =
                      (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1),
                        ejpRateCur σ ⟨k.1 + 1, by omega⟩ * d k) +
                      ejpRateCur σ i * d ⟨i.1 - 1, by omega⟩ := by
                  have hfs : (Finset.univ.filter fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1) =
                      insert ⟨i.1 - 1, by omega⟩
                        (Finset.univ.filter fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1) := by
                    ext k
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Fin.ext_iff]
                    omega
                  have hnot : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) ∉
                      Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                  rw [hfs, Finset.sum_insert hnot, add_comm]
                  congr 1
                  congr 1
                  exact congrArg (ejpRateCur σ) (Fin.ext (by dsimp only; omega))
                have hsub_sum :
                    ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                        (ejpRateCur σ ⟨k.1 + 1, by omega⟩ - ejpRatePrev σ ⟨k.1 +
                          1, by omega⟩) * d k =
                      (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                        ejpRateCur σ ⟨k.1 + 1, by omega⟩ * d k) -
                      (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                        ejpRate σ k * d k) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun k _ => by rw [hprev_eq]; ring
                rw [hsub_sum, hsplit_cur]
              -- Match the middle sum `∑_{i₀ < j < i} λ_j * (d_{j-1} - d_j)`
              have hterm3 :
                  ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                      ejpRate σ j * (d ⟨j.1 - 1, by omega⟩ - d j) =
                    (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 + 1 < i.1),
                      ejpRateCur σ ⟨k.1 + 1, by omega⟩ * d k) -
                    (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                      ejpRate σ j * d j) := by
                have hsplit_sub :
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                        ejpRate σ j * (d ⟨j.1 - 1, by omega⟩ - d j) =
                      (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                        ejpRate σ j * d ⟨j.1 - 1, by omega⟩) -
                      (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                        ejpRate σ j * d j) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => by ring
                rw [hsplit_sub]
                congr 1
                refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
                · intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                  have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
                · intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  refine ⟨⟨k.1 + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                · intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  rw [ejpRateCur_eq]
                  have hlt : j.1 - 1 + 1 < n - 1 := by omega
                  simp only [hlt, ↓reduceDIte]
                  congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
              have hsplit_all :
                  (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                    ejpRate σ k * d k) =
                  ejpRate σ ⟨i₀.1, by omega⟩ * d ⟨i₀.1, by omega⟩ +
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1),
                      ejpRate σ j * d j := by
                have hfs : (Finset.univ.filter fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1) =
                    insert ⟨i₀.1, by omega⟩
                      (Finset.univ.filter fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1) := by
                  ext k
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]
                  omega
                have hnot : (⟨i₀.1, by omega⟩ : Fin (n - 1)) ∉
                    Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 < j.1 ∧ j.1 < i.1) := by simp
                rw [hfs, Finset.sum_insert hnot]
              rw [hterm1, hterm2, hterm3, hterm4, hRHS_sum, hsplit_all]
              ring
            have hsub : ∑ j : Fin (n - 1), ejpRate σ j * (d₀ j - d j) =
                (∑ j : Fin (n - 1), ejpRate σ j * d₀ j) - ∑ j : Fin (n - 1), ejpRate σ j * d j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            linarith
          have hrate_i0 := ejpRate_diff_add_one σ i₀
          have hrate_k :
              ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                  (ejpRateCur σ ⟨k.1 + 1, by omega⟩ - ejpRatePrev σ ⟨k.1 + 1, by omega⟩) * d k +
              ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1), d k =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                  (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hr := ejpRate_diff_add_one σ ⟨k.1 + 1, by omega⟩
            calc (ejpRateCur σ ⟨k.1 + 1, by omega⟩ - ejpRatePrev σ ⟨k.1 + 1, by omega⟩) * d k + d k
                = (ejpRateCur σ ⟨k.1 + 1, by omega⟩ -
                    ejpRatePrev σ ⟨k.1 + 1, by omega⟩ + 1) * d k := by ring
              _ = (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k := by rw [hr]
          change -(∑ j : Fin (n - 1), ejpRate σ j * d₀ j) +
              -(cumGap d₀ i₀ i + (invMapLt i₀ i hio_lt (d, u)).2) = _
          rw [hsum_d0, hcum_d0]
          nlinarith [hrate_i0, hrate_k]
        · have hnot_dom : ¬ ((invMapLt i₀ i hio_lt (d, u)).1 ∈ Pos ∧
              0 < (invMapLt i₀ i hio_lt (d, u)).2 ∧
              (∀ h : i.1 + 1 < n, (invMapLt i₀ i hio_lt (d, u)).2 <
                (invMapLt i₀ i hio_lt (d, u)).1 ⟨i.1, by omega⟩) ∧ d ∈ A) := fun h =>
            hu ⟨((hdom_iff u).mp ⟨h.1, h.2.1, h.2.2.1⟩).2.1,
              ((hdom_iff u).mp ⟨h.1, h.2.1, h.2.2.1⟩).2.2⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_dom),
            ite_eq_right_iff.mpr (fun h => absurd h hu)]
      simp_rw [hG0_eval]
      have hm_exp_u : Measurable (fun u : ℝ =>
          ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i₀).toReal * u)))) :=
        (Real.continuous_exp.comp (continuous_neg.comp
          (continuous_const.mul continuous_id))).measurable.ennreal_ofReal
      by_cases h0 : 0 < i₀.1
      · rw [dite_eq_left_of_eq_true (eq_true h0)]
        have hIoo :
            ∫⁻ u, (if 0 < u ∧ ∀ _ : 0 < i₀.1, u < d ⟨i₀.1 - 1, by omega⟩ then
                ejpDensity σ d * ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i₀).toReal * u))) *
                  ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
                    (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                    (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k))
              else 0) ∂volume =
            ejpDensity σ d *
              ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
                (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) *
              ∫⁻ u in Ioo (0 : ℝ) (d ⟨i₀.1 - 1, by omega⟩),
                ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i₀).toReal * u))) ∂volume := by
          rw [← lintegral_const_mul _ hm_exp_u, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ Ioo (0 : ℝ) (d ⟨i₀.1 - 1, by omega⟩)
          · simp only [Set.indicator_of_mem hu, mem_Ioo.mp hu, h0, forall_const, and_self,
              ↓reduceIte]
            ring
          · have hnot : ¬ (0 < u ∧ ∀ _ : 0 < i₀.1, u < d ⟨i₀.1 - 1, by omega⟩) := by
              intro ⟨h1, h2⟩; exact hu ⟨h1, h2 h0⟩
            simp [Set.indicator_of_notMem hu, hnot]
        have hval := lintegral_exp_Ioo_mul_eq hn_pos (c := (σ i₀).toReal) ENNReal.toReal_nonneg
          (hdPA.1 ⟨i₀.1 - 1, by omega⟩)
        rw [← hσ_eq] at hval
        rw [hIoo, ← mul_assoc, mul_comm (σ i₀), mul_assoc, hval]
        ring
      · rw [dite_eq_right_of_eq_false (eq_false h0), mul_one]
        have hi0 : i₀ = ⟨0, hn_pos⟩ := Fin.ext (by dsimp only; omega)
        have hσ_pos : 0 < (σ i₀).toReal := hi0 ▸ pmf_zero_pos_of_satisfiesStar hσ hn_pos
        have hIoi :
            ∫⁻ u, (if 0 < u ∧ ∀ h : 0 < i₀.1, u < d ⟨i₀.1 - 1, by omega⟩ then
                ejpDensity σ d * ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i₀).toReal * u))) *
                  ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
                    (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                    (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k))
              else 0) ∂volume =
            ejpDensity σ d *
              ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.univ.filter
                (fun k : Fin (n - 1) => i₀.1 ≤ k.1 ∧ k.1 < i.1),
                (n : ℝ) * (σ ⟨k.1 + 1, by omega⟩).toReal * d k)) *
              ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-((n : ℝ) * (σ i₀).toReal * u))) ∂volume := by
          rw [← lintegral_const_mul _ hm_exp_u, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun u => ?_
          by_cases hu : 0 < u
          · simp only [Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), hu, h0,
              IsEmpty.forall_iff, and_self, ↓reduceIte]
            ring
          · simp [hu]
        have hval := lintegral_exp_Ioi_mul_eq hn_pos hσ_pos
        rw [← hσ_eq] at hval
        rw [hIoi, ← mul_assoc, mul_comm (σ i₀), mul_assoc, hval]
        ring
    · simp only [Set.indicator_of_notMem hdPA]
      have hzero_u : ∀ u : ℝ, G0 (invMapLt i₀ i hio_lt (d, u)) = 0 := fun u => by
        dsimp only [G0]
        rw [fwdMapLt_invMapLt]
        dsimp only
        have hnot : ¬ ((invMapLt i₀ i hio_lt (d, u)).1 ∈ Pos ∧
            0 < (invMapLt i₀ i hio_lt (d, u)).2 ∧
            (∀ h : i.1 + 1 < n, (invMapLt i₀ i hio_lt (d, u)).2 <
              (invMapLt i₀ i hio_lt (d, u)).1 ⟨i.1, by omega⟩) ∧ d ∈ A) := by
          rintro ⟨h1, h2, h3, h4⟩
          exact hdPA ⟨((hdom_iff u).mp ⟨h1, h2, h3⟩).1, h4⟩
        simp [hnot]
      simp_rw [hzero_u, lintegral_zero, mul_zero]

end Papers.arxiv_2410_08714
