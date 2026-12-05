/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06903.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Papers.arxiv_2407_06903.Drift
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Hitting Probability Recurrence and First-Step Calculations (`arXiv:2407.06903`)

Formalization of the hitting probability recurrence and first-step identities in Section 3 of
Timo Vilkas, *Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, lines 187–219, `arXiv:2407.06903`):

* Path-space first-step conditioning for `walkLaw` and hitting powers `ρ ^ (k + 1)` when starting at
  `k : ℕ`;
* Strict positivity of `stepProb P Y (-1)` and `rhoProb`, strict inequality `rhoProb < 1` under
  positive drift, and the fixed-point equation `ρ = ρ * stepGenFun P (X 0) ρ`;
* Strict convexity of `stepGenFun` on `(0, 1]` and uniqueness of the root `g(x) = 1` in `(0, 1)`;
* Positivity of some positive increment step mass, `stepProb P (X 0) (-1) < rhoProb P (walkSum X)`,
  positivity of `tauProb` and `sigmaProb`, and the closed-form expressions for `sigmaProb` and
  `tauProb`.

## Main declarations

* Path-space conditioning and hitting powers: `walkLaw_map_shift_one`,
  `hasSum_walkLaw_shift_preimage`, `walkLaw_shift_preimage_eq_tsum`,
  `hasSum_walkLaw_shift_preimage_nat`, `walkLaw_shift_preimage_eq_tsum_nat`,
  `walkLaw_hittingNegOne_ne_top_eq_pow`, `hittingNegOne_walkFrom_eq_pow`.
* Non-monotonicity, positive drift, and fixed-point recursion: `stepProb_neg_one_pos_iff`,
  `rhoProb_lt_one_of_pos_drift`, `rhoProb_pos_of_nonmono`, `eq_rhorec`.
* Strict convexity and root uniqueness: `strictConvexOn_stepGenFun`, `lemma_rhorec`,
  `rhoProb_eq_of_stepGenFun_eq_one`.
* Step-mass comparison and first-step calculus: `exists_pos_stepProb_pos`,
  `stepProb_neg_one_lt_rhoProb`, `stepProb_neg_one_add_tauProb_add_sigmaProb_eq_one`,
  `lemma_calc_a`, `lemma_calc_b`, `lemma_calc`, `tauProb_pos`, `sigmaProb_pos`.

## Source correspondence

* Eq. `\label{eq:rhorec}` (`left-continuous_RW.tex`, lines 195–197): `eq_rhorec`.
* Lemma `\label{rhorec}` (`left-continuous_RW.tex`, lines 189–199): `strictConvexOn_stepGenFun`,
  `lemma_rhorec`, `rhoProb_eq_of_stepGenFun_eq_one`.
* Observation (`left-continuous_RW.tex`, lines 201–202): `exists_pos_stepProb_pos`,
  `stepProb_neg_one_lt_rhoProb`.
* Lemma `\label{calc}` (`left-continuous_RW.tex`, lines 205–219): `lemma_calc_a`, `lemma_calc_b`,
  `lemma_calc`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

section FirstStepAndPowers

private lemma measurableSet_coord_hittingAfter_ne_top (b : ℤ) (m : ℕ) :
    MeasurableSet {w : ℕ → ℤ | hittingAfter (fun n x ↦ x n) {b} m w ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl.preimage
    ((isStoppingTime_hittingAfter_singleton_piLE b m).measurable')

private lemma measurableSet_coord_hittingNegOne_ne_top :
    MeasurableSet {w : ℕ → ℤ | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma hasLaw_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n))
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) :
    HasLaw (X n) (P.map (X 0)) P :=
  ⟨(hXm n).aemeasurable, (hident n).map_eq⟩

private lemma ae_map_neg_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℤ} (hY : Measurable Y) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) :
    ∀ᵐ k ∂(P.map Y), (-1 : ℤ) ≤ k := by
  rw [ae_iff, Measure.map_apply hY (MeasurableSet.of_discrete)]
  exact ae_iff.1 hlc

private lemma walkLaw_data_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    IsProbabilityMeasure (P.map (X 0)) ∧
      (∀ n, HasLaw (X n) (P.map (X 0)) P) ∧
      (∀ᵐ m ∂P.map (X 0), (-1 : ℤ) ≤ m) := by
  have := hindep.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  exact ⟨hμ_prob, hasLaw_of_identDistrib hXm hident, ae_map_neg_one_le (hXm 0) hlc⟩

/-- Pushing the canonical walk path law forward by a single left shift yields the Markov chain law
started from the one-step transition distribution `Measure.additiveWalk μ a`. -/
theorem walkLaw_map_shift_one (μ : Measure ℤ) [IsProbabilityMeasure μ] (a : ℤ) :
    (walkLaw μ a).map (TauCeti.Probability.shift ℤ) =
      TauCeti.Probability.markovChainLaw (Measure.additiveWalk μ a) (Measure.additiveWalk μ) := by
  rw [walkLaw_def]
  change (TauCeti.Probability.markovChainLaw (Measure.dirac a) (Measure.additiveWalk μ)).map
      ((TauCeti.Probability.shift ℤ)^[1]) = _
  rw [Measure.markovChainLaw_map_shift_iterate (Measure.dirac a) (Measure.additiveWalk μ) 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _)]

/-- First-step conditioning formula (`HasSum` over `ℤ`) for a measurable event under the one-step
path shift `shift ℤ`. -/
theorem hasSum_walkLaw_shift_preimage (μ : Measure ℤ) [IsProbabilityMeasure μ] (a : ℤ)
    {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    HasSum (fun k : ℤ ↦ μ.real {k} * (walkLaw μ (a + k)).real B)
      ((walkLaw μ a).real (TauCeti.Probability.shift ℤ ⁻¹' B)) := by
  have hmap : walkLaw μ a (TauCeti.Probability.shift ℤ ⁻¹' B) =
      ∑' k : ℤ, μ {k} * walkLaw μ (a + k) B := by
    rw [← Measure.map_apply TauCeti.Probability.measurable_shift hB, walkLaw_map_shift_one,
      Measure.markovChainLaw_eq_comp, Measure.bind_apply hB (Kernel.aemeasurable _),
      Measure.additiveWalk_apply,
      lintegral_map (Kernel.measurable_coe _ hB) Measurable.of_discrete, lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    rw [Kernel.markovChainKernel_apply, ← walkLaw_def, mul_comm]
  have hne : (∑' k : ℤ, μ {k} * walkLaw μ (a + k) B) ≠ ⊤ := hmap ▸ measure_ne_top _ _
  have hreal := ENNReal.hasSum_toReal hne
  have htsum_real := ENNReal.tsum_toReal_eq (f := fun k : ℤ ↦ μ {k} * walkLaw μ (a + k) B)
    fun k ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← htsum_real, ← hmap] at hreal
  simpa only [ENNReal.toReal_mul, ← measureReal_def] using hreal

/-- First-step conditioning formula over `ℤ` for a measurable event under the one-step path shift
`shift ℤ`. -/
theorem walkLaw_shift_preimage_eq_tsum (μ : Measure ℤ) [IsProbabilityMeasure μ] (a : ℤ)
    {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    (walkLaw μ a).real (TauCeti.Probability.shift ℤ ⁻¹' B) =
      ∑' k : ℤ, μ.real {k} * (walkLaw μ (a + k)).real B :=
  (hasSum_walkLaw_shift_preimage μ a hB).tsum_eq.symm

/-- First-step conditioning formula (`HasSum` over `ℕ`, shifted by `-1`) for a left-continuous step
law `μ`. -/
theorem hasSum_walkLaw_shift_preimage_nat (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (a : ℤ) {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    HasSum (fun k : ℕ ↦ μ.real {(k : ℤ) - 1} * (walkLaw μ (a + ((k : ℤ) - 1))).real B)
      ((walkLaw μ a).real (TauCeti.Probability.shift ℤ ⁻¹' B)) := by
  have hZ := hasSum_walkLaw_shift_preimage μ a hB
  let g : ℕ → ℤ := fun k ↦ (k : ℤ) - 1
  have hg : Function.Injective g := fun m n h ↦ by dsimp [g] at h; omega
  have hzero : ∀ z : ℤ, z ∉ Set.range g → μ.real {z} * (walkLaw μ (a + z)).real B = 0 := by
    intro z hz
    have hlt : ¬ (-1 : ℤ) ≤ z := by
      intro hge
      exact hz ⟨(z + 1).toNat, by dsimp [g]; omega⟩
    have hnull : μ {z} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 hlt) (ae_iff.1 hμ)
    simp [measureReal_def, hnull]
  exact (hg.hasSum_iff hzero).2 hZ

/-- First-step conditioning formula over `ℕ` (shifted by `-1`) for a left-continuous step law
`μ`. -/
theorem walkLaw_shift_preimage_eq_tsum_nat (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (a : ℤ) {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    (walkLaw μ a).real (TauCeti.Probability.shift ℤ ⁻¹' B) =
      ∑' k : ℕ, μ.real {(k : ℤ) - 1} * (walkLaw μ (a + ((k : ℤ) - 1))).real B :=
  (hasSum_walkLaw_shift_preimage_nat μ hμ a hB).tsum_eq.symm

/-- Spatial translation invariance of the probability of hitting `{b}` in finite time under
`walkLaw`. -/
theorem walkLaw_hittingAfter_ne_top_add (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (a b c : ℤ) (m : ℕ) :
    (walkLaw μ (a + c)).real {w | hittingAfter (fun n x ↦ x n) {b + c} m w ≠ ⊤} =
      (walkLaw μ a).real {w | hittingAfter (fun n x ↦ x n) {b} m w ≠ ⊤} := by
  have htr : Measurable (fun (w : ℕ → ℤ) n ↦ w n + c) :=
    measurable_pi_iff.2 fun n ↦ (measurable_pi_apply n).add measurable_const
  rw [← walkLaw_map_add μ a c,
    map_measureReal_apply htr (measurableSet_coord_hittingAfter_ne_top (b + c) m)]
  congr 1; ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hshift := hittingAfter_add_const_singleton (fun n (x : ℕ → ℤ) ↦ x n) b c m w
  exact iff_of_eq (congrArg (· ≠ ⊤) hshift)

/-- Starting a left-continuous canonical walk from `k : ℕ`, the probability of eventually hitting
`-1` equals `ρ ^ (k + 1)`. -/
theorem walkLaw_hittingNegOne_ne_top_eq_pow (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (k : ℕ) :
    (walkLaw μ (k : ℤ)).real {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} =
      (rhoProb (walkLaw μ 0) (fun n x ↦ x n)) ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_one, rhoProb_def]
  | succ k ih =>
    let P := walkLaw μ ((k + 1 : ℕ) : ℤ)
    let τ : (ℕ → ℤ) → WithTop ℕ := hittingAfter (fun n (w : ℕ → ℤ) ↦ w n) {(k : ℤ)} 0
    have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) τ :=
      isStoppingTime_hittingAfter_singleton_piLE (k : ℤ) 0
    let θ := stoppedValue (fun n ↦ (TauCeti.Probability.shift ℤ)^[n]) τ
    have hθ : Measurable θ := measurable_stoppedValue_of_countable
      (fun n ↦ TauCeti.Probability.measurable_shift_iterate n) hτ.measurable'
    have hsmul := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac ((k + 1 : ℕ) : ℤ)) (Measure.additiveWalk μ) hτ MeasurableSet.univ
      (y := (k : ℤ)) fun w hw ↦ by
        simp only [stoppedValue, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq,
          true_and] at hw ⊢
        exact Set.mem_singleton_iff.1 (hittingAfter_mem_set_of_ne_top hw)
    rw [← walkLaw_def, ← walkLaw_def, Set.univ_inter] at hsmul
    let B : Set (ℕ → ℤ) := {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤}
    have hB := measurableSet_coord_hittingNegOne_ne_top
    have heval := congrArg (fun ν : Measure (ℕ → ℤ) ↦ ν.real B) hsmul
    have hlhs_set : {w | τ w ≠ ⊤} ∩ θ ⁻¹' B =ᵐ[P] B := by
      filter_upwards [walkLaw_ae_apply_zero μ ((k + 1 : ℕ) : ℤ),
        walkLaw_ae_neg_one_le_step hμ ((k + 1 : ℕ) : ℤ)] with w hw0 hstep
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B]
      have hw0' : w 0 - 1 = (k : ℤ) := by omega
      have hlt : (-1 : ℤ) < w 0 := by omega
      have hτ_det : τ w = hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () := by
        rw [hw0']; exact (hittingAfter_const_eq_hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) _ _ _).symm
      have hhit_det : hittingNegOne (fun n x ↦ x n) w =
          hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () := by
        rw [hittingNegOne_def]
        exact (hittingAfter_const_eq_hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) _ _ _).symm
      by_cases hτ_top : τ w = ⊤
      · refine ⟨fun h ↦ absurd hτ_top h.1, fun hB_w ↦ ?_⟩
        exfalso
        rw [hhit_det] at hB_w
        have hlt_sub := hittingAfter_sub_one_lt_top_of_lt_top hstep hlt
          (lt_top_iff_ne_top.2 hB_w)
        rw [← hτ_det] at hlt_sub
        exact hlt_sub.ne hτ_top
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, τ w = (m : WithTop ℕ) := by
          cases htw : τ w with
          | top => exact absurd htw hτ_top
          | coe m => exact ⟨m, rfl⟩
        have hm_det : hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () = m := by
          rw [← hτ_det, hm]
        have hiff := hittingAfter_ne_top_iff_of_sub_one_eq hstep hlt hm_det
        have hθ_eq : θ w = fun n ↦ w (m + n) := by
          have hs : θ w = (TauCeti.Probability.shift ℤ)^[m] w :=
            stoppedValue_of_eq (u := fun n ↦ (TauCeti.Probability.shift ℤ)^[n]) hm
          funext n
          have hs' := congrFun hs n
          rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm] at hs'
          exact hs'
        have hshift_eq : hittingNegOne (fun n x ↦ x n) (θ w) =
            hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {(-1 : ℤ)} 0 () := by
          rw [hittingNegOne_def]
          calc
            hittingAfter (fun n x ↦ x n) {(-1 : ℤ)} 0 (θ w)
              = hittingAfter (fun n (_ : Unit) ↦ θ w n) {(-1 : ℤ)} 0 () :=
                (hittingAfter_const_eq_hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) _ _ _).symm
            _ = hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {(-1 : ℤ)} 0 () := by rw [hθ_eq]
        rw [hshift_eq, hhit_det]
        constructor
        · rintro ⟨_, hne2⟩
          exact hiff.2 ⟨by rw [← hτ_det]; exact hτ_top, hne2⟩
        · intro hB_w
          exact ⟨hτ_top, (hiff.1 hB_w).2⟩
    have hlhs : ((P.restrict {w | τ w ≠ ⊤}).map θ).real B = P.real B := by
      rw [map_measureReal_apply hθ hB, measureReal_def,
        Measure.restrict_apply (hB.preimage hθ), Set.inter_comm]
      exact congrArg ENNReal.toReal (measure_congr hlhs_set)
    have hrhs : (P {w | τ w ≠ ⊤} • walkLaw μ (k : ℤ)).real B =
        P.real {w | τ w ≠ ⊤} * (walkLaw μ (k : ℤ)).real B := by
      rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    have hτ_prob : P.real {w | τ w ≠ ⊤} = rhoProb (walkLaw μ 0) (fun n x ↦ x n) := by
      have hadd := walkLaw_hittingAfter_ne_top_add μ 0 (-1) ((k + 1 : ℕ) : ℤ) 0
      have h0 : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := zero_add _
      have hm1 : (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) := by omega
      rw [h0, hm1] at hadd
      simpa [P, τ, rhoProb_def, hittingNegOne_def] using hadd
    rw [hlhs, hrhs, hτ_prob, ih] at heval
    simpa [P, B, pow_succ'] using heval

/-- Starting at `(k : ℤ) - 1` for `k : ℕ`, a left-continuous canonical walk hits `-1` with
probability `ρ ^ k`. -/
theorem walkLaw_hittingNegOne_ne_top_sub_one_eq_pow (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (k : ℕ) :
    (walkLaw μ ((k : ℤ) - 1)).real {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} =
      (rhoProb (walkLaw μ 0) (fun n x ↦ x n)) ^ k := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, pow_zero]
    have hae : ∀ᵐ w ∂walkLaw μ (-1), hittingNegOne (fun n x ↦ x n) w ≠ ⊤ := by
      filter_upwards [walkLaw_ae_apply_zero μ (-1)] with w hw0
      exact (hittingNegOne_ne_top_iff _ _).2 ⟨0, hw0⟩
    have hcomp : walkLaw μ (-1) {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤}ᶜ = 0 := ae_iff.1 hae
    have h1 : walkLaw μ (-1) {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} = 1 := by
      have hadd := measure_add_measure_compl (μ := walkLaw μ (-1))
        measurableSet_coord_hittingNegOne_ne_top
      rw [measure_univ, hcomp, add_zero] at hadd
      exact hadd
    rw [measureReal_def, h1, ENNReal.toReal_one]
  | succ m =>
    have heq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [heq]
    exact walkLaw_hittingNegOne_ne_top_eq_pow μ hμ m

/-- Starting an i.i.d. left-continuous random walk `walkFrom X (k : ℤ)` at level `k : ℕ`, the
probability of eventually hitting `-1` equals `(rhoProb P (walkSum X)) ^ (k + 1)`. -/
theorem hittingNegOne_walkFrom_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (k : ℕ) :
    P.real {ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤} =
      (rhoProb P (walkSum X)) ^ (k + 1) := by
  obtain ⟨hμ_prob, hlaw, hμ_lc⟩ := walkLaw_data_of_iid hXm hindep hident hlc
  let μ := P.map (X 0)
  have hfrom := walkFrom_hasLaw_walkLaw hXm hindep hlaw (k : ℤ)
  have hsum_law := walkSum_hasLaw_walkLaw hXm hindep hlaw
  rw [← rhoProb_def, rhoProb_eq_of_hasLaw hfrom, rhoProb_eq_of_hasLaw hsum_law, rhoProb_def]
  exact walkLaw_hittingNegOne_ne_top_eq_pow μ hμ_lc k

end FirstStepAndPowers

section PositivityDriftAndRecurrence

/-- Under a probability measure with `Y ≥ -1` almost surely, `stepProb P Y (-1) > 0` holds if and
only if `P {Y ≥ 0} < 1`. -/
theorem stepProb_neg_one_pos_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : Measurable Y)
    (hge : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) :
    0 < stepProb P Y (-1) ↔ P {ω | (0 : ℤ) ≤ Y ω} < 1 := by
  let A : Set Ω := {ω | Y ω = -1}
  let B : Set Ω := {ω | (0 : ℤ) ≤ Y ω}
  have hA : MeasurableSet A := (measurableSet_singleton (-1 : ℤ)).preimage hY
  have hB : MeasurableSet B := measurableSet_Ici.preimage hY
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun ω h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq, A, B] at h1 h2; omega
  have hunion : A ∪ B = {ω | (-1 : ℤ) ≤ Y ω} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]; omega
  have hAB : P.real A + P.real B = 1 := by
    rw [← measureReal_union hdisj hB, hunion, measureReal_def]
    have hcomp : P {ω | (-1 : ℤ) ≤ Y ω}ᶜ = 0 := ae_iff.1 hge
    have hadd := measure_add_measure_compl (μ := P)
      ((measurableSet_Ici (a := (-1 : ℤ))).preimage hY)
    rw [measure_univ] at hadd
    change P {ω | (-1 : ℤ) ≤ Y ω} + P {ω | (-1 : ℤ) ≤ Y ω}ᶜ = 1 at hadd
    rw [hcomp, add_zero] at hadd
    rw [hadd, ENNReal.toReal_one]
  have hB_iff : P B < 1 ↔ P.real B < 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one,
      ENNReal.toReal_lt_toReal (measure_ne_top P B) ENNReal.one_ne_top]
  rw [stepProb_def, show P.real A = 1 - P.real B by linarith, sub_pos, ← hB_iff]

/-- Under positive drift, an i.i.d. random walk hits `-1` with probability strictly less than
`1`. -/
theorem rhoProb_lt_one_of_pos_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    rhoProb P (walkSum X) < 1 := by
  have := hindep.isProbabilityMeasure
  let A : Set Ω := {ω | hittingNegOne (walkSum X) ω ≠ ⊤}
  let B : Set Ω := {ω | ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range n, X j ω}
  have hB : MeasurableSet B := by
    have heq : B = ⋂ n : ℕ, (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) ⁻¹' Set.Ici 0 := by
      ext ω; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ measurableSet_Ici.preimage
      (Finset.measurable_sum _ fun j _ ↦ hXm j)
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun ω hA hB_mem ↦ hA ?_
    rw [hittingNegOne_def, hittingAfter_eq_top_iff]
    intro n _
    have hn := hB_mem n
    simp only [walkSum_def, walkFrom_def, zero_add, Set.mem_singleton_iff]
    omega
  have hsum : P.real A + P.real B ≤ 1 := by
    rw [← measureReal_union hdisj hB]
    exact measureReal_le_one
  have hpos := lemma_drift_int X hXm hindep hident hdrift
  rw [rhoProb_def]
  change P.real A < 1
  linarith

/-- If a left-continuous random walk is non-monotonic (`P {X 0 ≥ 0} < 1`), then `rhoProb > 0`. -/
theorem rhoProb_pos_of_nonmono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} (hX0 : Measurable (X 0))
    (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) :
    0 < rhoProb P (walkSum X) := by
  have hp : 0 < stepProb P (X 0) (-1) := (stepProb_neg_one_pos_iff hX0 hlc).2 hnm
  have hle : stepProb P (X 0) (-1) ≤ rhoProb P (walkSum X) :=
    stepProb_neg_one_le_rhoProb (walkSum_zero X) fun n ω ↦ by
      rw [walkSum_succ]; omega
  exact lt_of_lt_of_le hp hle

/-- First-step recurrence equation for a left-continuous i.i.d. random walk:
`ρ = ρ * stepGenFun P (X 0) ρ`. -/
theorem eq_rhorec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    rhoProb P (walkSum X) =
      rhoProb P (walkSum X) * stepGenFun P (X 0) (rhoProb P (walkSum X)) := by
  have := hindep.isProbabilityMeasure
  by_cases hrho0 : rhoProb P (walkSum X) = 0
  · simp [hrho0]
  have hrho_pos : 0 < rhoProb P (walkSum X) :=
    lt_of_le_of_ne (rhoProb_nonneg P (walkSum X)) (Ne.symm hrho0)
  have hrho_le : rhoProb P (walkSum X) ≤ 1 := rhoProb_le_one P (walkSum X)
  obtain ⟨hμ_prob, hlaw, hμ_lc⟩ := walkLaw_data_of_iid hXm hindep hident hlc
  let μ := P.map (X 0)
  have hsum_law := walkSum_hasLaw_walkLaw hXm hindep hlaw
  have hrho_eq : rhoProb P (walkSum X) = rhoProb (walkLaw μ 0) (fun n x ↦ x n) :=
    rhoProb_eq_of_hasLaw hsum_law
  let B : Set (ℕ → ℤ) := {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤}
  have hB := measurableSet_coord_hittingNegOne_ne_top
  have hae_shift : B =ᵐ[walkLaw μ 0] TauCeti.Probability.shift ℤ ⁻¹' B := by
    filter_upwards [walkLaw_ae_apply_zero μ 0] with w hw0
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hittingNegOne_ne_top_iff,
      TauCeti.Probability.shift_apply, B]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => omega
      | succ m => exact ⟨m, hn⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, hm⟩
  have hstep1 : rhoProb (walkLaw μ 0) (fun n x ↦ x n) =
      (walkLaw μ 0).real (TauCeti.Probability.shift ℤ ⁻¹' B) := by
    rw [rhoProb_def]
    exact congrArg ENNReal.toReal (measure_congr hae_shift)
  have htsum := walkLaw_shift_preimage_eq_tsum_nat μ hμ_lc 0 hB
  simp only [zero_add] at htsum
  have htsum2 : rhoProb (walkLaw μ 0) (fun n x ↦ x n) =
      ∑' k : ℕ, stepProb P (X 0) ((k : ℤ) - 1) * (rhoProb P (walkSum X)) ^ k := by
    rw [hstep1, htsum]
    refine tsum_congr fun k ↦ ?_
    rw [stepProb_eq_measureReal_map (hXm 0).aemeasurable,
      walkLaw_hittingNegOne_ne_top_sub_one_eq_pow μ hμ_lc k, ← hrho_eq]
  have hs_gen : Summable (fun k : ℕ ↦
      stepProb P (X 0) ((k : ℤ) - 1) * (rhoProb P (walkSum X)) ^ ((k : ℤ) - 1)) :=
    summable_stepProb_mul_zpow (hXm 0) hrho0 (abs_le.2 ⟨by linarith, hrho_le⟩)
  calc
    rhoProb P (walkSum X)
      = rhoProb (walkLaw μ 0) (fun n x ↦ x n) := hrho_eq
    _ = ∑' k : ℕ, stepProb P (X 0) ((k : ℤ) - 1) * (rhoProb P (walkSum X)) ^ k := htsum2
    _ = ∑' k : ℕ, rhoProb P (walkSum X) *
          (stepProb P (X 0) ((k : ℤ) - 1) * (rhoProb P (walkSum X)) ^ ((k : ℤ) - 1)) := by
          refine tsum_congr fun k ↦ ?_
          have hpow : rhoProb P (walkSum X) * (rhoProb P (walkSum X)) ^ ((k : ℤ) - 1) =
              (rhoProb P (walkSum X)) ^ k := by
            nth_rw 1 [← zpow_one (rhoProb P (walkSum X))]
            rw [← zpow_add₀ hrho0]
            simp [zpow_natCast]
          calc
            stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ k
              = stepProb P (X 0) ((k : ℤ) - 1) *
                  (rhoProb P (walkSum X) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1)) := by rw [hpow]
            _ = rhoProb P (walkSum X) *
                  (stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1)) := by
                  ring
    _ = rhoProb P (walkSum X) * stepGenFun P (X 0) (rhoProb P (walkSum X)) := by
          rw [hs_gen.tsum_mul_left, stepGenFun_def]

end PositivityDriftAndRecurrence

section StrictConvexityAndRhorec

private lemma summable_stepProb_mul_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℤ} (hY : Measurable Y) {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : |x| ≤ 1) :
    Summable (fun k : ℕ ↦ stepProb P Y k * x ^ k) := by
  have hs := (summable_stepProb_mul_zpow (P := P) hY hx0 hx1).comp_injective Nat.succ_injective
  refine hs.congr fun k ↦ ?_
  simp [Function.comp_apply, zpow_natCast]

/-- Strict convexity of `stepGenFun P Y` on `(0, 1]` whenever `P(Y = -1) > 0`. -/
theorem strictConvexOn_stepGenFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℤ} (hY : Measurable Y) (hp : 0 < stepProb P Y (-1)) :
    StrictConvexOn ℝ (Set.Ioc (0 : ℝ) 1) (stepGenFun P Y) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hz : a • x + b • y ∈ Set.Ioc (0 : ℝ) 1 := (convex_Ioc 0 1) hx hy ha.le hb.le hab
  have hx0 : x ≠ 0 := hx.1.ne'
  have hy0 : y ≠ 0 := hy.1.ne'
  have hz0 : a • x + b • y ≠ 0 := hz.1.ne'
  have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
  have hz1 : |a • x + b • y| ≤ 1 := abs_le.2 ⟨by linarith [hz.1], hz.2⟩
  rw [stepGenFun_eq_div_add_tsum hY hz0 hz1, stepGenFun_eq_div_add_tsum hY hx0 hx1,
    stepGenFun_eq_div_add_tsum hY hy0 hy1]
  have hhead_pow : (a • x + b • y) ^ (-1 : ℤ) < a • x ^ (-1 : ℤ) + b • y ^ (-1 : ℤ) :=
    (strictConvexOn_zpow (m := -1) (by decide) (by decide)).2 hx.1 hy.1 hxy ha hb hab
  have hhead : stepProb P Y (-1) / (a • x + b • y) <
      a * (stepProb P Y (-1) / x) + b * (stepProb P Y (-1) / y) := by
    simp only [zpow_neg_one, smul_eq_mul] at hhead_pow
    have hlt := mul_lt_mul_of_pos_left hhead_pow hp
    calc
      stepProb P Y (-1) / (a • x + b • y)
        = stepProb P Y (-1) * (a * x + b * y)⁻¹ := by simp [smul_eq_mul, div_eq_mul_inv]
      _ < stepProb P Y (-1) * (a * x⁻¹ + b * y⁻¹) := hlt
      _ = a * (stepProb P Y (-1) / x) + b * (stepProb P Y (-1) / y) := by
        simp only [div_eq_mul_inv]; ring
  have hsx := (summable_stepProb_mul_pow (P := P) hY hx0 hx1).mul_left a
  have hsy := (summable_stepProb_mul_pow (P := P) hY hy0 hy1).mul_left b
  have hsz := summable_stepProb_mul_pow (P := P) hY hz0 hz1
  have htail : ∑' k : ℕ, stepProb P Y k * (a • x + b • y) ^ k ≤
      a * ∑' k : ℕ, stepProb P Y k * x ^ k + b * ∑' k : ℕ, stepProb P Y k * y ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsx.tsum_add hsy]
    refine hsz.tsum_le_tsum (fun k ↦ ?_) (hsx.add hsy)
    have hconv := (convexOn_pow k).2 hx.1.le hy.1.le ha.le hb.le hab
    have hle := mul_le_mul_of_nonneg_left hconv (stepProb_nonneg P Y k)
    calc
      stepProb P Y k * (a • x + b • y) ^ k
        = stepProb P Y k * (a • x + b • y) ^ k := rfl
      _ ≤ stepProb P Y k * (a • x ^ k + b • y ^ k) := hle
      _ = a * (stepProb P Y k * x ^ k) + b * (stepProb P Y k * y ^ k) := by
        simp only [smul_eq_mul]; ring
  calc
    stepProb P Y (-1) / (a • x + b • y) + ∑' k : ℕ, stepProb P Y k * (a • x + b • y) ^ k
      < (a * (stepProb P Y (-1) / x) + b * (stepProb P Y (-1) / y)) +
          (a * ∑' k : ℕ, stepProb P Y k * x ^ k + b * ∑' k : ℕ, stepProb P Y k * y ^ k) :=
        add_lt_add_of_lt_of_le hhead htail
    _ = a • (stepProb P Y (-1) / x + ∑' k : ℕ, stepProb P Y k * x ^ k) +
          b • (stepProb P Y (-1) / y + ∑' k : ℕ, stepProb P Y k * y ^ k) := by
        simp only [smul_eq_mul]; ring

private lemma unique_stepGenFun_eq_one_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : Measurable Y)
    (hge : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) (hp : 0 < stepProb P Y (-1))
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hgx : stepGenFun P Y x = 1) (hgy : stepGenFun P Y y = 1) : x = y := by
  have hsc := strictConvexOn_stepGenFun hY hp
  have hg1 : stepGenFun P Y 1 = 1 := stepGenFun_one_eq_one P hY hge
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hy_seg : y ∈ openSegment ℝ x 1 := Ioo_subset_openSegment ⟨hlt, hy.2⟩
    have hcontra := hsc.lt_on_openSegment ⟨hx.1, hx.2.le⟩ h1_mem hx.2.ne hy_seg
    rw [hgx, hg1, max_self, hgy] at hcontra
    exact absurd hcontra (lt_irrefl 1)
  · rfl
  · have hx_seg : x ∈ openSegment ℝ y 1 := Ioo_subset_openSegment ⟨hgt, hx.2⟩
    have hcontra := hsc.lt_on_openSegment ⟨hy.1, hy.2.le⟩ h1_mem hy.2.ne hx_seg
    rw [hgy, hg1, max_self, hgx] at hcontra
    exact absurd hcontra (lt_irrefl 1)

/-- For a left-continuous, non-monotonic random walk with positive drift, `0 < ρ < 1` and `ρ` is
the unique solution to `stepGenFun P (X 0) x = 1` in `(0, 1)`. -/
theorem lemma_rhorec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    0 < rhoProb P (walkSum X) ∧ rhoProb P (walkSum X) < 1 ∧
      (∃! x ∈ Set.Ioo (0 : ℝ) 1, stepGenFun P (X 0) x = 1) ∧
      stepGenFun P (X 0) (rhoProb P (walkSum X)) = 1 := by
  have := hindep.isProbabilityMeasure
  have hpos : 0 < rhoProb P (walkSum X) := rhoProb_pos_of_nonmono (hXm 0) hlc hnm
  have hlt : rhoProb P (walkSum X) < 1 := rhoProb_lt_one_of_pos_drift hXm hindep hident hdrift
  have hrec := eq_rhorec hXm hindep hident hlc
  have hgrho : stepGenFun P (X 0) (rhoProb P (walkSum X)) = 1 := by
    have hmul : rhoProb P (walkSum X) * stepGenFun P (X 0) (rhoProb P (walkSum X)) =
        rhoProb P (walkSum X) * 1 := by
      rw [mul_one, ← hrec]
    exact mul_left_cancel₀ hpos.ne' hmul
  have hp : 0 < stepProb P (X 0) (-1) := (stepProb_neg_one_pos_iff (hXm 0) hlc).2 hnm
  refine ⟨hpos, hlt, ?_, hgrho⟩
  refine ⟨rhoProb P (walkSum X), ⟨⟨hpos, hlt⟩, hgrho⟩, fun x ⟨hx, hgx⟩ ↦ ?_⟩
  exact unique_stepGenFun_eq_one_Ioo (hXm 0) hlc hp hx ⟨hpos, hlt⟩ hgx hgrho

/-- Uniqueness characterization of `rhoProb P (walkSum X)`: any root `x ∈ (0, 1)` of
`stepGenFun P (X 0) x = 1` equals `rhoProb P (walkSum X)`. -/
theorem rhoProb_eq_of_stepGenFun_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hgx : stepGenFun P (X 0) x = 1) :
    x = rhoProb P (walkSum X) := by
  have h := lemma_rhorec hXm hindep hident hlc hnm hdrift
  exact h.2.2.1.unique ⟨hx, hgx⟩ ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩

end StrictConvexityAndRhorec

section ObservationAndCalc

/-- If `Y` has strictly positive expectation under a finite measure, then `stepProb P Y k > 0`
for some positive integer `k > 0`. -/
theorem exists_pos_stepProb_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℤ} (hdrift : 0 < ∫ ω, (Y ω : ℝ) ∂P) :
    ∃ k : ℕ, 0 < k ∧ 0 < stepProb P Y k := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ k : ℕ, 0 < k → P {ω | Y ω = (k : ℤ)} = 0 := fun k hk ↦ by
    have hle := hnone k hk
    have hnn := stepProb_nonneg P Y k
    have heq : stepProb P Y k = 0 := le_antisymm hle hnn
    rw [stepProb_def, measureReal_eq_zero_iff (measure_ne_top P _)] at heq
    exact heq
  have hpos_set : {ω | (0 : ℤ) < Y ω} = ⋃ k : ℕ, ⋃ (_ : 0 < k), {ω | Y ω = (k : ℤ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨(Y ω).toNat, by omega, by omega⟩, fun ⟨k, hk, hwk⟩ ↦ by omega⟩
  have hnull : P {ω | ¬ Y ω ≤ 0} = 0 := by
    have heq : {ω | ¬ Y ω ≤ 0} = {ω | (0 : ℤ) < Y ω} := by ext ω; simp
    rw [heq, hpos_set, measure_iUnion_null_iff]
    intro k
    rw [measure_iUnion_null_iff]
    intro hk
    exact hzero k hk
  have hae : ∀ᵐ ω ∂P, (Y ω : ℝ) ≤ 0 := by
    filter_upwards [ae_iff.2 hnull] with ω hω
    exact Int.cast_nonpos.2 hω
  exact not_le_of_gt hdrift (integral_nonpos_of_ae hae)

/-- For a left-continuous, non-monotonic random walk with positive drift,
`stepProb P (X 0) (-1) < rhoProb P (walkSum X)`. -/
theorem stepProb_neg_one_lt_rhoProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    stepProb P (X 0) (-1) < rhoProb P (walkSum X) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hpos, hlt, _, hgrho⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  obtain ⟨k, _, hkpos⟩ := exists_pos_stepProb_pos (P := P) hdrift
  have hsum := summable_stepProb_mul_pow (P := P) (hXm 0) hpos.ne'
    (abs_le.2 ⟨by linarith, hlt.le⟩)
  have hterm : 0 < stepProb P (X 0) k * (rhoProb P (walkSum X)) ^ k :=
    mul_pos hkpos (pow_pos hpos k)
  have htsum_pos : 0 < ∑' m : ℕ, stepProb P (X 0) m * (rhoProb P (walkSum X)) ^ m :=
    lt_of_lt_of_le hterm (hsum.le_tsum k fun m _ ↦
      mul_nonneg (stepProb_nonneg P (X 0) m) (pow_nonneg hpos.le m))
  have hexp := stepGenFun_eq_div_add_tsum (P := P) (hXm 0) hpos.ne'
    (abs_le.2 ⟨by linarith, hlt.le⟩)
  rw [hgrho] at hexp
  have hdiv : stepProb P (X 0) (-1) / rhoProb P (walkSum X) < 1 := by linarith
  exact (div_lt_one hpos).1 hdiv

/-- First-step partition identity `p₋₁ + τ + σ = 1` for any left-continuous identically
distributed increment sequence. -/
theorem stepProb_neg_one_add_tauProb_add_sigmaProb_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    stepProb P (X 0) (-1) + tauProb P (walkSum X) + sigmaProb P (walkSum X) = 1 := by
  let A₁ : Set Ω := {ω | walkSum X 1 ω = -1}
  let A₂ : Set Ω := {ω | returnZeroPos (walkSum X) ω < hittingNegOne (walkSum X) ω}
  let A₃ : Set Ω := {ω | ∀ n : ℕ, 1 ≤ n → 0 < walkSum X n ω}
  have hA₁_eq : A₁ = {ω | X 0 ω = -1} := by
    ext ω; simp [A₁, walkSum_succ, walkSum_zero]
  have hA₁ : MeasurableSet A₁ := by
    rw [hA₁_eq]; exact (measurableSet_singleton (-1 : ℤ)).preimage (hXm 0)
  have hA₂ : MeasurableSet A₂ := by
    have hlt_set : MeasurableSet {p : WithTop ℕ × WithTop ℕ | p.1 < p.2} :=
      MeasurableSet.of_discrete
    exact hlt_set.preimage ((measurable_returnZeroPos (measurable_walkSum hXm)).prodMk
      (measurable_hittingNegOne (measurable_walkSum hXm)))
  have hA₃ : MeasurableSet A₃ := by
    have heq : A₃ = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (walkSum X n) ⁻¹' Set.Ioi 0 := by
      ext ω; simp [A₃]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Ioi.preimage (measurable_walkSum hXm n)
  have hd12 : Disjoint A₁ A₂ := disjoint_eval_one_neg_one_returnZeroPos_lt_hittingNegOne _
  have hd13 : Disjoint A₁ A₃ := disjoint_eval_one_neg_one_pos_after_one _
  have hd23 : Disjoint A₂ A₃ := disjoint_returnZeroPos_lt_hittingNegOne_pos_after_one _
  have hae_lc : ∀ᵐ ω ∂P, walkSum X 0 ω = 0 ∧
      ∀ n : ℕ, (-1 : ℤ) ≤ walkSum X (n + 1) ω - walkSum X n ω := by
    have h_all : ∀ᵐ ω ∂P, ∀ n : ℕ, (-1 : ℤ) ≤ X n ω :=
      ae_all_iff.2 fun n ↦ (hident n).symm.ae_snd
        (measurableSet_Ici : MeasurableSet (Set.Ici (-1 : ℤ))) hlc
    filter_upwards [h_all] with ω hω
    refine ⟨walkSum_zero X ω, fun n ↦ ?_⟩
    rw [walkSum_succ]; simpa using hω n
  have hae_union : ∀ᵐ ω ∂P, ω ∈ A₁ ∪ A₂ ∪ A₃ :=
    hae_lc.mono fun ω hω ↦ leftContinuous_start_zero_subset_union (walkSum X) hω
  have hprob_union : P.real (A₁ ∪ A₂ ∪ A₃) = 1 := by
    have hcompl : P (A₁ ∪ A₂ ∪ A₃)ᶜ = 0 := ae_iff.1 hae_union
    have hadd := measure_add_measure_compl (μ := P) ((hA₁.union hA₂).union hA₃)
    rw [measure_univ, hcompl, add_zero] at hadd
    rw [measureReal_def, hadd, ENNReal.toReal_one]
  rw [measureReal_union (Disjoint.union_left hd13 hd23) hA₃,
    measureReal_union hd12 hA₂] at hprob_union
  simpa [stepProb_def, tauProb_def, sigmaProb_def, hA₁_eq] using hprob_union

/-- Power-series expansion of `tauProb` after conditioning on the first step of a left-continuous
i.i.d. random walk. -/
private lemma tauProb_eq_tsum_stepProb_mul_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    tauProb P (walkSum X) =
      ∑' m : ℕ, stepProb P (X 0) m * (rhoProb P (walkSum X)) ^ m := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hμ_prob, hlaw, hμ_lc⟩ := walkLaw_data_of_iid hXm hindep hident hlc
  let μ := P.map (X 0)
  have hsum_law := walkSum_hasLaw_walkLaw hXm hindep hlaw
  have hrho_eq : rhoProb P (walkSum X) = rhoProb (walkLaw μ 0) (fun n x ↦ x n) :=
    rhoProb_eq_of_hasLaw hsum_law
  have htau_eq : tauProb P (walkSum X) = tauProb (walkLaw μ 0) (fun n x ↦ x n) :=
    tauProb_eq_of_hasLaw hsum_law
  let B : Set (ℕ → ℤ) :=
    {u | (0 : ℤ) ≤ u 0 ∧ hittingAfter (fun n x ↦ x n) {(0 : ℤ)} 0 u ≠ ⊤}
  have hB : MeasurableSet B :=
    (measurableSet_Ici.preimage (measurable_pi_apply 0)).inter
      (measurableSet_coord_hittingAfter_ne_top 0 0)
  have hae_ret : {w : ℕ → ℤ | returnZeroPos (fun n x ↦ x n) w < hittingNegOne (fun n x ↦ x n) w}
      =ᵐ[walkLaw μ 0] TauCeti.Probability.shift ℤ ⁻¹' B := by
    filter_upwards [walkLaw_ae_apply_zero μ 0, walkLaw_ae_neg_one_le_step hμ_lc 0] with w hw0 hstep
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
    have hret_eq : returnZeroPos (fun n (x : ℕ → ℤ) ↦ x n) w =
        returnZeroPos (fun n (_ : Unit) ↦ w n) () := by
      rw [returnZeroPos_def, returnZeroPos_def]
      exact (hittingAfter_const_eq_hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) _ _ _).symm
    have hhit_eq : hittingNegOne (fun n (x : ℕ → ℤ) ↦ x n) w =
        hittingNegOne (fun n (_ : Unit) ↦ w n) () := by
      rw [hittingNegOne_def, hittingNegOne_def]
      exact (hittingAfter_const_eq_hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) _ _ _).symm
    rw [hret_eq, hhit_eq, returnZeroPos_lt_hittingNegOne_iff_shift hstep hw0]
    simp only [TauCeti.Probability.shift_apply]
    have hshift_eq : hittingAfter (fun n x ↦ x n) {(0 : ℤ)} 0 (TauCeti.Probability.shift ℤ w) =
        hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () := by
      calc
        hittingAfter (fun n x ↦ x n) {(0 : ℤ)} 0 (TauCeti.Probability.shift ℤ w)
          = hittingAfter (fun n (_ : Unit) ↦ TauCeti.Probability.shift ℤ w n) {(0 : ℤ)} 0 () :=
            (hittingAfter_const_eq_hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) _ _ _).symm
        _ = hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () := by
            simp only [TauCeti.Probability.shift_apply]
    rw [hshift_eq]
  have htau_shift : tauProb P (walkSum X) =
      (walkLaw μ 0).real (TauCeti.Probability.shift ℤ ⁻¹' B) := by
    rw [htau_eq, tauProb_def]
    exact congrArg ENNReal.toReal (measure_congr hae_ret)
  have hhasSum := hasSum_walkLaw_shift_preimage_nat μ hμ_lc 0 hB
  simp only [zero_add] at hhasSum
  have hterm : ∀ k : ℕ, μ.real {(k : ℤ) - 1} * (walkLaw μ ((k : ℤ) - 1)).real B =
      if k = 0 then 0 else stepProb P (X 0) ((k : ℤ) - 1) *
        (rhoProb P (walkSum X)) ^ (k - 1) := by
    intro k
    cases k with
    | zero =>
      simp only [↓reduceIte]
      have hae_neg : ∀ᵐ u ∂walkLaw μ (-1), u ∉ B := by
        filter_upwards [walkLaw_ae_apply_zero μ (-1)] with u hu0
        simp only [Set.mem_ofPred_eq, not_and, B]
        intro h0; omega
      have hB0 : walkLaw μ (-1) B = 0 := by
        have hc : B = {u | ¬ u ∉ B} := by ext u; simp
        rw [hc]; exact ae_iff.1 hae_neg
      simp only [Nat.cast_zero, zero_sub, measureReal_def, hB0, ENNReal.toReal_zero, mul_zero]
    | succ m =>
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hexp]
      have hae_B : B =ᵐ[walkLaw μ (m : ℤ)]
          {u | hittingAfter (fun n x ↦ x n) {(0 : ℤ)} 0 u ≠ ⊤} := by
        filter_upwards [walkLaw_ae_apply_zero μ (m : ℤ)] with u hu0
        simp only [Set.mem_ofPred_eq, B]
        exact and_iff_right (hu0 ▸ Int.natCast_nonneg m)
      have hB_eq : (walkLaw μ (m : ℤ)).real B =
          (walkLaw μ (m : ℤ)).real {u | hittingAfter (fun n x ↦ x n) {(0 : ℤ)} 0 u ≠ ⊤} :=
        congrArg ENNReal.toReal (measure_congr hae_B)
      have hadd := walkLaw_hittingAfter_ne_top_add μ ((m : ℤ) - 1) (-1) 1 0
      have hm1 : (m : ℤ) - 1 + 1 = (m : ℤ) := by omega
      have hb1 : (-1 : ℤ) + 1 = 0 := by omega
      rw [hm1, hb1] at hadd
      rw [hB_eq, hadd, ← hittingNegOne_def,
        walkLaw_hittingNegOne_ne_top_sub_one_eq_pow μ hμ_lc m, ← hrho_eq,
        ← stepProb_eq_measureReal_map (hXm 0).aemeasurable]
  rw [htau_shift, ← hhasSum.tsum_eq]
  have hs_if : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else stepProb P (X 0) ((k : ℤ) - 1) *
        (rhoProb P (walkSum X)) ^ (k - 1)) :=
    hhasSum.summable.congr hterm
  rw [tsum_congr hterm, hs_if.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
  rw [ite_eq_right (Nat.succ_ne_zero m), hexp, Nat.add_sub_cancel]

/-- Closed-form expressions for `σ = P(∀ n ≥ 1, Sₙ > 0)` and `τ = P(T₀⁺ < T₋₁)` in terms of
`p₋₁` and `ρ` for a left-continuous, non-monotonic random walk with positive drift. -/
theorem lemma_calc_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    sigmaProb P (walkSum X) =
        stepProb P (X 0) (-1) * ((1 - rhoProb P (walkSum X)) / rhoProb P (walkSum X)) ∧
      tauProb P (walkSum X) = 1 - stepProb P (X 0) (-1) / rhoProb P (walkSum X) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hpos, hlt, _, hgrho⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have htau_tsum := tauProb_eq_tsum_stepProb_mul_pow hXm hindep hident hlc
  have hexp := stepGenFun_eq_div_add_tsum (P := P) (hXm 0) hpos.ne'
    (abs_le.2 ⟨by linarith, hlt.le⟩)
  rw [hgrho, ← htau_tsum] at hexp
  have htau_ans : tauProb P (walkSum X) = 1 - stepProb P (X 0) (-1) / rhoProb P (walkSum X) := by
    linarith
  have ha := stepProb_neg_one_add_tauProb_add_sigmaProb_eq_one hXm hident hlc
  refine ⟨?_, htau_ans⟩
  rw [htau_ans] at ha
  have hsig : sigmaProb P (walkSum X) =
      stepProb P (X 0) (-1) / rhoProb P (walkSum X) - stepProb P (X 0) (-1) := by
    linarith
  rw [hsig]
  have hrho_ne : rhoProb P (walkSum X) ≠ 0 := hpos.ne'
  field_simp [hrho_ne]

/-- First-step partition and closed-form hitting/return identities for a left-continuous,
non-monotonic random walk with positive drift. -/
theorem lemma_calc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    (stepProb P (X 0) (-1) + tauProb P (walkSum X) + sigmaProb P (walkSum X) = 1) ∧
      (sigmaProb P (walkSum X) =
          stepProb P (X 0) (-1) * ((1 - rhoProb P (walkSum X)) / rhoProb P (walkSum X)) ∧
        tauProb P (walkSum X) = 1 - stepProb P (X 0) (-1) / rhoProb P (walkSum X)) :=
  have := hindep.isProbabilityMeasure
  ⟨stepProb_neg_one_add_tauProb_add_sigmaProb_eq_one hXm hident hlc,
    lemma_calc_b hXm hindep hident hlc hnm hdrift⟩

/-- Partition identity `p₋₁ + τ + σ = 1` for a left-continuous, non-monotonic random walk with
positive drift. -/
theorem lemma_calc_a {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    stepProb P (X 0) (-1) + tauProb P (walkSum X) + sigmaProb P (walkSum X) = 1 :=
  (lemma_calc hXm hindep hident hlc hnm hdrift).1

/-- Positivity of `τ = P(T_0^+ < T_{-1})` for a left-continuous, non-monotonic random walk with
positive drift. -/
theorem tauProb_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    0 < tauProb P (walkSum X) := by
  have hlt_rho := stepProb_neg_one_lt_rhoProb hXm hindep hident hlc hnm hdrift
  have hrho_pos := (lemma_rhorec hXm hindep hident hlc hnm hdrift).1
  have htau := (lemma_calc_b hXm hindep hident hlc hnm hdrift).2
  rw [htau, sub_pos]
  exact (div_lt_one hrho_pos).2 hlt_rho

/-- Positivity of `σ = P(∀ n ≥ 1, S_n > 0)` for a left-continuous, non-monotonic random walk with
positive drift. -/
theorem sigmaProb_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    0 < sigmaProb P (walkSum X) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hpos, hlt, _, _⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have hp : 0 < stepProb P (X 0) (-1) := (stepProb_neg_one_pos_iff (hXm 0) hlc).2 hnm
  have hsig := (lemma_calc_b hXm hindep hident hlc hnm hdrift).1
  rw [hsig]
  exact mul_pos hp (div_pos (sub_pos.2 hlt) hpos)

end ObservationAndCalc

end Papers.arxiv_2407_06903
