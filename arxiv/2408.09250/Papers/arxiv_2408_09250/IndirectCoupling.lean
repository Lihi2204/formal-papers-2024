module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Papers.arxiv_2408_09250.IndirectInPlane
public import Papers.arxiv_2408_09250.IndirectParkingStationary

/-!
# Coupled Fixed-Point Iteration and Equilibrium Existence for Indirect Resupply

This module formalizes Section 4.3 (*Overall Procedure to Compute the Solution*,
Algorithm 1, `AAStemplatev2_0_6.tex`, lines 576–603) of Han, Noro,
and Ho (`arXiv:2408.09250v1`), coupling the in-plane orbit Markov chain (`IndirectInPlane`) with
the parking-orbit Markov chain (`IndirectParkingTransitions`, `IndirectParkingStationary`):

1. **Coupled demand map `indirectDemandOfParking`**: maps a candidate average parking-orbit
   stationary distribution $\pi^{\mathrm{ir}_p} \in \Delta_{q_p + r_p}$ to the parking availability
   probabilities $\kappa_j$ (Eq. (34)), the induced in-plane stationary
   distributions $(\pi^{q_i}, \pi^{r_i}, \pi^{\mathrm{ir}_i})$, and the resulting in-plane spare
   demand probability distribution $\eta_d$ (Eq. (39)). Proves
   nonnegativity, unit-bounded partial sums, existence of positive demand at some $d \ge 1$,
   and continuity on `standardSimplex (q_p + r_p)`.
2. **Coupled parking endomap `indirectStepMap`**: maps $\pi^{\mathrm{ir}_p}$ through
   `indirectDemandOfParking` and the parking-orbit stationary solver `parkingPiIR`
   (Eq. (53)), proving invariance of `standardSimplex (q_p + r_p)` and
   continuity on `standardSimplex (q_p + r_p)`.
3. **Algorithm 1 fixed-point iteration (`indirectInitParkingDist`, `indirectIter`,
   `indirectResidual`)**: models initialization $\kappa^{(0)} = [1\ 1\ \cdots\ 1]^\top$ via the
   full-parking state distribution $\pi_p^{(0)} = e_0$, discrete iterates
   $\pi_p^{(k+1)} = \mathcal{F}(\pi_p^{(k)})$, simplex invariance at every step, and the
   Algorithm 1 stopping residual.
4. **Consistent coupled equilibrium (`IsConsistentIndirectEquilibrium`) and Brouwer existence
   (`exists_consistentIndirectEquilibrium`)**: defines a self-consistent coupled solution
   $(\kappa, \pi^{q_i}, \pi^{r_i}, \pi^{\mathrm{ir}_i}, \eta, \pi^{q_p}, \pi^{r_p},
   \pi^{\mathrm{ir}_p})$ satisfying all coupled equations of Sections 4.1–4.3 simultaneously, and
   proves unconditionally via `TauCeti.brouwerFixedPoint_compactConvex_continuousOn` that such a
   consistent coupled equilibrium always exists.

## Main declarations

* `Papers.«arxiv-2408.09250».indirectDemandOfParking`,
  `Papers.«arxiv-2408.09250».indirectDemandOfParking_nonneg`,
  `Papers.«arxiv-2408.09250».indirectDemandOfParking_sum_le_one`,
  `Papers.«arxiv-2408.09250».indirectDemandOfParking_exists_pos`,
  `Papers.«arxiv-2408.09250».continuousOn_indirectDemandOfParking`.
* `Papers.«arxiv-2408.09250».indirectStepMap`,
  `Papers.«arxiv-2408.09250».indirectStepMap_mapsTo`,
  `Papers.«arxiv-2408.09250».continuousOn_indirectStepMap`.
* `Papers.«arxiv-2408.09250».indirectInitParkingDist`,
  `Papers.«arxiv-2408.09250».parkingAvail_indirectInitParkingDist`,
  `Papers.«arxiv-2408.09250».indirectIter`,
  `Papers.«arxiv-2408.09250».indirectIter_mem_standardSimplex`,
  `Papers.«arxiv-2408.09250».indirectResidual`.
* `Papers.«arxiv-2408.09250».IsConsistentIndirectEquilibrium`,
  `Papers.«arxiv-2408.09250».isConsistentIndirectEquilibrium_of_isFixedPt`,
  `Papers.«arxiv-2408.09250».exists_consistentIndirectEquilibrium`.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 4.3
  (`Overall Procedure to Compute the Solution`, Algorithm 1, lines 576–603).

-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2408_09250

private lemma parkingAvail_props {N_bar_p : ℕ} {pi_p : Fin (N_bar_p + 1) → ℝ}
    (hpi : pi_p ∈ standardSimplex N_bar_p) :
    parkingAvail N_bar_p pi_p 0 = 1 ∧ (∀ k, 0 ≤ parkingAvail N_bar_p pi_p k) ∧
      Antitone (parkingAvail N_bar_p pi_p) :=
  let hprob := (mem_standardSimplex_iff N_bar_p).mp hpi
  let hnn := (ProbabilityTheory.isProbDist_iff.mp hprob).1
  ⟨parkingAvail_zero hprob, parkingAvail_nonneg hnn, parkingAvail_antitone hnn⟩

/-! ### 1. Coupled in-plane demand map $\pi^{\mathrm{ir}_p} \mapsto \eta$ -/

section IndirectDemandMap

/-- In-plane spare demand probability distribution $\eta_d$ induced by a candidate average
parking-orbit distribution $\pi_p \in \Delta_{q_p + r_p}$ via Eqs. (34), (37), and (39). -/
noncomputable def indirectDemandOfParking (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (q_p r_p : ℕ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (pi_p : Fin (q_p + r_p + 1) → ℝ) (hpi : pi_p ∈ standardSimplex (q_p + r_p)) (d : ℕ) : ℝ :=
  inPlaneDemandDist q_i r_i
    (inPlanePiR q_i r_i N_sat k_i lam (parkingAvail (q_p + r_p) pi_p)
      hq_i hN_i hk_i hlam
      (parkingAvail_zero ((mem_standardSimplex_iff (q_p + r_p)).mp hpi))
      (parkingAvail_nonneg
        (ProbabilityTheory.isProbDist_iff.mp ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1)
      (parkingAvail_antitone
        (ProbabilityTheory.isProbDist_iff.mp ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1))
    d

/-- Definitional formula for `indirectDemandOfParking`. -/
theorem indirectDemandOfParking_def :
    indirectDemandOfParking = fun (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (q_p r_p : ℕ)
      (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
      (pi_p : Fin (q_p + r_p + 1) → ℝ) (hpi : pi_p ∈ standardSimplex (q_p + r_p)) (d : ℕ) ↦
      inPlaneDemandDist q_i r_i
        (inPlanePiR q_i r_i N_sat k_i lam (parkingAvail (q_p + r_p) pi_p)
          hq_i hN_i hk_i hlam
          (parkingAvail_zero ((mem_standardSimplex_iff (q_p + r_p)).mp hpi))
          (parkingAvail_nonneg
            (ProbabilityTheory.isProbDist_iff.mp
              ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1)
          (parkingAvail_antitone
            (ProbabilityTheory.isProbDist_iff.mp
              ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1))
        d := by
  rfl

/-- Evaluation formula for `indirectDemandOfParking`. -/
@[simp, grind =] theorem indirectDemandOfParking_apply (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p : ℕ) (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (pi_p : Fin (q_p + r_p + 1) → ℝ) (hpi : pi_p ∈ standardSimplex (q_p + r_p)) (d : ℕ) :
    indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi d =
      inPlaneDemandDist q_i r_i
        (inPlanePiR q_i r_i N_sat k_i lam (parkingAvail (q_p + r_p) pi_p)
          hq_i hN_i hk_i hlam
          (parkingAvail_zero ((mem_standardSimplex_iff (q_p + r_p)).mp hpi))
          (parkingAvail_nonneg
            (ProbabilityTheory.isProbDist_iff.mp
              ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1)
          (parkingAvail_antitone
            (ProbabilityTheory.isProbDist_iff.mp
              ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1))
        d := by
  rfl

/-- Nonnegativity of `indirectDemandOfParking`. -/
theorem indirectDemandOfParking_nonneg (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (q_p r_p : ℕ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    {pi_p : Fin (q_p + r_p + 1) → ℝ} (hpi : pi_p ∈ standardSimplex (q_p + r_p)) (d : ℕ) :
    0 ≤ indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi d := by
  rw [indirectDemandOfParking_apply]
  exact inPlaneDemandDist_nonneg q_i r_i (isProbDist_inPlanePiR.nonneg) d

/-- Every finite partial sum of `indirectDemandOfParking` is bounded above by `1`. -/
theorem indirectDemandOfParking_sum_le_one (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (q_p r_p : ℕ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    {pi_p : Fin (q_p + r_p + 1) → ℝ} (hpi : pi_p ∈ standardSimplex (q_p + r_p)) (n : ℕ) :
    ∑ d ∈ Finset.range n,
      indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi d ≤ 1 := by
  let hv := parkingAvail_props hpi
  let pi_r := inPlanePiR q_i r_i N_sat k_i lam (parkingAvail (q_p + r_p) pi_p)
    hq_i hN_i hk_i hlam hv.1 hv.2.1 hv.2.2
  let M := inPlaneDemandMax q_i r_i + 1
  have hle : ∑ d ∈ Finset.range n, inPlaneDemandDist q_i r_i pi_r d ≤
      ∑ d ∈ Finset.range (max n M), inPlaneDemandDist q_i r_i pi_r d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n M))
      fun d _ _ ↦ inPlaneDemandDist_nonneg q_i r_i isProbDist_inPlanePiR.nonneg d
  have htail : ∑ d ∈ Finset.range (max n M), inPlaneDemandDist q_i r_i pi_r d =
      ∑ d ∈ Finset.range M, inPlaneDemandDist q_i r_i pi_r d := by
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_right n M)) fun d _ hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hnot
    exact inPlaneDemandDist_of_gt q_i r_i pi_r (Nat.lt_of_succ_le hnot)
  simp only [indirectDemandOfParking_apply]
  calc
    ∑ d ∈ Finset.range n, inPlaneDemandDist q_i r_i pi_r d
      ≤ ∑ d ∈ Finset.range (max n M), inPlaneDemandDist q_i r_i pi_r d := hle
    _ = ∑ d ∈ Finset.range M, inPlaneDemandDist q_i r_i pi_r d := htail
    _ = 1 := inPlaneDemandDist_sum_one q_i r_i isProbDist_inPlanePiR

/-- Existence of positive batch demand `d ≥ 1` in `indirectDemandOfParking`. -/
theorem indirectDemandOfParking_exists_pos (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (q_p r_p : ℕ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    {pi_p : Fin (q_p + r_p + 1) → ℝ} (hpi : pi_p ∈ standardSimplex (q_p + r_p)) :
    ∃ d, 1 ≤ d ∧
      0 < indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi d := by
  obtain ⟨j, hj_le, hj_pos⟩ :=
    inPlanePiR_exists_le_pos (q_i := q_i) (r_i := r_i) (N_sat := N_sat) (k_i := k_i) (lam := lam)
      (κ := parkingAvail (q_p + r_p) pi_p) (hq := hq_i) (hN := hN_i) (hk := hk_i) (hlam := hlam)
      (hκ0 := parkingAvail_zero ((mem_standardSimplex_iff (q_p + r_p)).mp hpi))
      (hκ_nonneg := parkingAvail_nonneg (ProbabilityTheory.isProbDist_iff.mp
        ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1)
      (hκ_anti := parkingAvail_antitone (ProbabilityTheory.isProbDist_iff.mp
        ((mem_standardSimplex_iff (q_p + r_p)).mp hpi)).1)
  simpa only [indirectDemandOfParking_apply] using
    inPlaneDemandDist_exists_pos_of_le q_i r_i isProbDist_inPlanePiR.nonneg hj_le hj_pos

/-- Continuity of `pi_p ↦ indirectDemandOfParking ... pi_p hpi d` on
`standardSimplex (q_p + r_p)`. -/
theorem continuousOn_indirectDemandOfParking (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (q_p r_p : ℕ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam) (d : ℕ) :
    ContinuousOn
      (fun pi_p : Fin (q_p + r_p + 1) → ℝ ↦
        @dite ℝ (pi_p ∈ standardSimplex (q_p + r_p)) (Classical.propDecidable _)
          (fun hpi ↦
            indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi d)
          (fun _ ↦ 0))
      (standardSimplex (q_p + r_p)) := by
  let piR_ext : (Fin (q_p + r_p + 1) → ℝ) → (Fin (q_i + r_i + 1) → ℝ) :=
    fun pi_p ↦ @dite (Fin (q_i + r_i + 1) → ℝ) (pi_p ∈ standardSimplex (q_p + r_p))
      (Classical.propDecidable _)
      (fun hpi ↦ inPlanePiR q_i r_i N_sat k_i lam (parkingAvail (q_p + r_p) pi_p)
        hq_i hN_i hk_i hlam (parkingAvail_props hpi).1 (parkingAvail_props hpi).2.1
        (parkingAvail_props hpi).2.2)
      (fun _ ↦ 0)
  have hpiR_cont : ContinuousOn piR_ext (standardSimplex (q_p + r_p)) :=
    continuousOn_inPlanePiR_of_parkingAvail (q_p + r_p) q_i r_i N_sat k_i hq_i hN_i hk_i hlam
  refine ((continuous_inPlaneDemandDist q_i r_i d).comp_continuousOn hpiR_cont).congr
    fun pi_p hpi ↦ ?_
  simp only [Function.comp_apply, piR_ext, dite_eq_left hpi, indirectDemandOfParking_apply]

end IndirectDemandMap

/-! ### 2. Coupled parking-orbit endomap on `standardSimplex (q_p + r_p)` -/

section IndirectStepMap

/-- One coupled fixed-point iteration step mapping a parking-orbit distribution $\pi_p$ to the
updated average parking-orbit distribution $\pi^{\mathrm{ir}_p}$ (Algorithm 1, lines 591–597). -/
noncomputable def indirectStepMap (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
    (pi_p : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  @dite (Fin (q_p + r_p + 1) → ℝ) (pi_p ∈ standardSimplex (q_p + r_p)) (Classical.propDecidable _)
    (fun hpi ↦ parkingPiIR q_p r_p k_p
      (indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi)
      mu_LV T_LV T_park T_mc
      (indirectDemandOfParking_nonneg q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
      (indirectDemandOfParking_sum_le_one q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
      (indirectDemandOfParking_exists_pos q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
      hmu hT_park)
    (fun _ ↦ pi_p)

/-- Definitional formula for `indirectStepMap`. -/
theorem indirectStepMap_def :
    indirectStepMap = fun (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
      (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
      (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
      (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
      (pi_p : Fin (q_p + r_p + 1) → ℝ) ↦
      @dite (Fin (q_p + r_p + 1) → ℝ) (pi_p ∈ standardSimplex (q_p + r_p))
        (Classical.propDecidable _)
        (fun hpi ↦ parkingPiIR q_p r_p k_p
          (indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi)
          mu_LV T_LV T_park T_mc
          (indirectDemandOfParking_nonneg q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
          (indirectDemandOfParking_sum_le_one q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
          (indirectDemandOfParking_exists_pos q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
          hmu hT_park)
        (fun _ ↦ pi_p) := by
  rfl

/-- Evaluation formula for `indirectStepMap` on `standardSimplex (q_p + r_p)`. -/
theorem indirectStepMap_apply_of_mem {q_i r_i N_sat k_i : ℕ} {lam : ℝ}
    {q_p r_p k_p : ℕ} {mu_LV T_LV T_park T_mc : ℝ}
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
    {pi_p : Fin (q_p + r_p + 1) → ℝ} (hpi : pi_p ∈ standardSimplex (q_p + r_p)) :
    indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_park pi_p =
      parkingPiIR q_p r_p k_p
        (indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi)
        mu_LV T_LV T_park T_mc
        (indirectDemandOfParking_nonneg q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
        (indirectDemandOfParking_sum_le_one q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
        (indirectDemandOfParking_exists_pos q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi)
        hmu hT_park := by
  simp only [indirectStepMap_def, dite_eq_left hpi]

/-- `indirectStepMap` maps `standardSimplex (q_p + r_p)` into itself. -/
theorem indirectStepMap_mapsTo (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p : ℕ) {k_p : ℕ} (hk_p : 1 ≤ k_p) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    Set.MapsTo
      (indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
        hq_i hN_i hk_i hlam hmu hT_park)
      (standardSimplex (q_p + r_p)) (standardSimplex (q_p + r_p)) := by
  intro pi_p hpi
  rw [indirectStepMap_apply_of_mem hq_i hN_i hk_i hlam hmu hT_park hpi]
  exact mem_standardSimplex_parkingPiIR q_p r_p hk_p _ mu_LV T_LV T_park T_mc _ _ _
    hmu hT_LV hT_park hT_mc hT_rel

/-- Continuity of `indirectStepMap` on `standardSimplex (q_p + r_p)`. -/
theorem continuousOn_indirectStepMap (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p : ℕ) {k_p : ℕ} (hk_p : 1 ≤ k_p) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    ContinuousOn
      (indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
        hq_i hN_i hk_i hlam hmu hT_park)
      (standardSimplex (q_p + r_p)) := by
  let s := standardSimplex (q_p + r_p)
  let η_ext : (Fin (q_p + r_p + 1) → ℝ) → ℕ → ℝ := fun pi_p d ↦
    @dite ℝ (pi_p ∈ s) (Classical.propDecidable _)
      (fun hpi ↦
        indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi d)
      (fun _ ↦ 0)
  have hη_cont : ∀ d, ContinuousOn (fun pi_p ↦ η_ext pi_p d) s := fun d ↦
    continuousOn_indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam d
  have hη_nonneg : ∀ pi_p ∈ s, ∀ d, 0 ≤ η_ext pi_p d := fun pi_p hpi d ↦ by
    simp only [η_ext, dite_eq_left hpi]
    exact indirectDemandOfParking_nonneg q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi d
  have hη_sum : ∀ pi_p ∈ s, ∀ n, ∑ d ∈ Finset.range n, η_ext pi_p d ≤ 1 := fun pi_p hpi n ↦ by
    simp only [η_ext, dite_eq_left hpi]
    exact indirectDemandOfParking_sum_le_one q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi n
  have hη_pos : ∀ pi_p ∈ s, ∃ d, 1 ≤ d ∧ 0 < η_ext pi_p d := fun pi_p hpi ↦ by
    obtain ⟨d, hd, hpos⟩ :=
      indirectDemandOfParking_exists_pos q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi
    exact ⟨d, hd, by simpa only [η_ext, dite_eq_left hpi] using hpos⟩
  have hmain := continuousOn_parkingPiIR q_p r_p hk_p (s := s) (η := η_ext)
    (mu_LV := mu_LV) (T_LV := T_LV) (T_park := T_park) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hη_pos hmu hT_LV hT_park hT_mc hT_rel
  refine hmain.congr fun pi_p hpi ↦ ?_
  simp only [dite_eq_left hpi, indirectStepMap_apply_of_mem hq_i hN_i hk_i hlam hmu hT_park hpi]
  congr 1 with d
  simp only [η_ext, dite_eq_left hpi]

end IndirectStepMap

/-! ### 3. Algorithm 1 discrete-time iteration (`indirectInitParkingDist`, `indirectIter`) -/

section AlgorithmOne

/-- Initial full-stock parking distribution $\pi_p^{(0)} = e_0$, which induces
$\kappa^{(0)} = [1\ 1\ \cdots\ 1]^\top$ in Algorithm 1 (line 589). -/
noncomputable def indirectInitParkingDist (N_bar_p : ℕ) : Fin (N_bar_p + 1) → ℝ :=
  Pi.single 0 1

/-- Definitional formula for `indirectInitParkingDist`. -/
theorem indirectInitParkingDist_def :
    indirectInitParkingDist = fun (N_bar_p : ℕ) ↦ (Pi.single 0 1 : Fin (N_bar_p + 1) → ℝ) := by
  rfl

/-- Evaluation formula for `indirectInitParkingDist`. -/
@[simp, grind =] theorem indirectInitParkingDist_apply (N_bar_p : ℕ) (i : Fin (N_bar_p + 1)) :
    indirectInitParkingDist N_bar_p i = (Pi.single 0 (1 : ℝ) : Fin (N_bar_p + 1) → ℝ) i := by
  rfl

/-- `indirectInitParkingDist N_bar_p` is a probability distribution. -/
theorem isProbDist_indirectInitParkingDist (N_bar_p : ℕ) :
    ProbabilityTheory.IsProbDist (indirectInitParkingDist N_bar_p) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · simp only [indirectInitParkingDist_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [indirectInitParkingDist_def, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]

/-- `indirectInitParkingDist N_bar_p` belongs to `standardSimplex N_bar_p`. -/
theorem mem_standardSimplex_indirectInitParkingDist (N_bar_p : ℕ) :
    indirectInitParkingDist N_bar_p ∈ standardSimplex N_bar_p :=
  (mem_standardSimplex_iff N_bar_p).mpr (isProbDist_indirectInitParkingDist N_bar_p)

/-- Under `indirectInitParkingDist N_bar_p`, the parking availability probability satisfies
$\kappa_k = 1$ for every $k \le \bar{N}_p$ (Algorithm 1, line 589). -/
theorem parkingAvail_indirectInitParkingDist (N_bar_p : ℕ) {k : ℕ} (hk : k ≤ N_bar_p) :
    parkingAvail N_bar_p (indirectInitParkingDist N_bar_p) k = 1 := by
  rw [parkingAvail_apply, indirectInitParkingDist_def]
  have hsum :
      (∑ j : Fin (N_bar_p + 1),
        if k ≤ stockLevel N_bar_p j then (Pi.single (0 : Fin (N_bar_p + 1)) (1 : ℝ)) j else 0) =
      ∑ j : Fin (N_bar_p + 1),
        (Pi.single (0 : Fin (N_bar_p + 1)) (1 : ℝ)) j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      have h0 : k ≤ stockLevel N_bar_p 0 := by
        rw [stockLevel_eq_sub]; simp only [Fin.val_zero, tsub_zero]; exact hk
      simp only [h0, ↓reduceIte]
    · simp only [Pi.single_eq_of_ne hj, ite_self]
  rw [hsum, Finset.sum_pi_single', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim]

/-- The $k$-th iterate $\pi_p^{(k)}$ of Algorithm 1 starting from `indirectInitParkingDist`. -/
noncomputable def indirectIter (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (k : ℕ) : Fin (q_p + r_p + 1) → ℝ :=
  (indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
    hq_i hN_i hk_i hlam hmu hT_park)^[k] (indirectInitParkingDist (q_p + r_p))

/-- Base case `k = 0` of `indirectIter`. -/
@[simp, grind =] theorem indirectIter_zero (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    indirectIter q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_park 0 = indirectInitParkingDist (q_p + r_p) := by
  rfl

/-- Inductive step `k + 1` of `indirectIter`. -/
@[simp, grind =] theorem indirectIter_succ (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (k : ℕ) :
    indirectIter q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_park (k + 1) =
      indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
        hq_i hN_i hk_i hlam hmu hT_park
        (indirectIter q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
          hq_i hN_i hk_i hlam hmu hT_park k) :=
  Function.iterate_succ_apply' _ _ _

/-- Every iterate `indirectIter ... k` remains inside `standardSimplex (q_p + r_p)`. -/
theorem indirectIter_mem_standardSimplex (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p : ℕ) {k_p : ℕ} (hk_p : 1 ≤ k_p) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) (k : ℕ) :
    indirectIter q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_park k ∈ standardSimplex (q_p + r_p) := by
  induction k with
  | zero => exact mem_standardSimplex_indirectInitParkingDist (q_p + r_p)
  | succ k ih =>
    rw [indirectIter_succ]
    exact indirectStepMap_mapsTo q_i r_i N_sat k_i lam q_p r_p hk_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_LV hT_park hT_mc hT_rel ih

/-- Single-step residual `dist (indirectStepMap ... pi_p) pi_p` measuring convergence of
Algorithm 1. -/
noncomputable def indirectResidual (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
    (pi_p : Fin (q_p + r_p + 1) → ℝ) : ℝ :=
  dist
    (indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_park pi_p)
    pi_p

/-- `indirectResidual` vanishes if and only if `pi_p` is a fixed point of `indirectStepMap`. -/
theorem indirectResidual_eq_zero_iff_isFixedPt (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
    (pi_p : Fin (q_p + r_p + 1) → ℝ) :
    indirectResidual q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
      hq_i hN_i hk_i hlam hmu hT_park pi_p = 0 ↔
      Function.IsFixedPt
        (indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
          hq_i hN_i hk_i hlam hmu hT_park)
        pi_p :=
  dist_eq_zero

end AlgorithmOne

/-! ### 4. Self-consistent coupled equilibrium and Brouwer fixed-point existence -/

section ConsistentEquilibrium

/-- Self-consistent coupled equilibrium predicate for the indirect resupply strategy
(Sections 4.1–4.3), stating that the parking availability probabilities $\kappa$, in-plane
distributions $(\pi^{q_i}, \pi^{r_i}, \pi^{\mathrm{ir}_i})$, in-plane demand probabilities
$\eta$, and parking distributions $(\pi^{q_p}, \pi^{r_p}, \pi^{\mathrm{ir}_p})$ are valid
probability distributions satisfying all coupled equations of Sections 4.1–4.3 simultaneously. -/
noncomputable def IsConsistentIndirectEquilibrium (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p k_p : ℕ) (mu_LV T_LV T_park T_mc : ℝ)
    (κ : ℕ → ℝ)
    (pi_qi pi_ri pi_iri : Fin (q_i + r_i + 1) → ℝ)
    (η : ℕ → ℝ)
    (pi_qp pi_rp pi_irp : Fin (q_p + r_p + 1) → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist pi_qi ∧
  ProbabilityTheory.IsProbDist pi_ri ∧
  ProbabilityTheory.IsProbDist pi_iri ∧
  ProbabilityTheory.IsProbDist pi_qp ∧
  ProbabilityTheory.IsProbDist pi_rp ∧
  ProbabilityTheory.IsProbDist pi_irp ∧
  (∀ k, κ k = parkingAvail (q_p + r_p) pi_irp k) ∧
  pi_qi = inPlaneReplenishMatrix q_i r_i κ *ᵥ pi_ri ∧
  pi_ri = inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ pi_qi ∧
  pi_iri =
    (1 / (k_i : ℝ)) •
      ∑ t ∈ Finset.range k_i, (failureMatrix (q_i + r_i) N_sat lam ^ t) *ᵥ pi_qi ∧
  (∀ d, η d = inPlaneDemandDist q_i r_i pi_ri d) ∧
  pi_qp = parkingRToQTransition q_p r_p η mu_LV T_LV T_park *ᵥ pi_rp ∧
  pi_rp = parkingQToRTransition q_p r_p η *ᵥ pi_qp ∧
  pi_irp =
    (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_qp /
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_qp +
        parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_rp)) •
      parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_qp +
    (parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_rp /
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_qp +
        parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_rp)) •
      parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_rp

/-- Every fixed point $\pi_p \in \Delta_{q_p + r_p}$ of `indirectStepMap` yields a tuple
$(\kappa, \pi^{q_i}, \pi^{r_i}, \pi^{\mathrm{ir}_i}, \eta, \pi^{q_p}, \pi^{r_p},
\pi^{\mathrm{ir}_p})$ with $\pi^{\mathrm{ir}_p} = \pi_p$ satisfying
`IsConsistentIndirectEquilibrium`. -/
theorem isConsistentIndirectEquilibrium_of_isFixedPt
    (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p : ℕ) {k_p : ℕ} (hk_p : 1 ≤ k_p) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc)
    {pi_p : Fin (q_p + r_p + 1) → ℝ} (hpi : pi_p ∈ standardSimplex (q_p + r_p))
    (hfix :
      Function.IsFixedPt
        (indirectStepMap q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
          hq_i hN_i hk_i hlam hmu hT_park)
        pi_p) :
    ∃ (κ : ℕ → ℝ)
      (pi_qi pi_ri pi_iri : Fin (q_i + r_i + 1) → ℝ)
      (η : ℕ → ℝ)
      (pi_qp pi_rp pi_irp : Fin (q_p + r_p + 1) → ℝ),
      pi_irp = pi_p ∧
      IsConsistentIndirectEquilibrium q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
        κ pi_qi pi_ri pi_iri η pi_qp pi_rp pi_irp := by
  let hv := parkingAvail_props hpi
  let κ := parkingAvail (q_p + r_p) pi_p
  let pi_qi := inPlanePiQ q_i r_i N_sat k_i lam κ hq_i hN_i hk_i hlam hv.1 hv.2.1 hv.2.2
  let pi_ri := inPlanePiR q_i r_i N_sat k_i lam κ hq_i hN_i hk_i hlam hv.1 hv.2.1 hv.2.2
  let pi_iri := inPlanePiIR q_i r_i N_sat k_i lam κ hq_i hN_i hk_i hlam hv.1 hv.2.1 hv.2.2
  let η := indirectDemandOfParking q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam pi_p hpi
  have hη_nn := indirectDemandOfParking_nonneg q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi
  have hη_sum :=
    indirectDemandOfParking_sum_le_one q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi
  have hη_pos :=
    indirectDemandOfParking_exists_pos q_i r_i N_sat k_i lam q_p r_p hq_i hN_i hk_i hlam hpi
  let pi_qp := parkingPiQ q_p r_p η mu_LV T_LV T_park hη_nn hη_sum hη_pos hmu hT_park
  let pi_rp := parkingPiR q_p r_p η mu_LV T_LV T_park hη_nn hη_sum hη_pos hmu hT_park
  let pi_irp :=
    parkingPiIR q_p r_p k_p η mu_LV T_LV T_park T_mc hη_nn hη_sum hη_pos hmu hT_park
  have hpi_eq : pi_irp = pi_p := by
    have hstep := indirectStepMap_apply_of_mem (r_i := r_i) (k_p := k_p) (T_LV := T_LV)
      (T_mc := T_mc) hq_i hN_i hk_i hlam hmu hT_park hpi
    exact hstep.symm.trans hfix
  refine ⟨κ, pi_qi, pi_ri, pi_iri, η, pi_qp, pi_rp, pi_irp, hpi_eq,
    isProbDist_inPlanePiQ, isProbDist_inPlanePiR, isProbDist_inPlanePiIR,
    isProbDist_parkingPiQ, isProbDist_parkingPiR,
    isProbDist_parkingPiIR q_p r_p hk_p η mu_LV T_LV T_park T_mc
      hη_nn hη_sum hη_pos hmu hT_LV hT_park hT_mc hT_rel,
    fun k ↦ by simp only [κ, hpi_eq],
    inPlanePiQ_eq_mulVec, inPlanePiR_eq_mulVec, ?_,
    fun d ↦ indirectDemandOfParking_apply _ _ _ _ _ _ _ _ _ _ _ _ _ d,
    parkingPiQ_eq_mulVec, parkingPiR_eq_mulVec, ?_⟩
  · ext i; dsimp only [pi_iri, pi_qi]
    rw [Pi.smul_apply, smul_eq_mul, inPlanePiIR_apply, Finset.sum_apply]
  · ext i; exact parkingPiIR_apply _ _ _ _ _ _ _ _ _ _ _ _ _ i

/-- **Existence of a self-consistent coupled equilibrium for indirect resupply** (Section 4.3,
Algorithm 1): for every valid parameter tuple `(q_i, r_i, N_sat, k_i, lam, q_p, r_p, k_p, mu_LV,
T_LV, T_park, T_mc)`, there exists a coupled tuple satisfying
`IsConsistentIndirectEquilibrium`. -/
theorem exists_consistentIndirectEquilibrium (q_i r_i N_sat k_i : ℕ) (lam : ℝ)
    (q_p r_p : ℕ) {k_p : ℕ} (hk_p : 1 ≤ k_p) (mu_LV T_LV T_park T_mc : ℝ)
    (hq_i : 1 ≤ q_i) (hN_i : 1 ≤ N_sat) (hk_i : 1 ≤ k_i) (hlam : 0 < lam)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    ∃ (κ : ℕ → ℝ)
      (pi_qi pi_ri pi_iri : Fin (q_i + r_i + 1) → ℝ)
      (η : ℕ → ℝ)
      (pi_qp pi_rp pi_irp : Fin (q_p + r_p + 1) → ℝ),
      IsConsistentIndirectEquilibrium q_i r_i N_sat k_i lam q_p r_p k_p mu_LV T_LV T_park T_mc
        κ pi_qi pi_ri pi_iri η pi_qp pi_rp pi_irp := by
  obtain ⟨pi_p, hpi, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn
      (isCompact_standardSimplex (q_p + r_p))
      (convex_standardSimplex (q_p + r_p))
      (nonempty_standardSimplex (q_p + r_p))
      (continuousOn_indirectStepMap q_i r_i N_sat k_i lam q_p r_p hk_p mu_LV T_LV T_park T_mc
        hq_i hN_i hk_i hlam hmu hT_LV hT_park hT_mc hT_rel)
      (indirectStepMap_mapsTo q_i r_i N_sat k_i lam q_p r_p hk_p mu_LV T_LV T_park T_mc
        hq_i hN_i hk_i hlam hmu hT_LV hT_park hT_mc hT_rel)
  obtain ⟨κ, pi_qi, pi_ri, pi_iri, η, pi_qp, pi_rp, pi_irp, _, hcons⟩ :=
    isConsistentIndirectEquilibrium_of_isFixedPt q_i r_i N_sat k_i lam q_p r_p hk_p
      mu_LV T_LV T_park T_mc hq_i hN_i hk_i hlam hmu hT_LV hT_park hT_mc hT_rel hpi hfix
  exact ⟨κ, pi_qi, pi_ri, pi_iri, η, pi_qp, pi_rp, pi_irp, hcons⟩

end ConsistentEquilibrium

end Papers.arxiv_2408_09250
