module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs
public import Papers.arxiv_2405_08595.ExtendTwo
public import Papers.arxiv_2405_08595.OnlineGreedyTracking

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Upper Bound — Bounded Parallelism with Arbitrary Processing Times

Formalization of Theorem `thm:bounded_general_ub` (`main.tex:558-567`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`), combining `Extend(2)` job fixing
(`ExtendTwo.lean`) with `OnlineGreedyTracking` (`OnlineGreedyTracking.lean`).

## Main definitions

- `onlineGreedyTrackingGeneralAlg`: Combined `p_max`-lookahead online algorithm for bounded
  parallelism `g ≥ 2` and arbitrary flexible jobs with processing times at most `p_max`.

## Main results

- `bounded_general_nine_competitive` (`thm:bounded_general_ub`, `main.tex:558-560`):
  `onlineGreedyTrackingGeneralAlg` is `9`-competitive with `p_max` lookahead for bounded
  parallelism `g ≥ 2` and arbitrary processing times at most `p_max`.
- `domain_nonvacuity_witness`: Non-degenerate multi-job witnesses establishing joint
  inhabitability of `IsUniform`, `IsStrictlyAgreeable`, `IsAgreeable`, `IsRigidInstance`,
  `MaxProcLe`, `IsTrack`, and `IsFeasible` with strictly positive busy time.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Combined `9`-Competitive Algorithm (`thm:bounded_general_ub`) -/

/-- Combined `p_max`-lookahead online algorithm for bounded parallelism `g ≥ 2` and arbitrary
flexible jobs with processing times at most `p_max`: first fixes jobs to rigid intervals via
`Extend(2)` (`fixInstance`) and then assigns the resulting rigid jobs to machines via
`OnlineGreedyTracking`. -/
public noncomputable def onlineGreedyTrackingGeneralAlg {g : ℕ} (hg : 2 ≤ g)
    {p_max : ℝ} (hp : 0 < p_max) : OnlineAlgorithm (g : ℕ∞) p_max (MaxProcLe p_max) where
  run J _ := onlineGreedyTrackingSchedule g p_max (fixInstance J)
  feasible J hJ :=
    isFeasible_of_fixInstance
      (isFeasible_onlineGreedyTrackingSchedule hg (fixInstance J)
        (isRigidInstance_fixInstance J) (maxProcLe_fixInstance hJ))
  causal h J₁ J₂ hJ₁ hJ₂ t hpref hnew i := by
    simp only [onlineGreedyTrackingSchedule_start, onlineGreedyTrackingSchedule_machine,
      fixInstance_release]
    have hc_ext := extendTwoAlg.causal h J₁ J₂ trivial trivial t hpref
      (fun j hj ↦ by linarith [hnew j hj]) i
    refine ⟨hc_ext.1, fun hle ↦ ⟨(hc_ext.2 hle).1, ?_⟩⟩
    congr 1
    have hfix := fixInstance_causal_prefix h J₁ J₂ t p_max hpref hnew
    exact ogtPairs_causal_weak h (fixInstance J₁) (fixInstance J₂)
      (isRigidInstance_fixInstance J₁) (isRigidInstance_fixInstance J₂)
      hp (maxProcLe_fixInstance hJ₁) (maxProcLe_fixInstance hJ₂) t
      hfix.1 hfix.2 i (by rwa [fixInstance_release])

/-- Theorem (`thm:bounded_general_ub`, `main.tex:558-560`):
Combining `Extend(2)` job fixing with `OnlineGreedyTracking` yields a `9`-competitive online
algorithm with `p_max` lookahead for bounded parallelism `g ≥ 2` and arbitrary flexible jobs
with processing times at most `p_max`. -/
public theorem bounded_general_nine_competitive {g : ℕ} (hg : 2 ≤ g)
    {p_max : ℝ} (hp : 0 < p_max) :
    (onlineGreedyTrackingGeneralAlg hg hp).IsCompetitive 9 := by
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ Sstar hSstar
  dsimp [onlineGreedyTrackingGeneralAlg]
  rw [← busyTime_fixInstance J (onlineGreedyTrackingSchedule g p_max (fixInstance J))]
  have hspan := onlineGreedyTracking_span_bound hg (fixInstance J)
    (isRigidInstance_fixInstance J) (maxProcLe_fixInstance hJ)
  rw [span_fixInstance_eq_busyTime_extendTwo J, totalLoad_fixInstance J] at hspan
  have hext : busyTime J (extendTwoAlg.run J trivial) ≤ 5 * busyTime J Sstar :=
    extendTwoAlg_five_competitive.bound J trivial Sstar (hSstar.mono_parallelism le_top)
  have hload : totalLoad J ≤ (g : ℝ) * busyTime J Sstar :=
    totalLoad_le_mul_busyTime J Sstar hSstar
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h3_le : (3 / (g : ℝ)) * totalLoad J ≤ 3 * busyTime J Sstar := by
    have h1 : (3 / (g : ℝ)) * totalLoad J ≤ (3 / (g : ℝ)) * ((g : ℝ) * busyTime J Sstar) :=
      mul_le_mul_of_nonneg_left hload (by positivity)
    have h2 : (3 / (g : ℝ)) * ((g : ℝ) * busyTime J Sstar) = 3 * busyTime J Sstar := by
      field_simp [ne_of_gt hg_pos]
    linarith
  have hnn : 0 ≤ busyTime J Sstar := busyTime_nonneg J Sstar
  linarith

/-! ### Non-Degenerate Domain Non-Vacuity Witnesses -/

/-- Non-degenerate 3-job intended-domain witness establishing joint inhabitability of
`IsUniform`, `IsStrictlyAgreeable`, `IsAgreeable`, `MaxProcLe`, `IsRigidInstance`, `IsTrack`,
and `IsFeasible` with strictly positive busy time and optimal busy time. -/
public theorem domain_nonvacuity_witness :
    (∃ (J : JobInstance 3) (S : Schedule 3),
      IsUniform 2 J ∧ IsStrictlyAgreeable J ∧ IsAgreeable J ∧ MaxProcLe 2 J ∧
      IsFeasible (2 : ℕ∞) J S ∧ 0 < optBusyTime (2 : ℕ∞) J) ∧
    (∃ (J : JobInstance 3) (T : Finset (Fin 3)) (S : Schedule 3),
      IsRigidInstance J ∧ MaxProcLe 3 J ∧ IsTrack J T ∧ T.card = 2 ∧
      IsFeasible (2 : ℕ∞) J S ∧ 0 < busyTime J S) := by
  constructor
  · -- Flexible uniform strictly-agreeable 3-job instance with `p = 2` and non-trivial slack.
    let j0 : Job := ⟨0, 3, 2, by norm_num, by norm_num⟩
    let j1 : Job := ⟨1, 4, 2, by norm_num, by norm_num⟩
    let j2 : Job := ⟨4, 7, 2, by norm_num, by norm_num⟩
    let J : JobInstance 3 := ![j0, j1, j2]
    let S : Schedule 3 :=
      { start := ![1, 1, 4]
        machine := ![0, 0, 0] }
    have hU : IsUniform 2 J := isUniform_iff.mpr fun i ↦ by fin_cases i <;> rfl
    have hSA : IsStrictlyAgreeable J := isStrictlyAgreeable_iff.mpr fun a b ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [J, j0, j1, j2] <;> norm_num
    have hM : MaxProcLe 2 J := maxProcLe_iff.mpr fun i ↦ by
      fin_cases i <;> dsimp [J, j0, j1, j2] <;> norm_num
    have hF : IsFeasible (2 : ℕ∞) J S :=
      { release_le := fun i ↦ by fin_cases i <;> dsimp [J, S, j0, j1, j2] <;> norm_num
        end_le_deadline := fun i ↦ by fin_cases i <;> dsimp [J, S, j0, j1, j2] <;> norm_num
        parallelism_le := fun m t ↦ by
          have hle : (runningOn J S m t).card ≤ 2 := by
            by_cases h2 : (2 : Fin 3) ∈ runningOn J S m t
            · have hsub : runningOn J S m t ⊆ ({2} : Finset (Fin 3)) := by
                intro i hi
                have h2m := (mem_runningOn.mp h2).2
                have him := (mem_runningOn.mp hi).2
                rw [mem_jobInterval] at h2m him
                fin_cases i <;> dsimp [J, S, j0, j1, j2] at h2m him ⊢ <;>
                  first | (simp; done) | linarith
              exact le_trans (Finset.card_le_card hsub) (by simp)
            · have hsub : runningOn J S m t ⊆ ({0, 1} : Finset (Fin 3)) := by
                intro i hi
                fin_cases i
                · simp
                · simp
                · exact absurd hi h2
              exact le_trans (Finset.card_le_card hsub) (by decide)
          exact_mod_cast hle }
    have hopt_pos : 0 < optBusyTime (2 : ℕ∞) J := by
      have hge : (3 : ℝ) ≤ optBusyTime (2 : ℕ∞) J := by
        refine le_optBusyTime (by norm_num) fun S' hS' ↦ ?_
        have hload := totalLoad_le_mul_busyTime J S' hS'
        have htl : totalLoad J = 6 := by
          rw [totalLoad_eq_sum, Fin.sum_univ_three]
          dsimp [J, j0, j1, j2]; norm_num
        rw [htl] at hload
        norm_num at hload
        linarith
      linarith
    exact ⟨J, S, hU, hSA, hSA.isAgreeable, hM, hF, hopt_pos⟩
  · -- Rigid 3-job instance with varied processing times (`2, 3, 1 ≤ 3`) and a 2-job track.
    let j0 : Job := ⟨0, 2, 2, by norm_num, by norm_num⟩
    let j1 : Job := ⟨1, 4, 3, by norm_num, by norm_num⟩
    let j2 : Job := ⟨2, 3, 1, by norm_num, by norm_num⟩
    let J : JobInstance 3 := ![j0, j1, j2]
    let T : Finset (Fin 3) := {0, 2}
    let S : Schedule 3 :=
      { start := ![0, 1, 2]
        machine := ![0, 0, 0] }
    have hRig : IsRigidInstance J := isRigidInstance_iff.mpr fun i ↦ by
      rw [Job.isRigid_iff]; fin_cases i <;> dsimp [J, j0, j1, j2] <;> norm_num
    have hM : MaxProcLe 3 J := maxProcLe_iff.mpr fun i ↦ by
      fin_cases i <;> dsimp [J, j0, j1, j2] <;> norm_num
    have hT : IsTrack J T := isTrack_iff.mpr
      ⟨fun i _ ↦ hRig.isRigid i, fun a ha b hb hab ↦ by
        rw [Finset.mem_coe] at ha hb
        fin_cases a <;> fin_cases b <;> simp [T] at ha hb hab ⊢
        · dsimp [J, j0, j2]; norm_num
        · dsimp [J, j0, j2]; norm_num⟩
    have hF : IsFeasible (2 : ℕ∞) J S :=
      { release_le := fun i ↦ by fin_cases i <;> dsimp [J, S, j0, j1, j2] <;> norm_num
        end_le_deadline := fun i ↦ by fin_cases i <;> dsimp [J, S, j0, j1, j2] <;> norm_num
        parallelism_le := fun m t ↦ by
          have hle : (runningOn J S m t).card ≤ 2 := by
            by_cases h0 : (0 : Fin 3) ∈ runningOn J S m t
            · have hsub : runningOn J S m t ⊆ ({0, 1} : Finset (Fin 3)) := by
                intro i hi
                have h0m := (mem_runningOn.mp h0).2
                have him := (mem_runningOn.mp hi).2
                rw [mem_jobInterval] at h0m him
                fin_cases i <;> dsimp [J, S, j0, j1, j2] at h0m him ⊢ <;>
                  first | (simp; done) | linarith
              exact le_trans (Finset.card_le_card hsub) (by decide)
            · have hsub : runningOn J S m t ⊆ ({1, 2} : Finset (Fin 3)) := by
                intro i hi
                fin_cases i
                · exact absurd hi h0
                · simp
                · simp
              exact le_trans (Finset.card_le_card hsub) (by decide)
          exact_mod_cast hle }
    have hbt_pos : 0 < busyTime J S := by
      have hload := totalLoad_le_mul_busyTime J S hF
      have htl : totalLoad J = 6 := by
        rw [totalLoad_eq_sum, Fin.sum_univ_three]
        dsimp [J, j0, j1, j2]; norm_num
      rw [htl] at hload
      norm_num at hload
      linarith
    exact ⟨J, T, S, hRig, hM, hT, by decide, hF, hbt_pos⟩

end Papers.arxiv_2405_08595
