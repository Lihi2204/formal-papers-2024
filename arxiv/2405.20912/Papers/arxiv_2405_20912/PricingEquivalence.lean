module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2405_20912.PricingDMPSoundness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Appendix E Equivalence and General Partitioned SPPRC Abstraction

Formalization under standard Lean axioms of the repaired Appendix E Lemma 3 and Theorem 3
(`sections/appendix.tex`, Appendix E) and the general universe-polymorphic SPPRC
network-partition abstraction (`PartitionedSPPRC`, `sections/solution_approach.tex`) instantiated
on the disaggregated pricing networks `disaggPricingPartitionedSPPRCOfBinMono` /
`disaggPricingPartitionedSPPRC` from Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.exists_le_sinkLabel_of_sublabel_dominated`,
  `Papers.arxiv_2405_20912.sublabel_nondominated_of_unique_opt_binMono`,
  `Papers.arxiv_2405_20912.sublabel_nondominated_of_unique_opt_binInvariant`: repaired
  Appendix E Lemma 3 under `IsBinFsdMonotone` and bin-invariance.
- `Papers.arxiv_2405_20912.exists_nondom_sink_cover`,
  `Papers.arxiv_2405_20912.equivPricingNetworks_attains_min_cost`: repaired Appendix E Theorem 3
  showing exact single-representative enumeration over $s \in \mathcal{S}_q$ attains the minimum
  `dmpReducedCost`.
- `Papers.arxiv_2405_20912.PartitionedSPPRC`,
  `Papers.arxiv_2405_20912.disaggPricingPartitionedSPPRCOfBinMono`,
  `Papers.arxiv_2405_20912.disaggPricingPartitionedSPPRC`: universe-polymorphic partitioned SPPRC
  abstraction (properties (i)–(iii)) and its concrete DMP instantiation.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.3) and
  `sections/appendix.tex` (Appendix E, `arXiv:2405.20912v6`).

## Formalization notes

See `Papers/arxiv_2405_20912/README.md` for counterexamples to the unguarded literal Appendix E
Lemma 3 / Theorem 3 statements (`PricingEquivalenceCE`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Repaired Appendix E Lemma 3 and Theorem 3 -/

section AppendixEEquivalence

/-- Sharper no-worse-completion version of Appendix E Lemma 3 holding under time-bin FSD
monotonicity (`IsBinFsdMonotone`) even with optimal-route ties. -/
theorem exists_le_sinkLabel_of_sublabel_dominated (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ)
    (hmono : M.IsBinFsdMonotone)
    (S_opt : SinkLabel P) (hS_opt : IsFeasibleDMPSinkLabel P M dual q s S_opt)
    (j₀ : Fin P.numTasks) (rest sfx : List (Fin P.numTasks))
    (hpath : S_opt.path = (j₀ :: rest) ++ sfx) (L_dom : PricingLabel P)
    (hL_dom : IsFeasibleDMPLabel P M dual q s' L_dom) (hsafe : HasSafePerf P M q L_dom)
    (hdom : DominatesDMP P dual q s' L_dom
      (extendLabelsDMP P M dual q s' (initLabelDMP P M dual q s' S_opt.leaveTime j₀) rest)) :
    let S' := closeLabelDMP P M dual s
      (extendLabelsDMP P M dual q s (transferLabelDMP P dual s' s L_dom) sfx)
    IsFeasibleDMPSinkLabel P M dual q s S' ∧ S'.cost ≤ S_opt.cost ∧
      S'.leaveTime = L_dom.leaveTime ∧ S'.path = L_dom.path ++ sfx := by
  intro S'
  let st₀ := StochasticTravelModel.initTimingState P S_opt.leaveTime
  let st₁ := M.stepTimingState q st₀ j₀
  let L_init_s := initLabelDMP P M dual q s S_opt.leaveTime j₀
  let L_sub_s := extendLabelsDMP P M dual q s L_init_s rest
  have hf_opt := hS_opt.feasible
  rw [isFeasibleSinkLabel_def] at hf_opt
  rcases hf_opt with ⟨_, hnd, hc, hhor, _, hret, hrecs, _, _⟩
  have hev_eq : M.evalTaskSteps q st₀ S_opt.path =
      let res₁ := M.evalTaskSteps q st₀ (j₀ :: rest)
      let res₂ := M.evalTaskSteps q res₁.2 sfx
      (res₁.1 ++ res₂.1, res₂.2) := by
    rw [hpath, M.evalTaskSteps_append]
  have hrecs_sub : ∀ rec ∈ (M.evalTaskSteps q st₀ (j₀ :: rest)).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := fun rec hr ↦
    hrecs rec (by rw [hev_eq]; exact List.mem_append_left _ hr)
  have hrecs_sfx : ∀ rec ∈ (M.evalTaskSteps q (M.evalTaskSteps q st₁ rest).2 sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := fun rec hr ↦
    hrecs rec (by
      rw [hev_eq, StochasticTravelModel.evalTaskSteps_cons]
      exact List.mem_append_right _ hr)
  have hst_final : (M.evalTaskSteps q st₀ S_opt.path).2 =
      (M.evalTaskSteps q (M.evalTaskSteps q st₁ rest).2 sfx).2 := by
    rw [hev_eq, StochasticTravelModel.evalTaskSteps_cons]
  have hfinal_le_ret : (M.evalTaskSteps q st₀ S_opt.path).2.qTime ≤ S_opt.returnTime := by
    dsimp only at hret
    exact (Nat.le_add_right _ _).trans_eq hret
  have hrest_le_ret : (M.evalTaskSteps q st₁ rest).2.qTime ≤ S_opt.returnTime := by
    refine (M.evalTaskSteps_qTime_le_final q _ sfx).trans ?_
    rw [← hst_final]
    exact hfinal_le_ret
  have hst1_le_ret : st₁.qTime ≤ S_opt.returnTime :=
    (M.evalTaskSteps_qTime_le_final q st₁ rest).trans hrest_le_ret
  have hinit_f : IsFeasibleDMPLabel P M dual q s L_init_s := by
    refine isFeasibleDMPLabel_initLabelDMP P M dual q s S_opt.leaveTime j₀
      (hc j₀ (hpath ▸ List.mem_append_left _ (List.mem_cons_self ..)))
      (fun τ hτ ↦ hhor (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
        (Finset.mem_Icc.mp hτ).2.trans hst1_le_ret⟩)) ?_
    exact hrecs_sub ⟨j₀, st₁.dist, st₁.qTime⟩
      (by rw [StochasticTravelModel.evalTaskSteps_cons]; exact List.mem_cons_self ..)
  have hLsub_s_f : IsFeasibleDMPLabel P M dual q s L_sub_s := by
    refine isFeasibleDMPLabel_extendLabelsDMP L_init_s rest hinit_f
      (by rw [initLabelDMP_path, List.singleton_append]
          exact (List.nodup_append.mp (hpath ▸ hnd)).1)
      (fun i hi ↦ hc i (hpath ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hi)))
      (fun τ hτ ↦ by
        rw [initLabelDMP_leaveTime, initLabelDMP_toTimingState] at hτ
        exact hhor (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
          (Finset.mem_Icc.mp hτ).2.trans hrest_le_ret⟩))
      (fun rec hrec ↦ hrecs_sub rec (by
        rw [StochasticTravelModel.evalTaskSteps_cons]
        rw [initLabelDMP_toTimingState] at hrec
        exact List.mem_cons_of_mem _ hrec))
  have hLsub_ts : L_sub_s.toTimingState = (M.evalTaskSteps q st₁ rest).2 := by
    rw [extendLabelsDMP_toTimingState, initLabelDMP_toTimingState]
  have hLsub_lt : L_sub_s.leaveTime = S_opt.leaveTime := by
    rw [extendLabelsDMP_leaveTime, initLabelDMP_leaveTime]
  have hLsub_path : L_sub_s.path = j₀ :: rest := by
    rw [extendLabelsDMP_path, initLabelDMP_path, List.singleton_append]
  let L_end := extendLabelsDMP P M dual q s L_sub_s sfx
  have hLend_f : IsFeasibleDMPLabel P M dual q s L_end := by
    refine isFeasibleDMPLabel_extendLabelsDMP L_sub_s sfx hLsub_s_f
      (by rw [hLsub_path, ← hpath]; exact hnd)
      (fun i hi ↦ hc i (hpath ▸ List.mem_append_right _ hi))
      (fun τ hτ ↦ by
        rw [hLsub_lt, hLsub_ts] at hτ
        exact hhor (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
          (Finset.mem_Icc.mp hτ).2.trans (by rw [← hst_final]; exact hfinal_le_ret)⟩))
      (fun rec hrec ↦ hrecs_sfx rec (by rwa [hLsub_ts] at hrec))
  have hLend_lt : L_end.leaveTime = S_opt.leaveTime := by
    rw [extendLabelsDMP_leaveTime, hLsub_lt]
  have hLend_path : L_end.path = S_opt.path := by
    rw [extendLabelsDMP_path, hLsub_path, ← hpath]
  have hLend_ts : L_end.toTimingState = (M.evalTaskSteps q st₀ S_opt.path).2 := by
    have hev := hLend_f.feasible.eval_eq
    rw [hLend_lt, hLend_path] at hev
    exact hev.symm
  let S_close_s := closeLabelDMP P M dual s L_end
  have hSclose_s_f : IsFeasibleDMPSinkLabel P M dual q s S_close_s := by
    refine isFeasibleDMPSinkLabel_closeLabelDMP P M dual q s L_end hLend_f (fun τ hτ ↦ hhor ?_)
    have heq_rt : L_end.qTime + M.quantileTravelTime (P.binOf L_end.dist.median)
        (some L_end.lastTask) none = S_opt.returnTime := by
      rw [← PricingLabel.toTimingState_qTime L_end, ← PricingLabel.toTimingState_dist L_end,
        ← PricingLabel.toTimingState_loc L_end, hLend_ts]
      exact hret
    rw [hLend_lt, heq_rt] at hτ
    exact hτ
  have hSclose_cost : S_close_s.cost = S_opt.cost := by
    rw [hSclose_s_f.cost_eq, hS_opt.cost_eq, closeLabelDMP_leaveTime, closeLabelDMP_path,
      hLend_lt, hLend_path]
  have hLsub_tr : extendLabelsDMP P M dual q s' (initLabelDMP P M dual q s' S_opt.leaveTime j₀) rest
      = transferLabelDMP P dual s s' L_sub_s := by
    dsimp only [L_sub_s, L_init_s]
    rw [transferLabelDMP_extendLabelsDMP _ _ _ _ _ _ _ _ hinit_f.feasible.leaveTime_le_qTime,
      transferLabelDMP_initLabelDMP]
  have hLdom_s_f : IsFeasibleDMPLabel P M dual q s (transferLabelDMP P dual s' s L_dom) :=
    (isFeasibleDMPLabel_transferLabelDMP ..).mpr hL_dom
  have hsafe_s : HasSafePerf P M q (transferLabelDMP P dual s' s L_dom) :=
    (hasSafePerf_transferLabelDMP ..).mpr hsafe
  have hdom_s : DominatesDMP P dual q s (transferLabelDMP P dual s' s L_dom) L_sub_s := by
    have h1 := (dominatesDMP_transferLabelDMP_iff P dual q s' s _ _).mp (hLsub_tr ▸ hdom)
    rwa [transferLabelDMP_trans, transferLabelDMP_self] at h1
  obtain ⟨hS', hsink⟩ := dominatesDMP_suffix_sink_of_binMono hmono hLdom_s_f hLsub_s_f hsafe_s
    hdom_s sfx hSclose_s_f
  refine ⟨hS', hsink.cost_le.trans_eq hSclose_cost, ?_, ?_⟩
  · rw [closeLabelDMP_leaveTime, extendLabelsDMP_leaveTime, transferLabelDMP_leaveTime]
  · rw [closeLabelDMP_path, extendLabelsDMP_path, transferLabelDMP_path]

/-- Repaired Appendix E Lemma 3: under time-bin FSD monotonicity (`IsBinFsdMonotone`) and strict
optimality on distinct `(leaveTime, path)`, no safe DMP label of a distinct partial path in
$\mathcal{G}^{q,\tilde{s}}$ dominates any sublabel of the transferred optimal sink label. -/
theorem sublabel_nondominated_of_unique_opt_binMono (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ)
    (hmono : M.IsBinFsdMonotone)
    (S_opt : SinkLabel P) (hS_opt : IsFeasibleDMPSinkLabel P M dual q s S_opt)
    (huniq : ∀ S : SinkLabel P, IsFeasibleDMPSinkLabel P M dual q s S →
      (S.leaveTime ≠ S_opt.leaveTime ∨ S.path ≠ S_opt.path) → S_opt.cost < S.cost)
    (j₀ : Fin P.numTasks) (rest sfx : List (Fin P.numTasks))
    (hpath : S_opt.path = (j₀ :: rest) ++ sfx) (L_dom : PricingLabel P)
    (hL_dom : IsFeasibleDMPLabel P M dual q s' L_dom) (hsafe : HasSafePerf P M q L_dom)
    (hneq : L_dom.leaveTime ≠ S_opt.leaveTime ∨ L_dom.path ≠ j₀ :: rest) :
    ¬ DominatesDMP P dual q s' L_dom
        (extendLabelsDMP P M dual q s' (initLabelDMP P M dual q s' S_opt.leaveTime j₀) rest) := by
  intro hdom
  let S' := closeLabelDMP P M dual s
    (extendLabelsDMP P M dual q s (transferLabelDMP P dual s' s L_dom) sfx)
  obtain ⟨hS', hcost_le, htl, hp⟩ := exists_le_sinkLabel_of_sublabel_dominated P M dual q s s'
    hmono S_opt hS_opt j₀ rest sfx hpath L_dom hL_dom hsafe hdom
  by_cases hsame : S'.leaveTime = S_opt.leaveTime ∧ S'.path = S_opt.path
  · rcases hneq with h1 | h2
    · exact h1 (htl.symm.trans hsame.1)
    · exact h2 (List.append_cancel_right (hp.symm.trans (hsame.2.trans hpath)))
  · rw [not_and_or] at hsame
    exact absurd (huniq _ hS' hsame) (not_lt.mpr hcost_le)

/-- Repaired Appendix E Lemma 3 under bin-invariance (specialization of
`sublabel_nondominated_of_unique_opt_binMono`). -/
theorem sublabel_nondominated_of_unique_opt_binInvariant (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    (S_opt : SinkLabel P) (hS_opt : IsFeasibleDMPSinkLabel P M dual q s S_opt)
    (huniq : ∀ S : SinkLabel P, IsFeasibleDMPSinkLabel P M dual q s S →
      (S.leaveTime ≠ S_opt.leaveTime ∨ S.path ≠ S_opt.path) → S_opt.cost < S.cost)
    (j₀ : Fin P.numTasks) (rest sfx : List (Fin P.numTasks))
    (hpath : S_opt.path = (j₀ :: rest) ++ sfx) (L_dom : PricingLabel P)
    (hL_dom : IsFeasibleDMPLabel P M dual q s' L_dom) (hsafe : HasSafePerf P M q L_dom)
    (hneq : L_dom.leaveTime ≠ S_opt.leaveTime ∨ L_dom.path ≠ j₀ :: rest) :
    ¬ DominatesDMP P dual q s' L_dom
        (extendLabelsDMP P M dual q s' (initLabelDMP P M dual q s' S_opt.leaveTime j₀) rest) :=
  sublabel_nondominated_of_unique_opt_binMono P M dual q s s'
    (StochasticTravelModel.isBinFsdMonotone_of_binInvariant hbin)
    S_opt hS_opt huniq j₀ rest sfx hpath L_dom hL_dom hsafe hneq

private lemma prune_finset_nondom {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {dual : DualSolution P} {q : Fin P.numProfiles} {s' : Fin P.numSkills → ℕ} :
    ∀ n : ℕ, ∀ B : Finset (SinkLabel P), B.card ≤ n →
      (∀ S ∈ B, IsFeasibleDMPSinkLabel P M dual q s' S) →
      ∃ L ⊆ B, (∀ S₁ ∈ L, ∀ S₂ ∈ L, S₁ ≠ S₂ → ¬ DominatesDMPSink P dual s' S₁ S₂) ∧
        (∀ S ∈ B, ∃ S' ∈ L, DominatesDMPSink P dual s' S' S)
  | 0, B, hcard, hfeas => ⟨B, Finset.Subset.rfl, fun _ h₁ _ h₂ hne ↦ by
      have : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard); subst this; simp at h₁,
    fun S hS ↦ ⟨S, hS, DominatesDMPSink.refl P dual s' S⟩⟩
  | n + 1, B, hcard, hfeas => by
    classical
    by_cases hnd : ∀ S₁ ∈ B, ∀ S₂ ∈ B, S₁ ≠ S₂ → ¬ DominatesDMPSink P dual s' S₁ S₂
    · exact ⟨B, Finset.Subset.rfl, hnd, fun S hS ↦ ⟨S, hS, DominatesDMPSink.refl P dual s' S⟩⟩
    · push Not at hnd
      obtain ⟨S₁, h₁, S₂, h₂, hne, hdom⟩ := hnd
      have hcard' : (B.erase S₂).card ≤ n := by
        have := Finset.card_erase_lt_of_mem h₂; omega
      obtain ⟨L, hsub, hl_nd, hl_cov⟩ := prune_finset_nondom n (B.erase S₂) hcard'
        fun S hS ↦ hfeas S (Finset.mem_of_mem_erase hS)
      refine ⟨L, hsub.trans (Finset.erase_subset S₂ B), hl_nd, fun S hS ↦ ?_⟩
      by_cases hEq : S = S₂
      · subst hEq
        obtain ⟨S', hS', hdom'⟩ := hl_cov S₁ (Finset.mem_erase.mpr ⟨hne, h₁⟩)
        exact ⟨S', hS', hdom'.trans hdom⟩
      · exact hl_cov S (Finset.mem_erase.mpr ⟨hEq, hS⟩)

/-- Existence of a finite pairwise non-dominated sink cover in $\mathcal{G}^{q,\tilde{s}}$ covering
all feasible `DisaggTeamRoute`s of profile `q` via `DominatesDMPSink`. -/
theorem exists_nondom_sink_cover (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s' : Fin P.numSkills → ℕ) :
    ∃ L_nondom : Finset (SinkLabel P),
      (∀ S ∈ L_nondom, IsFeasibleDMPSinkLabel P M dual q s' S) ∧
      (∀ S₁ ∈ L_nondom, ∀ S₂ ∈ L_nondom, S₁ ≠ S₂ → ¬ DominatesDMPSink P dual s' S₁ S₂) ∧
      (∀ dtr : DisaggTeamRoute P M, dtr.teamRoute.profile = q →
        ∃ Lt ∈ L_nondom, DominatesDMPSink P dual s' Lt
          (transferSinkLabelDMP P dual dtr.skillComp s'
            (sinkLabelOfDisaggTeamRoute P M dual dtr))) := by
  classical
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  obtain ⟨s₀, hs₀⟩ := P.skillComps_nonempty q
  let toSink : TeamRoute P M → SinkLabel P := fun tr ↦
    if h : tr.profile = q then
      transferSinkLabelDMP P dual s₀ s' (sinkLabelOfDisaggTeamRoute P M dual
        ⟨tr, s₀, (P.mem_skillComps_iff tr.profile s₀).mp (h.symm ▸ hs₀)⟩)
    else sinkLabelOfDisaggTeamRoute P M dual
      ⟨tr, Classical.choose (P.skillComps_nonempty tr.profile),
       (P.mem_skillComps_iff _ _).mp (Classical.choose_spec (P.skillComps_nonempty tr.profile))⟩
  let B : Finset (SinkLabel P) :=
    (Finset.univ.filter (fun tr : TeamRoute P M ↦ tr.profile = q)).image toSink
  have hB : ∀ S ∈ B, IsFeasibleDMPSinkLabel P M dual q s' S := by
    intro S hS; rw [Finset.mem_image] at hS; obtain ⟨tr, htr, rfl⟩ := hS
    rw [Finset.mem_filter] at htr
    dsimp only [toSink]; rw [dite_eq_left htr.2]
    have htr_eq : ∀ q' : Fin P.numProfiles, tr.profile = q' →
        ∀ L : SinkLabel P, IsFeasibleDMPSinkLabel P M dual tr.profile s₀ L →
          IsFeasibleDMPSinkLabel P M dual q' s₀ L := by
      rintro q' rfl L h; exact h
    exact (isFeasibleDMPSinkLabel_transferSinkLabelDMP ..).mpr
      (htr_eq q htr.2 _ (isFeasibleDMPSinkLabel_sinkLabelOfDisaggTeamRoute P M dual
        ⟨tr, s₀, (P.mem_skillComps_iff tr.profile s₀).mp (htr.2.symm ▸ hs₀)⟩))
  obtain ⟨L_nondom, hsub, hnd, hcov⟩ := prune_finset_nondom B.card B le_rfl hB
  refine ⟨L_nondom, fun S hS ↦ hB S (hsub hS), hnd, fun dtr hq ↦ ?_⟩
  let S_ref := toSink dtr.teamRoute
  have hSref_mem : S_ref ∈ B := Finset.mem_image.mpr
    ⟨dtr.teamRoute, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  obtain ⟨Lt, hLt, hdom⟩ := hcov S_ref hSref_mem
  have hfe1 := hB S_ref hSref_mem
  have hfe2 : IsFeasibleDMPSinkLabel P M dual q s'
      (transferSinkLabelDMP P dual dtr.skillComp s' (sinkLabelOfDisaggTeamRoute P M dual dtr)) := by
    have hf := isFeasibleDMPSinkLabel_sinkLabelOfDisaggTeamRoute P M dual dtr
    rw [hq] at hf; exact (isFeasibleDMPSinkLabel_transferSinkLabelDMP ..).mpr hf
  have hSref_eq : S_ref = transferSinkLabelDMP P dual s₀ s' (sinkLabelOfDisaggTeamRoute P M dual
      ⟨dtr.teamRoute, s₀, (P.mem_skillComps_iff dtr.teamRoute.profile s₀).mp (hq.symm ▸ hs₀)⟩) :=
    dite_eq_left hq
  have hsame : DominatesDMPSink P dual s' S_ref
      (transferSinkLabelDMP P dual dtr.skillComp s' (sinkLabelOfDisaggTeamRoute P M dual dtr)) := by
    have hl : S_ref.leaveTime =
        (transferSinkLabelDMP P dual dtr.skillComp s'
          (sinkLabelOfDisaggTeamRoute P M dual dtr)).leaveTime := by
      rw [hSref_eq, transferSinkLabelDMP_leaveTime, sinkLabelOfDisaggTeamRoute_leaveTime,
        transferSinkLabelDMP_leaveTime, sinkLabelOfDisaggTeamRoute_leaveTime]
    have hr : S_ref.returnTime =
        (transferSinkLabelDMP P dual dtr.skillComp s'
          (sinkLabelOfDisaggTeamRoute P M dual dtr)).returnTime := by
      rw [hSref_eq, transferSinkLabelDMP_returnTime, sinkLabelOfDisaggTeamRoute_returnTime,
        transferSinkLabelDMP_returnTime, sinkLabelOfDisaggTeamRoute_returnTime]
    have hp : S_ref.path =
        (transferSinkLabelDMP P dual dtr.skillComp s'
          (sinkLabelOfDisaggTeamRoute P M dual dtr)).path := by
      rw [hSref_eq, transferSinkLabelDMP_path, sinkLabelOfDisaggTeamRoute_path,
        transferSinkLabelDMP_path, sinkLabelOfDisaggTeamRoute_path]
    have hc : S_ref.cost =
        (transferSinkLabelDMP P dual dtr.skillComp s'
          (sinkLabelOfDisaggTeamRoute P M dual dtr)).cost := by
      rw [hfe1.cost_eq, hfe2.cost_eq, hl, hp]
    exact (dominatesDMPSink_def ..).mpr ⟨by rw [hc, hl, hr], hl.ge, hr.le⟩
  exact ⟨Lt, hLt, hdom.trans hsame⟩

/-- Repaired Appendix E Theorem 3 (Appendix E, `sections/appendix.tex`):
given any finite set `L_nondom` of feasible DMP sink labels in $\mathcal{G}^{q,\tilde{s}}$ covering
every minimal-cost `DisaggTeamRoute` of profile `q` via `DominatesDMPSink`, explicit enumeration of
`transferSinkLabelDMP` over `(s, Lt) ∈ P.skillComps q ×ˢ L_nondom` attains the exact global
minimum `dmpReducedCost` over all `DisaggTeamRoute`s of profile `q`. -/
theorem equivPricingNetworks_attains_min_cost (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s' : Fin P.numSkills → ℕ) (L_nondom : Finset (SinkLabel P))
    (hfeas : ∀ Lt ∈ L_nondom, IsFeasibleDMPSinkLabel P M dual q s' Lt)
    (hcover : ∀ dtr : DisaggTeamRoute P M, dtr.teamRoute.profile = q →
      ∃ Lt ∈ L_nondom, DominatesDMPSink P dual s' Lt
        (transferSinkLabelDMP P dual dtr.skillComp s' (sinkLabelOfDisaggTeamRoute P M dual dtr)))
    (hne : ∃ dtr : DisaggTeamRoute P M, dtr.teamRoute.profile = q) :
    ∃ s_opt ∈ P.skillComps q, ∃ L_opt ∈ L_nondom,
      ∃ dtr_opt : DisaggTeamRoute P M,
        dtr_opt.teamRoute.profile = q ∧ dtr_opt.skillComp = s_opt ∧
        dmpReducedCost P M dual dtr_opt = (transferSinkLabelDMP P dual s' s_opt L_opt).cost ∧
        (∀ s ∈ P.skillComps q, ∀ Lt ∈ L_nondom,
          dmpReducedCost P M dual dtr_opt ≤ (transferSinkLabelDMP P dual s' s Lt).cost) ∧
        (∀ dtr : DisaggTeamRoute P M, dtr.teamRoute.profile = q →
          dmpReducedCost P M dual dtr_opt ≤ dmpReducedCost P M dual dtr) := by
  obtain ⟨dtr₀, hdtr₀⟩ := hne
  obtain ⟨L₀, hL₀, _⟩ := hcover dtr₀ hdtr₀
  obtain ⟨s₀, hs₀⟩ := P.skillComps_nonempty q
  let pairs := P.skillComps q ×ˢ L_nondom
  let costFn : (Fin P.numSkills → ℕ) × SinkLabel P → ℝ :=
    fun p ↦ (transferSinkLabelDMP P dual s' p.1 p.2).cost
  obtain ⟨⟨s_opt, L_opt⟩, hpair_mem, hpair_min⟩ := Finset.exists_min_image pairs costFn
    ⟨(s₀, L₀), Finset.mem_product.mpr ⟨hs₀, hL₀⟩⟩
  rw [Finset.mem_product] at hpair_mem
  have hSopt_f : IsFeasibleDMPSinkLabel P M dual q s_opt
      (transferSinkLabelDMP P dual s' s_opt L_opt) :=
    (isFeasibleDMPSinkLabel_transferSinkLabelDMP ..).mpr (hfeas L_opt hpair_mem.2)
  let dtr_opt := disaggTeamRouteOfSinkLabel P M q s_opt hpair_mem.1
    (transferSinkLabelDMP P dual s' s_opt L_opt) hSopt_f.feasible
  have hc_opt : dmpReducedCost P M dual dtr_opt =
      (transferSinkLabelDMP P dual s' s_opt L_opt).cost :=
    dmpReducedCost_disaggTeamRouteOfSinkLabel _ _ _ _ _ hpair_mem.1 _ hSopt_f
  refine ⟨s_opt, hpair_mem.1, L_opt, hpair_mem.2, dtr_opt, by simp [dtr_opt], by simp [dtr_opt],
    hc_opt, fun s hs Lt hLt ↦ hc_opt.symm ▸ hpair_min (s, Lt) (Finset.mem_product.mpr ⟨hs, hLt⟩),
    fun dtr hdtr ↦ ?_⟩
  obtain ⟨Lt, hLt, hdom⟩ := hcover dtr hdtr
  have hdom_tr := (dominatesDMPSink_transferSinkLabelDMP_iff P dual s' dtr.skillComp _ _).mp hdom
  rw [transferSinkLabelDMP_trans, transferSinkLabelDMP_self] at hdom_tr
  have hdtr_mem : (dtr.skillComp, Lt) ∈ pairs := Finset.mem_product.mpr
    ⟨(P.mem_skillComps_iff q dtr.skillComp).mpr (hdtr ▸ dtr.isAssignable), hLt⟩
  have h1 : dmpReducedCost P M dual dtr_opt ≤
    (transferSinkLabelDMP P dual s' dtr.skillComp Lt).cost := by
    rw [hc_opt]
    exact hpair_min (dtr.skillComp, Lt) hdtr_mem
  exact h1.trans (hdom_tr.cost_le.trans_eq (sinkLabelOfDisaggTeamRoute_cost P M dual dtr))

end AppendixEEquivalence

/-! ### General SPPRC Network-Partition Abstraction (`sections/solution_approach.tex`) -/

section PartitionedSPPRCSection

universe u₁ u₂ u₃ u₄ u₅ u₆

/-- Universe-polymorphic abstraction of a partitioned family of SPPRC pricing networks
$\mathcal{N} = \bigsqcup_{i \in I} \mathcal{N}_i$ satisfying properties (i)–(iii)
(`sections/solution_approach.tex`). -/
structure PartitionedSPPRC (I : Type u₁) (Net : Type u₂) (Path : Type u₃)
    (Label : Type u₄) (Sink : Type u₅) (Suffix : Type u₆) where
  /-- Partition of networks into parts indexed by `i : I`. -/
  part : I → Set Net
  /-- Distinct indices have disjoint network parts. -/
  part_disjoint : ∀ {i₁ i₂ : I} {G : Net}, G ∈ part i₁ → G ∈ part i₂ → i₁ = i₂
  /-- Every network belongs to some part `part i`. -/
  part_cover : ∀ G : Net, ∃ i : I, G ∈ part i
  /-- Underlying path of a partial label. -/
  pathOfLabel : Label → Path
  /-- Underlying path of a sink label. -/
  pathOfSink : Sink → Path
  /-- Feasible paths in part `i`. -/
  feasiblePath : I → Set Path
  /-- Feasible partial labels in network `G`. -/
  feasibleLabel : Net → Set Label
  /-- Feasible sink labels in network `G`. -/
  feasibleSink : Net → Set Sink
  /-- Accumulated cost of a partial label. -/
  labelCost : Label → ℝ
  /-- Total cost of a sink label. -/
  sinkCost : Sink → ℝ
  /-- Bijective transfer of a partial label from network `G₁` to `G₂`. -/
  transferLabel : Net → Net → Label → Label
  /-- Bijective transfer of a sink label from network `G₁` to `G₂`. -/
  transferSink : Net → Net → Sink → Sink
  /-- Extension of a partial label by a suffix to a sink label in `G`. -/
  extendSink : Net → Label → Suffix → Sink
  /-- Network-independent dominance conditions shared across `part i`. -/
  sharedDom : I → Set (Label × Label)
  /-- Network-dependent cost offset of a partial label in `G`. -/
  offsetCost : Net → Label → ℝ
  /-- Original dominance relation in network `G`. -/
  OrigDom : Net → Set (Label × Label)
  /-- Dominance relation on sink labels in network `G`. -/
  sinkDom : Net → Set (Sink × Sink)
  feasibleLabel_path : ∀ {i G L}, G ∈ part i → L ∈ feasibleLabel G →
    pathOfLabel L ∈ feasiblePath i
  feasibleSink_path : ∀ {i G S}, G ∈ part i → S ∈ feasibleSink G →
    pathOfSink S ∈ feasiblePath i
  pathOfLabel_transfer : ∀ G₁ G₂ L, pathOfLabel (transferLabel G₁ G₂ L) = pathOfLabel L
  pathOfSink_transfer : ∀ G₁ G₂ S, pathOfSink (transferSink G₁ G₂ S) = pathOfSink S
  feasibleLabel_transfer_iff : ∀ {i G₁ G₂ L}, G₁ ∈ part i → G₂ ∈ part i →
    (transferLabel G₁ G₂ L ∈ feasibleLabel G₂ ↔ L ∈ feasibleLabel G₁)
  feasibleSink_transfer_iff : ∀ {i G₁ G₂ S}, G₁ ∈ part i → G₂ ∈ part i →
    (transferSink G₁ G₂ S ∈ feasibleSink G₂ ↔ S ∈ feasibleSink G₁)
  transferSink_self : ∀ G S, transferSink G G S = S
  transferSink_trans : ∀ {i G₁ G₂ G₃ S}, G₁ ∈ part i → G₂ ∈ part i → G₃ ∈ part i →
    transferSink G₂ G₃ (transferSink G₁ G₂ S) = transferSink G₁ G₃ S
  offsetCost_transfer : ∀ {i G₁ G₂ L}, G₁ ∈ part i → G₂ ∈ part i →
    labelCost (transferLabel G₁ G₂ L) + offsetCost G₂ (transferLabel G₁ G₂ L) =
      labelCost L + offsetCost G₁ L
  sharedDom_transfer_left : ∀ {i G₁ G₂ L₁ L₂}, G₁ ∈ part i → G₂ ∈ part i →
    ((transferLabel G₁ G₂ L₁, L₂) ∈ sharedDom i ↔ (L₁, L₂) ∈ sharedDom i)
  sharedDom_transfer_right : ∀ {i G₁ G₂ L₁ L₂}, G₁ ∈ part i → G₂ ∈ part i →
    ((L₁, transferLabel G₁ G₂ L₂) ∈ sharedDom i ↔ (L₁, L₂) ∈ sharedDom i)
  adjDom_implies_origDom : ∀ {i G G' L₁ L₂}, G ∈ part i → G' ∈ part i →
    labelCost L₁ + offsetCost G L₁ ≤ labelCost L₂ + offsetCost G L₂ →
    (L₁, L₂) ∈ sharedDom i → (transferLabel G G' L₁, transferLabel G G' L₂) ∈ OrigDom G'
  sinkDom_refl : ∀ G S, (S, S) ∈ sinkDom G
  sinkDom_trans : ∀ {G S₁ S₂ S₃},
    (S₁, S₂) ∈ sinkDom G → (S₂, S₃) ∈ sinkDom G → (S₁, S₃) ∈ sinkDom G
  sinkDom_cost_le : ∀ {G S₁ S₂}, (S₁, S₂) ∈ sinkDom G → sinkCost S₁ ≤ sinkCost S₂
  sinkDom_transfer_iff : ∀ {i G₁ G₂ S₁ S₂}, G₁ ∈ part i → G₂ ∈ part i →
    ((S₁, S₂) ∈ sinkDom G₁ ↔ (transferSink G₁ G₂ S₁, transferSink G₁ G₂ S₂) ∈ sinkDom G₂)
  extendSink_sound : ∀ {i G L₁ L₂ sfx}, G ∈ part i →
    L₁ ∈ feasibleLabel G → L₂ ∈ feasibleLabel G →
    labelCost L₁ + offsetCost G L₁ ≤ labelCost L₂ + offsetCost G L₂ →
    (L₁, L₂) ∈ sharedDom i → extendSink G L₂ sfx ∈ feasibleSink G →
    extendSink G L₁ sfx ∈ feasibleSink G ∧
      (extendSink G L₁ sfx, extendSink G L₂ sfx) ∈ sinkDom G

namespace PartitionedSPPRC

section
variable {I : Type u₁} {Net : Type u₂} {Path : Type u₃} {Label : Type u₄} {Sink : Type u₅}
variable {Suffix : Type u₆} (sp : PartitionedSPPRC I Net Path Label Sink Suffix)

/-- Network-agnostic adjusted dominance rule on `part i`. -/
def AdjDom (i : I) (G : Net) (L₁ L₂ : Label) : Prop :=
  sp.labelCost L₁ + sp.offsetCost G L₁ ≤ sp.labelCost L₂ + sp.offsetCost G L₂ ∧
    (L₁, L₂) ∈ sp.sharedDom i

theorem adjDom_def (i : I) (G : Net) (L₁ L₂ : Label) :
    sp.AdjDom i G L₁ L₂ =
      (sp.labelCost L₁ + sp.offsetCost G L₁ ≤ sp.labelCost L₂ + sp.offsetCost G L₂ ∧
        (L₁, L₂) ∈ sp.sharedDom i) := by rfl

/-- Adjusted dominance is invariant under label transfer within `part i`. -/
theorem adjDom_transfer_iff {i : I} {G₁ G₂ : Net} (h₁ : G₁ ∈ sp.part i) (h₂ : G₂ ∈ sp.part i)
    (L₁ L₂ : Label) :
    sp.AdjDom i G₁ L₁ L₂ ↔ sp.AdjDom i G₂ (sp.transferLabel G₁ G₂ L₁) (sp.transferLabel G₁ G₂ L₂) :=
  by simp only [adjDom_def, sp.offsetCost_transfer h₁ h₂,
    (sp.sharedDom_transfer_left h₁ h₂).trans (sp.sharedDom_transfer_right h₁ h₂)]

/-- Property (iii): adjusted dominance in `G ∈ part i` implies original dominance in every
`G' ∈ part i`. -/
theorem adjDom_transfers_to_all_origDom {i : I} {G G' : Net} (h : G ∈ sp.part i)
    (h' : G' ∈ sp.part i) {L₁ L₂ : Label} (hadj : sp.AdjDom i G L₁ L₂) :
    (sp.transferLabel G G' L₁, sp.transferLabel G G' L₂) ∈ sp.OrigDom G' :=
  sp.adjDom_implies_origDom h h' hadj.1 hadj.2

/-- Exact single-representative pricing optimality over partition class `part i`. -/
theorem attains_min_cost_on_part {i : I} {G_ref : Net} (href : G_ref ∈ sp.part i)
    (nets : Finset Net) (hnets : ∀ G, G ∈ nets ↔ G ∈ sp.part i) (L_nondom : Finset Sink)
    (hfeas_ref : ∀ St ∈ L_nondom, St ∈ sp.feasibleSink G_ref)
    (hcover : ∀ G ∈ sp.part i, ∀ S : Sink, S ∈ sp.feasibleSink G →
      ∃ St ∈ L_nondom, (St, sp.transferSink G G_ref S) ∈ sp.sinkDom G_ref)
    (hne : ∃ G ∈ sp.part i, ∃ S : Sink, S ∈ sp.feasibleSink G) :
    ∃ G_opt ∈ sp.part i, ∃ S_opt ∈ L_nondom,
      sp.transferSink G_ref G_opt S_opt ∈ sp.feasibleSink G_opt ∧
      (∀ G ∈ sp.part i, ∀ S ∈ L_nondom,
        sp.sinkCost (sp.transferSink G_ref G_opt S_opt) ≤ sp.sinkCost (sp.transferSink G_ref G S)) ∧
      (∀ G ∈ sp.part i, ∀ S : Sink, S ∈ sp.feasibleSink G →
        sp.sinkCost (sp.transferSink G_ref G_opt S_opt) ≤ sp.sinkCost S) := by
  classical
  obtain ⟨G₀, hG₀, S₀, hS₀⟩ := hne
  obtain ⟨St₀, hSt₀, _⟩ := hcover G₀ hG₀ S₀ hS₀
  let pairs := nets ×ˢ L_nondom
  let costFn : Net × Sink → ℝ := fun p ↦ sp.sinkCost (sp.transferSink G_ref p.1 p.2)
  obtain ⟨⟨G_opt, S_opt⟩, hmem, hmin⟩ := Finset.exists_min_image pairs costFn
    ⟨(G₀, St₀), Finset.mem_product.mpr ⟨(hnets G₀).mpr hG₀, hSt₀⟩⟩
  rw [Finset.mem_product] at hmem
  have hGopt : G_opt ∈ sp.part i := (hnets G_opt).mp hmem.1
  refine ⟨G_opt, hGopt, S_opt, hmem.2,
    (sp.feasibleSink_transfer_iff href hGopt).mpr (hfeas_ref S_opt hmem.2),
    fun G hG S hS ↦ hmin (G, S) (Finset.mem_product.mpr ⟨(hnets G).mpr hG, hS⟩),
    fun G hG S hS ↦ ?_⟩
  obtain ⟨St, hSt, hdom⟩ := hcover G hG S hS
  have hdom' := (sp.sinkDom_transfer_iff href hG).mp hdom
  rw [sp.transferSink_trans hG href hG, sp.transferSink_self] at hdom'
  exact (hmin (G, St) (Finset.mem_product.mpr ⟨(hnets G).mpr hG, hSt⟩)).trans
    (sp.sinkDom_cost_le hdom')

end
end PartitionedSPPRC

/-- Concrete `PartitionedSPPRC` instantiation for the disaggregated pricing networks
$\mathcal{N}_q = \{\mathcal{G}^{q,s} : s \in \mathcal{S}_q\}$ under time-bin FSD monotonicity
(`IsBinFsdMonotone`). -/
noncomputable def disaggPricingPartitionedSPPRCOfBinMono (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P)
    (hmono : M.IsBinFsdMonotone) :
    PartitionedSPPRC (Fin P.numProfiles) P.DisaggProfile (ℕ × List (Fin P.numTasks))
      (PricingLabel P) (SinkLabel P) (List (Fin P.numTasks)) where
  part q := {g | g.1 = q}
  part_disjoint h₁ h₂ := h₁.symm.trans h₂
  part_cover g := ⟨g.1, rfl⟩
  pathOfLabel L := (L.leaveTime, L.path)
  pathOfSink S := (S.leaveTime, S.path)
  feasiblePath q := {p | p.2 ≠ [] ∧ p.2.Nodup ∧ (∀ j ∈ p.2, q ∈ P.compatProfiles j) ∧
    Finset.Icc p.1 (M.evalTaskSteps q (StochasticTravelModel.initTimingState P p.1) p.2).2.qTime ⊆
      P.horizon ∧
    ∀ rec ∈ (M.evalTaskSteps q (StochasticTravelModel.initTimingState P p.1) p.2).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist}
  feasibleLabel g := {L | IsFeasibleDMPLabel P M dual g.1 g.2.1 L ∧ HasSafePerf P M g.1 L}
  feasibleSink g := {S | IsFeasibleDMPSinkLabel P M dual g.1 g.2.1 S}
  labelCost L := L.cost
  sinkCost S := S.cost
  transferLabel g₁ g₂ L := transferLabelDMP P dual g₁.2.1 g₂.2.1 L
  transferSink g₁ g₂ S := transferSinkLabelDMP P dual g₁.2.1 g₂.2.1 S
  extendSink g L sfx := closeLabelDMP P M dual g.2.1 (extendLabelsDMP P M dual g.1 g.2.1 L sfx)
  sharedDom q := {p | p.1.lastTask = p.2.lastTask ∧
    (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → p.2.perf i ≤ p.1.perf i) ∧
    FinDist.FsdLeOn (P.earliestStart p.1.lastTask + P.procTime p.1.lastTask q)
      (P.extLatestFinish p.1.lastTask) p.1.dist p.2.dist ∧
    p.1.dist.median = p.2.dist.median ∧ p.1.qTime = p.2.qTime ∧ p.2.leaveTime ≤ p.1.leaveTime}
  offsetCost g L := labelWorkforcePenalty P dual g.2.1 L.leaveTime L.qTime
  OrigDom g := {p | DominatesAMP P g.1 p.1 p.2}
  sinkDom g := {p | DominatesDMPSink P dual g.2.1 p.1 p.2}
  feasibleLabel_path := fun {q g L} hg hL ↦ by
    have hgq : g.1 = q := hg
    rw [← hgq]
    have hf := hL.1.feasible
    have hq := congrArg StochasticTravelModel.PathTimingState.qTime hf.eval_eq
    rw [PricingLabel.toTimingState_qTime] at hq
    exact ⟨hf.path_ne_nil, hf.nodup, hf.compat, hq ▸ hf.horizon, hf.stepRecords_feasible⟩
  feasibleSink_path := fun {q g S} hg hS ↦ by
    have hgq : g.1 = q := hg
    rw [← hgq]
    have hf := hS.feasible
    refine ⟨hf.path_ne_nil, hf.nodup, hf.compat, fun τ hτ ↦ hf.horizon (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hτ).1, (Finset.mem_Icc.mp hτ).2.trans (by
        change (M.evalTaskSteps g.1 (StochasticTravelModel.initTimingState P S.leaveTime)
          S.path).2.qTime ≤ S.returnTime
        exact (Nat.le_add_right _ _).trans_eq hf.returnTime_eq)⟩), hf.stepRecords_feasible⟩
  pathOfLabel_transfer _ _ _ :=
    Prod.ext (transferLabelDMP_leaveTime ..) (transferLabelDMP_path ..)
  pathOfSink_transfer _ _ _ :=
    Prod.ext (transferSinkLabelDMP_leaveTime ..) (transferSinkLabelDMP_path ..)
  feasibleLabel_transfer_iff := fun {q g₁ g₂ L} h₁ h₂ ↦ by
    rcases g₁ with ⟨q₁, s₁, hs₁⟩
    rcases g₂ with ⟨q₂, s₂, hs₂⟩
    obtain rfl : q = q₁ := h₁.symm
    obtain rfl : q = q₂ := h₂.symm
    change (IsFeasibleDMPLabel P M dual q s₂ _ ∧ HasSafePerf P M q _) ↔
      (IsFeasibleDMPLabel P M dual q s₁ _ ∧ HasSafePerf P M q _)
    rw [isFeasibleDMPLabel_transferLabelDMP, hasSafePerf_transferLabelDMP]
  feasibleSink_transfer_iff := fun {q g₁ g₂ S} h₁ h₂ ↦ by
    rcases g₁ with ⟨q₁, s₁, hs₁⟩
    rcases g₂ with ⟨q₂, s₂, hs₂⟩
    obtain rfl : q = q₁ := h₁.symm
    obtain rfl : q = q₂ := h₂.symm
    exact isFeasibleDMPSinkLabel_transferSinkLabelDMP ..
  transferSink_self _ _ := transferSinkLabelDMP_self ..
  transferSink_trans _ _ _ := transferSinkLabelDMP_trans ..
  offsetCost_transfer _ _ := by
    simp only [transferLabelDMP_cost, transferLabelDMP_leaveTime, transferLabelDMP_qTime]; ring
  sharedDom_transfer_left _ _ := by
    simp only [Set.mem_ofPred_eq, transferLabelDMP_lastTask, transferLabelDMP_perf,
      transferLabelDMP_dist, transferLabelDMP_qTime, transferLabelDMP_leaveTime]
  sharedDom_transfer_right _ _ := by
    simp only [Set.mem_ofPred_eq, transferLabelDMP_lastTask, transferLabelDMP_perf,
      transferLabelDMP_dist, transferLabelDMP_qTime, transferLabelDMP_leaveTime]
  adjDom_implies_origDom := fun {q g g' L₁ L₂} h h' hcost hsh ↦ by
    rcases g with ⟨q₁, s₁, hs₁⟩
    rcases g' with ⟨q₂, s₂, hs₂⟩
    obtain rfl : q = q₁ := h.symm
    obtain rfl : q = q₂ := h'.symm
    exact ((dominatesDMP_transferLabelDMP_iff P dual q s₁ s₂ L₁ L₂).mp
      ((dominatesDMP_def ..).mpr ⟨hsh.1, hcost, hsh.2⟩)).to_dominatesAMP
  sinkDom_refl g S := DominatesDMPSink.refl P dual g.2.1 S
  sinkDom_trans h₁₂ h₂₃ := h₁₂.trans h₂₃
  sinkDom_cost_le h := h.cost_le
  sinkDom_transfer_iff _ _ := dominatesDMPSink_transferSinkLabelDMP_iff ..
  extendSink_sound := fun {q g L₁ L₂ sfx} h hL₁ hL₂ hcost hsh hclose₂ ↦ by
    rcases g with ⟨q₁, s₁, hs₁⟩
    obtain rfl : q = q₁ := h.symm
    exact dominatesDMP_suffix_sink_of_binMono hmono hL₁.1 hL₂.1 hL₁.2
      ((dominatesDMP_def ..).mpr ⟨hsh.1, hcost, hsh.2⟩) _ hclose₂

/-- Concrete `PartitionedSPPRC` instantiation for the disaggregated pricing networks
$\mathcal{N}_q = \{\mathcal{G}^{q,s} : s \in \mathcal{S}_q\}$ under bin-invariance
(specialization of `disaggPricingPartitionedSPPRCOfBinMono`). -/
noncomputable def disaggPricingPartitionedSPPRC (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v) :
    PartitionedSPPRC (Fin P.numProfiles) P.DisaggProfile (ℕ × List (Fin P.numTasks))
      (PricingLabel P) (SinkLabel P) (List (Fin P.numTasks)) :=
  disaggPricingPartitionedSPPRCOfBinMono P M dual
    (StochasticTravelModel.isBinFsdMonotone_of_binInvariant hbin)

section DisaggSPPRCAPI
variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
variable (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)

@[simp] theorem disaggPricingPartitionedSPPRC_part (q : Fin P.numProfiles) :
    (disaggPricingPartitionedSPPRC P M dual hbin).part q = {g | g.1 = q} := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_pathOfLabel (L : PricingLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).pathOfLabel L = (L.leaveTime, L.path) := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_pathOfSink (S : SinkLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).pathOfSink S = (S.leaveTime, S.path) := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_feasibleLabel (g : P.DisaggProfile)
    (L : PricingLabel P) :
    L ∈ (disaggPricingPartitionedSPPRC P M dual hbin).feasibleLabel g ↔
      (IsFeasibleDMPLabel P M dual g.1 g.2.1 L ∧ HasSafePerf P M g.1 L) := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_feasibleSink (g : P.DisaggProfile)
    (S : SinkLabel P) :
    S ∈ (disaggPricingPartitionedSPPRC P M dual hbin).feasibleSink g ↔
      IsFeasibleDMPSinkLabel P M dual g.1 g.2.1 S := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_labelCost (L : PricingLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).labelCost L = L.cost := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_sinkCost (S : SinkLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).sinkCost S = S.cost := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_transferLabel (g₁ g₂ : P.DisaggProfile)
    (L : PricingLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).transferLabel g₁ g₂ L =
      transferLabelDMP P dual g₁.2.1 g₂.2.1 L := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_transferSink (g₁ g₂ : P.DisaggProfile)
    (S : SinkLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).transferSink g₁ g₂ S =
      transferSinkLabelDMP P dual g₁.2.1 g₂.2.1 S := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_extendSink (g : P.DisaggProfile)
    (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (disaggPricingPartitionedSPPRC P M dual hbin).extendSink g L sfx =
      closeLabelDMP P M dual g.2.1 (extendLabelsDMP P M dual g.1 g.2.1 L sfx) := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_offsetCost (g : P.DisaggProfile)
    (L : PricingLabel P) :
    (disaggPricingPartitionedSPPRC P M dual hbin).offsetCost g L =
      labelWorkforcePenalty P dual g.2.1 L.leaveTime L.qTime := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_OrigDom (g : P.DisaggProfile)
    (L₁ L₂ : PricingLabel P) :
    (L₁, L₂) ∈ (disaggPricingPartitionedSPPRC P M dual hbin).OrigDom g ↔
      DominatesAMP P g.1 L₁ L₂ := by rfl
@[simp] theorem disaggPricingPartitionedSPPRC_sinkDom (g : P.DisaggProfile)
    (S₁ S₂ : SinkLabel P) :
    (S₁, S₂) ∈ (disaggPricingPartitionedSPPRC P M dual hbin).sinkDom g ↔
      DominatesDMPSink P dual g.2.1 S₁ S₂ := by rfl

end DisaggSPPRCAPI

end PartitionedSPPRCSection

end Papers.arxiv_2405_20912
