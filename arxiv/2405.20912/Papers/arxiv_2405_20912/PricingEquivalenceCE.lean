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

public import Papers.arxiv_2405_20912.PricingDMPSoundness
public import Papers.arxiv_2405_20912.PricingAMPCounterexample

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Appendix E Lemma 3 and Theorem 3

Counterexamples demonstrating two failure modes of the literal Appendix E Lemma 3 and Theorem 3
statements (Appendix E, `sections/appendix.tex`) from Hagn, Kolisch, Dall'Olio, and Weltge
(`arXiv:2405.20912v6`), proved under standard Lean axioms:

1. `appendixE_no_binInvariant_counterexample`: without bin-invariance (`numBins = 2`
   equal-cardinality bins, strictly positive distinct-arc deterministic travel times), an optimal
   sink label's sublabel can be dominated in a transferred pricing network
   $\mathcal{G}^{q,\tilde{s}}$
   by a safe label `L_dom` whose suffix completion becomes infeasible.
2. `appendixE_tie_counterexample`: even under bin-invariance (with equal-cardinality bins and
   strictly positive distinct-arc deterministic travel times), when two distinct routes tie for
   minimum reduced cost, a sublabel of one optimal sink label can be strictly dominated by a label
   whose completion yields an alternative optimal sink label.

Repaired statements under bin-invariance (`exists_le_sinkLabel_of_sublabel_dominated`,
`sublabel_nondominated_of_unique_opt_binInvariant`, and
`equivPricingNetworks_attains_min_cost`) live in `PricingEquivalence`.

## Main declarations

- `Papers.arxiv_2405_20912.appendixE_no_binInvariant_counterexample`
- `Papers.arxiv_2405_20912.appendixE_tie_counterexample`

## Source correspondence

- `sections/appendix.tex` (Appendix E, `arXiv:2405.20912v6`).

## Formalization notes

See `Papers/arxiv_2405_20912/README.md` for details of the Appendix E Lemma 3 / Theorem 3
counterexamples and repairs.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Counterexamples to Literal Appendix E Lemma 3 and Theorem 3 -/

section AppendixECounterexamples

private lemma sum_fin2 {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    (∑ k : Fin n, f k) = f ⟨0, hn ▸ by decide⟩ + f ⟨1, hn ▸ by decide⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma sum_fin3 {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 3) (f : Fin n → α) :
    (∑ k : Fin n, f k) =
      f ⟨0, hn ▸ by decide⟩ + f ⟨1, hn ▸ by decide⟩ + f ⟨2, hn ▸ by decide⟩ := by
  subst hn; exact Fin.sum_univ_three f

private lemma isAssignable_fin2 {n : ℕ} [NeZero n] (hn : n = 2) (req s : Fin n → ℕ)
    (hsum : s ⟨0, hn ▸ by decide⟩ + s ⟨1, hn ▸ by decide⟩ = req ⟨0, hn ▸ by decide⟩)
    (h1 : req ⟨1, hn ▸ by decide⟩ ≤ s ⟨1, hn ▸ by decide⟩) :
    IsAssignableSkillComp req s := by
  subst hn
  rw [isAssignableSkillComp_def, Fin.sum_univ_two]
  refine ⟨hsum, fun k' ↦ ?_⟩
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases k'
  · simpa using hsum.ge
  · simpa using h1

private noncomputable def aeCeProblem : TaskRoutingProblem where
  numTasks := 4; numSkills := 2; numProfiles := 1; numBins := 2
  supply _ := 1; supply_pos _ := Nat.zero_lt_one
  req _ k := if k.1 = 0 then 1 else 0
  req_antitone _ k₁ k₂ h := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  compatProfiles _ := {0}; compatProfiles_nonempty _ := ⟨0, by simp⟩
  procTime _ _ := 1; procTime_pos _ _ := Nat.zero_lt_one
  earliestStart i := if i.1 = 0 then 3 else 0
  latestFinish i := if i.1 = 0 then 6 else if i.1 = 1 then 10 else if i.1 = 2 then 12 else 4
  extLatestFinish i := if i.1 = 0 then 6 else if i.1 = 1 then 10 else if i.1 = 2 then 12 else 4
  es_le_lf i := by fin_cases i <;> simp
  lf_le_ext i := by fin_cases i <;> simp
  weight i := if i.1 = 0 then 10 else 0
  weight_nonneg i := by fin_cases i <;> norm_num
  horizon := Finset.range 16
  binSet b := if b.1 = 0 then Finset.Icc 0 7 else Finset.Icc 8 15
  binOf t := ⟨if t ≤ 7 then 0 else 1, by split_ifs <;> omega⟩
  binSet_subset b _ ht := by
    rw [Finset.mem_range]; split_ifs at ht <;> rw [Finset.mem_Icc] at ht <;> omega
  mem_binSet_iff _ ht b := twoBin_mem_iff (N := 8) ht b
  minServiceLevel := 1 / 2; alpha_nonneg := (by norm_num); alpha_le_one := (by norm_num)
  workforceQuantile := 1 / 2; gamma_nonneg := (by norm_num); gamma_le_one := (by norm_num)

private abbrev aeT0 : Fin aeCeProblem.numTasks := ⟨0, by decide⟩
private abbrev aeT1 : Fin aeCeProblem.numTasks := ⟨1, by decide⟩
private abbrev aeT2 : Fin aeCeProblem.numTasks := ⟨2, by decide⟩
private abbrev aeT3 : Fin aeCeProblem.numTasks := ⟨3, by decide⟩
private abbrev aeProf : Fin aeCeProblem.numProfiles := ⟨0, by decide⟩
private noncomputable def aeS0 : Fin aeCeProblem.numSkills → ℕ :=
  fun k ↦ if k.1 = 0 then 1 else 0
private noncomputable def aeS1 : Fin aeCeProblem.numSkills → ℕ :=
  fun k ↦ if k.1 = 1 then 1 else 0

private lemma aeS0_mem : aeS0 ∈ aeCeProblem.skillComps aeProf :=
  (aeCeProblem.mem_skillComps_iff aeProf aeS0).mpr
    (isAssignable_fin2 rfl (aeCeProblem.req aeProf) aeS0 rfl (by decide))

private lemma aeS1_mem : aeS1 ∈ aeCeProblem.skillComps aeProf :=
  (aeCeProblem.mem_skillComps_iff aeProf aeS1).mpr
    (isAssignable_fin2 rfl (aeCeProblem.req aeProf) aeS1 rfl (by decide))

private noncomputable def aeCeTravel : StochasticTravelModel aeCeProblem where
  detTravelTime u v := if u = v then 0 else 1
  delayDist b u v :=
    if u = none ∧ v = some aeT3 then FinDist.dirac 0
    else if u = none ∧ v = some aeT0 then FinDist.dirac 0
    else if u = some aeT3 ∧ v = some aeT0 then halfDist 0 2 (by decide)
    else if u = some aeT0 ∧ v = some aeT1 then halfDist 0 2 (by decide)
    else if b.1 = 1 ∧ u = some aeT1 ∧ v = some aeT2 then FinDist.dirac 0
    else if v = none then FinDist.dirac 0
    else FinDist.dirac 14

private noncomputable def aeCeDual : DualSolution aeCeProblem where
  mu i := if i.1 = 2 then 100 else 0
  delta k _ := if k.1 = 1 then -1 else 0
  mu_nonneg i := by fin_cases i <;> norm_num
  delta_nonpos k _ := by fin_cases k <;> norm_num

private lemma aeTravel_eq_map_of_delay {b : Fin aeCeProblem.numBins}
    {u v : aeCeProblem.Location} (huv : u ≠ v) {d : FinDist}
    (h : aeCeTravel.delayDist b u v = d) :
    aeCeTravel.travelTimeDist b u v = d.map (1 + ·) := by
  rw [StochasticTravelModel.travelTimeDist_def, h,
    show aeCeTravel.detTravelTime u v = 1 by simp [aeCeTravel, huv]]

private lemma ae_step_not_ext_of_delay14 {st : StochasticTravelModel.PathTimingState aeCeProblem}
    {j : Fin aeCeProblem.numTasks}
    (hd : aeCeTravel.delayDist (aeCeProblem.binOf st.dist.median) st.loc (some j) =
      FinDist.dirac 14) :
    ¬ SatisfiesExtTimeWindow aeCeProblem j (aeCeTravel.stepTimingState aeProf st j).dist := by
  let next := aeCeTravel.stepTimingState aeProf st j
  have htr : aeCeTravel.travelTimeDist (aeCeProblem.binOf st.dist.median) st.loc (some j) =
      FinDist.dirac (aeCeTravel.detTravelTime st.loc (some j) + 14) := by
    rw [StochasticTravelModel.travelTimeDist_def, hd, map_dirac]
  have hmem : max (st.dist.minSupport + (aeCeTravel.detTravelTime st.loc (some j) + 14))
      (aeCeProblem.earliestStart j) + 1 ∈ next.dist.support := by
    dsimp only [next]; rw [StochasticTravelModel.stepTimingState_def, htr,
      FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add, FinDist.support_dirac]
    exact Finset.mem_image.mpr ⟨st.dist.minSupport +
        (aeCeTravel.detTravelTime st.loc (some j) + 14),
      Finset.mem_image₂.mpr
        ⟨st.dist.minSupport, st.dist.minSupport_mem_support,
          aeCeTravel.detTravelTime st.loc (some j) + 14, by simp, rfl⟩, rfl⟩
  have hle : aeCeProblem.extLatestFinish j ≤ 12 := by fin_cases j <;> simp [aeCeProblem]
  exact ce_not_ext_of_support hmem (by omega)

private lemma ae_allowed_step {st : StochasticTravelModel.PathTimingState aeCeProblem}
    {j : Fin aeCeProblem.numTasks}
    (hext : SatisfiesExtTimeWindow aeCeProblem j (aeCeTravel.stepTimingState aeProf st j).dist) :
    (st.loc = none ∧ j = aeT3) ∨ (st.loc = none ∧ j = aeT0) ∨
      (st.loc = some aeT3 ∧ j = aeT0) ∨ (st.loc = some aeT0 ∧ j = aeT1) ∨
      (st.loc = some aeT1 ∧ j = aeT2 ∧ (aeCeProblem.binOf st.dist.median).1 = 1) := by
  by_contra hnot; apply ae_step_not_ext_of_delay14 _ hext
  simp only [aeCeTravel, Option.some.injEq, not_or, not_and] at hnot ⊢
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact absurd h1.2 (hnot.1 h1.1)
  · exact absurd h2.2 (hnot.2.1 h2.1)
  · exact absurd h3.2 (hnot.2.2.1 h3.1)
  · exact absurd h4.2 (hnot.2.2.2.1 h4.1)
  · exact absurd h5.1 (hnot.2.2.2.2 h5.2.1 h5.2.2)
  · cases h6
  · rfl

private lemma ae_no_step_from_t2 {d : FinDist} {qT : ℕ} {j : Fin aeCeProblem.numTasks} :
    ¬ SatisfiesExtTimeWindow aeCeProblem j
      (aeCeTravel.stepTimingState aeProf ⟨some aeT2, d, qT⟩ j).dist := fun hext ↦ by
  rcases ae_allowed_step hext with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · cases h
  · cases h
  · exact absurd (Option.some.inj h) (by decide)
  · exact absurd (Option.some.inj h) (by decide)
  · exact absurd (Option.some.inj h) (by decide)

private lemma ae_path_of_mem_t2 (tasks : List (Fin aeCeProblem.numTasks))
    (st : StochasticTravelModel.PathTimingState aeCeProblem)
    (hext : ∀ rec ∈ (aeCeTravel.evalTaskSteps aeProf st tasks).1,
      SatisfiesExtTimeWindow aeCeProblem rec.task rec.dist)
    (hmem : aeT2 ∈ tasks) :
    (st.loc = none → tasks = [aeT0, aeT1, aeT2] ∨ tasks = [aeT3, aeT0, aeT1, aeT2]) ∧
    (st.loc = some aeT3 → tasks = [aeT0, aeT1, aeT2]) ∧
    (st.loc = some aeT0 → tasks = [aeT1, aeT2]) ∧
    (st.loc = some aeT1 → (aeCeProblem.binOf st.dist.median).1 = 1 ∧ tasks = [aeT2]) ∧
    st.loc ≠ some aeT2 := by
  induction tasks generalizing st with
  | nil => simp at hmem
  | cons j rest ih =>
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.mem_cons] at hext hmem
    have hrest : ∀ r ∈ (aeCeTravel.evalTaskSteps aeProf
        (aeCeTravel.stepTimingState aeProf st j) rest).1,
        SatisfiesExtTimeWindow aeCeProblem r.task r.dist := fun r hr ↦ hext r (Or.inr hr)
    have hloc_next : (aeCeTravel.stepTimingState aeProf st j).loc = some j := by
      rw [StochasticTravelModel.stepTimingState_def]
    rcases ae_allowed_step (hext _ (Or.inl rfl)) with
      ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl, hb⟩
    · have ih' := ih _ hrest (hmem.resolve_left (by decide)); rw [hloc_next] at ih'
      exact ⟨fun _ ↦ Or.inr (congrArg _ (ih'.2.1 rfl)),
        (by intro h; have hne := h1.symm.trans h; cases hne),
        (by intro h; have hne := h1.symm.trans h; cases hne),
        (by intro h; have hne := h1.symm.trans h; cases hne),
        (by intro h; have hne := h1.symm.trans h; cases hne)⟩
    · have ih' := ih _ hrest (hmem.resolve_left (by decide)); rw [hloc_next] at ih'
      exact ⟨fun _ ↦ Or.inl (congrArg _ (ih'.2.2.1 rfl)),
        (by intro h; have hne := h1.symm.trans h; cases hne),
        (by intro h; have hne := h1.symm.trans h; cases hne),
        (by intro h; have hne := h1.symm.trans h; cases hne),
        (by intro h; have hne := h1.symm.trans h; cases hne)⟩
    · have ih' := ih _ hrest (hmem.resolve_left (by decide)); rw [hloc_next] at ih'
      exact ⟨(by intro h; have hne := h1.symm.trans h; cases hne),
        fun _ ↦ congrArg _ (ih'.2.2.1 rfl),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide)⟩
    · have ih' := ih _ hrest (hmem.resolve_left (by decide)); rw [hloc_next] at ih'
      exact ⟨(by intro h; have hne := h1.symm.trans h; cases hne),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide),
        fun _ ↦ congrArg _ (ih'.2.2.2.1 rfl).2,
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide)⟩
    · have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons k _ =>
          rw [StochasticTravelModel.evalTaskSteps_cons] at hrest
          have hstep_k := hrest _ (List.mem_cons_self ..)
          have hst2_eq : aeCeTravel.stepTimingState aeProf st aeT2 =
              ⟨some aeT2, (aeCeTravel.stepTimingState aeProf st aeT2).dist,
                (aeCeTravel.stepTimingState aeProf st aeT2).qTime⟩ := by
            cases hst2 : aeCeTravel.stepTimingState aeProf st aeT2
            rw [hst2] at hloc_next; cases hloc_next; rfl
          rw [hst2_eq] at hstep_k
          exact absurd hstep_k ae_no_step_from_t2
      subst hnil
      exact ⟨(by intro h; have hne := h1.symm.trans h; cases hne),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide),
        fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide),
        fun _ ↦ ⟨hb, rfl⟩, fun h ↦ absurd (Option.some.inj (h1.symm.trans h)) (by decide)⟩

/-- Counterexample showing literal Appendix E Lemma 3 / Theorem 3 fail without bin-invariance:
in $\mathcal{G}^{q,s}$, a strictly optimal sink label's sublabel becomes dominated in
$\mathcal{G}^{q,\tilde{s}}$ (`L_dom` dominates `L_sub`), yet `L_dom` cannot complete along the
suffix `[aeT1, aeT2]`. -/
theorem appendixE_no_binInvariant_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
      (q : Fin P.numProfiles) (s s' : Fin P.numSkills → ℕ)
      (S_opt : SinkLabel P) (L_dom : PricingLabel P)
      (j₀ : Fin P.numTasks) (rest sfx : List (Fin P.numTasks)),
      P.numBins = 2 ∧
      (∀ b₁ b₂ : Fin P.numBins, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      s ∈ P.skillComps q ∧ s' ∈ P.skillComps q ∧
      IsFeasibleDMPSinkLabel P M dual q s S_opt ∧
      (∀ S : SinkLabel P, IsFeasibleDMPSinkLabel P M dual q s S →
        (S.leaveTime ≠ S_opt.leaveTime ∨ S.path ≠ S_opt.path) → S_opt.cost < S.cost) ∧
      S_opt.path = (j₀ :: rest) ++ sfx ∧
      let L_sub :=
        extendLabelsDMP P M dual q s' (initLabelDMP P M dual q s' S_opt.leaveTime j₀) rest
      IsFeasibleDMPLabel P M dual q s' L_sub ∧
      IsFeasibleDMPLabel P M dual q s' L_dom ∧ HasSafePerf P M q L_dom ∧
      DominatesDMP P dual q s' L_dom L_sub ∧
      ¬ IsFeasibleLabel P M q (extendLabelsDMP P M dual q s' L_dom sfx) := by
  have hpen0 : ∀ a b, labelWorkforcePenalty aeCeProblem aeCeDual aeS0 a b = 0 := fun _ _ ↦ by
    rw [labelWorkforcePenalty_def, sum_fin2 (show aeCeProblem.numSkills = 2 from rfl)]
    simp [aeCeDual, aeS0]
  have hcompat : ∀ i, aeProf ∈ aeCeProblem.compatProfiles i := fun _ ↦
    Finset.mem_singleton.mpr (Fin.ext rfl)
  have hhor : ∀ {a b}, b ≤ 15 → Finset.Icc a b ⊆ aeCeProblem.horizon := fun hb τ hτ ↦ by
    rw [Finset.mem_Icc] at hτ; change τ ∈ Finset.range 16; rw [Finset.mem_range]; omega
  have htr_n3 : ∀ b, aeCeTravel.travelTimeDist b none (some aeT3) = FinDist.dirac 1 := fun b ↦
    (aeTravel_eq_map_of_delay (by simp) (by simp [aeCeTravel])).trans (map_dirac _ 0)
  have htr_n0 : ∀ b, aeCeTravel.travelTimeDist b none (some aeT0) = FinDist.dirac 1 := fun b ↦
    (aeTravel_eq_map_of_delay (by simp)
      (by simp [aeCeTravel, show aeT0 ≠ aeT3 by decide])).trans (map_dirac _ 0)
  have htr_30 : ∀ b, aeCeTravel.travelTimeDist b (some aeT3) (some aeT0) =
      halfDist 1 3 (by decide) := fun b ↦
    (aeTravel_eq_map_of_delay (by decide) (by simp [aeCeTravel])).trans
      (halfDist_map_of_lt (a := 0) (b := 2) (by decide) (by decide))
  have htr_01 : ∀ b, aeCeTravel.travelTimeDist b (some aeT0) (some aeT1) =
      halfDist 1 3 (by decide) := fun b ↦
    (aeTravel_eq_map_of_delay (by decide) (by simp [aeCeTravel])).trans
      (halfDist_map_of_lt (a := 0) (b := 2) (by decide) (by decide))
  have htr_12 : aeCeTravel.travelTimeDist ⟨1, by decide⟩ (some aeT1) (some aeT2) =
      FinDist.dirac 1 :=
    (aeTravel_eq_map_of_delay (by decide) (by simp [aeCeTravel])).trans (map_dirac _ 0)
  have htr_ret : ∀ b, aeCeTravel.travelTimeDist b (some aeT2) none = FinDist.dirac 1 := fun b ↦
    (aeTravel_eq_map_of_delay (by simp) (by simp [aeCeTravel])).trans (map_dirac _ 0)
  let L0 := initLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS0 0 aeT3
  let L1 := extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS0 L0 aeT0
  let L2 := extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS0 L1 aeT1
  let L3 := extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS0 L2 aeT2
  let S_opt := closeLabelDMP aeCeProblem aeCeTravel aeCeDual aeS0 L3
  have hL0_d : L0.dist = FinDist.dirac 2 := by
    dsimp only [L0]
    rw [initLabelDMP_dist, step_dirac_dist (by rw [StochasticTravelModel.initTimingState_def])
      (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n3 _)]; rfl
  have hL0_q : L0.qTime = 2 := by
    dsimp only [L0]
    rw [initLabelDMP_qTime, step_dirac_qTime (by rw [StochasticTravelModel.initTimingState_def])
      (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n3 _),
      StochasticTravelModel.initTimingState_def]; rfl
  have hL0_f := ce_initDMP_feas _ _ _ _ _ 0 aeT3 (hcompat _) hL0_d
    (by rw [hL0_q]; exact hhor (by decide))
    (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hL1_d : L1.dist = halfDist 4 6 (by decide) := by
    dsimp only [L1]; rw [extendLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, initLabelDMP_lastTask,
      htr_30, hL0_d]; exact stepDist_dirac_half (by decide) (by decide)
  have hL1_q : L1.qTime = 4 := by
    dsimp only [L1]; rw [extendLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_loc, hL0_q,
      initLabelDMP_lastTask, StochasticTravelModel.quantileTravelTime_def, htr_30,
      show aeCeProblem.workforceQuantile = 1 / 2 from rfl, halfDist_quantile_half]; rfl
  have hL1_f := ce_extendDMP_feas _ _ _ _ _ hL0_f (by simp) (hcompat _)
    (by rw [initLabelDMP_leaveTime, hL1_q]; exact hhor (by decide)) hL1_d
    (by rw [halfDist_maxSupport]; decide) (by rw [halfDist_maxSupport]; decide)
  have hL2_eq : L2.dist = FinDist.stepDist (halfDist 4 6 (by decide))
      (halfDist 1 3 (by decide)) 0 1 := by
    dsimp only [L2]; rw [extendLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, extendLabelDMP_lastTask,
      htr_01, hL1_d]; rfl
  obtain ⟨hL2_max, hL2_med⟩ := stepDist_half_half_props (a := 4) (b := 6) (c := 1) (d := 3)
    (by decide) (by decide) (by decide)
  rw [← hL2_eq] at hL2_max hL2_med
  have hL2_q : L2.qTime = 6 := by
    dsimp only [L2]; rw [extendLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_loc, hL1_q,
      extendLabelDMP_lastTask, StochasticTravelModel.quantileTravelTime_def, htr_01,
      show aeCeProblem.workforceQuantile = 1 / 2 from rfl, halfDist_quantile_half]; decide
  have hL2_f := ce_extendDMP_feas _ _ _ _ _ hL1_f (by simp) (hcompat _)
    (by rw [extendLabelDMP_leaveTime, initLabelDMP_leaveTime, hL2_q]; exact hhor (by decide))
    rfl (hL2_max.trans (by decide)) (hL2_max.trans (by decide))
  have hL3_max : L3.dist.maxSupport ≤ 12 := by
    have heq : L3.dist = L2.dist.map (fun t ↦ t + 2) := by
      dsimp only [L3]; rw [extendLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
        PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, extendLabelDMP_lastTask,
        hL2_med, show aeCeProblem.binOf 8 = ⟨1, by decide⟩ from rfl, htr_12,
        FinDist.stepDist_eq_map_add, FinDist.add_comm, dirac_add_eq, finDist_map_map]
      dsimp only; congr 1; ext t; change max (1 + t) 0 + 1 = t + 2; omega
    rw [heq]; have hm := (L2.dist.map (fun t ↦ t + 2)).maxSupport_mem_support
    rw [FinDist.support_map, Finset.mem_image] at hm; obtain ⟨a, ha, _⟩ := hm
    have := (L2.dist.le_maxSupport ha).trans hL2_max; omega
  have hL3_q : L3.qTime = 8 := by
    dsimp only [L3]; rw [extendLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_dist,
      PricingLabel.toTimingState_loc, hL2_q, extendLabelDMP_lastTask,
      StochasticTravelModel.quantileTravelTime_def, hL2_med,
      show aeCeProblem.binOf 8 = ⟨1, by decide⟩ from rfl, htr_12, quantile_dirac]; decide
  have hL3_f := ce_extendDMP_feas _ _ _ _ _ hL2_f (by simp) (hcompat _)
    (by rw [extendLabelDMP_leaveTime, extendLabelDMP_leaveTime, initLabelDMP_leaveTime, hL3_q]
        exact hhor (by decide))
    rfl (hL3_max.trans (by decide)) (hL3_max.trans (by decide))
  have hSopt_f : IsFeasibleDMPSinkLabel aeCeProblem aeCeTravel aeCeDual aeProf aeS0 S_opt :=
    isFeasibleDMPSinkLabel_closeLabelDMP _ _ _ _ aeS0 L3 hL3_f (by
      rw [StochasticTravelModel.quantileTravelTime_def, extendLabelDMP_lastTask, htr_ret,
        quantile_dirac, hL3_q, extendLabelDMP_leaveTime, extendLabelDMP_leaveTime,
        extendLabelDMP_leaveTime, initLabelDMP_leaveTime]; exact hhor (by decide))
  have hepf : ∀ i, aeCeProblem.earliestPossibleFinish i = aeCeProblem.earliestStart i + 1 :=
    fun i ↦ by rw [TaskRoutingProblem.earliestPossibleFinish_def]; congr 1
  have htc3 : ∀ d, taskExpectedCost aeCeProblem aeT3 d = 0 := fun d ↦ by
    rw [taskExpectedCost_def, show aeCeProblem.weight aeT3 = 0 from rfl, zero_mul]
  have htc0 : taskExpectedCost aeCeProblem aeT0 (halfDist 4 6 (by decide)) = 10 := by
    rw [taskExpectedCost_def, halfDist_expect, hepf,
      aeCeProblem.delayPenalty_of_le (t := 4) aeT0 (by decide),
      aeCeProblem.delayPenalty_of_le (t := 6) aeT0 (by decide)]
    rw [show aeCeProblem.weight aeT0 = 10 from rfl, show aeCeProblem.earliestStart aeT0 =
      3 from rfl]
    norm_num
  have htc0_4 : taskExpectedCost aeCeProblem aeT0 (FinDist.dirac 4) = 0 := by
    rw [taskExpectedCost_def, FinDist.expect_dirac, hepf,
      aeCeProblem.delayPenalty_of_le (t := 4) aeT0 (by decide)]
    rw [show aeCeProblem.weight aeT0 = 10 from rfl, show aeCeProblem.earliestStart aeT0 =
      3 from rfl]
    norm_num
  have htc1 : ∀ d, taskExpectedCost aeCeProblem aeT1 d = 0 := fun d ↦ by
    rw [taskExpectedCost_def, show aeCeProblem.weight aeT1 = 0 from rfl, zero_mul]
  have htc2 : ∀ d, taskExpectedCost aeCeProblem aeT2 d = 0 := fun d ↦ by
    rw [taskExpectedCost_def, show aeCeProblem.weight aeT2 = 0 from rfl, zero_mul]
  have hmu3 : aeCeDual.mu aeT3 = 0 := rfl
  have hmu0 : aeCeDual.mu aeT0 = 0 := rfl
  have hmu1 : aeCeDual.mu aeT1 = 0 := rfl
  have hmu2 : aeCeDual.mu aeT2 = 100 := rfl
  have hSopt_cost : S_opt.cost = -90 := by
    dsimp only [S_opt, L3, L2, L1, L0]
    rw [closeLabelDMP_cost, dmpArcWeightEnd_def, extendLabelDMP_cost, dmpArcWeightStep_def,
      extendLabelDMP_cost, dmpArcWeightStep_def, extendLabelDMP_cost, dmpArcWeightStep_def,
      initLabelDMP_cost, dmpArcWeightStart_def, ← initLabelDMP_dist, hL0_d,
      ← extendLabelDMP_dist (L := L0), hL1_d, hpen0, hpen0, hpen0, hpen0, hpen0,
      htc3, htc0, htc1, htc2, hmu3, hmu0, hmu1, hmu2]
    norm_num
  have hSopt_uniq : ∀ S : SinkLabel aeCeProblem,
      IsFeasibleDMPSinkLabel aeCeProblem aeCeTravel aeCeDual aeProf aeS0 S →
      (S.leaveTime ≠ S_opt.leaveTime ∨ S.path ≠ S_opt.path) → S_opt.cost < S.cost := by
    intro S hS hneq; rw [hSopt_cost]
    let hdtr := disaggTeamRouteOfSinkLabel aeCeProblem aeCeTravel aeProf aeS0 aeS0_mem S
      hS.feasible
    have hprof : hdtr.teamRoute.profile = aeProf := by simp [hdtr]
    have htl_eq : hdtr.teamRoute.leaveTime = S.leaveTime := by simp [hdtr]
    have hret_eq : hdtr.teamRoute.returnTime = S.returnTime := by simp [hdtr]
    have htasks : hdtr.teamRoute.route.tasks = S.path := by simp [hdtr]
    have hcost_ge : expectedRouteCost aeCeProblem aeCeTravel hdtr.teamRoute.route aeProf
        S.leaveTime - (∑ i ∈ hdtr.teamRoute.route.taskSet, aeCeDual.mu i) = S.cost := by
      have h1 : dmpReducedCost aeCeProblem aeCeTravel aeCeDual hdtr = S.cost :=
        dmpReducedCost_disaggTeamRouteOfSinkLabel _ _ _ _ _ aeS0_mem S hS
      rw [dmpReducedCost_def, hprof, htl_eq, hret_eq] at h1
      have h0 : (∑ k : Fin aeCeProblem.numSkills,
          ∑ τ ∈ Finset.Icc S.leaveTime S.returnTime,
            aeCeDual.delta k τ * (disaggWorkforceUsage _ _ hdtr k τ : ℝ)) = 0 := by
        rw [sum_fin2 (show aeCeProblem.numSkills = 2 from rfl)]
        simp [aeCeDual, disaggWorkforceUsage_def, hdtr, aeS0]
      linarith
    by_cases ht2 : aeT2 ∈ S.path
    · rcases (ae_path_of_mem_t2 S.path
          (StochasticTravelModel.initTimingState aeCeProblem S.leaveTime)
          (fun r hr ↦ (hS.feasible.stepRecords_feasible r hr).2) ht2).1
          (by rw [StochasticTravelModel.initTimingState_def]) with hp0 | hp3
      · by_cases htl : S.leaveTime ≤ 3
        · exfalso
          let st0 := aeCeTravel.stepTimingState aeProf
            (StochasticTravelModel.initTimingState aeCeProblem S.leaveTime) aeT0
          let st1 := aeCeTravel.stepTimingState aeProf st0 aeT1
          have hst0_d : st0.dist = FinDist.dirac (max (S.leaveTime + 1) 3 + 1) := by
            dsimp only [st0]
            rw [step_dirac_dist (by rw [StochasticTravelModel.initTimingState_def])
              (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n0 _)]; rfl
          have hst1_d : st1.dist = halfDist (max (S.leaveTime + 1) 3 + 3)
              (max (S.leaveTime + 1) 3 + 5) (by omega) := by
            dsimp only [st1]; rw [StochasticTravelModel.stepTimingState_def, hst0_d,
              show st0.loc = some aeT0 from by
                dsimp only [st0]; rw [StochasticTravelModel.stepTimingState_def], htr_01,
              show aeCeProblem.earliestStart aeT1 = 0 from rfl,
              show aeCeProblem.procTime aeT1 aeProf = 1 from rfl]
            exact stepDist_dirac_half (tl := max (S.leaveTime + 1) 3 + 1)
              (a := 1) (b := 3) (es := 0) (proc := 1) (by decide) (by omega)
          have hbin0 : (aeCeProblem.binOf st1.dist.median).1 = 0 := by
            rw [hst1_d, halfDist_median]
            change (if max (S.leaveTime + 1) 3 + 3 ≤ 7 then 0 else 1) = 0; split_ifs <;> omega
          have hrec2 := hS.feasible.stepRecords_feasible
            ⟨aeT2, (aeCeTravel.stepTimingState aeProf st1 aeT2).dist,
              (aeCeTravel.stepTimingState aeProf st1 aeT2).qTime⟩
            (by rw [hp0]; simp [st0, st1])
          exact ae_step_not_ext_of_delay14 (by simp [aeCeTravel, hbin0]) hrec2.2
        · have hsum_mu : (∑ i ∈ hdtr.teamRoute.route.taskSet, aeCeDual.mu i) = 100 := by
            rw [sum_mu_taskSet_eq_list_of_teamRoute, htasks, hp0]; simp [aeCeDual]
          have hrc : 20 ≤ expectedRouteCost aeCeProblem aeCeTravel hdtr.teamRoute.route aeProf
              S.leaveTime := by
            rw [expectedRouteCost_def, StochasticTravelModel.routeStepRecords_def, htasks, hp0]
            simp only [StochasticTravelModel.evalTaskSteps_cons,
              StochasticTravelModel.evalTaskSteps_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
            have h0 : 20 ≤ taskExpectedCost aeCeProblem aeT0
                (aeCeTravel.stepTimingState aeProf
                  (StochasticTravelModel.initTimingState aeCeProblem S.leaveTime) aeT0).dist := by
              rw [step_dirac_dist (by rw [StochasticTravelModel.initTimingState_def])
                  (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n0 _),
                taskExpectedCost_def, FinDist.expect_dirac, hepf]
              have hmax : max (S.leaveTime + 1) (aeCeProblem.earliestStart aeT0) +
                  aeCeProblem.procTime aeT0 aeProf = S.leaveTime + 2 := by
                rw [show aeCeProblem.earliestStart aeT0 = 3 from rfl,
                  show aeCeProblem.procTime aeT0 aeProf = 1 from rfl]; omega
              rw [hmax]; have hdp := aeCeProblem.delayPenalty_nonneg aeT0 (S.leaveTime + 2)
              have hw0 : aeCeProblem.weight aeT0 = 10 := rfl
              have hes : aeCeProblem.earliestStart aeT0 = 3 := rfl
              have h4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
              have hle6 : (6 : ℝ) ≤ (S.leaveTime + 2 : ℕ) := by
                exact_mod_cast (by omega : 6 ≤ S.leaveTime + 2)
              rw [hw0, hes, h4]; nlinarith
            rw [htc1, htc2, add_zero, add_zero]; exact h0
          linarith
      · have htl0 : S.leaveTime = 0 := by
          by_contra hpos
          let st3 := aeCeTravel.stepTimingState aeProf
            (StochasticTravelModel.initTimingState aeCeProblem S.leaveTime) aeT3
          let st0 := aeCeTravel.stepTimingState aeProf st3 aeT0
          have hst3_d : st3.dist = FinDist.dirac (S.leaveTime + 2) := by
            dsimp only [st3]
            rw [step_dirac_dist (by rw [StochasticTravelModel.initTimingState_def])
                (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n3 _),
              show aeCeProblem.earliestStart aeT3 = 0 from rfl,
              show aeCeProblem.procTime aeT3 aeProf = 1 from rfl]; simp
          have hmem7 : S.leaveTime + 6 ∈ st0.dist.support := by
            dsimp only [st0]; rw [StochasticTravelModel.stepTimingState_def, hst3_d,
              show st3.loc = some aeT3 from by
                dsimp only [st3]; rw [StochasticTravelModel.stepTimingState_def], htr_30,
              FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add,
              FinDist.support_dirac, halfDist_support]
            exact Finset.mem_image.mpr ⟨(S.leaveTime + 2) + 3,
              Finset.mem_image₂.mpr ⟨S.leaveTime + 2, by simp, 3, by simp, rfl⟩, by
                rw [show aeCeProblem.earliestStart aeT0 = 3 from rfl,
                  show aeCeProblem.procTime aeT0 aeProf = 1 from rfl]; omega⟩
          exact ce_not_ext_of_support hmem7
            (by rw [show aeCeProblem.extLatestFinish aeT0 = 6 from rfl]; omega)
            (hS.feasible.stepRecords_feasible ⟨aeT0, st0.dist, st0.qTime⟩
              (by rw [hp3]; simp [st3, st0])).2
        exfalso; rcases hneq with hne | hne
        · exact hne (htl0.trans (by simp [S_opt, L3, L2, L1, L0]))
        · exact hne (by simpa [S_opt, L3, L2, L1, L0] using hp3)
    · have hmu0 : (∑ i ∈ hdtr.teamRoute.route.taskSet, aeCeDual.mu i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne2 : i ≠ aeT2 := fun h ↦
            ht2 (htasks ▸ h ▸ (hdtr.teamRoute.route.mem_taskSet_iff i).mp hi)
          simp [aeCeDual, show i.1 ≠ 2 from fun hv ↦ hne2 (Fin.ext hv)]
      have hexp := expectedRouteCost_nonneg aeCeProblem aeCeTravel hdtr.teamRoute.route aeProf
        S.leaveTime (hprof ▸ hdtr.teamRoute.profile_mem_routeProfiles)
      linarith
  let L_sub := extendLabelsDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1
    (initLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1 S_opt.leaveTime aeT3) [aeT0]
  have hLsub_eq : L_sub = transferLabelDMP aeCeProblem aeCeDual aeS0 aeS1 L1 := by
    dsimp only [L_sub, L1, L0]; rw [extendLabelsDMP_cons, extendLabelsDMP_nil,
      show S_opt.leaveTime = 0 by simp [S_opt, L3, L2, L1, L0],
      ← transferLabelDMP_initLabelDMP _ _ _ _ aeS0 aeS1,
      ← transferLabelDMP_extendLabelDMP _ _ _ _ aeS0 aeS1 _ _ (by simp)]
  have hLsub_f : IsFeasibleDMPLabel aeCeProblem aeCeTravel aeCeDual aeProf aeS1 L_sub :=
    hLsub_eq ▸ (isFeasibleDMPLabel_transferLabelDMP ..).mpr hL1_f
  let L_dom := initLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1 2 aeT0
  have hLdom_d : L_dom.dist = FinDist.dirac 4 := by
    dsimp only [L_dom]
    rw [initLabelDMP_dist, step_dirac_dist (by rw [StochasticTravelModel.initTimingState_def])
      (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n0 _)]; rfl
  have hLdom_q : L_dom.qTime = 4 := by
    dsimp only [L_dom]
    rw [initLabelDMP_qTime, step_dirac_qTime (by rw [StochasticTravelModel.initTimingState_def])
      (by rw [StochasticTravelModel.initTimingState_def]; exact htr_n0 _),
      StochasticTravelModel.initTimingState_def]; rfl
  have hLdom_f := ce_initDMP_feas _ _ _ _ _ 2 aeT0 (hcompat _) hLdom_d
    (by rw [hLdom_q]; exact hhor (by decide))
    (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hdom : DominatesDMP aeCeProblem aeCeDual aeProf aeS1 L_dom L_sub := by
    have hLdom_c : L_dom.cost + labelWorkforcePenalty aeCeProblem aeCeDual aeS1 2 4 = 0 := by
      dsimp only [L_dom]; rw [initLabelDMP_cost, dmpArcWeightStart_def, ← initLabelDMP_dist,
        hLdom_d, ← initLabelDMP_qTime, hLdom_q, htc0_4, hmu0]; ring
    have hLsub_c : L_sub.cost + labelWorkforcePenalty aeCeProblem aeCeDual aeS1 0 4 = 10 := by
      rw [hLsub_eq, transferLabelDMP_cost, show L1.leaveTime = 0 by simp [L1, L0], hL1_q, hpen0]
      dsimp only [L1, L0]; rw [extendLabelDMP_cost, dmpArcWeightStep_def,
        ← extendLabelDMP_dist (L := L0), hL1_d, initLabelDMP_cost, dmpArcWeightStart_def,
        ← initLabelDMP_dist, hL0_d, hpen0, hpen0, htc3, htc0, hmu3, hmu0]; ring
    refine (dominatesDMP_def ..).mpr ⟨by simp [L_dom, L_sub], by
        rw [show L_dom.leaveTime = 2 by simp [L_dom], hLdom_q,
          show L_sub.leaveTime = 0 by simp [L_sub, S_opt, L3, L2, L1, L0],
          show L_sub.qTime = 4 by rw [hLsub_eq, transferLabelDMP_qTime, hL1_q]]; linarith,
      fun i _ ↦ by
        fin_cases i <;>
          simp only [L_dom, L_sub, initLabelDMP_perf, extendLabelsDMP_cons,
            extendLabelsDMP_nil, extendLabelDMP_perf] <;>
          decide,
      (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ _ ↦ by
        rw [hLdom_d, hLsub_eq, transferLabelDMP_dist, hL1_d]
        exact (FinDist.fsdLe_def _ _).mp (fsdLe_dirac_left (by rw [halfDist_minSupport])) τ,
      by rw [hLdom_d, hLsub_eq, transferLabelDMP_dist, hL1_d, median_dirac, halfDist_median],
      by rw [hLdom_q, hLsub_eq, transferLabelDMP_qTime, hL1_q],
      by simp [L_dom, L_sub, S_opt, L3, L2, L1, L0]⟩
  have hfail : ¬ IsFeasibleLabel aeCeProblem aeCeTravel aeProf
      (extendLabelsDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1 L_dom [aeT1, aeT2]) := by
    intro hf; simp only [extendLabelsDMP_cons, extendLabelsDMP_nil] at hf
    let st_d0 := aeCeTravel.stepTimingState aeProf
      (StochasticTravelModel.initTimingState aeCeProblem 2) aeT0
    let st_d1 := aeCeTravel.stepTimingState aeProf st_d0 aeT1
    let st_d2 := aeCeTravel.stepTimingState aeProf st_d1 aeT2
    have hst0_eq : L_dom.toTimingState = st_d0 := initLabelDMP_toTimingState ..
    have hst1_eq : (extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1 L_dom aeT1).dist =
        st_d1.dist := by
      rw [extendLabelDMP_dist, hst0_eq]
    have hLd1_d : st_d1.dist = halfDist 6 8 (by decide) := by
      rw [← hst1_eq, extendLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
        PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, initLabelDMP_lastTask,
        htr_01, hLdom_d]; exact stepDist_dirac_half (by decide) (by decide)
    have hbin0 : (aeCeProblem.binOf st_d1.dist.median).1 = 0 := by
      rw [hLd1_d, halfDist_median]; rfl
    have hmem_rec : ⟨aeT2, st_d2.dist, st_d2.qTime⟩ ∈
        (aeCeTravel.evalTaskSteps aeProf
          (StochasticTravelModel.initTimingState aeCeProblem
            (extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1
              (extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1 L_dom aeT1)
              aeT2).leaveTime)
          (extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1
            (extendLabelDMP aeCeProblem aeCeTravel aeCeDual aeProf aeS1 L_dom aeT1)
            aeT2).path).1 := by
      rw [extendLabelDMP_leaveTime, extendLabelDMP_leaveTime, initLabelDMP_leaveTime,
        extendLabelDMP_path, extendLabelDMP_path, initLabelDMP_path]
      simp [st_d0, st_d1, st_d2, StochasticTravelModel.evalTaskSteps_cons]
    exact ae_step_not_ext_of_delay14 (st := st_d1) (j := aeT2)
      (by simp [aeCeTravel, hbin0]) (hf.stepRecords_feasible _ hmem_rec).2
  have hcard : ∀ b : Fin aeCeProblem.numBins, (aeCeProblem.binSet b).card = 8 := fun b ↦ by
    fin_cases b <;> decide
  exact ⟨aeCeProblem, aeCeTravel, aeCeDual, aeProf, aeS0, aeS1, S_opt, L_dom, aeT3, [aeT0],
    [aeT1, aeT2], rfl, fun b₁ b₂ ↦ (hcard b₁).trans (hcard b₂).symm,
    fun u v huv ↦ by
      change 0 < if u = v then 0 else 1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]; exact Nat.zero_lt_one,
    aeS0_mem, aeS1_mem, hSopt_f, hSopt_uniq, by simp [S_opt, L3, L2, L1, L0],
    hLsub_f, hLdom_f, HasExactPerf.to_safe ((hasExactPerf_def _).mpr fun _ ↦ by simp [L_dom]),
    hdom, hfail⟩

private noncomputable def tieCeProblem : TaskRoutingProblem where
  numTasks := 3; numSkills := 2; numProfiles := 1; numBins := 1
  supply _ := 1; supply_pos _ := Nat.zero_lt_one
  req _ k := if k.1 = 0 then 1 else 0
  req_antitone _ k₁ k₂ h := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  compatProfiles _ := {0}; compatProfiles_nonempty _ := ⟨0, by simp⟩
  procTime _ _ := 1; procTime_pos _ _ := Nat.zero_lt_one
  earliestStart i := if i.1 = 0 then 3 else if i.1 = 1 then 0 else 5
  latestFinish i := if i.1 = 0 then 4 else if i.1 = 1 then 2 else 6
  extLatestFinish i := if i.1 = 0 then 4 else if i.1 = 1 then 2 else 6
  es_le_lf i := by fin_cases i <;> simp
  lf_le_ext i := by fin_cases i <;> simp
  weight i := if i.1 = 1 then 0 else 1
  weight_nonneg i := by fin_cases i <;> norm_num
  horizon := Finset.range 10; binSet _ := Finset.range 10; binOf _ := 0
  binSet_subset _ _ ht := ht; mem_binSet_iff _ ht b := by simp [ht, Fin.eq_zero b]
  minServiceLevel := 1 / 2; alpha_nonneg := (by norm_num); alpha_le_one := (by norm_num)
  workforceQuantile := 1 / 2; gamma_nonneg := (by norm_num); gamma_le_one := (by norm_num)

private abbrev tieT0 : Fin tieCeProblem.numTasks := ⟨0, by decide⟩
private abbrev tieT1 : Fin tieCeProblem.numTasks := ⟨1, by decide⟩
private abbrev tieT2 : Fin tieCeProblem.numTasks := ⟨2, by decide⟩
private abbrev tieProf : Fin tieCeProblem.numProfiles := ⟨0, by decide⟩
private noncomputable def tieS0 : Fin tieCeProblem.numSkills → ℕ :=
  fun k ↦ if k.1 = 0 then 1 else 0
private noncomputable def tieS1 : Fin tieCeProblem.numSkills → ℕ :=
  fun k ↦ if k.1 = 1 then 1 else 0

private noncomputable def tieCeTravel : StochasticTravelModel tieCeProblem where
  detTravelTime u v := if u = v then 0 else 1
  delayDist _ _ _ := FinDist.dirac 0

private noncomputable def tieCeDual : DualSolution tieCeProblem where
  mu i := if i.1 = 1 then 0 else 10
  delta k _ := if k.1 = 1 then -1 else 0
  mu_nonneg i := by fin_cases i <;> norm_num
  delta_nonpos k _ := by fin_cases k <;> norm_num

/-- Counterexample showing literal Appendix E Lemma 3 fails even under bin-invariance when two
distinct routes tie for minimum reduced cost. -/
theorem appendixE_tie_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
      (q : Fin P.numProfiles) (s s' : Fin P.numSkills → ℕ)
      (S_opt : SinkLabel P) (L_dom : PricingLabel P)
      (j₀ : Fin P.numTasks) (rest sfx : List (Fin P.numTasks)),
      (∀ b₁ b₂ : Fin P.numBins, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      (∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v) ∧
      s ∈ P.skillComps q ∧ s' ∈ P.skillComps q ∧
      IsFeasibleDMPSinkLabel P M dual q s S_opt ∧
      (∀ S : SinkLabel P, IsFeasibleDMPSinkLabel P M dual q s S → S_opt.cost ≤ S.cost) ∧
      S_opt.path = (j₀ :: rest) ++ sfx ∧
      let L_sub :=
        extendLabelsDMP P M dual q s' (initLabelDMP P M dual q s' S_opt.leaveTime j₀) rest
      IsFeasibleDMPLabel P M dual q s' L_sub ∧
      IsFeasibleDMPLabel P M dual q s' L_dom ∧ HasSafePerf P M q L_dom ∧
      DominatesDMP P dual q s' L_dom L_sub ∧ ¬ DominatesDMP P dual q s' L_sub L_dom ∧
      let S_alt := transferSinkLabelDMP P dual s' s
        (closeLabelDMP P M dual s' (extendLabelsDMP P M dual q s' L_dom sfx))
      IsFeasibleDMPSinkLabel P M dual q s S_alt ∧ S_alt.cost = S_opt.cost ∧
        S_alt.path ≠ S_opt.path := by
  have hs0 : tieS0 ∈ tieCeProblem.skillComps tieProf :=
    (tieCeProblem.mem_skillComps_iff tieProf tieS0).mpr
      (isAssignable_fin2 rfl (tieCeProblem.req tieProf) tieS0 rfl (by decide))
  have hs1 : tieS1 ∈ tieCeProblem.skillComps tieProf :=
    (tieCeProblem.mem_skillComps_iff tieProf tieS1).mpr
      (isAssignable_fin2 rfl (tieCeProblem.req tieProf) tieS1 rfl (by decide))
  have htr : ∀ b u v, tieCeTravel.travelTimeDist b u v =
      FinDist.dirac (if u = v then 0 else 1) := fun b u v ↦ by
    rw [StochasticTravelModel.travelTimeDist_def,
      show tieCeTravel.delayDist b u v = FinDist.dirac 0 from rfl, map_dirac]; rfl
  have htr_ne : ∀ b {u v : tieCeProblem.Location}, u ≠ v →
      tieCeTravel.travelTimeDist b u v = FinDist.dirac 1 := fun b u v huv ↦ by
    rw [htr, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
  have hcompat : ∀ i, tieProf ∈ tieCeProblem.compatProfiles i := fun _ ↦
    Finset.mem_singleton.mpr (Fin.ext rfl)
  have hhor : ∀ {a b}, b ≤ 9 → Finset.Icc a b ⊆ tieCeProblem.horizon := fun hb τ hτ ↦ by
    rw [Finset.mem_Icc] at hτ; change τ ∈ Finset.range 10; rw [Finset.mem_range]; omega
  have hpen0 : ∀ a b, labelWorkforcePenalty tieCeProblem tieCeDual tieS0 a b = 0 := fun _ _ ↦ by
    rw [labelWorkforcePenalty_def, sum_fin2 (show tieCeProblem.numSkills = 2 from rfl)]
    simp [tieCeDual, tieS0]
  have hepf : ∀ i, tieCeProblem.earliestPossibleFinish i = tieCeProblem.earliestStart i + 1 :=
    fun i ↦ by rw [TaskRoutingProblem.earliestPossibleFinish_def]; congr 1
  let L_s0 := initLabelDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS0 0 tieT1
  let L_s1 := extendLabelDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS0 L_s0 tieT0
  let L_s2 := extendLabelDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS0 L_s1 tieT2
  let S_opt := closeLabelDMP tieCeProblem tieCeTravel tieCeDual tieS0 L_s2
  have hL_s0_d : L_s0.dist = FinDist.dirac 2 := by
    rw [initLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, htr_ne _ (by simp), stepDist_dirac_dirac]; rfl
  have hL_s0_q : L_s0.qTime = 2 := by
    rw [initLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, StochasticTravelModel.quantileTravelTime_def,
      htr_ne _ (by simp), quantile_dirac]; rfl
  have hL_s0_f := ce_initDMP_feas _ _ _ _ _ 0 tieT1 (hcompat _) hL_s0_d
    (by rw [hL_s0_q]; exact hhor (by decide))
    (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hL_s1_d : L_s1.dist = FinDist.dirac 4 := by
    rw [extendLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, initLabelDMP_lastTask,
      htr_ne _ (by decide), hL_s0_d, stepDist_dirac_dirac]; rfl
  have hL_s1_q : L_s1.qTime = 4 := by
    rw [extendLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_loc, hL_s0_q,
      initLabelDMP_lastTask, StochasticTravelModel.quantileTravelTime_def,
      htr_ne _ (by decide), quantile_dirac]; rfl
  have hL_s1_f := ce_extendDMP_feas _ _ _ _ _ hL_s0_f (by simp) (hcompat _)
    (by rw [initLabelDMP_leaveTime, hL_s1_q]; exact hhor (by decide)) hL_s1_d
    (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hL_s2_d : L_s2.dist = FinDist.dirac 6 := by
    rw [extendLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, extendLabelDMP_lastTask,
      htr_ne _ (by decide), hL_s1_d, stepDist_dirac_dirac]; rfl
  have hL_s2_q : L_s2.qTime = 6 := by
    rw [extendLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_loc, hL_s1_q,
      extendLabelDMP_lastTask, StochasticTravelModel.quantileTravelTime_def,
      htr_ne _ (by decide), quantile_dirac]; rfl
  have hL_s2_f := ce_extendDMP_feas _ _ _ _ _ hL_s1_f (by simp) (hcompat _)
    (by rw [extendLabelDMP_leaveTime, initLabelDMP_leaveTime, hL_s2_q]; exact hhor (by decide))
    hL_s2_d (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hSopt_f : IsFeasibleDMPSinkLabel tieCeProblem tieCeTravel tieCeDual tieProf tieS0 S_opt :=
    isFeasibleDMPSinkLabel_closeLabelDMP _ _ _ _ tieS0 L_s2 hL_s2_f (by
      rw [StochasticTravelModel.quantileTravelTime_def, extendLabelDMP_lastTask,
        htr_ne _ (by simp), quantile_dirac, hL_s2_q, extendLabelDMP_leaveTime,
        extendLabelDMP_leaveTime, initLabelDMP_leaveTime]
      exact hhor (by decide))
  have htc1 : taskExpectedCost tieCeProblem tieT1 (FinDist.dirac 2) = 0 := by
    rw [taskExpectedCost_def, show tieCeProblem.weight tieT1 = 0 from rfl, zero_mul]
  have htc0 : taskExpectedCost tieCeProblem tieT0 (FinDist.dirac 4) = 0 := by
    rw [taskExpectedCost_def, FinDist.expect_dirac, hepf,
      tieCeProblem.delayPenalty_of_le (t := 4) tieT0 (by decide)]
    rw [show tieCeProblem.weight tieT0 = 1 from rfl,
      show tieCeProblem.earliestStart tieT0 = 3 from rfl]
    norm_num
  have htc2 : taskExpectedCost tieCeProblem tieT2 (FinDist.dirac 6) = 0 := by
    rw [taskExpectedCost_def, FinDist.expect_dirac, hepf,
      tieCeProblem.delayPenalty_of_le (t := 6) tieT2 (by decide)]
    rw [show tieCeProblem.weight tieT2 = 1 from rfl,
      show tieCeProblem.earliestStart tieT2 = 5 from rfl]
    norm_num
  have hmu1 : tieCeDual.mu tieT1 = 0 := rfl
  have hmu0 : tieCeDual.mu tieT0 = 10 := rfl
  have hmu2 : tieCeDual.mu tieT2 = 10 := rfl
  have hSopt_cost : S_opt.cost = -20 := by
    dsimp only [S_opt, L_s2, L_s1, L_s0]
    rw [closeLabelDMP_cost, dmpArcWeightEnd_def, extendLabelDMP_cost, dmpArcWeightStep_def,
      extendLabelDMP_cost, dmpArcWeightStep_def, initLabelDMP_cost, dmpArcWeightStart_def,
      ← initLabelDMP_dist, hL_s0_d, ← extendLabelDMP_dist (L := L_s0), hL_s1_d,
      ← extendLabelDMP_dist (L := L_s1), hL_s2_d, hpen0, hpen0, hpen0, hpen0,
      htc1, htc0, htc2, hmu1, hmu0, hmu2]
    norm_num
  have hSopt_opt : ∀ S : SinkLabel tieCeProblem,
      IsFeasibleDMPSinkLabel tieCeProblem tieCeTravel tieCeDual tieProf tieS0 S →
      S_opt.cost ≤ S.cost := by
    intro S hS; rw [hSopt_cost]
    let hdtr := disaggTeamRouteOfSinkLabel tieCeProblem tieCeTravel tieProf tieS0 hs0 S hS.feasible
    have hprof : hdtr.teamRoute.profile = tieProf := by simp [hdtr]
    have htl_eq : hdtr.teamRoute.leaveTime = S.leaveTime := by simp [hdtr]
    have hret_eq : hdtr.teamRoute.returnTime = S.returnTime := by simp [hdtr]
    have hc : S.cost = expectedRouteCost tieCeProblem tieCeTravel hdtr.teamRoute.route tieProf
        S.leaveTime - (∑ i ∈ hdtr.teamRoute.route.taskSet, tieCeDual.mu i) := by
      have h1 : dmpReducedCost tieCeProblem tieCeTravel tieCeDual hdtr = S.cost :=
        dmpReducedCost_disaggTeamRouteOfSinkLabel _ _ _ _ _ hs0 S hS
      rw [dmpReducedCost_def, hprof, htl_eq, hret_eq] at h1
      have h0 : (∑ k : Fin tieCeProblem.numSkills, ∑ τ ∈ Finset.Icc S.leaveTime S.returnTime,
          tieCeDual.delta k τ * (disaggWorkforceUsage _ _ hdtr k τ : ℝ)) = 0 := by
        rw [sum_fin2 (show tieCeProblem.numSkills = 2 from rfl)]
        simp [tieCeDual, disaggWorkforceUsage_def, hdtr, tieS0]
      linarith
    have hexp := expectedRouteCost_nonneg tieCeProblem tieCeTravel hdtr.teamRoute.route tieProf
      S.leaveTime (hprof ▸ hdtr.teamRoute.profile_mem_routeProfiles)
    have hmu : ∑ i ∈ hdtr.teamRoute.route.taskSet, tieCeDual.mu i ≤ 20 := by
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := hdtr.teamRoute.route.taskSet)
        tieCeDual.mu_nonneg
      have huniv : (∑ i : Fin tieCeProblem.numTasks, tieCeDual.mu i) = 20 := by
        rw [sum_fin3 (show tieCeProblem.numTasks = 3 from rfl)]; simp [tieCeDual]; norm_num
      exact hsub.trans_eq huniv
    linarith
  let L_sub := extendLabelsDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1
    (initLabelDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 0 tieT1) [tieT0]
  have hLsub_eq : L_sub = transferLabelDMP tieCeProblem tieCeDual tieS0 tieS1 L_s1 := by
    dsimp only [L_sub, L_s1, L_s0]; rw [extendLabelsDMP_cons, extendLabelsDMP_nil,
      ← transferLabelDMP_initLabelDMP _ _ _ _ tieS0 tieS1,
      ← transferLabelDMP_extendLabelDMP _ _ _ _ tieS0 tieS1 _ _ hL_s0_f.feasible.leaveTime_le_qTime]
  have hLsub_f : IsFeasibleDMPLabel tieCeProblem tieCeTravel tieCeDual tieProf tieS1 L_sub :=
    hLsub_eq ▸ (isFeasibleDMPLabel_transferLabelDMP ..).mpr hL_s1_f
  let L_dom := initLabelDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 2 tieT0
  have hLdom_d : L_dom.dist = FinDist.dirac 4 := by
    rw [initLabelDMP_dist, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, htr_ne _ (by simp), stepDist_dirac_dirac]; rfl
  have hLdom_q : L_dom.qTime = 4 := by
    rw [initLabelDMP_qTime, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, StochasticTravelModel.quantileTravelTime_def,
      htr_ne _ (by simp), quantile_dirac]; rfl
  have hLdom_f := ce_initDMP_feas _ _ _ _ _ 2 tieT0 (hcompat _) hLdom_d
    (by rw [hLdom_q]; exact hhor (by decide))
    (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hdom : DominatesDMP tieCeProblem tieCeDual tieProf tieS1 L_dom L_sub := by
    have hc1 : L_dom.cost + labelWorkforcePenalty tieCeProblem tieCeDual tieS1 2 4 = -10 := by
      dsimp only [L_dom]
      rw [initLabelDMP_cost, dmpArcWeightStart_def, ← initLabelDMP_dist, hLdom_d,
        ← initLabelDMP_qTime, hLdom_q, htc0, hmu0]
      ring
    have hc2 : L_sub.cost + labelWorkforcePenalty tieCeProblem tieCeDual tieS1 0 4 = -10 := by
      rw [hLsub_eq, transferLabelDMP_cost,
        show L_s1.leaveTime = 0 by simp [L_s1, L_s0], hL_s1_q, hpen0]
      dsimp only [L_s1, L_s0]
      rw [extendLabelDMP_cost, dmpArcWeightStep_def, ← extendLabelDMP_dist (L := L_s0), hL_s1_d,
        initLabelDMP_cost, dmpArcWeightStart_def, ← initLabelDMP_dist, hL_s0_d, hpen0, hpen0,
        htc1, htc0, hmu1, hmu0]
      ring
    refine (dominatesDMP_def ..).mpr ⟨by simp [L_dom, L_sub], by
        rw [show L_dom.leaveTime = 2 by simp [L_dom], hLdom_q,
          show L_sub.leaveTime = 0 by simp [L_sub],
          show L_sub.qTime = 4 by rw [hLsub_eq, transferLabelDMP_qTime, hL_s1_q]]; linarith,
      fun i _ ↦ by
        fin_cases i <;>
          simp only [L_dom, L_sub, initLabelDMP_perf, extendLabelsDMP_cons,
            extendLabelsDMP_nil, extendLabelDMP_perf] <;>
          decide,
      (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ _ ↦ by
        rw [hLdom_d, hLsub_eq, transferLabelDMP_dist, hL_s1_d],
      by rw [hLdom_d, hLsub_eq, transferLabelDMP_dist, hL_s1_d],
      by rw [hLdom_q, hLsub_eq, transferLabelDMP_qTime, hL_s1_q],
      by simp [L_dom, L_sub]⟩
  have hnot_dom : ¬ DominatesDMP tieCeProblem tieCeDual tieProf tieS1 L_sub L_dom := fun h ↦ by
    have := (dominatesDMP_def ..).mp h; simp [L_sub, L_dom] at this
  have hSopt_s1 : IsFeasibleDMPSinkLabel tieCeProblem tieCeTravel tieCeDual tieProf tieS1
      (closeLabelDMP tieCeProblem tieCeTravel tieCeDual tieS1
        (extendLabelsDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 L_sub [tieT2])) := by
    have htr_eq : closeLabelDMP tieCeProblem tieCeTravel tieCeDual tieS1
        (extendLabelsDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 L_sub [tieT2]) =
        transferSinkLabelDMP tieCeProblem tieCeDual tieS0 tieS1 S_opt := by
      rw [hLsub_eq, extendLabelsDMP_cons, extendLabelsDMP_nil,
        ← transferLabelDMP_extendLabelDMP _ _ _ _ tieS0 tieS1 _ _
          (by rw [show L_s1.leaveTime = 0 by simp [L_s1, L_s0], hL_s1_q]; decide),
        ← transferSinkLabelDMP_closeLabelDMP _ _ _ tieS0 tieS1 _
          (by rw [extendLabelDMP_leaveTime, hL_s2_q,
                show L_s1.leaveTime = 0 by simp [L_s1, L_s0]]; decide)]
    exact htr_eq ▸ (isFeasibleDMPSinkLabel_transferSinkLabelDMP ..).mpr hSopt_f
  obtain ⟨hS_alt_s1, hdom_sink⟩ := dominatesDMP_suffix_sink_of_binInvariant
    (fun b₁ b₂ u v ↦ by rw [htr, htr]) hLdom_f hLsub_f
    (HasExactPerf.to_safe ((hasExactPerf_def _).mpr fun i ↦ by simp)) hdom [tieT2] hSopt_s1
  let S_alt := transferSinkLabelDMP tieCeProblem tieCeDual tieS1 tieS0
    (closeLabelDMP tieCeProblem tieCeTravel tieCeDual tieS1
      (extendLabelsDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 L_dom [tieT2]))
  have hS_alt_f : IsFeasibleDMPSinkLabel tieCeProblem tieCeTravel tieCeDual tieProf tieS0 S_alt :=
    (isFeasibleDMPSinkLabel_transferSinkLabelDMP ..).mpr hS_alt_s1
  have hS_alt_cost_le : S_alt.cost ≤ S_opt.cost := by
    have htr_opt : transferSinkLabelDMP tieCeProblem tieCeDual tieS1 tieS0
        (closeLabelDMP tieCeProblem tieCeTravel tieCeDual tieS1
          (extendLabelsDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 L_sub [tieT2])) =
        S_opt := by
      rw [hLsub_eq, extendLabelsDMP_cons, extendLabelsDMP_nil,
        ← transferLabelDMP_extendLabelDMP _ _ _ _ tieS0 tieS1 _ _
          (by rw [show L_s1.leaveTime = 0 by simp [L_s1, L_s0], hL_s1_q]; decide),
        ← transferSinkLabelDMP_closeLabelDMP _ _ _ tieS0 tieS1 _
          (by rw [extendLabelDMP_leaveTime, hL_s2_q,
                show L_s1.leaveTime = 0 by simp [L_s1, L_s0]]; decide)]
      rw [transferSinkLabelDMP_trans, transferSinkLabelDMP_self]
    have hds :=
      (dominatesDMPSink_transferSinkLabelDMP_iff tieCeProblem tieCeDual tieS1 tieS0 _ _).mp
        hdom_sink
    rw [htr_opt] at hds; exact hds.cost_le
  have hSopt_tl : S_opt.leaveTime = 0 := by simp [S_opt, L_s2, L_s1, L_s0]
  have hLsub_alt : extendLabelsDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1
      (initLabelDMP tieCeProblem tieCeTravel tieCeDual tieProf tieS1 S_opt.leaveTime tieT1)
      [tieT0] = L_sub := by rw [hSopt_tl]
  exact ⟨tieCeProblem, tieCeTravel, tieCeDual, tieProf, tieS0, tieS1, S_opt, L_dom, tieT1, [tieT0],
    [tieT2], fun b₁ b₂ ↦ by rw [Fin.eq_zero b₁, Fin.eq_zero b₂],
    fun u v huv ↦ by
      change 0 < if u = v then 0 else 1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]; exact Nat.zero_lt_one,
    fun b₁ b₂ u v ↦ by rw [htr, htr], hs0, hs1, hSopt_f, hSopt_opt,
    by simp [S_opt, L_s2, L_s1, L_s0], hLsub_alt ▸ hLsub_f,
    hLdom_f, HasExactPerf.to_safe ((hasExactPerf_def _).mpr fun i ↦ by simp [L_dom]),
    hLsub_alt ▸ hdom, hLsub_alt ▸ hnot_dom, hS_alt_f,
    le_antisymm hS_alt_cost_le (hSopt_opt S_alt hS_alt_f),
    by simp [L_dom, S_opt, L_s2, L_s1, L_s0]⟩

end AppendixECounterexamples

end Papers.arxiv_2405_20912
