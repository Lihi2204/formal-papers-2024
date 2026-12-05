module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Abate, Mirco Giacobbe, Yannik
   Schnitzer, "Bisimulation Learning", arXiv:2405.15723, https://arxiv.org/abs/2405.15723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_15723.ModelChecking

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Well-Founded Bisimulations, State Classifiers, and the Learner–Verifier Framework

This module formalizes Section 4 (Theorems 2–3, Remarks 3–4, Definition 7, and Section 4.1)
of Abate, Giacobbe, and Schnitzer, *Bisimulation Learning* (`arXiv:2405.15723`,
`main.tex`).

## Main definitions

- `LabelledTransitionSystem.IsLabelPreservingClassifier` and `StateClassifier`: State classifiers
  mapping concrete states to a finite class space `C` (Definition 7, `main.tex:556-559`).
- `classOfPreimage`: Canonical quotient class in `Quotient (Setoid.ker f)` corresponding to a
  nonempty preimage `f ⁻¹' {c}`.
- `phi1`, `phi2`, `LearnerSat`, `VerifierCounterexample`: The learner and verifier conditions
  of Equations (4)–(7) (`eqn:phi`, `eqn:cert`, `main.tex:661-686`).

## Main results

- `isStutterInsensitiveBisimulation_of_rankingFunctions`: **Theorem 2** (`thm:rankstutt`,
  `main.tex:472-495`) — well-founded ranking functions satisfying Eq. (1) certify a
  stutter-insensitive bisimulation.
- `isStutterInsensitiveBisimulation_iff_rankingFunctions`: Full bidirectional characterization
  (`main.tex:470`).
- `isStrongBisimulation_iff_const_rankingFunctions` and
  `natSimpleCountdown_no_finite_strongBisimulation`: **Remark 3** (`main.tex:546-548`).
- `classifier_bisimulation_and_quotient`: **Theorem 3** (`thm:stateclass`,
  `main.tex:563-578`) — state classifier, quotient transition map `g`, and ranking functions `h`
  satisfying Eq. (2)–(3) induce a stutter-insensitive bisimulation with quotient transition
  `T/≃_f (f⁻¹[c]) = {f⁻¹[g(c)]}`.
- `exists_classifier_triple_of_stutterInsensitiveBisimulation`: Completeness converse
  (**Remark 4**, `main.tex:579-581`).
- `verifier_unsat_sound`, `counterexample_not_mem_samples`, and
  `cegis_finite_termination_bound`: Soundness and finite-state termination of the CEGIS
  learner–verifier framework (`main.tex:659-687, 903`).
-/

public section

namespace Papers.arxiv_2405_15723

universe u v w

namespace LabelledTransitionSystem

variable {S : Type u} {AP : Type v}

/-! ## Theorem 2 (`thm:rankstutt`): Well-Founded Bisimulation via Ranking Functions -/

/-- Strong-induction helper for Theorem 2: from any state `u` in class `R`, if `hR` strictly
decreases while staying in `R` and exits only into `Q`, then `u` reaches `Q` via a finite
trajectory staying in `R` at all prior states. -/
private theorem exists_finite_exit_of_ranking {M : LabelledTransitionSystem S AP}
    (hdet : M.IsDeterministic) {r : Setoid S} {R Q : Quotient r} {hR : S → ℕ}
    (hstep : ∀ s : S, Quotient.mk r s = R →
      Quotient.mk r (M.nextState hdet s) = Q ∨
        (Quotient.mk r (M.nextState hdet s) = R ∧ hR (M.nextState hdet s) < hR s)) :
    ∀ (n : ℕ) (u : S), hR u = n → Quotient.mk r u = R →
      ∃ (k : ℕ) (τ : Fin (k + 1) → S),
        M.IsFiniteTrajectory τ ∧
        τ 0 = u ∧
        (∀ i : Fin k, Quotient.mk r (τ i.castSucc) = R) ∧
        Quotient.mk r (τ ⟨k, Nat.lt_succ_self k⟩) = Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hru huR
    rcases hstep u huR with htoQ | ⟨hstay, hdec⟩
    · let τ : Fin 2 → S := fun i ↦ if i.val = 0 then u else M.nextState hdet u
      refine ⟨1, τ, ?_, rfl, ?_, htoQ⟩
      · rw [TransitionSystem.isFiniteTrajectory_iff]
        intro ⟨i, hi⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        exact M.nextState_mem hdet u
      · intro ⟨i, hi⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        exact huR
    · have hlt : hR (M.nextState hdet u) < n := hru ▸ hdec
      obtain ⟨k, τ, hτ, h0, hstayτ, hendτ⟩ := ih _ hlt (M.nextState hdet u) rfl hstay
      refine ⟨k + 1, TransitionSystem.consFiniteTrajectory u τ, ?_, ?_, ?_, ?_⟩
      · apply TransitionSystem.isFiniteTrajectory_cons
        · rw [h0]
          exact M.nextState_mem hdet u
        · exact hτ
      · exact TransitionSystem.consFiniteTrajectory_zero u τ
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa only [Fin.castSucc_zero, TransitionSystem.consFiniteTrajectory_zero] using huR
        · intro j
          have hcast : j.succ.castSucc = j.castSucc.succ := rfl
          rw [hcast, TransitionSystem.consFiniteTrajectory_succ]
          exact hstayτ j
      · have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
            (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := rfl
        rw [hlast, TransitionSystem.consFiniteTrajectory_succ]
        exact hendτ

/-- **Theorem 2** (`thm:rankstutt`, `main.tex:472-495`): Let `M` be a deterministic labelled
transition system and `r` a label-preserving partition on `M`. Suppose that for every region
`R ∈ S/r` there exists a ranking function `hR : S → ℕ` such that for every `R ≠ Q ∈ T/r(R)`
and every `s ∈ R`, either `T(s) ∈ Q` or (`T(s) ∈ R` and `hR (T(s)) < hR s`) (Eq. (1), `eqn:rank`).
Then `r` is a stutter-insensitive bisimulation on `M`. -/
theorem isStutterInsensitiveBisimulation_of_rankingFunctions
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {r : Setoid S} (hlp : M.IsLabelPreserving r)
    (hrank : ∀ R : Quotient r, ∃ hR : S → ℕ,
      ∀ Q : Quotient r, R ≠ Q → Q ∈ (M.quotient r hlp).trans R →
        ∀ s : S, Quotient.mk r s = R →
          Quotient.mk r (M.nextState hdet s) = Q ∨
            (Quotient.mk r (M.nextState hdet s) = R ∧
              hR (M.nextState hdet s) < hR s)) :
    M.IsStutterInsensitiveBisimulation r := by
  rw [isStutterInsensitiveBisimulation_iff]
  refine ⟨hlp, fun s s' t hst hs' hne ↦ ?_⟩
  let R : Quotient r := Quotient.mk r s
  let Q : Quotient r := Quotient.mk r s'
  have hRQ : R ≠ Q := fun heq ↦ hne (Quotient.exact heq)
  have hQmem : Q ∈ (M.quotient r hlp).trans R := by
    rw [M.quotient_toTransitionSystem, M.toTransitionSystem.mem_quotient_trans_of_ne r hRQ]
    exact ⟨s, rfl, s', hs', rfl⟩
  obtain ⟨hR, hhR⟩ := hrank R
  have htR : Quotient.mk r t = R := Quotient.sound (r.symm hst)
  obtain ⟨k, τ, hτ, h0, hstay, hend⟩ :=
    exists_finite_exit_of_ranking hdet (hhR Q hRQ hQmem) (hR t) t rfl htR
  refine ⟨k, τ, hτ, h0, fun i ↦ Quotient.exact (hstay i), Quotient.exact hend⟩

/-- Converse of Theorem 2 (`main.tex:470`): every stutter-insensitive bisimulation on a
deterministic labelled transition system admits well-founded ranking functions satisfying
Eq. (1). -/
theorem exists_rankingFunctions_of_stutterInsensitiveBisimulation
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {r : Setoid S} (hbis : M.IsStutterInsensitiveBisimulation r) :
    ∀ R : Quotient r, ∃ hR : S → ℕ,
      ∀ Q : Quotient r, R ≠ Q → Q ∈ (M.quotient r hbis.isLabelPreserving).trans R →
        ∀ s : S, Quotient.mk r s = R →
          Quotient.mk r (M.nextState hdet s) = Q ∨
            (Quotient.mk r (M.nextState hdet s) = R ∧
              hR (M.nextState hdet s) < hR s) := by
  classical
  intro R
  by_cases hexQ : ∃ Q : Quotient r, R ≠ Q ∧ Q ∈ (M.quotient r hbis.isLabelPreserving).trans R
  · rcases hexQ with ⟨Q₀, hRQ₀, hQ₀mem⟩
    have hdetQ := isDeterministic_quotient_of_stutterInsensitiveBisimulation hdet hbis
    have hQ_uniq : ∀ Q : Quotient r, Q ∈ (M.quotient r hbis.isLabelPreserving).trans R → Q = Q₀ :=
      fun Q hQ ↦ ((TransitionSystem.isDeterministic_iff_subsingleton _).mp hdetQ R) hQ hQ₀mem
    have hex_src : ∃ u : S, Quotient.mk r u = R ∧ ∃ u' ∈ M.trans u, Quotient.mk r u' = Q₀ := by
      have h := hQ₀mem
      rw [M.quotient_toTransitionSystem, M.toTransitionSystem.mem_quotient_trans_of_ne r hRQ₀] at h
      exact h
    rcases hex_src with ⟨u₀, hu₀R, u₀', hu₀'mem, hu₀'Q⟩
    have hu₀ne : ¬ r u₀ u₀' := fun h ↦ hRQ₀ (hu₀R.symm.trans ((Quotient.sound h).trans hu₀'Q))
    have hreach : ∀ s : S, Quotient.mk r s = R →
        ∃ k : ℕ, 0 < k ∧
          (∀ i < k, Quotient.mk r (M.detTrajectory hdet s i) = R) ∧
          Quotient.mk r (M.detTrajectory hdet s k) = Q₀ := by
      intro s hsR
      have hu₀s : r u₀ s := Quotient.exact (hu₀R.trans hsR.symm)
      obtain ⟨k, τ, hτ, h0, hstay, hend⟩ :=
        ((M.isStutterInsensitiveBisimulation_iff r).mp hbis).2 hu₀s hu₀'mem hu₀ne
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exfalso
          have h0' : τ ⟨0, Nat.lt_succ_self 0⟩ = s := h0
          rw [h0'] at hend
          exact hu₀ne (r.trans hu₀s hend)
        · exact hpos
      refine ⟨k, hkpos, fun i hi ↦ ?_, ?_⟩
      · have hag := M.eq_detTrajectory_of_isFiniteTrajectory hdet hτ ⟨i, Nat.lt_succ_of_lt hi⟩
        rw [h0] at hag
        rw [← hag]
        exact (Quotient.sound (hstay ⟨i, hi⟩)).trans hu₀R
      · have hag := M.eq_detTrajectory_of_isFiniteTrajectory hdet hτ ⟨k, Nat.lt_succ_self k⟩
        rw [h0] at hag
        rw [← hag]
        exact (Quotient.sound hend).trans hu₀'Q
    let hR : S → ℕ := fun s ↦
      if h : ∃ k : ℕ, Quotient.mk r (M.detTrajectory hdet s k) ≠ R then Nat.find h else 0
    refine ⟨hR, fun Q _ hQmem s hsR ↦ ?_⟩
    have hQQ₀ : Q = Q₀ := hQ_uniq Q hQmem
    subst hQQ₀
    obtain ⟨k, hkpos, hstay, hend⟩ := hreach s hsR
    have hex_s : ∃ n : ℕ, Quotient.mk r (M.detTrajectory hdet s n) ≠ R :=
      ⟨k, by rw [hend]; exact hRQ₀.symm⟩
    have hfind_eq : Nat.find hex_s = k := by
      apply le_antisymm
      · exact Nat.find_le (by rw [hend]; exact hRQ₀.symm)
      · by_contra hlt
        push Not at hlt
        exact Nat.find_spec hex_s (hstay (Nat.find hex_s) hlt)
    have hRs_eq : hR s = k := by
      dsimp only [hR]
      split_ifs
      exact hfind_eq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with hk1 | hkgt
    · left
      have h1 := hend
      rw [← hk1, M.detTrajectory_succ, M.detTrajectory_zero] at h1
      exact h1
    · right
      have hs'_cls : Quotient.mk r (M.nextState hdet s) = R := by
        have h1 := hstay 1 hkgt
        rwa [M.detTrajectory_succ, M.detTrajectory_zero] at h1
      refine ⟨hs'_cls, ?_⟩
      have hex_s' : ∃ n : ℕ, Quotient.mk r (M.detTrajectory hdet (M.nextState hdet s) n) ≠ R := by
        refine ⟨k - 1, ?_⟩
        rw [← M.detTrajectory_succ_eq_from_next hdet s (k - 1), Nat.sub_add_cancel hkpos, hend]
        exact hRQ₀.symm
      have hRs'_le : hR (M.nextState hdet s) ≤ k - 1 := by
        dsimp only [hR]
        split_ifs
        exact Nat.find_le (by
          rw [← M.detTrajectory_succ_eq_from_next hdet s (k - 1), Nat.sub_add_cancel hkpos, hend]
          exact hRQ₀.symm)
      omega
  · refine ⟨fun _ ↦ 0, fun Q hRQ hQmem _ _ ↦ ?_⟩
    exact absurd ⟨Q, hRQ, hQmem⟩ hexQ

/-- Full characterization of stutter-insensitive bisimulations on deterministic labelled transition
systems via well-founded ranking functions (Theorem 2 and `main.tex:470`). -/
theorem isStutterInsensitiveBisimulation_iff_rankingFunctions
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {r : Setoid S} (hlp : M.IsLabelPreserving r) :
    M.IsStutterInsensitiveBisimulation r ↔
      ∀ R : Quotient r, ∃ hR : S → ℕ,
        ∀ Q : Quotient r, R ≠ Q → Q ∈ (M.quotient r hlp).trans R →
          ∀ s : S, Quotient.mk r s = R →
            Quotient.mk r (M.nextState hdet s) = Q ∨
              (Quotient.mk r (M.nextState hdet s) = R ∧
                hR (M.nextState hdet s) < hR s) :=
  ⟨exists_rankingFunctions_of_stutterInsensitiveBisimulation hdet,
    isStutterInsensitiveBisimulation_of_rankingFunctions hdet hlp⟩

/-! ## Remark 3 (`main.tex:546-548`): Strong Bisimulations as Constant Ranking Functions -/

/-- **Remark 3** (`main.tex:546-548`): On a deterministic labelled transition system, a
label-preserving partition is a strong bisimulation iff it satisfies Theorem 2's ranking
condition with constant ranking functions `hR`. -/
theorem isStrongBisimulation_iff_const_rankingFunctions
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {r : Setoid S} (hlp : M.IsLabelPreserving r) :
    M.IsStrongBisimulation r ↔
      ∀ R : Quotient r, ∃ c : ℕ,
        ∀ Q : Quotient r, R ≠ Q → Q ∈ (M.quotient r hlp).trans R →
          ∀ s : S, Quotient.mk r s = R →
            Quotient.mk r (M.nextState hdet s) = Q ∨
              (Quotient.mk r (M.nextState hdet s) = R ∧ c < c) := by
  rw [isStrongBisimulation_iff_nextState hdet]
  constructor
  · rintro ⟨_, hstep⟩ R
    refine ⟨0, fun Q hRQ hQmem s hsR ↦ Or.inl ?_⟩
    rw [M.quotient_toTransitionSystem, M.toTransitionSystem.mem_quotient_trans_of_ne r hRQ] at hQmem
    rcases hQmem with ⟨t, htR, t', ht'mem, ht'Q⟩
    have hts : r t s := Quotient.exact (htR.trans hsR.symm)
    have ht'_eq : M.nextState hdet t = t' := M.nextState_eq_of_mem hdet ht'mem
    have hnext := hstep hts
    rw [ht'_eq] at hnext
    exact (Quotient.sound (r.symm hnext)).trans ht'Q
  · intro hconst
    refine ⟨hlp, fun s t hst ↦ ?_⟩
    classical
    by_cases hs : Quotient.mk r (M.nextState hdet s) = Quotient.mk r s
    · by_cases ht : Quotient.mk r (M.nextState hdet t) = Quotient.mk r t
      · exact Quotient.exact (hs.trans ((Quotient.sound hst).trans ht.symm))
      · exfalso
        have hne : Quotient.mk r t ≠ Quotient.mk r (M.nextState hdet t) := fun h ↦ ht h.symm
        have hmem : Quotient.mk r (M.nextState hdet t) ∈
            (M.quotient r hlp).trans (Quotient.mk r t) := by
          rw [M.quotient_toTransitionSystem, M.toTransitionSystem.mem_quotient_trans_of_ne r hne]
          exact ⟨t, rfl, M.nextState hdet t, M.nextState_mem hdet t, rfl⟩
        obtain ⟨c, hc⟩ := hconst (Quotient.mk r t)
        rcases hc _ hne hmem s (Quotient.sound hst) with heq | ⟨_, hlt⟩
        · exact hne ((Quotient.sound (r.symm hst)).trans (hs.symm.trans heq))
        · exact (lt_irrefl c) hlt
    · have hne : Quotient.mk r s ≠ Quotient.mk r (M.nextState hdet s) := fun h ↦ hs h.symm
      have hmem : Quotient.mk r (M.nextState hdet s) ∈
          (M.quotient r hlp).trans (Quotient.mk r s) := by
        rw [M.quotient_toTransitionSystem, M.toTransitionSystem.mem_quotient_trans_of_ne r hne]
        exact ⟨s, rfl, M.nextState hdet s, M.nextState_mem hdet s, rfl⟩
      obtain ⟨c, hc⟩ := hconst (Quotient.mk r s)
      rcases hc _ hne hmem t (Quotient.sound (r.symm hst)) with heq | ⟨_, hlt⟩
      · exact Quotient.exact heq.symm
      · exact absurd hlt (lt_irrefl c)

/-! ## Definition 7 & Theorem 3 (`thm:stateclass`): State Classifiers -/

/-- A function `f : S → C` is a label-preserving state classifier if states assigned the same
class have identical observations (Definition 7, `main.tex:556-559`). -/
def IsLabelPreservingClassifier {C : Type w} (M : LabelledTransitionSystem S AP)
    (f : S → C) : Prop :=
  ∀ ⦃s t : S⦄, f s = f t → M.label s = M.label t

/-- Characterization of label-preserving state classifiers. -/
theorem isLabelPreservingClassifier_iff {C : Type w} (M : LabelledTransitionSystem S AP)
    (f : S → C) :
    M.IsLabelPreservingClassifier f ↔ ∀ ⦃s t : S⦄, f s = f t → M.label s = M.label t :=
  Iff.rfl

/-- A state classifier maps states to a finite set of classes `C` (Definition 7,
`main.tex:556-559`). -/
structure StateClassifier (M : LabelledTransitionSystem S AP) (C : Type w) where
  /-- The classification function `f : S → C`. -/
  classify : S → C
  /-- Finiteness of the class space `C`. -/
  finite_classes : Finite C

/-- A classifier `f` is label-preserving iff its kernel partition `Setoid.ker f` is
label-preserving. -/
theorem isLabelPreservingClassifier_iff_ker {C : Type w}
    (M : LabelledTransitionSystem S AP) (f : S → C) :
    M.IsLabelPreservingClassifier f ↔ M.IsLabelPreserving (Setoid.ker f) := by
  rw [M.isLabelPreserving_iff]
  rfl

/-- Canonical quotient class in `Quotient (Setoid.ker f)` representing the nonempty preimage
`f ⁻¹' {c}`. -/
noncomputable def classOfPreimage {C : Type w} (f : S → C) (c : C)
    (hc : (f ⁻¹' {c}).Nonempty) : Quotient (Setoid.ker f) :=
  Quotient.mk (Setoid.ker f) hc.choose

/-- `classOfPreimage f c hc` equals `⟦s⟧` for any state `s` with `f s = c`. -/
theorem classOfPreimage_eq_mk {C : Type w} (f : S → C) {c : C}
    (hc : (f ⁻¹' {c}).Nonempty) {s : S} (hs : f s = c) :
    classOfPreimage f c hc = Quotient.mk (Setoid.ker f) s := by
  unfold classOfPreimage
  apply Quotient.sound
  change f hc.choose = f s
  have hmem : f hc.choose = c := hc.choose_spec
  exact hmem.trans hs.symm

/-- The equivalence class of `classOfPreimage f c hc` is literally the preimage `f ⁻¹' {c}`. -/
theorem equivClass_classOfPreimage {C : Type w} (f : S → C) {c : C}
    (hc : (f ⁻¹' {c}).Nonempty) :
    TransitionSystem.equivClass (Setoid.ker f) (classOfPreimage f c hc) = f ⁻¹' {c} := by
  ext s
  rw [TransitionSystem.mem_equivClass_iff]
  unfold classOfPreimage
  constructor
  · intro heq
    have hrel : f s = f hc.choose := Quotient.exact heq
    have hch : f hc.choose = c := hc.choose_spec
    exact hrel.trans hch
  · intro hs
    apply Quotient.sound
    have hch : f hc.choose = c := hc.choose_spec
    exact hs.trans hch.symm

/-- Every quotient element `R : Quotient (Setoid.ker f)` has a unique class value in `C` via
`Quotient.lift f`. -/
private theorem eq_of_mk_ker_eq {C : Type w} {f : S → C} {s t : S}
    (h : Quotient.mk (Setoid.ker f) s = Quotient.mk (Setoid.ker f) t) : f s = f t :=
  Quotient.exact h

/-- **Theorem 3, Part 1** (`thm:stateclass`, `main.tex:563-578`): If `f : S → C`, `g : C → C`,
and `h : C → S → ℕ` satisfy Equations (2) and (3) (`eqn:stateclass1`, `eqn:stateclass2`) on a
deterministic labelled transition system `M`, then `Setoid.ker f` is a stutter-insensitive
bisimulation on `M`. -/
theorem isStutterInsensitiveBisimulation_of_classifier {C : Type w}
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {f : S → C} (hlp : M.IsLabelPreservingClassifier f)
    (g : C → C) (h : C → S → ℕ)
    (hcond1 : ∀ c d : C, c ≠ d → ∀ s : S, f s = c → g c = d →
      f (M.nextState hdet s) = d ∨
        (f (M.nextState hdet s) = c ∧ h c (M.nextState hdet s) < h c s))
    (hcond2 : ∀ c d : C, c ≠ d → ∀ s : S, f s = c → f (M.nextState hdet s) = d → g c = d) :
    M.IsStutterInsensitiveBisimulation (Setoid.ker f) := by
  have hlp' : M.IsLabelPreserving (Setoid.ker f) :=
    (M.isLabelPreservingClassifier_iff_ker f).mp hlp
  apply isStutterInsensitiveBisimulation_of_rankingFunctions hdet hlp'
  intro R
  induction R using Quotient.ind with
  | _ s₀ =>
    refine ⟨h (f s₀), fun Q hRQ hQmem s hsR ↦ ?_⟩
    rw [M.quotient_toTransitionSystem,
      M.toTransitionSystem.mem_quotient_trans_of_ne (Setoid.ker f) hRQ] at hQmem
    rcases hQmem with ⟨u, huR, u', hu'mem, hu'Q⟩
    have hfu : f u = f s₀ := eq_of_mk_ker_eq huR
    have hfs : f s = f s₀ := eq_of_mk_ker_eq hsR
    have hu'_eq : M.nextState hdet u = u' := M.nextState_eq_of_mem hdet hu'mem
    have hne : f s₀ ≠ f u' := by
      intro heq
      apply hRQ
      rw [← hu'Q]
      exact Quotient.sound heq
    have hgu : g (f s₀) = f u' := hcond2 (f s₀) (f u') hne u hfu (by rw [hu'_eq])
    rcases hcond1 (f s₀) (f u') hne s hfs hgu with hto | ⟨hstay, hdec⟩
    · left
      rw [← hu'Q]
      exact Quotient.sound hto
    · right
      exact ⟨Quotient.sound hstay, hdec⟩

/-- Helper for Theorem 3, Part 2: if `f s = c` and `g c = d ≠ c`, then by well-founded induction
on `h c s`, some state in `f ⁻¹' {c}` transitions directly into `f ⁻¹' {d}`. -/
private theorem exists_exit_in_class_of_ne {C : Type w}
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {f : S → C} {g : C → C} {h : C → S → ℕ} {c d : C} (hcd : c ≠ d) (hgc : g c = d)
    (hcond1 : ∀ c' d' : C, c' ≠ d' → ∀ s : S, f s = c' → g c' = d' →
      f (M.nextState hdet s) = d' ∨
        (f (M.nextState hdet s) = c' ∧ h c' (M.nextState hdet s) < h c' s)) :
    ∀ (n : ℕ) (s : S), h c s = n → f s = c →
      ∃ u : S, f u = c ∧ f (M.nextState hdet u) = d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hrs hfs
    rcases hcond1 c d hcd s hfs hgc with hto | ⟨hstay, hdec⟩
    · exact ⟨s, hfs, hto⟩
    · exact ih _ (hrs ▸ hdec) (M.nextState hdet s) rfl hstay

/-- **Theorem 3** (`thm:stateclass`, `main.tex:563-578`): Complete statement combining both
conclusions — `Setoid.ker f` is a stutter-insensitive bisimulation, and for every nonempty
class `f⁻¹[c] ∈ S/≃_f`, `f⁻¹[g(c)]` is nonempty and `T/≃_f(f⁻¹[c]) = {f⁻¹[g(c)]}`. -/
theorem classifier_bisimulation_and_quotient {C : Type w}
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {f : S → C} (hlp : M.IsLabelPreservingClassifier f)
    (g : C → C) (h : C → S → ℕ)
    (hcond1 : ∀ c d : C, c ≠ d → ∀ s : S, f s = c → g c = d →
      f (M.nextState hdet s) = d ∨
        (f (M.nextState hdet s) = c ∧ h c (M.nextState hdet s) < h c s))
    (hcond2 : ∀ c d : C, c ≠ d → ∀ s : S, f s = c → f (M.nextState hdet s) = d → g c = d) :
    M.IsStutterInsensitiveBisimulation (Setoid.ker f) ∧
      ∀ (c : C) (hc : (f ⁻¹' {c}).Nonempty),
        ∃ hgc : (f ⁻¹' {g c}).Nonempty,
          (M.quotient (Setoid.ker f) ((M.isLabelPreservingClassifier_iff_ker f).mp hlp)).trans
              (classOfPreimage f c hc) =
            {classOfPreimage f (g c) hgc} := by
  have hbis := isStutterInsensitiveBisimulation_of_classifier hdet hlp g h hcond1 hcond2
  have hlp' : M.IsLabelPreserving (Setoid.ker f) := (M.isLabelPreservingClassifier_iff_ker f).mp hlp
  have hdetQ := isDeterministic_quotient_of_stutterInsensitiveBisimulation hdet hbis
  refine ⟨hbis, fun c hc ↦ ?_⟩
  classical
  by_cases hgc : g c = c
  · have hgc_ne : (f ⁻¹' {g c}).Nonempty := by rwa [hgc]
    refine ⟨hgc_ne, ?_⟩
    have hself_eq : classOfPreimage f (g c) hgc_ne = classOfPreimage f c hc := by
      have hs : f hc.choose = g c := hc.choose_spec.trans hgc.symm
      rw [classOfPreimage_eq_mk f hgc_ne hs, classOfPreimage_eq_mk f hc hc.choose_spec]
    have hself_mem : classOfPreimage f c hc ∈
        (M.quotient (Setoid.ker f) hlp').trans (classOfPreimage f c hc) := by
      rw [M.quotient_toTransitionSystem,
        M.toTransitionSystem.mem_quotient_trans_self_iff (Setoid.ker f)]
      refine ⟨hc.choose, (classOfPreimage_eq_mk f hc hc.choose_spec).symm, ?_⟩
      rw [M.isDivergent_iff_detTrajectory hdet]
      have hstay_all : ∀ i : ℕ, f (M.detTrajectory hdet hc.choose i) = c := by
        intro i
        induction i with
        | zero =>
          rw [M.detTrajectory_zero]
          exact hc.choose_spec
        | succ k ih =>
          rw [M.detTrajectory_succ]
          by_contra hne
          have hcd : c ≠ f (M.nextState hdet (M.detTrajectory hdet hc.choose k)) :=
            fun heq ↦ hne heq.symm
          have hcontra := hcond2 c _ hcd _ ih rfl
          exact hcd (hgc.symm.trans hcontra)
      intro i
      change f (M.detTrajectory hdet hc.choose i) = f hc.choose
      exact (hstay_all i).trans hc.choose_spec.symm
    rw [hself_eq]
    have hsing :=
      (M.quotient (Setoid.ker f) hlp').trans_eq_singleton hdetQ (classOfPreimage f c hc)
    rw [hsing]
    congr 1
    exact (M.quotient (Setoid.ker f) hlp').nextState_eq_of_mem hdetQ hself_mem
  · have hcd : c ≠ g c := fun heq ↦ hgc heq.symm
    obtain ⟨u, hfu, hfu'⟩ :=
      exists_exit_in_class_of_ne hdet hcd rfl hcond1 (h c hc.choose) hc.choose rfl hc.choose_spec
    have hgc_ne : (f ⁻¹' {g c}).Nonempty := ⟨M.nextState hdet u, hfu'⟩
    refine ⟨hgc_ne, ?_⟩
    have hcls_ne : classOfPreimage f c hc ≠ classOfPreimage f (g c) hgc_ne := by
      intro heq
      have h1 : f hc.choose = f hgc_ne.choose := Quotient.exact heq
      have h2 : f hc.choose = c := hc.choose_spec
      have h3 : f hgc_ne.choose = g c := hgc_ne.choose_spec
      exact hcd (h2.symm.trans (h1.trans h3))
    have hmem : classOfPreimage f (g c) hgc_ne ∈
        (M.quotient (Setoid.ker f) hlp').trans (classOfPreimage f c hc) := by
      rw [M.quotient_toTransitionSystem,
        M.toTransitionSystem.mem_quotient_trans_of_ne (Setoid.ker f) hcls_ne]
      refine ⟨u, (classOfPreimage_eq_mk f hc hfu).symm,
        M.nextState hdet u, M.nextState_mem hdet u,
        (classOfPreimage_eq_mk f hgc_ne hfu').symm⟩
    have hsing :=
      (M.quotient (Setoid.ker f) hlp').trans_eq_singleton hdetQ (classOfPreimage f c hc)
    rw [hsing]
    congr 1
    exact (M.quotient (Setoid.ker f) hlp').nextState_eq_of_mem hdetQ hmem

/-- Set-of-preimages formulation of Theorem 3's quotient transition equality:
for every nonempty preimage `f⁻¹[c]`, the image of `T/≃_f(f⁻¹[c])` as subsets of `S` is
literally `{f⁻¹[g(c)]}` (`main.tex:569`). -/
theorem classifier_quotient_preimage_eq {C : Type w}
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {f : S → C} (hlp : M.IsLabelPreservingClassifier f)
    (g : C → C) (h : C → S → ℕ)
    (hcond1 : ∀ c d : C, c ≠ d → ∀ s : S, f s = c → g c = d →
      f (M.nextState hdet s) = d ∨
        (f (M.nextState hdet s) = c ∧ h c (M.nextState hdet s) < h c s))
    (hcond2 : ∀ c d : C, c ≠ d → ∀ s : S, f s = c → f (M.nextState hdet s) = d → g c = d)
    (c : C) (hc : (f ⁻¹' {c}).Nonempty) :
    TransitionSystem.equivClass (Setoid.ker f) ''
      (M.quotient (Setoid.ker f) ((M.isLabelPreservingClassifier_iff_ker f).mp hlp)).trans
        (classOfPreimage f c hc) =
      {f ⁻¹' {g c}} := by
  obtain ⟨_, hq⟩ := classifier_bisimulation_and_quotient hdet hlp g h hcond1 hcond2
  obtain ⟨hgc, htrans⟩ := hq c hc
  rw [htrans, Set.image_singleton, equivClass_classOfPreimage f hgc]

/-- **Remark 4** (`main.tex:579-581`): Completeness converse of Theorem 3 — every
stutter-insensitive bisimulation `r` on a deterministic labelled transition system `M` is
witnessed by a total quotient transition function `g : Quotient r → Quotient r` and ranking
functions `h : Quotient r → S → ℕ` satisfying Equations (2) and (3). -/
theorem exists_classifier_triple_of_stutterInsensitiveBisimulation
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {r : Setoid S} (hbis : M.IsStutterInsensitiveBisimulation r) :
    ∃ (g : Quotient r → Quotient r) (h : Quotient r → S → ℕ),
      (∀ c d : Quotient r, c ≠ d → ∀ s : S, Quotient.mk r s = c → g c = d →
        Quotient.mk r (M.nextState hdet s) = d ∨
          (Quotient.mk r (M.nextState hdet s) = c ∧ h c (M.nextState hdet s) < h c s)) ∧
      (∀ c d : Quotient r, c ≠ d → ∀ s : S,
        Quotient.mk r s = c → Quotient.mk r (M.nextState hdet s) = d → g c = d) := by
  have hdetQ := isDeterministic_quotient_of_stutterInsensitiveBisimulation hdet hbis
  let g : Quotient r → Quotient r := (M.quotient r hbis.isLabelPreserving).nextState hdetQ
  have hrank := exists_rankingFunctions_of_stutterInsensitiveBisimulation hdet hbis
  let h : Quotient r → S → ℕ := fun c ↦ (hrank c).choose
  refine ⟨g, h, fun c d hcd s hs hgc ↦ ?_, fun c d hcd s hs hs' ↦ ?_⟩
  · have hdmem : d ∈ (M.quotient r hbis.isLabelPreserving).trans c := by
      rw [← hgc]
      exact (M.quotient r hbis.isLabelPreserving).nextState_mem hdetQ c
    exact (hrank c).choose_spec d hcd hdmem s hs
  · have hdmem : d ∈ (M.quotient r hbis.isLabelPreserving).trans c := by
      rw [M.quotient_toTransitionSystem, M.toTransitionSystem.mem_quotient_trans_of_ne r hcd]
      exact ⟨s, hs, M.nextState hdet s, M.nextState_mem hdet s, hs'⟩
    exact (M.quotient r hbis.isLabelPreserving).nextState_eq_of_mem hdetQ hdmem

end LabelledTransitionSystem

/-! ## Remark 3 Separation Example (`main.tex:547-548`) -/

/-- Simple countdown transition system on `ℕ` distinguishing only `0` from `n > 0`:
admits a 2-class stutter-insensitive bisimulation but no finite strong bisimulation
(Remark 3, `main.tex:547-548`). -/
def natSimpleCountdownTS : LabelledTransitionSystem ℕ Unit where
  init := Set.univ
  trans n := {n - 1}
  nonblocking n := ⟨n - 1, rfl⟩
  label n := if n = 0 then {()} else ∅

/-- `natSimpleCountdownTS` is deterministic. -/
theorem natSimpleCountdownTS_isDeterministic : natSimpleCountdownTS.IsDeterministic :=
  (TransitionSystem.isDeterministic_iff _).mpr (fun n ↦ ⟨n - 1, rfl, fun _ h ↦ h⟩)

/-- The 2-class classifier separating `0` (`false`) from `n > 0` (`true`) induces a finite
stutter-insensitive bisimulation on `natSimpleCountdownTS` (Remark 3). -/
theorem natSimpleCountdownTS_has_finite_stutterInsensitiveBisimulation :
    ∃ (f : ℕ → Bool),
      natSimpleCountdownTS.IsStutterInsensitiveBisimulation (Setoid.ker f) := by
  let f : ℕ → Bool := fun n ↦ decide (0 < n)
  let g : Bool → Bool := fun _ ↦ false
  let h : Bool → ℕ → ℕ := fun _ n ↦ n
  refine ⟨f, LabelledTransitionSystem.isStutterInsensitiveBisimulation_of_classifier
    natSimpleCountdownTS_isDeterministic ?_ g h ?_ ?_⟩
  · intro s t hst
    cases s <;> cases t <;> first | rfl | simp [f] at hst
  · intro c d hcd s hfs hgc
    have hnext : natSimpleCountdownTS.nextState natSimpleCountdownTS_isDeterministic s = s - 1 :=
      natSimpleCountdownTS.nextState_eq_of_mem natSimpleCountdownTS_isDeterministic rfl
    rw [hnext]
    cases c <;> cases d
    · exact absurd rfl hcd
    · exact absurd hgc (by decide)
    · rcases s with _ | m
      · simp [f] at hfs
      · cases m with
        | zero => left; rfl
        | succ k =>
          right
          exact ⟨rfl, Nat.lt_succ_self (k + 1)⟩
    · exact absurd rfl hcd
  · intro c d hcd s hfs hfs'
    have hnext : natSimpleCountdownTS.nextState natSimpleCountdownTS_isDeterministic s = s - 1 :=
      natSimpleCountdownTS.nextState_eq_of_mem natSimpleCountdownTS_isDeterministic rfl
    rw [hnext] at hfs'
    cases c <;> cases d
    · exact absurd rfl hcd
    · rcases s with _ | m
      · simp [f] at hfs'
      · simp [f] at hfs
    · rfl
    · exact absurd rfl hcd

/-- Every strong bisimulation on `natSimpleCountdownTS` must be the equality relation, so no
finite strong bisimulation exists (Remark 3, `main.tex:547-548`). -/
theorem natSimpleCountdownTS_strongBisimulation_eq {r : Setoid ℕ}
    (hstrong : natSimpleCountdownTS.IsStrongBisimulation r) :
    ∀ m n : ℕ, r m n → m = n := by
  have ⟨hlp, hstep⟩ :=
    (natSimpleCountdownTS.isStrongBisimulation_iff_nextState
      natSimpleCountdownTS_isDeterministic r).mp hstrong
  have hnext : ∀ k : ℕ,
      natSimpleCountdownTS.nextState natSimpleCountdownTS_isDeterministic k = k - 1 :=
    fun k ↦ natSimpleCountdownTS.nextState_eq_of_mem natSimpleCountdownTS_isDeterministic rfl
  intro m
  induction m with
  | zero =>
    intro n h0n
    cases n with
    | zero => rfl
    | succ k =>
      exfalso
      have hlab := hlp.eq h0n
      have hmem : () ∈ natSimpleCountdownTS.label 0 := by simp [natSimpleCountdownTS]
      rw [hlab] at hmem
      simp [natSimpleCountdownTS] at hmem
  | succ m ih =>
    intro n hmn
    cases n with
    | zero =>
      exfalso
      have hlab := hlp.eq hmn
      have hmem : () ∈ natSimpleCountdownTS.label 0 := by simp [natSimpleCountdownTS]
      rw [← hlab] at hmem
      simp [natSimpleCountdownTS] at hmem
    | succ k =>
      have hprev := hstep hmn
      rw [hnext (m + 1), hnext (k + 1)] at hprev
      exact congrArg Nat.succ (ih k hprev)

/-- `natSimpleCountdownTS` admits no finite strong bisimulation (Remark 3, `main.tex:547-548`). -/
theorem natSimpleCountdownTS_no_finite_strongBisimulation :
    ¬ ∃ (r : Setoid ℕ), natSimpleCountdownTS.IsStrongBisimulation r ∧ Finite (Quotient r) := by
  rintro ⟨r, hstrong, hfin⟩
  have hinj : Function.Injective (Quotient.mk r) := fun m n hmn ↦
    natSimpleCountdownTS_strongBisimulation_eq hstrong m n (Quotient.exact hmn)
  have hnatFin : Finite ℕ := Finite.of_injective (Quotient.mk r) hinj
  exact not_finite ℕ

/-! ## Section 4.1: Learner–Verifier CEGIS Framework (`main.tex:659-688, 903`) -/

section LearnerVerifier

variable {S : Type u} {AP : Type v} {C Θ Γ H : Type*}

/-- Learner/verifier ranking condition `Φ₁(θ, γ, η; s, s')` (Eq. (5), `main.tex:669-671`). -/
def phi1 (f : Θ → S → C) (g : Γ → C → C) (h : C → H → S → ℕ)
    (θ : Θ) (γ : Γ) (η : H) (s s' : S) : Prop :=
  ∀ c d : C, c ≠ d → f θ s = c → g γ c = d →
    f θ s' = d ∨ (f θ s' = c ∧ h c η s' < h c η s)

/-- Characterization of `phi1`. -/
theorem phi1_iff (f : Θ → S → C) (g : Γ → C → C) (h : C → H → S → ℕ)
    (θ : Θ) (γ : Γ) (η : H) (s s' : S) :
    phi1 f g h θ γ η s s' ↔
      ∀ c d : C, c ≠ d → f θ s = c → g γ c = d →
        f θ s' = d ∨ (f θ s' = c ∧ h c η s' < h c η s) :=
  Iff.rfl

/-- Learner/verifier determinism condition `Φ₂(θ, γ; s, s')` (Eq. (6), `main.tex:674`). -/
def phi2 (f : Θ → S → C) (g : Γ → C → C) (θ : Θ) (γ : Γ) (s s' : S) : Prop :=
  ∀ c d : C, c ≠ d → f θ s = c → f θ s' = d → g γ c = d

/-- Characterization of `phi2`. -/
theorem phi2_iff (f : Θ → S → C) (g : Γ → C → C) (θ : Θ) (γ : Γ) (s s' : S) :
    phi2 f g θ γ s s' ↔ ∀ c d : C, c ≠ d → f θ s = c → f θ s' = d → g γ c = d :=
  Iff.rfl

/-- Learner satisfaction on a finite sample set `D ⊆ S` (Eq. (4), `eqn:phi`,
`main.tex:663-666`). -/
def LearnerSat (M : LabelledTransitionSystem S AP) (hdet : M.IsDeterministic)
    (f : Θ → S → C) (g : Γ → C → C) (h : C → H → S → ℕ)
    (D : Finset S) (θ : Θ) (γ : Γ) (η : H) : Prop :=
  ∀ s ∈ D,
    phi1 f g h θ γ η s (M.nextState hdet s) ∧
    phi2 f g θ γ s (M.nextState hdet s)

/-- Characterization of `LearnerSat`. -/
theorem learnerSat_iff (M : LabelledTransitionSystem S AP) (hdet : M.IsDeterministic)
    (f : Θ → S → C) (g : Γ → C → C) (h : C → H → S → ℕ)
    (D : Finset S) (θ : Θ) (γ : Γ) (η : H) :
    LearnerSat M hdet f g h D θ γ η ↔
      ∀ s ∈ D,
        phi1 f g h θ γ η s (M.nextState hdet s) ∧
        phi2 f g θ γ s (M.nextState hdet s) :=
  Iff.rfl

/-- Verifier counterexample predicate for candidate parameters `(θ, γ, η)`
(Eq. (7), `eqn:cert`, `main.tex:682-684`). -/
def VerifierCounterexample (M : LabelledTransitionSystem S AP) (hdet : M.IsDeterministic)
    (f : Θ → S → C) (g : Γ → C → C) (h : C → H → S → ℕ)
    (θ : Θ) (γ : Γ) (η : H) (s : S) : Prop :=
  ¬ phi1 f g h θ γ η s (M.nextState hdet s) ∨
  ¬ phi2 f g θ γ s (M.nextState hdet s)

/-- Characterization of `VerifierCounterexample`. -/
theorem verifierCounterexample_iff (M : LabelledTransitionSystem S AP) (hdet : M.IsDeterministic)
    (f : Θ → S → C) (g : Γ → C → C) (h : C → H → S → ℕ)
    (θ : Θ) (γ : Γ) (η : H) (s : S) :
    VerifierCounterexample M hdet f g h θ γ η s ↔
      ¬ phi1 f g h θ γ η s (M.nextState hdet s) ∨
      ¬ phi2 f g θ γ s (M.nextState hdet s) :=
  Iff.rfl

/-- **Verifier Soundness** (`main.tex:686`): If the verifier query (Eq. (7)) is unsatisfiable
for candidate parameters `(θ, γ, η)` of a label-preserving template `f`, then `Setoid.ker (f θ)`
is a valid stutter-insensitive bisimulation whose quotient transition is given by `g γ`, and
which preserves all $\mathrm{LTL}_{\setminus \bigcirc}$ formulas. -/
theorem verifier_unsat_sound {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {f : Θ → S → C} {g : Γ → C → C} {h : C → H → S → ℕ}
    {θ : Θ} {γ : Γ} {η : H}
    (hlp : M.IsLabelPreservingClassifier (f θ))
    (hunsat : ¬ ∃ s : S, VerifierCounterexample M hdet f g h θ γ η s) :
    M.IsStutterInsensitiveBisimulation (Setoid.ker (f θ)) ∧
      (∀ (c : C) (hc : (f θ ⁻¹' {c}).Nonempty),
        ∃ hgc : (f θ ⁻¹' {g γ c}).Nonempty,
          (M.quotient (Setoid.ker (f θ))
              ((M.isLabelPreservingClassifier_iff_ker (f θ)).mp hlp)).trans
              (LabelledTransitionSystem.classOfPreimage (f θ) c hc) =
            {LabelledTransitionSystem.classOfPreimage (f θ) (g γ c) hgc}) ∧
      (∀ φ : LTLFormula AP,
        M.Satisfies φ ↔
          (M.quotient (Setoid.ker (f θ))
            ((M.isLabelPreservingClassifier_iff_ker (f θ)).mp hlp)).Satisfies φ) := by
  have hall : ∀ s : S,
      phi1 f g h θ γ η s (M.nextState hdet s) ∧ phi2 f g θ γ s (M.nextState hdet s) := by
    intro s
    by_contra hbad
    rw [not_and_or] at hbad
    exact hunsat ⟨s, hbad⟩
  have hcond1 : ∀ c d : C, c ≠ d → ∀ s : S, f θ s = c → g γ c = d →
      f θ (M.nextState hdet s) = d ∨
        (f θ (M.nextState hdet s) = c ∧ h c η (M.nextState hdet s) < h c η s) :=
    fun c d hcd s hfs hgc ↦ (hall s).1 c d hcd hfs hgc
  have hcond2 : ∀ c d : C, c ≠ d → ∀ s : S,
      f θ s = c → f θ (M.nextState hdet s) = d → g γ c = d :=
    fun c d hcd s hfs hfs' ↦ (hall s).2 c d hcd hfs hfs'
  obtain ⟨hbis, hq⟩ := LabelledTransitionSystem.classifier_bisimulation_and_quotient
    hdet hlp (g γ) (fun c s ↦ h c η s) hcond1 hcond2
  exact ⟨hbis, hq, fun φ ↦ M.satisfies_iff_quotient_of_deterministic hdet (Setoid.ker (f θ)) hbis φ⟩

/-- **Counterexample Novelty** (`main.tex:659, 686`): Any verifier counterexample `s` for
candidate parameters `(θ, γ, η)` satisfying the learner on sample set `D` is strictly outside
`D`. -/
theorem counterexample_not_mem_samples {M : LabelledTransitionSystem S AP}
    (hdet : M.IsDeterministic) {f : Θ → S → C} {g : Γ → C → C} {h : C → H → S → ℕ}
    {D : Finset S} {θ : Θ} {γ : Γ} {η : H} {s : S}
    (hlearn : LearnerSat M hdet f g h D θ γ η)
    (hcex : VerifierCounterexample M hdet f g h θ γ η s) :
    s ∉ D := by
  intro hsD
  obtain ⟨h1, h2⟩ := hlearn s hsD
  rcases hcex with hn1 | hn2
  · exact hn1 h1
  · exact hn2 h2

/-- **Finite-State CEGIS Termination Bound** (`main.tex:903`): On any finite state space `S`,
any run of `k` CEGIS iterations (producing counterexamples `cex i` for learner solutions on
`D₀ ∪ {cex j | j < i}`) satisfies `k + D₀.card ≤ Fintype.card S`, so the CEGIS loop must
terminate in at most `Fintype.card S - D₀.card` counterexample rounds. -/
theorem cegis_finite_termination_bound [Fintype S] [DecidableEq S]
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic)
    {f : Θ → S → C} {g : Γ → C → C} {h : C → H → S → ℕ}
    (D₀ : Finset S) {k : ℕ}
    (θ : Fin k → Θ) (γ : Fin k → Γ) (η : Fin k → H) (cex : Fin k → S)
    (hlearn : ∀ i : Fin k,
      LearnerSat M hdet f g h
        (D₀ ∪ (Finset.univ.filter (fun j : Fin k ↦ j < i)).image cex) (θ i) (γ i) (η i))
    (hcex : ∀ i : Fin k, VerifierCounterexample M hdet f g h (θ i) (γ i) (η i) (cex i)) :
    k + D₀.card ≤ Fintype.card S := by
  have hnotmem : ∀ i : Fin k,
      cex i ∉ D₀ ∪ (Finset.univ.filter (fun j : Fin k ↦ j < i)).image cex :=
    fun i ↦ counterexample_not_mem_samples hdet (hlearn i) (hcex i)
  have hinj : Function.Injective cex := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exfalso
      apply hnotmem j
      rw [Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, hij⟩
    · exact heq
    · exfalso
      apply hnotmem i
      rw [Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, hij.symm⟩
  have hdisj : Disjoint (Finset.univ.image cex) D₀ := by
    rw [Finset.disjoint_left]
    intro s hsImg hsD₀
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsImg
    exact hnotmem i (Finset.mem_union_left _ hsD₀)
  have hcard_union : (Finset.univ.image cex ∪ D₀).card ≤ Fintype.card S :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin] at hcard_union
  exact hcard_union

end LearnerVerifier

end Papers.arxiv_2405_15723
