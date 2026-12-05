module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15963.OnlineProblem

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Deterministic Algorithm `DET`: Upper Bound (`thm:det-linear`)

This module formalizes Section 2 (`thm:det-linear`, `main.tex:301-304`) of Julien Dallot,
Maciej Pacut, Marcin Bienkowski, Darya Melnyk, and Stefan Schmid, *Learning Minimum Linear
Arrangement of Cliques and Lines* (`arXiv:2405.15963`).

## Main definitions

* `Papers.arxiv_2405_15963.IsDetMinDistClique`, `Papers.arxiv_2405_15963.IsDetMinDistLine`:
  the family of deterministic online algorithms that upon each revealed graph move to a MinLA
  minimizing Kendall's tau distance to the initial permutation `π₀`.
* `Papers.arxiv_2405_15963.detCliqueStrategy`, `Papers.arxiv_2405_15963.detLineStrategy`:
  concrete `DetStrategy` inhabitants of the `DET` family.

## Main results

* `det_clique_isCompetitive`, `det_line_isCompetitive` (`thm:det-linear`): every algorithm in the
  `DET` family is `(2n - 2)`-competitive for collections of cliques and collections of lines.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### The `DET` family of minimum-distance-to-`π₀` algorithms -/

/-- A deterministic online strategy for `cliqueProblem n` belongs to the `DET` family if, on every
genuine merge step from any admissible initial state `s₀`, it chooses a MinLA minimizing Kendall's
tau distance to `s₀.2`. -/
def IsDetMinDistClique {n : ℕ} (A : DetStrategy (cliqueProblem n)) : Prop :=
  ∀ (s₀ : (cliqueProblem n).State), (cliqueProblem n).ValidInit s₀ →
    ∀ (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n),
      let m := A.runMem (A.init s₀) reqs
      let s := A.project m
      let s' := A.project (A.step m r)
      ¬ s.1.Reachable r.1 r.2 →
        ∀ π : Equiv.Perm (Fin n), IsMinLA s'.1 π →
          kendallDist s₀.2 s'.2 ≤ kendallDist s₀.2 π

/-- A deterministic online strategy for `lineProblem n` belongs to the `DET` family if, on every
genuine merge step from any admissible initial state `s₀`, it chooses a MinLA minimizing Kendall's
tau distance to `s₀.2`. -/
def IsDetMinDistLine {n : ℕ} (A : DetStrategy (lineProblem n)) : Prop :=
  ∀ (s₀ : (lineProblem n).State), (lineProblem n).ValidInit s₀ →
    ∀ (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n),
      let m := A.runMem (A.init s₀) reqs
      let s := A.project m
      let s' := A.project (A.step m r)
      IsValidLineMerge s.1 r →
        ∀ π : Equiv.Perm (Fin n), IsMinLA s'.1 π →
          kendallDist s₀.2 s'.2 ≤ kendallDist s₀.2 π

/-- Elimination lemma for `IsDetMinDistClique`. -/
theorem IsDetMinDistClique.le {n : ℕ} {A : DetStrategy (cliqueProblem n)}
    (hA : IsDetMinDistClique A) {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n)
    (hmerge : ¬ (A.project (A.runMem (A.init s₀) reqs)).1.Reachable r.1 r.2)
    {π : Equiv.Perm (Fin n)}
    (hπ : IsMinLA (A.project (A.step (A.runMem (A.init s₀) reqs) r)).1 π) :
    kendallDist s₀.2 (A.project (A.step (A.runMem (A.init s₀) reqs) r)).2 ≤
      kendallDist s₀.2 π :=
  hA s₀ hs₀ reqs r hmerge π hπ

/-- Elimination lemma for `IsDetMinDistLine`. -/
theorem IsDetMinDistLine.le {n : ℕ} {A : DetStrategy (lineProblem n)}
    (hA : IsDetMinDistLine A) {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n)
    (hmerge : IsValidLineMerge (A.project (A.runMem (A.init s₀) reqs)).1 r)
    {π : Equiv.Perm (Fin n)}
    (hπ : IsMinLA (A.project (A.step (A.runMem (A.init s₀) reqs) r)).1 π) :
    kendallDist s₀.2 (A.project (A.step (A.runMem (A.init s₀) reqs) r)).2 ≤
      kendallDist s₀.2 π :=
  hA s₀ hs₀ reqs r hmerge π hπ

/-- Choose a MinLA of `G` minimizing Kendall's tau distance to `π₀`. -/
private noncomputable def closestMinLA {n : ℕ} (G : SimpleGraph (Fin n))
    (π₀ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  have hne : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ IsMinLA G π).Nonempty := by
    obtain ⟨π, hπ⟩ := exists_isMinLA G
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩⟩
  exact (Finset.exists_min_image _ (kendallDist π₀) hne).choose

private theorem closestMinLA_spec {n : ℕ} (G : SimpleGraph (Fin n)) (π₀ : Equiv.Perm (Fin n)) :
    IsMinLA G (closestMinLA G π₀) ∧
      ∀ π : Equiv.Perm (Fin n), IsMinLA G π →
        kendallDist π₀ (closestMinLA G π₀) ≤ kendallDist π₀ π := by
  classical
  have hne : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ IsMinLA G π).Nonempty := by
    obtain ⟨π, hπ⟩ := exists_isMinLA G
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩⟩
  have hspec := (Finset.exists_min_image _ (kendallDist π₀) hne).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun π hπ ↦ ?_⟩
  exact hspec.2 π (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩)

/-- Concrete `DET` deterministic online strategy for `cliqueProblem n`. -/
noncomputable def detCliqueStrategy (n : ℕ) : DetStrategy (cliqueProblem n) where
  Mem := Equiv.Perm (Fin n) × (cliqueProblem n).State
  ValidMem m := IsCliqueGraph m.2.1 ∧ IsMinLA m.2.1 m.2.2
  project m := m.2
  init s₀ := (s₀.2, s₀)
  step m r :=
    let G' := cliqueMergeStep m.2.1 r
    (m.1, (G', by
      classical
      exact if ¬ m.2.1.Reachable r.1 r.2 then closestMinLA G' m.1 else m.2.2))
  valid_init {s₀} hs₀ := by
    change s₀.1 = ⊥ at hs₀
    refine ⟨⟨hs₀ ▸ isCliqueGraph_bot, hs₀ ▸ isMinLA_bot s₀.2⟩, rfl⟩
  valid_step {m} r hm := by
    have hG' : IsCliqueGraph (cliqueMergeStep m.2.1 r) := isCliqueGraph_cliqueMergeStep hm.1 r
    dsimp only
    split_ifs with hreach
    · have hnoop : cliqueMergeStep m.2.1 r = m.2.1 := cliqueMergeStep_of_reachable hreach
      exact ⟨⟨hG', hnoop.symm ▸ hm.2⟩, ⟨hm.1, rfl, fun hnr ↦ absurd hreach hnr, fun _ ↦ rfl⟩⟩
    · have hmin := (closestMinLA_spec (cliqueMergeStep m.2.1 r) m.1).1
      exact ⟨⟨hG', hmin⟩, ⟨hm.1, rfl, fun _ ↦ hmin, fun hr ↦ absurd hr hreach⟩⟩

/-- `detCliqueStrategy n` belongs to `IsDetMinDistClique`. -/
theorem isDetMinDistClique_detCliqueStrategy (n : ℕ) :
    IsDetMinDistClique (detCliqueStrategy n) := by
  intro s₀ _ reqs r
  dsimp only
  have hmem_fst : ∀ rs, ((detCliqueStrategy n).runMem ((detCliqueStrategy n).init s₀) rs).1 =
      s₀.2 := by
    intro rs
    suffices ∀ m, ((detCliqueStrategy n).runMem m rs).1 = m.1 from this _
    induction rs with
    | nil => intro _; rfl
    | cons a as ih => intro m; exact ih _
  intro hmerge π hπ
  have hfst := hmem_fst reqs
  set m := (detCliqueStrategy n).runMem ((detCliqueStrategy n).init s₀) reqs
  change ¬ m.2.1.Reachable r.1 r.2 at hmerge
  have hperm : ((detCliqueStrategy n).project ((detCliqueStrategy n).step m r)).2 =
      closestMinLA (cliqueMergeStep m.2.1 r) s₀.2 := by
    change (by
      classical
      exact if ¬ m.2.1.Reachable r.1 r.2 then closestMinLA (cliqueMergeStep m.2.1 r) m.1
        else m.2.2) = _
    rw [hfst]
    split_ifs
    rfl
  rw [hperm]
  exact (closestMinLA_spec _ s₀.2).2 π hπ

/-- Concrete `DET` deterministic online strategy for `lineProblem n`. -/
noncomputable def detLineStrategy (n : ℕ) : DetStrategy (lineProblem n) where
  Mem := Equiv.Perm (Fin n) × (lineProblem n).State
  ValidMem m := IsLineGraph m.2.1 ∧ IsMinLA m.2.1 m.2.2
  project m := m.2
  init s₀ := (s₀.2, s₀)
  step m r :=
    let G' := lineMergeStep m.2.1 r
    (m.1, (G', by
      classical
      exact if IsValidLineMerge m.2.1 r then closestMinLA G' m.1 else m.2.2))
  valid_init {s₀} hs₀ := by
    change s₀.1 = ⊥ at hs₀
    refine ⟨⟨hs₀ ▸ isLineGraph_bot, hs₀ ▸ isMinLA_bot s₀.2⟩, rfl⟩
  valid_step {m} r hm := by
    have hG' : IsLineGraph (lineMergeStep m.2.1 r) := isLineGraph_lineMergeStep hm.1 r
    dsimp only
    split_ifs with hmerge
    · have hmin := (closestMinLA_spec (lineMergeStep m.2.1 r) m.1).1
      exact ⟨⟨hG', hmin⟩, ⟨hm.1, rfl, fun _ ↦ hmin, fun hnv ↦ absurd hmerge hnv⟩⟩
    · have hnoop : lineMergeStep m.2.1 r = m.2.1 := lineMergeStep_of_not_valid hmerge
      exact ⟨⟨hG', hnoop.symm ▸ hm.2⟩, ⟨hm.1, rfl, fun hv ↦ absurd hv hmerge, fun _ ↦ rfl⟩⟩

/-- `detLineStrategy n` belongs to `IsDetMinDistLine`. -/
theorem isDetMinDistLine_detLineStrategy (n : ℕ) :
    IsDetMinDistLine (detLineStrategy n) := by
  intro s₀ _ reqs r
  dsimp only
  have hmem_fst : ∀ rs, ((detLineStrategy n).runMem ((detLineStrategy n).init s₀) rs).1 =
      s₀.2 := by
    intro rs
    suffices ∀ m, ((detLineStrategy n).runMem m rs).1 = m.1 from this _
    induction rs with
    | nil => intro _; rfl
    | cons a as ih => intro m; exact ih _
  intro hmerge π hπ
  have hfst := hmem_fst reqs
  set m := (detLineStrategy n).runMem ((detLineStrategy n).init s₀) reqs
  change IsValidLineMerge m.2.1 r at hmerge
  have hperm : ((detLineStrategy n).project ((detLineStrategy n).step m r)).2 =
      closestMinLA (lineMergeStep m.2.1 r) s₀.2 := by
    change (by
      classical
      exact if IsValidLineMerge m.2.1 r then closestMinLA (lineMergeStep m.2.1 r) m.1
        else m.2.2) = _
    rw [hfst]
    split_ifs
    rfl
  rw [hperm]
  exact (closestMinLA_spec _ s₀.2).2 π hπ

/-! ### Theorem 1 (`thm:det-linear`, `main.tex:301-304`): `(2n - 2)`-competitiveness of `DET` -/

/-- Helper: graph component of `A.project (A.runMem (A.init s₀) reqs)` equals `cliqueGraphAfter`. -/
theorem detClique_graph_eq {n : ℕ} (A : DetStrategy (cliqueProblem n))
    {s₀ : (cliqueProblem n).State} (hs₀ : (cliqueProblem n).ValidInit s₀)
    (reqs : List (Fin n × Fin n)) :
    (A.project (A.runMem (A.init s₀) reqs)).1 = cliqueGraphAfter s₀.1 reqs := by
  have haux : ∀ (m : A.Mem) (rs : List (cliqueProblem n).Req), A.ValidMem m →
      (A.project (A.runMem m rs)).1 = cliqueGraphAfter (A.project m).1 rs := by
    intro m rs
    induction rs generalizing m with
    | nil => intro _; rw [DetStrategy.runMem_nil, cliqueGraphAfter_nil]
    | cons r rs ih =>
      intro hm
      obtain ⟨hm', hstep⟩ := A.valid_step r hm
      rw [DetStrategy.runMem_cons, cliqueGraphAfter_cons, ih (A.step m r) hm', hstep.2.1]
  have hinit := A.valid_init hs₀
  simpa only [hinit.2] using haux (A.init s₀) reqs hinit.1

/-- Helper: graph component of `A.project (A.runMem (A.init s₀) reqs)` equals `lineGraphAfter`. -/
theorem detLine_graph_eq {n : ℕ} (A : DetStrategy (lineProblem n))
    {s₀ : (lineProblem n).State} (hs₀ : (lineProblem n).ValidInit s₀)
    (reqs : List (Fin n × Fin n)) :
    (A.project (A.runMem (A.init s₀) reqs)).1 = lineGraphAfter s₀.1 reqs := by
  have haux : ∀ (m : A.Mem) (rs : List (lineProblem n).Req), A.ValidMem m →
      (A.project (A.runMem m rs)).1 = lineGraphAfter (A.project m).1 rs := by
    intro m rs
    induction rs generalizing m with
    | nil => intro _; rw [DetStrategy.runMem_nil, lineGraphAfter_nil]
    | cons r rs ih =>
      intro hm
      obtain ⟨hm', hstep⟩ := A.valid_step r hm
      rw [DetStrategy.runMem_cons, lineGraphAfter_cons, ih (A.step m r) hm', hstep.2.1]
  have hinit := A.valid_init hs₀
  simpa only [hinit.2] using haux (A.init s₀) reqs hinit.1

/-- **Theorem 1 (`thm:det-linear`, `main.tex:301-304`) for cliques**: every deterministic online
algorithm in the `DET` family is `(2n - 2)`-competitive for online MinLA of cliques. -/
theorem det_clique_isCompetitive {n : ℕ} {A : DetStrategy (cliqueProblem n)}
    (hA : IsDetMinDistClique A) : A.IsCompetitive (2 * n - 2) 0 := by
  intro s₀ hs₀ reqs offStates hv
  obtain ⟨πStar, hπStar_all, hπStar_cost, _⟩ := exists_static_opt_clique hs₀ hv
  set Δ := kendallDist s₀.2 πStar
  have hmain : ∀ (pre suf : List (cliqueProblem n).Req) (st_suf : List (cliqueProblem n).State)
      (s_mid : (cliqueProblem n).State),
      s_mid.1 = cliqueGraphAfter s₀.1 pre →
      (cliqueProblem n).ValidSchedule s_mid suf st_suf →
      (∀ s ∈ st_suf, IsMinLA s.1 πStar) →
      kendallDist s₀.2 (A.project (A.runMem (A.init s₀) pre)).2 ≤ Δ →
      A.costFrom (A.runMem (A.init s₀) pre) suf ≤
        countCliqueMerges (cliqueGraphAfter s₀.1 pre) suf * (2 * Δ) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro _ _ _ _ _ _
      rw [DetStrategy.costFrom_nil, countCliqueMerges_nil, zero_mul]
    | cons r rs ih =>
      intro st_suf s_mid hG_mid hv_suf hall_suf hdist_pre
      cases st_suf with
      | nil => cases hv_suf
      | cons s_next ss =>
        obtain ⟨hstep_off, hrest_off⟩ := hv_suf
        set m := A.runMem (A.init s₀) pre
        have hm_valid : A.ValidMem m := A.validMem_runMem (A.valid_init hs₀).1 pre
        obtain ⟨_, hstep_on⟩ := A.valid_step r hm_valid
        have hG_on : (A.project m).1 = cliqueGraphAfter s₀.1 pre := detClique_graph_eq A hs₀ pre
        have hG_eq : (A.project m).1 = s_mid.1 := hG_on.trans hG_mid.symm
        have hG'_eq : (A.project (A.step m r)).1 = s_next.1 := by
          rw [hstep_on.2.1, hstep_off.2.1, hG_eq]
        have hrun_app : A.runMem (A.init s₀) (pre ++ [r]) = A.step m r := by
          have haux : ∀ (m₀ : A.Mem) (l : List (cliqueProblem n).Req),
              A.runMem m₀ (l ++ [r]) = A.step (A.runMem m₀ l) r := by
            intro m₀ l
            induction l generalizing m₀ with
            | nil => rfl
            | cons a as ihl => exact ihl (A.step m₀ a)
          exact haux (A.init s₀) pre
        have hG_app : cliqueGraphAfter s₀.1 (pre ++ [r]) =
            cliqueMergeStep (cliqueGraphAfter s₀.1 pre) r := by
          rw [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil]
        have hdist_next : kendallDist s₀.2 (A.project (A.step m r)).2 ≤ Δ := by
          by_cases hm : ¬ (A.project m).1.Reachable r.1 r.2
          · have hmin_next : IsMinLA (A.project (A.step m r)).1 πStar :=
              hG'_eq ▸ hall_suf s_next (List.mem_cons_self ..)
            exact hA s₀ hs₀ pre r hm πStar hmin_next
          · rw [hstep_on.2.2.2 (not_not.mp hm)]
            exact hdist_pre
        have hih := ih (pre ++ [r]) ss s_next (by rw [hG_app, hstep_off.2.1, hG_mid])
          hrest_off (fun s hs ↦ hall_suf s (List.mem_cons_of_mem _ hs)) (hrun_app ▸ hdist_next)
        rw [hrun_app, hG_app] at hih
        rw [DetStrategy.costFrom_cons]
        change kendallDist (A.project m).2 (A.project (A.step m r)).2 +
            A.costFrom (A.step m r) rs ≤ _
        by_cases hmerge : ¬ (cliqueGraphAfter s₀.1 pre).Reachable r.1 r.2
        · rw [countCliqueMerges_cons_of_not_reachable hmerge, Nat.add_mul, Nat.one_mul]
          have htri := kendallDist_triangle (A.project m).2 s₀.2 (A.project (A.step m r)).2
          rw [kendallDist_comm (A.project m).2 s₀.2] at htri
          omega
        · have hreach : (cliqueGraphAfter s₀.1 pre).Reachable r.1 r.2 := not_not.mp hmerge
          rw [countCliqueMerges_cons_of_reachable hreach]
          rw [hstep_on.2.2.2 (hG_on.symm ▸ hreach), kendallDist_self, zero_add]
          rw [cliqueMergeStep_of_reachable hreach] at hih
          exact hih
  have hcost := hmain [] reqs offStates s₀ (cliqueGraphAfter_nil s₀.1).symm hv hπStar_all (by
    rw [DetStrategy.runMem_nil, (A.valid_init hs₀).2, kendallDist_self]
    exact Nat.zero_le _)
  rw [DetStrategy.cost_eq_costFrom A hs₀]
  have hs₀_bot : s₀.1 = ⊥ := hs₀
  rw [DetStrategy.runMem_nil, cliqueGraphAfter_nil, hs₀_bot] at hcost
  have hmerges : countCliqueMerges (⊥ : SimpleGraph (Fin n)) reqs ≤ n - 1 :=
    countCliqueMerges_le reqs
  have h2n : (n - 1) * (2 * Δ) = (2 * n - 2) * Δ := by
    calc (n - 1) * (2 * Δ) = (n - 1) * 2 * Δ := (Nat.mul_assoc ..).symm
      _ = (2 * n - 2) * Δ := by congr 1; omega
  calc A.costFrom (A.init s₀) reqs
      ≤ countCliqueMerges (⊥ : SimpleGraph (Fin n)) reqs * (2 * Δ) := hcost
    _ ≤ (n - 1) * (2 * Δ) := Nat.mul_le_mul_right _ hmerges
    _ = (2 * n - 2) * Δ := h2n
    _ ≤ (2 * n - 2) * (cliqueProblem n).scheduleCost s₀ reqs offStates + 0 := by
        rw [Nat.add_zero]
        exact Nat.mul_le_mul_left _ hπStar_cost

/-- **Theorem 1 (`thm:det-linear`, `main.tex:301-304`) for lines**: every deterministic online
algorithm in the `DET` family is `(2n - 2)`-competitive for online MinLA of lines. -/
theorem det_line_isCompetitive {n : ℕ} {A : DetStrategy (lineProblem n)}
    (hA : IsDetMinDistLine A) : A.IsCompetitive (2 * n - 2) 0 := by
  intro s₀ hs₀ reqs offStates hv
  obtain ⟨hπStar_all, hπStar_cost⟩ := exists_static_opt_line hs₀ hv
  set πStar := ((lineProblem n).finalState s₀ offStates).2
  set Δ := kendallDist s₀.2 πStar
  have hmain : ∀ (pre suf : List (lineProblem n).Req) (st_suf : List (lineProblem n).State)
      (s_mid : (lineProblem n).State),
      s_mid.1 = lineGraphAfter s₀.1 pre →
      (lineProblem n).ValidSchedule s_mid suf st_suf →
      (∀ s ∈ st_suf, IsMinLA s.1 πStar) →
      kendallDist s₀.2 (A.project (A.runMem (A.init s₀) pre)).2 ≤ Δ →
      A.costFrom (A.runMem (A.init s₀) pre) suf ≤
        countLineMerges (lineGraphAfter s₀.1 pre) suf * (2 * Δ) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro _ _ _ _ _ _
      rw [DetStrategy.costFrom_nil, countLineMerges_nil, zero_mul]
    | cons r rs ih =>
      intro st_suf s_mid hG_mid hv_suf hall_suf hdist_pre
      cases st_suf with
      | nil => cases hv_suf
      | cons s_next ss =>
        obtain ⟨hstep_off, hrest_off⟩ := hv_suf
        set m := A.runMem (A.init s₀) pre
        have hm_valid : A.ValidMem m := A.validMem_runMem (A.valid_init hs₀).1 pre
        obtain ⟨_, hstep_on⟩ := A.valid_step r hm_valid
        have hG_on : (A.project m).1 = lineGraphAfter s₀.1 pre := detLine_graph_eq A hs₀ pre
        have hG_eq : (A.project m).1 = s_mid.1 := hG_on.trans hG_mid.symm
        have hG'_eq : (A.project (A.step m r)).1 = s_next.1 := by
          rw [hstep_on.2.1, hstep_off.2.1, hG_eq]
        have hrun_app : A.runMem (A.init s₀) (pre ++ [r]) = A.step m r := by
          have haux : ∀ (m₀ : A.Mem) (l : List (lineProblem n).Req),
              A.runMem m₀ (l ++ [r]) = A.step (A.runMem m₀ l) r := by
            intro m₀ l
            induction l generalizing m₀ with
            | nil => rfl
            | cons a as ihl => exact ihl (A.step m₀ a)
          exact haux (A.init s₀) pre
        have hG_app : lineGraphAfter s₀.1 (pre ++ [r]) =
            lineMergeStep (lineGraphAfter s₀.1 pre) r := by
          rw [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil]
        have hdist_next : kendallDist s₀.2 (A.project (A.step m r)).2 ≤ Δ := by
          by_cases hm : IsValidLineMerge (A.project m).1 r
          · have hmin_next : IsMinLA (A.project (A.step m r)).1 πStar :=
              hG'_eq ▸ hall_suf s_next (List.mem_cons_self ..)
            exact hA s₀ hs₀ pre r hm πStar hmin_next
          · rw [hstep_on.2.2.2 hm]
            exact hdist_pre
        have hih := ih (pre ++ [r]) ss s_next (by rw [hG_app, hstep_off.2.1, hG_mid])
          hrest_off (fun s hs ↦ hall_suf s (List.mem_cons_of_mem _ hs)) (hrun_app ▸ hdist_next)
        rw [hrun_app, hG_app] at hih
        rw [DetStrategy.costFrom_cons]
        change kendallDist (A.project m).2 (A.project (A.step m r)).2 +
            A.costFrom (A.step m r) rs ≤ _
        by_cases hmerge : IsValidLineMerge (lineGraphAfter s₀.1 pre) r
        · rw [countLineMerges_cons_of_valid hmerge, Nat.add_mul, Nat.one_mul]
          have htri := kendallDist_triangle (A.project m).2 s₀.2 (A.project (A.step m r)).2
          rw [kendallDist_comm (A.project m).2 s₀.2] at htri
          omega
        · rw [countLineMerges_cons_of_not_valid hmerge]
          rw [hstep_on.2.2.2 (hG_on.symm ▸ hmerge), kendallDist_self, zero_add]
          rw [lineMergeStep_of_not_valid hmerge] at hih
          exact hih
  have hcost := hmain [] reqs offStates s₀ (lineGraphAfter_nil s₀.1).symm hv hπStar_all (by
    rw [DetStrategy.runMem_nil, (A.valid_init hs₀).2, kendallDist_self]
    exact Nat.zero_le _)
  rw [DetStrategy.cost_eq_costFrom A hs₀]
  have hs₀_bot : s₀.1 = ⊥ := hs₀
  rw [DetStrategy.runMem_nil, lineGraphAfter_nil, hs₀_bot] at hcost
  have hmerges : countLineMerges (⊥ : SimpleGraph (Fin n)) reqs ≤ n - 1 :=
    countLineMerges_le reqs
  have h2n : (n - 1) * (2 * Δ) = (2 * n - 2) * Δ := by
    calc (n - 1) * (2 * Δ) = (n - 1) * 2 * Δ := (Nat.mul_assoc ..).symm
      _ = (2 * n - 2) * Δ := by congr 1; omega
  calc A.costFrom (A.init s₀) reqs
      ≤ countLineMerges (⊥ : SimpleGraph (Fin n)) reqs * (2 * Δ) := hcost
    _ ≤ (n - 1) * (2 * Δ) := Nat.mul_le_mul_right _ hmerges
    _ = (2 * n - 2) * Δ := h2n
    _ ≤ (2 * n - 2) * (lineProblem n).scheduleCost s₀ reqs offStates + 0 := by
        rw [Nat.add_zero]
        exact Nat.mul_le_mul_left _ hπStar_cost

end Papers.arxiv_2405_15963
