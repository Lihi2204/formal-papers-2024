module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Norouzifar, Marcus Dees, Wil van der
   Aalst, "Imposing Rules in Process Discovery: an Inductive Mining Approach", arXiv:2408.17326,
   https://arxiv.org/abs/2408.17326. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17326.StrictGuarantees

import Cslib.Computability.Languages.Language
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Common

/-!
# Paper Examples, Open-Challenge Counterexamples, and Non-Vacuity Witnesses

Formalizes every concrete mathematical example and counterexample in
Ali Norouzifar, Marcus Dees, and Wil van der Aalst,
*Imposing Rules in Process Discovery: an Inductive Mining Approach* (`arXiv:2408.17326`),
together with non-degenerate intended-domain joint non-vacuity witnesses for all main theorems:

## Main results

- Section 4 language examples (lines 170–176):
  - `Papers.arxiv_2408_17326.example_seq_language`, `example_xor_language`,
    `example_par_language`, `example_loop_traces`
  - `Papers.arxiv_2408_17326.example_complex_tree_language`:
    `φ(×(→(a, b), ∧(×(c, τ), d))) = {[a, b], [d], [c, d], [d, c]}`
- Section 5.1 examples (lines 250, 258):
  - `Papers.arxiv_2408_17326.example_response_trace_violation`: `⟨a, b, a, c⟩ ⊭ response(a, b)`
  - `Papers.arxiv_2408_17326.example_response_cut_violation`: `(→, {b}, {a}) ⊭ response(a, b)`
- Section 7 Open Challenges examples (lines 525–538):
  - `Papers.arxiv_2408_17326.FiveAct.example_L1_satisfies_R1`,
    `Papers.arxiv_2408_17326.FiveAct.example_L1_zeroDeviationSeqCuts_iff`,
    `Papers.arxiv_2408_17326.FiveAct.example_L1_pruneCuts_empty`,
    `Papers.arxiv_2408_17326.FiveAct.example_L1_fallback` (long-term dependency example `L₁, R₁`)
  - `Papers.arxiv_2408_17326.FiveAct.example_L2_satisfies_R2`,
    `Papers.arxiv_2408_17326.FiveAct.example_L2_outer_cut_allowed`,
    `Papers.arxiv_2408_17326.FiveAct.example_L2_inner_cut_violates`,
    `Papers.arxiv_2408_17326.FiveAct.example_L2_unpruned_model_violates` (loop example `L₂, R₂`)
  - `Papers.arxiv_2408_17326.FiveAct.example_L5_satisfies_R3`,
    `Papers.arxiv_2408_17326.FiveAct.example_L5_strictIMr`,
    `Papers.arxiv_2408_17326.FiveAct.example_L5_trace_violates`,
    `Papers.arxiv_2408_17326.FiveAct.example_L5_precedencePossible`
    (strict-IMr counterexample `L₅, R₃`)
- Non-degenerate joint non-vacuity witness
  (`Papers.arxiv_2408_17326.FiveAct.strictIMr_joint_nonvacuity`):
  inhabits all eight strict-IMr guarantee theorems simultaneously on a five-activity tree.
-/

public section

namespace Papers.arxiv_2408_17326

universe u

/-! ### Section 4: Process Tree Language Examples (lines 170–176) -/

/-- Section 4 (line 170): `φ(→(a, b)) = {[a, b]}`. -/
theorem example_seq_language {α : Type u} (a b : α) :
    (ProcessTree.binary .seq (.leaf a) (.leaf b)).language = {[a, b]} := by
  ext σ
  rw [ProcessTree.language_binary_seq, ProcessTree.language_leaf, ProcessTree.language_leaf,
    Language.mem_mul, Language.mem_singleton]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Language.mem_singleton] at hu hv
    rw [hu, hv]; rfl
  · rintro rfl
    exact ⟨[a], (Language.mem_singleton _ _).mpr rfl,
      [b], (Language.mem_singleton _ _).mpr rfl, rfl⟩

/-- Section 4 (line 171): `φ(×(a, b)) = {[a], [b]}`. -/
theorem example_xor_language {α : Type u} (a b : α) :
    (ProcessTree.binary .xor (.leaf a) (.leaf b)).language = {[a], [b]} := by
  ext σ
  rw [ProcessTree.language_binary_xor, ProcessTree.language_leaf, ProcessTree.language_leaf,
    Language.mem_add, Language.mem_singleton, Language.mem_singleton]
  rfl

private theorem isInterleaving_singleton_singleton {α : Type u} {a b : α} {w : List α} :
    IsInterleaving [a] [b] w ↔ w = [a, b] ∨ w = [b, a] := by
  constructor
  · intro h
    cases h with
    | cons_left _ h1 =>
      rw [isInterleaving_nil_left_iff] at h1
      exact Or.inl (congrArg (a :: ·) h1)
    | cons_right _ h2 =>
      rw [isInterleaving_nil_right_iff] at h2
      exact Or.inr (congrArg (b :: ·) h2)
  · rintro (rfl | rfl)
    · exact .cons_left a (.cons_right b .nil_nil)
    · exact .cons_right b (.cons_left a .nil_nil)

/-- Section 4 (line 172): `φ(∧(a, b)) = {[a, b], [b, a]}`. -/
theorem example_par_language {α : Type u} (a b : α) :
    (ProcessTree.binary .par (.leaf a) (.leaf b)).language = {[a, b], [b, a]} := by
  ext σ
  rw [ProcessTree.language_binary_par, ProcessTree.language_leaf, ProcessTree.language_leaf,
    mem_shuffleLang]
  constructor
  · rintro ⟨u, hu, v, hv, hint⟩
    rw [Language.mem_singleton] at hu hv
    rw [hu, hv] at hint
    exact isInterleaving_singleton_singleton.mp hint
  · rintro (rfl | rfl)
    · exact ⟨[a], (Language.mem_singleton _ _).mpr rfl, [b], (Language.mem_singleton _ _).mpr rfl,
        .cons_left a (.cons_right b .nil_nil)⟩
    · exact ⟨[a], (Language.mem_singleton _ _).mpr rfl, [b], (Language.mem_singleton _ _).mpr rfl,
        .cons_right b (.cons_left a .nil_nil)⟩

/-- Section 4 (line 173): `φ(↺(a, b))` contains `[a]`, `[a, b, a]`, and `[a, b, a, b, a]`. -/
theorem example_loop_traces {α : Type u} (a b : α) :
    [a] ∈ (ProcessTree.binary .loop (.leaf a) (.leaf b)).language ∧
    [a, b, a] ∈ (ProcessTree.binary .loop (.leaf a) (.leaf b)).language ∧
    [a, b, a, b, a] ∈ (ProcessTree.binary .loop (.leaf a) (.leaf b)).language := by
  have ha : [a] ∈ (ProcessTree.leaf a).language := by
    rw [ProcessTree.language_leaf, Language.mem_singleton]
  have hb : [b] ∈ (ProcessTree.leaf b).language := by
    rw [ProcessTree.language_leaf, Language.mem_singleton]
  exact ⟨ProcessTree.mem_language_binary_loop_zero ha,
    ProcessTree.mem_language_binary_loop_one ha hb ha,
    ProcessTree.mem_language_binary_loop_two ha hb ha hb ha⟩

/-- Section 4 (line 176): for `M = ×(→(a, b), ∧(×(c, τ), d))`,
`φ(M) = {[a, b], [d], [c, d], [d, c]}`. -/
theorem example_complex_tree_language {α : Type u} (a b c d : α) :
    (ProcessTree.binary .xor
      (ProcessTree.binary .seq (.leaf a) (.leaf b))
      (ProcessTree.binary .par
        (ProcessTree.binary .xor (.leaf c) .tau)
        (.leaf d))).language =
      {[a, b], [d], [c, d], [d, c]} := by
  ext σ
  rw [ProcessTree.language_binary_xor, example_seq_language, ProcessTree.language_binary_par,
    ProcessTree.language_binary_xor, ProcessTree.language_leaf, ProcessTree.language_tau,
    ProcessTree.language_leaf, Language.mem_add, Language.mem_singleton, mem_shuffleLang]
  constructor
  · rintro (rfl | ⟨u, hu, v, hv, hint⟩)
    · exact Or.inl rfl
    · rw [Language.mem_add, Language.mem_singleton, Language.mem_one] at hu
      rw [Language.mem_singleton] at hv
      subst hv
      rcases hu with rfl | rfl
      · rcases isInterleaving_singleton_singleton.mp hint with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [isInterleaving_nil_left_iff] at hint
        subst hint
        exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr ⟨[], Or.inr Language.nil_mem_one, [d],
        (Language.mem_singleton _ _).mpr rfl, isInterleaving_nil_left [d]⟩
    · refine Or.inr ⟨[c], Or.inl ((Language.mem_singleton _ _).mpr rfl), [d],
        (Language.mem_singleton _ _).mpr rfl, .cons_left c (.cons_right d .nil_nil)⟩
    · refine Or.inr ⟨[c], Or.inl ((Language.mem_singleton _ _).mpr rfl), [d],
        (Language.mem_singleton _ _).mpr rfl, .cons_right d (.cons_left c .nil_nil)⟩

/-! ### Section 5.1: Trace and Cut Violation Examples (lines 250, 258) -/

/-- Section 5.1 (line 250): `⟨a, b, a, c⟩ ⊭ response(a, b)` whenever `c ≠ b`. -/
theorem example_response_trace_violation {α : Type u} {a b c : α} (hcb : c ≠ b) :
    ¬ (DeclareRule.response a b).Satisfies [a, b, a, c] := by
  rw [DeclareRule.satisfies_response_iff]
  intro h
  rcases h 2 (by simp) rfl with ⟨j, hj, h2j, hjb⟩
  have hj3 : j = 3 := by simp at hj; omega
  subst hj3
  exact hcb hjb

/-- Section 5.1 (line 258): `(→, {b}, {a}) ⊭ response(a, b)` for `a ≠ b`. -/
theorem example_response_cut_violation {α : Type u} {a b : α} (hab : a ≠ b) :
    CutViolates
      ⟨.seq, {b}, {a}, Finset.disjoint_singleton.mpr hab.symm⟩
      (.response a b) :=
  cutViolates_response_of_seq rfl (Finset.mem_singleton_self a) (Finset.mem_singleton_self b)

/-! ### Section 7: Open Challenges Examples (`L₁/R₁`, `L₂/R₂`, `L₅/R₃`) -/

/-- Five distinct activities `{a, b, c, d, e}` used in the Section 7 Open Challenges examples. -/
inductive FiveAct : Type
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

namespace FiveAct

/-- Event log `L₁ = [⟨a, c, d⟩, ⟨b, c, e⟩]` (Section 7, line 525). -/
def logL1 : EventLog FiveAct :=
  ([a, c, d] : Trace FiveAct) ::ₘ ({[b, c, e]} : EventLog FiveAct)

/-- Rule set `R₁ = {not-co-existence(a, e), not-co-existence(b, d)}` (Section 7, line 526). -/
def rulesR1 : Set (DeclareRule FiveAct) :=
  {.notCoExistence a e, .notCoExistence b d}

/-- All traces in `L₁` satisfy all rules in `R₁` (Section 7, line 526). -/
theorem example_L1_satisfies_R1 : DeclareRule.LogSatisfies logL1 rulesR1 := by
  rw [DeclareRule.logSatisfies_iff]
  intro σ hσ r hr
  simp only [logL1, Multiset.mem_cons, Multiset.mem_singleton] at hσ
  rcases hσ with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rw [DeclareRule.satisfies_notCoExistence_iff] <;> decide

/-- The DFG `G(L₁)` has activity set `{a, b, c, d, e}` and edges
`(a, c), (b, c), (c, d), (c, e)`. -/
theorem example_L1_dfg_edges :
    (dfg logL1).activities = Set.univ ∧
    (dfg logL1).graph.Adj a c ∧
    (dfg logL1).graph.Adj b c ∧
    (dfg logL1).graph.Adj c d ∧
    (dfg logL1).graph.Adj c e := by
  have hmem₁ : [a, c, d] ∈ logL1 := Multiset.mem_cons_self _ _
  have hmem₂ : [b, c, e] ∈ logL1 :=
    Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [mem_dfg_activities]
    simp only [Set.mem_univ, iff_true]
    cases x with
    | a => exact ⟨[a, c, d], hmem₁, by simp⟩
    | b => exact ⟨[b, c, e], hmem₂, by simp⟩
    | c => exact ⟨[a, c, d], hmem₁, by simp⟩
    | d => exact ⟨[a, c, d], hmem₁, by simp⟩
    | e => exact ⟨[b, c, e], hmem₂, by simp⟩
  · exact dfg_adj_iff.mpr ⟨[a, c, d], hmem₁, 0, by simp, rfl, rfl⟩
  · exact dfg_adj_iff.mpr ⟨[b, c, e], hmem₂, 0, by simp, rfl, rfl⟩
  · exact dfg_adj_iff.mpr ⟨[a, c, d], hmem₁, 1, by simp, rfl, rfl⟩
  · exact dfg_adj_iff.mpr ⟨[b, c, e], hmem₂, 1, by simp, rfl, rfl⟩

/-- The six candidate sequence cuts listed in Section 7, lines 527–533. -/
def candidateCutsL1 : Set (BinaryCut FiveAct) :=
  { ⟨.seq, {a}, {b, c, d, e}, by decide⟩,
    ⟨.seq, {b}, {a, c, d, e}, by decide⟩,
    ⟨.seq, {a, b}, {c, d, e}, by decide⟩,
    ⟨.seq, {a, b, c}, {d, e}, by decide⟩,
    ⟨.seq, {a, b, c, d}, {e}, by decide⟩,
    ⟨.seq, {a, b, c, e}, {d}, by decide⟩ }

/-- Section 7 (lines 527–533): a binary cut is a zero-deviation sequence cut of `G(L₁)` if and
only if it is one of the six cuts in `candidateCutsL1`. -/
theorem example_L1_zeroDeviationSeqCuts_iff (cut : BinaryCut FiveAct) :
    cut.IsZeroDeviationSeqCut (dfg logL1) ↔ cut ∈ candidateCutsL1 := by
  rcases example_L1_dfg_edges with ⟨hact, hac, hbc, hcd, hce⟩
  rw [BinaryCut.isZeroDeviationSeqCut_iff, BinaryCut.isCutOf_iff, BinaryCut.isNonTrivial_iff, hact]
  constructor
  · rintro ⟨hop, huniv, ⟨hneL, hneR⟩, hnoback⟩
    have hcover : ∀ x : FiveAct, x ∈ cut.left ∨ x ∈ cut.right := fun x =>
      BinaryCut.mem_alphabet_iff.mp (huniv.symm ▸ Set.mem_univ x)
    have hdisj : ∀ x : FiveAct, x ∈ cut.left → x ∉ cut.right := fun _ hx =>
      cut.not_mem_right_of_mem_left hx
    have hclose : ∀ x y : FiveAct, (dfg logL1).graph.Adj x y → y ∈ cut.left → x ∈ cut.left := by
      intro x y hadj hy
      exact (hcover x).resolve_right (fun hxR => hnoback x hxR y hy hadj)
    have hcut_eq : ∀ s₁ s₂ : Finset FiveAct, (∀ x : FiveAct, x ∈ cut.left ↔ x ∈ s₁) →
        (∀ x : FiveAct, x ∈ cut.right ↔ x ∈ s₂) →
        ∃ hdis : Disjoint s₁ s₂, cut = ⟨.seq, s₁, s₂, hdis⟩ := by
      intro s₁ s₂ h₁ h₂
      have heq₁ : cut.left = s₁ := Finset.ext h₁
      have heq₂ : cut.right = s₂ := Finset.ext h₂
      refine ⟨heq₁ ▸ heq₂ ▸ cut.disjoint, ?_⟩
      ext <;> simp [hop, heq₁, heq₂]
    by_cases hc : c ∈ cut.left
    · have haL : a ∈ cut.left := hclose a c hac hc
      have hbL : b ∈ cut.left := hclose b c hbc hc
      by_cases hd : d ∈ cut.left <;> by_cases he : e ∈ cut.left
      · rcases hneR with ⟨x, hxR⟩
        cases x
        · exact absurd hxR (hdisj a haL)
        · exact absurd hxR (hdisj b hbL)
        · exact absurd hxR (hdisj c hc)
        · exact absurd hxR (hdisj d hd)
        · exact absurd hxR (hdisj e he)
      · have heR : e ∈ cut.right := (hcover e).resolve_left he
        obtain ⟨_, rfl⟩ := hcut_eq {a, b, c, d} {e}
          (fun x => by cases x <;> simp [haL, hbL, hc, hd, he])
          (fun x => by
            cases x <;> simp [hdisj a haL, hdisj b hbL, hdisj c hc, hdisj d hd, heR])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hdR : d ∈ cut.right := (hcover d).resolve_left hd
        obtain ⟨_, rfl⟩ := hcut_eq {a, b, c, e} {d}
          (fun x => by cases x <;> simp [haL, hbL, hc, hd, he])
          (fun x => by
            cases x <;> simp [hdisj a haL, hdisj b hbL, hdisj c hc, hdR, hdisj e he])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · have hdR : d ∈ cut.right := (hcover d).resolve_left hd
        have heR : e ∈ cut.right := (hcover e).resolve_left he
        obtain ⟨_, rfl⟩ := hcut_eq {a, b, c} {d, e}
          (fun x => by cases x <;> simp [haL, hbL, hc, hd, he])
          (fun x => by cases x <;> simp [hdisj a haL, hdisj b hbL, hdisj c hc, hdR, heR])
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have hcR : c ∈ cut.right := (hcover c).resolve_left hc
      have hd : d ∉ cut.left := fun hdL => hc (hclose c d hcd hdL)
      have he : e ∉ cut.left := fun heL => hc (hclose c e hce heL)
      have hdR : d ∈ cut.right := (hcover d).resolve_left hd
      have heR : e ∈ cut.right := (hcover e).resolve_left he
      by_cases ha : a ∈ cut.left <;> by_cases hb : b ∈ cut.left
      · obtain ⟨_, rfl⟩ := hcut_eq {a, b} {c, d, e}
          (fun x => by cases x <;> simp [ha, hb, hc, hd, he])
          (fun x => by cases x <;> simp [hdisj a ha, hdisj b hb, hcR, hdR, heR])
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hbR : b ∈ cut.right := (hcover b).resolve_left hb
        obtain ⟨_, rfl⟩ := hcut_eq {a} {b, c, d, e}
          (fun x => by cases x <;> simp [ha, hb, hc, hd, he])
          (fun x => by cases x <;> simp [hdisj a ha, hbR, hcR, hdR, heR])
        exact Or.inl rfl
      · have haR : a ∈ cut.right := (hcover a).resolve_left ha
        obtain ⟨_, rfl⟩ := hcut_eq {b} {a, c, d, e}
          (fun x => by cases x <;> simp [ha, hb, hc, hd, he])
          (fun x => by cases x <;> simp [haR, hdisj b hb, hcR, hdR, heR])
        exact Or.inr (Or.inl rfl)
      · rcases hneL with ⟨x, hxL⟩
        cases x
        · exact absurd hxL ha
        · exact absurd hxL hb
        · exact absurd hxL hc
        · exact absurd hxL hd
        · exact absurd hxL he
  · intro hmem
    have hno_adj : ∀ x y : FiveAct, (dfg logL1).graph.Adj x y →
        (x = a ∧ y = c) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = c ∧ y = e) := by
      intro x y hadj
      rw [dfg_adj_iff] at hadj
      rcases hadj with ⟨σ, hσ, i, hi, rfl, rfl⟩
      simp only [logL1, Multiset.mem_cons, Multiset.mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl <;> simp
      · rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl <;> simp
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_, ⟨by decide, by decide⟩, ?_⟩
    all_goals
      first
      | (ext x; rw [BinaryCut.mem_alphabet_iff]; cases x <;> decide)
      | (intro x hx y hy hadj
         rcases hno_adj x y hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
           simp at hx hy)

/-- Section 7 (line 534): all six candidate cuts in `candidateCutsL1` are rejected by `R₁`, so
strict pruning yields `∅`. -/
theorem example_L1_pruneCuts_empty : pruneCuts candidateCutsL1 rulesR1 = ∅ := by
  ext cut
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_pruneCuts]
  rintro ⟨hmem, hallow⟩
  have hact_ae : (DeclareRule.notCoExistence a e).activities ⊆ cut.alphabet := by
    intro x _; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [BinaryCut.mem_alphabet_iff]; cases x <;> decide)
  have hact_bd : (DeclareRule.notCoExistence b d).activities ⊆ cut.alphabet := by
    intro x _; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [BinaryCut.mem_alphabet_iff]; cases x <;> decide)
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hallow (.notCoExistence a e) (Or.inl rfl) hact_ae
      (cutViolates_notCoExistence_of_seq rfl (Or.inl ⟨by decide, by decide⟩))
  · exact hallow (.notCoExistence b d) (Or.inr rfl) hact_bd
      (cutViolates_notCoExistence_of_seq rfl (Or.inl ⟨by decide, by decide⟩))
  · exact hallow (.notCoExistence a e) (Or.inl rfl) hact_ae
      (cutViolates_notCoExistence_of_seq rfl (Or.inl ⟨by decide, by decide⟩))
  · exact hallow (.notCoExistence a e) (Or.inl rfl) hact_ae
      (cutViolates_notCoExistence_of_seq rfl (Or.inl ⟨by decide, by decide⟩))
  · exact hallow (.notCoExistence a e) (Or.inl rfl) hact_ae
      (cutViolates_notCoExistence_of_seq rfl (Or.inl ⟨by decide, by decide⟩))
  · exact hallow (.notCoExistence b d) (Or.inr rfl) hact_bd
      (cutViolates_notCoExistence_of_seq rfl (Or.inl ⟨by decide, by decide⟩))

/-- Section 7 (line 534): when all cuts are rejected by `R₁`, `pruneCutsWithFallback` ignores `R₁`
and returns `candidateCutsL1`. -/
theorem example_L1_fallback :
    pruneCutsWithFallback candidateCutsL1 rulesR1 = candidateCutsL1 :=
  pruneCutsWithFallback_of_empty example_L1_pruneCuts_empty

/-- Event log `L₂ = [⟨c, a, c, b, c⟩]` (Section 7, line 536). -/
def logL2 : EventLog FiveAct :=
  {([c, a, c, b, c] : Trace FiveAct)}

/-- Rule set `R₂ = {response(a, b)}` (Section 7, line 536). -/
def rulesR2 : Set (DeclareRule FiveAct) :=
  {.response a b}

/-- Section 7 (line 536): `L₂` satisfies `R₂`. -/
theorem example_L2_satisfies_R2 : DeclareRule.LogSatisfies logL2 rulesR2 := by
  rw [DeclareRule.logSatisfies_iff]
  intro σ hσ r hr
  rw [logL2, Multiset.mem_singleton] at hσ
  rw [rulesR2, Set.mem_singleton_iff] at hr
  subst hσ hr
  rw [DeclareRule.satisfies_response_iff]
  intro i hi hia
  have hi1 : i = 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by simp at hi; omega) with
      rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp at hia)
  subst hi1
  exact ⟨3, by simp, by omega, rfl⟩

/-- Section 7 (line 536): the outer loop cut `↺({c}, {a, b})` does NOT violate `response(a, b)`. -/
theorem example_L2_outer_cut_allowed :
    ¬ CutViolates ⟨.loop, {c}, {a, b}, by decide⟩ (.response a b) := by
  rw [cutViolates_response_iff (by rw [BinaryCut.mem_alphabet_iff]; decide)
    (by rw [BinaryCut.mem_alphabet_iff]; decide) (by decide),
    cutTableRejects_response_iff]
  decide

/-- Section 7 (line 536): the inner choice cut `×({a}, {b})` violates `response(a, b)`. -/
theorem example_L2_inner_cut_violates :
    CutViolates ⟨.xor, {a}, {b}, by decide⟩ (.response a b) :=
  cutViolates_response_of_xor rfl (Or.inl ⟨by decide, by decide⟩)

/-- Section 7 (line 536): the unpruned model `↺(c, ×(a, b))` generates `⟨c, a, c⟩` and
`⟨c, b, c, a, c⟩`, both of which violate `response(a, b)`. -/
theorem example_L2_unpruned_model_violates :
    let M₂ := ProcessTree.binary .loop (.leaf c)
      (ProcessTree.binary .xor (.leaf a) (.leaf b))
    [c, a, c] ∈ M₂.language ∧ ¬ (DeclareRule.response a b).Satisfies [c, a, c] ∧
    [c, b, c, a, c] ∈ M₂.language ∧
      ¬ (DeclareRule.response a b).Satisfies [c, b, c, a, c] := by
  have hc : [c] ∈ (ProcessTree.leaf c).language := by
    rw [ProcessTree.language_leaf, Language.mem_singleton]
  have ha : [a] ∈ (ProcessTree.binary .xor (.leaf a) (.leaf b)).language :=
    ProcessTree.mem_language_binary_xor_left
      (by rw [ProcessTree.language_leaf, Language.mem_singleton])
  have hb : [b] ∈ (ProcessTree.binary .xor (.leaf a) (.leaf b)).language :=
    ProcessTree.mem_language_binary_xor_right
      (by rw [ProcessTree.language_leaf, Language.mem_singleton])
  refine ⟨ProcessTree.mem_language_binary_loop_one hc ha hc, ?_,
    ProcessTree.mem_language_binary_loop_two hc hb hc ha hc, ?_⟩
  · rw [DeclareRule.satisfies_response_iff]
    intro h
    rcases h 1 (by simp) rfl with ⟨j, hj, h1j, hjb⟩
    have hj2 : j = 2 := by simp at hj; omega
    subst hj2
    simp at hjb
  · rw [DeclareRule.satisfies_response_iff]
    intro h
    rcases h 3 (by simp) rfl with ⟨j, hj, h3j, hjb⟩
    have hj4 : j = 4 := by simp at hj; omega
    subst hj4
    simp at hjb

/-- Event log `L₅ = [⟨a, c, b⟩⁵⁰, ⟨d, c⟩⁵⁰]` (Section 7, line 538). -/
def logL5 : EventLog FiveAct :=
  Multiset.replicate 50 [a, c, b] + Multiset.replicate 50 [d, c]

/-- Rule set `R₃ = {precedence(a, b)}` (Section 7, line 538). -/
def rulesR3 : Set (DeclareRule FiveAct) :=
  {.precedence a b}

/-- Model `M₅ = →(×(a, d), →(c, ×(b, τ)))` discovered by IMr for `L₅` and `R₃`
(Section 7, line 538). -/
def modelM5 : ProcessTree FiveAct :=
  ProcessTree.binary .seq
    (ProcessTree.binary .xor (.leaf a) (.leaf d))
    (ProcessTree.binary .seq (.leaf c) (ProcessTree.binary .xor (.leaf b) .tau))

/-- Section 7 (line 538): all traces in `L₅` satisfy `R₃ = {precedence(a, b)}`. -/
theorem example_L5_satisfies_R3 : DeclareRule.LogSatisfies logL5 rulesR3 := by
  rw [DeclareRule.logSatisfies_iff]
  intro σ hσ r hr
  rw [rulesR3, Set.mem_singleton_iff] at hr
  subst hr
  rw [logL5, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hσ
  rw [DeclareRule.satisfies_precedence_iff]
  rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · intro j hj hjb
    have hj2 : j = 2 := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl <;>
        first | rfl | (simp at hjb)
    subst hj2
    exact ⟨0, by simp, by omega, rfl⟩
  · intro j hj hjb
    rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl <;> simp at hjb

/-- Section 7 (line 538): `M₅ = →(×(a, d), →(c, ×(b, τ)))` is a genuine strict-IMr tree for
`R₃ = {precedence(a, b)}` (every internal cut survives strict pruning). -/
theorem example_L5_strictIMr : StrictIMrTree rulesR3 modelM5 := by
  refine StrictIMrTreeWith.cut ⟨.seq, {a, d}, {c, b}, by decide⟩ ?_ ?_ ?_ ?_ ?_
  · rw [ProcessTree.mem_treesOver]; ext x
    simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf, Set.union_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton]
    cases x <;> decide
  · rw [ProcessTree.mem_treesOver]; ext x
    simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf,
      ProcessTree.activities_tau, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      or_false, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
  · intro r hr _
    rw [rulesR3, Set.mem_singleton_iff] at hr
    subst hr
    rw [cutViolates_precedence_iff (by rw [BinaryCut.mem_alphabet_iff]; decide)
      (by rw [BinaryCut.mem_alphabet_iff]; decide) (by decide),
      cutTableRejects_precedence_iff]
    decide
  · refine StrictIMrTreeWith.cut ⟨.xor, {a}, {d}, by decide⟩ ?_ ?_ ?_
      (.base (.leaf a)) (.base (.leaf d))
    · rw [ProcessTree.mem_treesOver]; ext x; simp
    · rw [ProcessTree.mem_treesOver]; ext x; simp
    · intro r hr hact
      rw [rulesR3, Set.mem_singleton_iff] at hr; subst hr
      have hb := hact (by rw [DeclareRule.activities_precedence]; exact Or.inr rfl)
      rw [BinaryCut.mem_alphabet_iff] at hb
      simp at hb
  · refine StrictIMrTreeWith.cut ⟨.seq, {c}, {b}, by decide⟩ ?_ ?_ ?_
      (.base (.leaf c)) (.base (.optional b))
    · rw [ProcessTree.mem_treesOver]; ext x; simp
    · rw [ProcessTree.mem_treesOver]; ext x; simp
    · intro r hr hact
      rw [rulesR3, Set.mem_singleton_iff] at hr; subst hr
      have ha := hact (by rw [DeclareRule.activities_precedence]; exact Or.inl rfl)
      rw [BinaryCut.mem_alphabet_iff] at ha
      simp at ha

/-- Section 7 (line 538): `M₅` allows trace `⟨d, c, b⟩`, which violates `precedence(a, b)`,
demonstrating that strict IMr cannot guarantee full trace satisfaction of `precedence(a, b)`. -/
theorem example_L5_trace_violates :
    [d, c, b] ∈ modelM5.language ∧
    ¬ (DeclareRule.precedence a b).Satisfies [d, c, b] := by
  have hd : [d] ∈ (ProcessTree.binary .xor (.leaf a) (.leaf d)).language :=
    ProcessTree.mem_language_binary_xor_right
      (by rw [ProcessTree.language_leaf, Language.mem_singleton])
  have hc : [c] ∈ (ProcessTree.leaf c).language := by
    rw [ProcessTree.language_leaf, Language.mem_singleton]
  have hb : [b] ∈ (ProcessTree.binary .xor (.leaf b) .tau).language :=
    ProcessTree.mem_language_binary_xor_left
      (by rw [ProcessTree.language_leaf, Language.mem_singleton])
  refine ⟨ProcessTree.mem_language_binary_seq hd (ProcessTree.mem_language_binary_seq hc hb), ?_⟩
  rw [DeclareRule.satisfies_precedence_iff]
  intro h
  rcases h 2 (by simp) rfl with ⟨i, hi, hi2, hia⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp at hia

/-- Section 7 (line 541): although `M₅` violates `precedence(a, b)` on `⟨d, c, b⟩`, it satisfies
Guarantee 4 (`PrecedencePossible modelM5 a b`). -/
theorem example_L5_precedencePossible : PrecedencePossible modelM5 a b :=
  strictIMr_precedence_possible example_L5_strictIMr (Set.mem_singleton _) (by decide)
    (fun _ => by simp [modelM5])

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Rich five-activity process tree `→(∧(a, b), →(×(c, d), e))` simultaneously witnessing
non-degenerate satisfaction of all eight strict-IMr guarantees and the master cut-pruning
theorem without any toy/singleton carrier. -/
def witnessTree : ProcessTree FiveAct :=
  ProcessTree.binary .seq
    (ProcessTree.binary .par (.leaf a) (.leaf b))
    (ProcessTree.binary .seq
      (ProcessTree.binary .xor (.leaf c) (.leaf d))
      (.leaf e))

/-- Simultaneous rule set on `FiveAct` covering all eight Declare templates. -/
def witnessRules : Set (DeclareRule FiveAct) :=
  { .atMost a,
    .existence e,
    .response a e,
    .precedence b e,
    .coExistence a b,
    .notCoExistence c d,
    .notSuccession e a,
    .respondedExistence c e }

/-- Joint non-vacuity witness: `witnessTree` is a non-looping, mandatory strict-IMr tree over
five distinct activities satisfying the hypotheses of all eight Section 7 guarantee theorems
simultaneously. -/
theorem strictIMr_joint_nonvacuity :
    StrictIMrTreeWith NonLoopingBaseCase witnessRules witnessTree ∧
    StrictIMrTreeWith MandatoryBaseCase witnessRules witnessTree ∧
    witnessTree.activities = Set.univ ∧
    (∀ σ ∈ witnessTree.language, (DeclareRule.atMost a).Satisfies σ) ∧
    (∀ σ ∈ witnessTree.language, (DeclareRule.existence e).Satisfies σ) ∧
    ResponsePossible witnessTree a e ∧
    PrecedencePossible witnessTree b e ∧
    (∃ σ ∈ witnessTree.language, a ∈ σ ∧ b ∈ σ) ∧
    (∀ σ ∈ witnessTree.language, (DeclareRule.notCoExistence c d).Satisfies σ) ∧
    (∀ σ ∈ witnessTree.language, (DeclareRule.notSuccession e a).Satisfies σ) ∧
    (∀ σ ∈ witnessTree.language, c ∈ σ → ∃ σ' ∈ witnessTree.language, c ∈ σ' ∧ e ∈ σ') := by
  have hallow_all : ∀ (cut : BinaryCut FiveAct),
      (∀ r ∈ witnessRules, r.activities ⊆ cut.alphabet → cutTableRejectsBool cut r = false) →
      ∀ r ∈ witnessRules, r.activities ⊆ cut.alphabet → ¬ CutViolates cut r := by
    intro cut hbool r hr hact
    have hdist : r.DistinctParams := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [DeclareRule.distinctParams_atMost]; trivial
      · rw [DeclareRule.distinctParams_existence]; trivial
      · rw [DeclareRule.distinctParams_response]; decide
      · rw [DeclareRule.distinctParams_precedence]; decide
      · rw [DeclareRule.distinctParams_coExistence]; decide
      · rw [DeclareRule.distinctParams_notCoExistence]; decide
      · rw [DeclareRule.distinctParams_notSuccession]; decide
      · rw [DeclareRule.distinctParams_respondedExistence]; decide
    rw [cutViolates_iff_cutTableRejects hact hdist, ← cutTableRejectsBool_eq_true_iff,
      hbool r hr hact]
    decide
  have htree_leaf : StrictIMrTreeWith (fun T => ∃ x, T = .leaf x) witnessRules witnessTree := by
    refine .cut ⟨.seq, {a, b}, {c, d, e}, by decide⟩
      (by
        rw [ProcessTree.mem_treesOver]; ext x
        simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf, Set.mem_union,
          Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff])
      (by
        rw [ProcessTree.mem_treesOver]; ext x
        simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf, Set.mem_union,
          Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
        cases x <;> decide)
      (hallow_all _ (fun r hr _ => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      (.cut ⟨.par, {a}, {b}, by decide⟩
        (by rw [ProcessTree.mem_treesOver]; ext x; simp)
        (by rw [ProcessTree.mem_treesOver]; ext x; simp)
        (hallow_all _ (fun r hr hact => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · exfalso; have := hact (by rw [DeclareRule.activities_existence]; rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · exfalso; have := hact (by rw [DeclareRule.activities_response]; exact Or.inr rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · exfalso; have := hact (by rw [DeclareRule.activities_precedence]; exact Or.inr rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · decide
          · exfalso; have := hact (by rw [DeclareRule.activities_notCoExistence]; exact Or.inl rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · exfalso; have := hact (by rw [DeclareRule.activities_notSuccession]; exact Or.inl rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · exfalso
            have := hact (by rw [DeclareRule.activities_respondedExistence]; exact Or.inl rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this))
        (.base ⟨a, rfl⟩) (.base ⟨b, rfl⟩))
      (.cut ⟨.seq, {c, d}, {e}, by decide⟩
        (by
          rw [ProcessTree.mem_treesOver]; ext x
          simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf, Set.mem_union,
            Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff])
        (by rw [ProcessTree.mem_treesOver]; ext x; simp)
        (hallow_all _ (fun r hr hact => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; have := hact (by rw [DeclareRule.activities_atMost]; rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · decide
          · exfalso; have := hact (by rw [DeclareRule.activities_response]; exact Or.inl rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · exfalso; have := hact (by rw [DeclareRule.activities_precedence]; exact Or.inl rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · exfalso; have := hact (by rw [DeclareRule.activities_coExistence]; exact Or.inl rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · decide
          · exfalso; have := hact (by rw [DeclareRule.activities_notSuccession]; exact Or.inr rfl)
            rw [BinaryCut.mem_alphabet_iff] at this; simp at this
          · decide))
        (.cut ⟨.xor, {c}, {d}, by decide⟩
          (by rw [ProcessTree.mem_treesOver]; ext x; simp)
          (by rw [ProcessTree.mem_treesOver]; ext x; simp)
          (hallow_all _ (fun r hr hact => by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exfalso; have := hact (by rw [DeclareRule.activities_atMost]; rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this
            · exfalso; have := hact (by rw [DeclareRule.activities_existence]; rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this
            · exfalso; have := hact (by rw [DeclareRule.activities_response]; exact Or.inl rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this
            · exfalso; have := hact (by rw [DeclareRule.activities_precedence]; exact Or.inl rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this
            · exfalso; have := hact (by rw [DeclareRule.activities_coExistence]; exact Or.inl rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this
            · decide
            · exfalso; have := hact (by rw [DeclareRule.activities_notSuccession]; exact Or.inl rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this
            · exfalso
              have := hact (by rw [DeclareRule.activities_respondedExistence]; exact Or.inr rfl)
              rw [BinaryCut.mem_alphabet_iff] at this; simp at this))
          (.base ⟨c, rfl⟩) (.base ⟨d, rfl⟩))
        (.base ⟨e, rfl⟩))
  have htree_nonloop : StrictIMrTreeWith NonLoopingBaseCase witnessRules witnessTree :=
    htree_leaf.mono_base (by rintro _ ⟨x, rfl⟩; exact .leaf x)
  have htree_mand : StrictIMrTreeWith MandatoryBaseCase witnessRules witnessTree :=
    htree_leaf.mono_base (by rintro _ ⟨x, rfl⟩; exact .leaf x)
  have htree : StrictIMrTree witnessRules witnessTree :=
    htree_leaf.mono_base (by rintro _ ⟨x, rfl⟩; exact .leaf x)
  have hact : witnessTree.activities = Set.univ := by
    ext x
    simp only [witnessTree, ProcessTree.activities_binary, ProcessTree.activities_leaf,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    cases x <;> tauto
  refine ⟨htree_nonloop, htree_mand, hact, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact strictIMr_atMost_of_nonLooping htree_nonloop (by simp [witnessRules])
  · exact strictIMr_existence_mandatory htree_mand (by simp [witnessRules]) (by rw [hact]; trivial)
  · exact strictIMr_response_possible htree (by simp [witnessRules]) (by decide)
      (fun _ => by rw [hact]; trivial)
  · exact strictIMr_precedence_possible htree (by simp [witnessRules]) (by decide)
      (fun _ => by rw [hact]; trivial)
  · exact strictIMr_coExistence_possible htree (by simp [witnessRules])
      (by rw [hact]; trivial) (by rw [hact]; trivial)
  · exact strictIMr_notCoExistence htree (by simp [witnessRules]) (by decide)
  · exact strictIMr_notSuccession htree (by simp [witnessRules]) (by decide)
  · exact strictIMr_respondedExistence_possible htree (by simp [witnessRules])
      (fun _ => by rw [hact]; trivial)

end FiveAct

end Papers.arxiv_2408_17326

end
