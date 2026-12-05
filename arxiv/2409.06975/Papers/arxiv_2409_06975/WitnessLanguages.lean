module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06975.NormalForm

import Mathlib.Computability.MyhillNerode
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Basic

/-!
# Concrete Witness Languages and Automata for Hierarchy Separations

This module constructs the concrete witness languages and finite automata used for the hierarchy
separations (Theorem `ThmnrNFA`, Corollaries `CorLvee`, `CorRDFAinnrDFA`, `CorRDFAvsROWJFA`) in
František Mráz and Friedrich Otto, *Repetitive Finite Automata With Translucent Letters*
(`arXiv:2409.06975`).

## Main definitions

* `langEq` (`L_= = {w ∈ {a,b}* | |w|_a = |w|_b}`) and its 3-state `DFAwtl`.
* `langTwoEq` (`L_{2=} = {w ∈ {a,b}* | 2|w|_a = |w|_b}`) and its 4-state `DFAwtl`.
* `langLvee` (`L_∨ = L_= ∪ L_{2=}`) as both an `NFAwtl` and an `NROWJFA`.
* `langAnBn` (`L_2 = {a^n b^n | n ≥ 0}`) as a 3-state `nr-DFAwtl`.
* `langRowSep`: a 5-state `ROWJFA` language separating `ROWJFA` from `NFAwtl`.
* `langDfaSep`: a 3-state `DFAwtl` language over `{a, b, c}` separating `DFAwtl` from `NROWJFA`.
-/

public section

namespace Papers.arxiv_2409_06975

/-! ### `L_= = {w ∈ {a,b}* | |w|_a = |w|_b}`: `DFAwtl`, not regular -/

/-- `L_= = {w ∈ {a, b}* | |w|_a = |w|_b}` (`main.tex:972`). -/
def langEq : Language Alpha2 :=
  {w | w.count .a = w.count .b}

/-- Membership in `langEq`. -/
theorem mem_langEq_iff (w : List Alpha2) : w ∈ langEq ↔ w.count .a = w.count .b := Iff.rfl

private inductive EqState : Type where
  | q0 | qa | qb
deriving DecidableEq

private instance : Fintype EqState where
  elems := {.q0, .qa, .qb}
  complete x := by cases x <;> simp

private def dfaEq : NFAwtl Alpha2 EqState where
  tau
    | .q0 => ∅
    | .qa => {.a}
    | .qb => {.b}
  start := {.q0}
  accept := {.q0}
  step
    | .q0, .a => {.qa}
    | .q0, .b => {.qb}
    | .qa, .b => {.q0}
    | .qb, .a => {.q0}
    | _, _ => ∅
  step_eq_empty_of_mem_tau q ch h := by cases q <;> cases ch <;> simp_all

private theorem dfaEq_isDeterministic : dfaEq.IsDeterministic := by
  refine ⟨⟨.q0, rfl⟩, fun q ch => ?_⟩
  cases q <;> cases ch <;> simp [dfaEq]

private theorem dfaEq_q0_iff (w : List Alpha2) :
    dfaEq.Steps (.running .q0 w) .accept ↔ w.count .a = w.count .b := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      simp only [List.count_nil, iff_true]
      exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)
    | cons x xs =>
      cases x with
      | a =>
        have h1 : dfaEq.Step (.running .q0 (.a :: xs)) (.running .qa xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaEq]) (by simp [dfaEq])
        rw [dfaEq.steps_accept_iff_of_step dfaEq_isDeterministic h1]
        rcases exists_split_or_all_mem (dfaEq.tau .qa) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
        · have h2 : dfaEq.Step (.running .qa xs) .reject :=
            .rejectEnd hall (by simp [dfaEq])
          rw [dfaEq.steps_accept_iff_of_step dfaEq_isDeterministic h2]
          have hb0 : xs.count .b = 0 := List.count_eq_zero.mpr fun hbm => by
            have := hall .b hbm; simp [dfaEq] at this
          simp [dfaEq.not_steps_reject_accept, hb0]
        · have hd_eq : d = .b := by
            cases d with
            | b => rfl
            | a => exact absurd (by simp [dfaEq] : Alpha2.a ∈ dfaEq.tau .qa) hd
          subst hd_eq
          have h2 : dfaEq.Step (.running .qa xs) (.running .q0 (u ++ v)) :=
            .read hxs hu hd (by simp [dfaEq])
          rw [dfaEq.steps_accept_iff_of_step dfaEq_isDeterministic h2]
          have hlt : (u ++ v).length < n := by rw [← hn, List.length_cons, hxs]; simp; omega
          rw [ih _ hlt _ rfl]
          have ha_eq : (Alpha2.a :: xs).count .a = (u ++ v).count .a + 1 := by
            rw [List.count_cons, hxs, List.count_append, List.count_cons, List.count_append]
            simp
          have hb_eq : (Alpha2.a :: xs).count .b = (u ++ v).count .b + 1 := by
            rw [List.count_cons, hxs, List.count_append, List.count_cons, List.count_append]
            simp; omega
          omega
      | b =>
        have h1 : dfaEq.Step (.running .q0 (.b :: xs)) (.running .qb xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaEq]) (by simp [dfaEq])
        rw [dfaEq.steps_accept_iff_of_step dfaEq_isDeterministic h1]
        rcases exists_split_or_all_mem (dfaEq.tau .qb) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
        · have h2 : dfaEq.Step (.running .qb xs) .reject :=
            .rejectEnd hall (by simp [dfaEq])
          rw [dfaEq.steps_accept_iff_of_step dfaEq_isDeterministic h2]
          have ha0 : xs.count .a = 0 := List.count_eq_zero.mpr fun ham => by
            have := hall .a ham; simp [dfaEq] at this
          simp [dfaEq.not_steps_reject_accept, ha0]
        · have hd_eq : d = .a := by
            cases d with
            | a => rfl
            | b => exact absurd (by simp [dfaEq] : Alpha2.b ∈ dfaEq.tau .qb) hd
          subst hd_eq
          have h2 : dfaEq.Step (.running .qb xs) (.running .q0 (u ++ v)) :=
            .read hxs hu hd (by simp [dfaEq])
          rw [dfaEq.steps_accept_iff_of_step dfaEq_isDeterministic h2]
          have hlt : (u ++ v).length < n := by rw [← hn, List.length_cons, hxs]; simp; omega
          rw [ih _ hlt _ rfl]
          have ha_eq : (Alpha2.b :: xs).count .a = (u ++ v).count .a + 1 := by
            rw [List.count_cons, hxs, List.count_append, List.count_cons, List.count_append]
            simp; omega
          have hb_eq : (Alpha2.b :: xs).count .b = (u ++ v).count .b + 1 := by
            rw [List.count_cons, hxs, List.count_append, List.count_cons, List.count_append]
            simp
          omega

/-- `L_=` is accepted by a `DFAwtl` with empty translucency set at its start state. -/
theorem exists_dfawtl_empty_tau_langEq :
    ∃ (Q : Type) (_ : Fintype Q) (A : NFAwtl Alpha2 Q) (q₀ : Q),
      A.IsDeterministic ∧ A.start = {q₀} ∧ A.tau q₀ = ∅ ∧ q₀ ∈ A.accept ∧
        A.language = langEq := by
  refine ⟨EqState, inferInstance, dfaEq, .q0, dfaEq_isDeterministic, rfl, rfl, rfl, ?_⟩
  ext w
  simp only [NFAwtl.mem_language_iff, dfaEq, Set.mem_singleton_iff, exists_eq_left, mem_langEq_iff]
  exact dfaEq_q0_iff w

/-- `L_=` is accepted by a `DFAwtl`. -/
theorem isDFAwtlLang_langEq : IsDFAwtlLang langEq := by
  obtain ⟨Q, hF, A, _, hdet, _, _, _, hlang⟩ := exists_dfawtl_empty_tau_langEq
  rw [isDFAwtlLang_iff]
  exact ⟨Q, hF, A, hdet, hlang⟩

/-- `L_=` is not regular (via Myhill–Nerode: the left quotients `aⁿ ⁻¹ L_=` are pairwise
distinct). -/
theorem not_isRegular_langEq : ¬ langEq.IsRegular := by
  intro hreg
  have hfin := hreg.finite_range_leftQuotient
  have hinj : Function.Injective (fun n : ℕ => langEq.leftQuotient (List.replicate n .a)) := by
    intro m n hmn
    dsimp only at hmn
    have hne1 : (Alpha2.b == Alpha2.a) = false := rfl
    have hne2 : (Alpha2.a == Alpha2.b) = false := rfl
    have hmem : List.replicate m .b ∈ langEq.leftQuotient (List.replicate m .a) := by
      rw [Language.mem_leftQuotient, mem_langEq_iff]
      simp [List.count_append, List.count_replicate, hne1, hne2]
    rw [hmn, Language.mem_leftQuotient, mem_langEq_iff] at hmem
    simp [List.count_append, List.count_replicate, hne1, hne2] at hmem
    exact hmem.symm
  have hrange : (Set.range (fun n : ℕ => langEq.leftQuotient (List.replicate n .a))).Finite :=
    hfin.subset (by rintro _ ⟨n, rfl⟩; exact ⟨List.replicate n .a, rfl⟩)
  exact Set.infinite_range_of_injective hinj hrange

/-! ### `L_{2=} = {w ∈ {a,b}* | 2|w|_a = |w|_b}`: `DFAwtl` -/

/-- `L_{2=} = {w ∈ {a, b}* | 2|w|_a = |w|_b}` (`main.tex:973`). -/
def langTwoEq : Language Alpha2 :=
  {w | 2 * w.count .a = w.count .b}

/-- Membership in `langTwoEq`. -/
theorem mem_langTwoEq_iff (w : List Alpha2) :
    w ∈ langTwoEq ↔ 2 * w.count .a = w.count .b := Iff.rfl

private inductive TwoEqState : Type where
  | q4 | q5 | q6 | q7
deriving DecidableEq

private instance : Fintype TwoEqState where
  elems := {.q4, .q5, .q6, .q7}
  complete x := by cases x <;> simp

private def dfaTwoEq : NFAwtl Alpha2 TwoEqState where
  tau
    | .q4 => ∅
    | .q5 => {.a}
    | .q6 => {.a}
    | .q7 => {.b}
  start := {.q4}
  accept := {.q4}
  step
    | .q4, .a => {.q5}
    | .q4, .b => {.q7}
    | .q5, .b => {.q6}
    | .q6, .b => {.q4}
    | .q7, .a => {.q6}
    | _, _ => ∅
  step_eq_empty_of_mem_tau q ch h := by cases q <;> cases ch <;> simp_all

private theorem dfaTwoEq_isDeterministic : dfaTwoEq.IsDeterministic := by
  refine ⟨⟨.q4, rfl⟩, fun q ch => ?_⟩
  cases q <;> cases ch <;> simp [dfaTwoEq]

private theorem dfaTwoEq_del_b {q q' : TwoEqState}
    (htau : dfaTwoEq.tau q = {.a}) (hstep : dfaTwoEq.step q .b = {q'})
    (hacc : q ∉ dfaTwoEq.accept) (w : List Alpha2) :
    (w.count .b = 0 → dfaTwoEq.Step (.running q w) .reject) ∧
    (0 < w.count .b → ∃ w', dfaTwoEq.Step (.running q w) (.running q' w') ∧
      w'.length + 1 = w.length ∧ w'.count .a = w.count .a ∧ w'.count .b + 1 = w.count .b) := by
  constructor
  · intro hb0
    have hall : ∀ y ∈ w, y ∈ dfaTwoEq.tau q := by
      intro y hy
      have hne : y ≠ .b := fun h => by
        subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
      cases y <;> simp_all
    exact .rejectEnd hall hacc
  · intro hbpos
    have hbm : Alpha2.b ∈ w := List.count_pos_iff.mp hbpos
    rcases exists_split_or_all_mem (dfaTwoEq.tau q) w with hall | ⟨u, d, v, hw, hu, hd⟩
    · exact absurd (hall .b hbm) (by simp [htau])
    · have hd_eq : d = .b := by
        cases d with
        | b => rfl
        | a => exact absurd (by simp [htau] : Alpha2.a ∈ dfaTwoEq.tau q) hd
      subst hd_eq
      refine ⟨u ++ v, .read hw hu hd (by simp [hstep]), ?_, ?_, ?_⟩
      · rw [hw]; simp; omega
      · rw [hw]; simp [List.count_append]
      · rw [hw]; simp [List.count_append]; omega

private theorem dfaTwoEq_q4_iff (w : List Alpha2) :
    dfaTwoEq.Steps (.running .q4 w) .accept ↔ 2 * w.count .a = w.count .b := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      simp only [List.count_nil, mul_zero, iff_true]
      exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)
    | cons x xs =>
      cases x with
      | a =>
        have h1 : dfaTwoEq.Step (.running .q4 (.a :: xs)) (.running .q5 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaTwoEq]) (by simp [dfaTwoEq])
        rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h1]
        have hq5 := dfaTwoEq_del_b (q := .q5) (q' := .q6) rfl rfl (by simp [dfaTwoEq]) xs
        by_cases hb1 : xs.count .b = 0
        · rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic (hq5.1 hb1)]
          simp [dfaTwoEq.not_steps_reject_accept, hb1]
        · obtain ⟨w₁, h2, hlen₁, ha₁, hb₁⟩ := hq5.2 (Nat.pos_of_ne_zero hb1)
          rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h2]
          have hq6 := dfaTwoEq_del_b (q := .q6) (q' := .q4) rfl rfl (by simp [dfaTwoEq]) w₁
          by_cases hb2 : w₁.count .b = 0
          · rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic (hq6.1 hb2)]
            simp only [dfaTwoEq.not_steps_reject_accept, false_iff, List.count_cons]
            have h1' : (Alpha2.a == Alpha2.a) = true := rfl
            have h2' : (Alpha2.a == Alpha2.b) = false := rfl
            simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
            omega
          · obtain ⟨w₂, h3, hlen₂, ha₂, hb₂⟩ := hq6.2 (Nat.pos_of_ne_zero hb2)
            rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h3]
            have hlt : w₂.length < n := by rw [← hn, List.length_cons]; omega
            rw [ih _ hlt _ rfl]
            simp only [List.count_cons]
            have h1' : (Alpha2.a == Alpha2.a) = true := rfl
            have h2' : (Alpha2.a == Alpha2.b) = false := rfl
            simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
            omega
      | b =>
        have h1 : dfaTwoEq.Step (.running .q4 (.b :: xs)) (.running .q7 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaTwoEq]) (by simp [dfaTwoEq])
        rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h1]
        rcases exists_split_or_all_mem (dfaTwoEq.tau .q7) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
        · have h2 : dfaTwoEq.Step (.running .q7 xs) .reject :=
            .rejectEnd hall (by simp [dfaTwoEq])
          rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h2]
          have ha0 : xs.count .a = 0 := List.count_eq_zero.mpr fun ham => by
            have := hall .a ham; simp [dfaTwoEq] at this
          simp [dfaTwoEq.not_steps_reject_accept, ha0]
        · have hd_eq : d = .a := by
            cases d with
            | a => rfl
            | b => exact absurd (by simp [dfaTwoEq] : Alpha2.b ∈ dfaTwoEq.tau .q7) hd
          subst hd_eq
          have h2 : dfaTwoEq.Step (.running .q7 xs) (.running .q6 (u ++ v)) :=
            .read hxs hu hd (by simp [dfaTwoEq])
          rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h2]
          have huv_a : (u ++ v).count .a + 1 = xs.count .a := by
            rw [hxs]; simp [List.count_append]; omega
          have huv_b : (u ++ v).count .b = xs.count .b := by
            rw [hxs]; simp [List.count_append]
          have huv_len : (u ++ v).length + 1 = xs.length := by
            rw [hxs]; simp; omega
          have hq6 := dfaTwoEq_del_b (q := .q6) (q' := .q4) rfl rfl (by simp [dfaTwoEq]) (u ++ v)
          by_cases hb2 : (u ++ v).count .b = 0
          · rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic (hq6.1 hb2)]
            simp only [dfaTwoEq.not_steps_reject_accept, false_iff, List.count_cons]
            have h1' : (Alpha2.b == Alpha2.a) = false := rfl
            have h2' : (Alpha2.b == Alpha2.b) = true := rfl
            simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
            omega
          · obtain ⟨w₂, h3, hlen₂, ha₂, hb₂⟩ := hq6.2 (Nat.pos_of_ne_zero hb2)
            rw [dfaTwoEq.steps_accept_iff_of_step dfaTwoEq_isDeterministic h3]
            have hlt : w₂.length < n := by rw [← hn, List.length_cons]; omega
            rw [ih _ hlt _ rfl]
            simp only [List.count_cons]
            have h1' : (Alpha2.b == Alpha2.a) = false := rfl
            have h2' : (Alpha2.b == Alpha2.b) = true := rfl
            simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
            omega

/-- `L_{2=}` is accepted by a `DFAwtl` with empty translucency set at its start state. -/
theorem exists_dfawtl_empty_tau_langTwoEq :
    ∃ (Q : Type) (_ : Fintype Q) (A : NFAwtl Alpha2 Q) (q₀ : Q),
      A.IsDeterministic ∧ A.start = {q₀} ∧ A.tau q₀ = ∅ ∧ q₀ ∈ A.accept ∧
        A.language = langTwoEq := by
  refine ⟨TwoEqState, inferInstance, dfaTwoEq, .q4, dfaTwoEq_isDeterministic, rfl, rfl, rfl, ?_⟩
  ext w
  simp only [NFAwtl.mem_language_iff, dfaTwoEq, Set.mem_singleton_iff, exists_eq_left,
    mem_langTwoEq_iff]
  exact dfaTwoEq_q4_iff w

/-- `L_{2=}` is accepted by a `DFAwtl`. -/
theorem isDFAwtlLang_langTwoEq : IsDFAwtlLang langTwoEq := by
  obtain ⟨Q, hF, A, _, hdet, _, _, _, hlang⟩ := exists_dfawtl_empty_tau_langTwoEq
  rw [isDFAwtlLang_iff]
  exact ⟨Q, hF, A, hdet, hlang⟩

/-! ### `L_∨ = L_= ∪ L_{2=}`: `NFAwtl` and `NROWJFA` -/

/-- `L_∨ = {w ∈ {a, b}* | |w|_b = |w|_a ∨ |w|_b = 2|w|_a}` (`main.tex:763`). -/
def langLvee : Language Alpha2 :=
  langEq + langTwoEq

/-- Membership in `langLvee`. -/
theorem mem_langLvee_iff (w : List Alpha2) :
    w ∈ langLvee ↔ w.count .a = w.count .b ∨ 2 * w.count .a = w.count .b := Iff.rfl

/-- Disjoint union of two `NFAwtl`s accepts the union of their languages. -/
def NFAwtl.union {α : Type*} {Q₁ Q₂ : Type*} (A₁ : NFAwtl α Q₁) (A₂ : NFAwtl α Q₂) :
    NFAwtl α (Q₁ ⊕ Q₂) where
  tau
    | .inl q => A₁.tau q
    | .inr q => A₂.tau q
  start := Sum.inl '' A₁.start ∪ Sum.inr '' A₂.start
  accept := Sum.inl '' A₁.accept ∪ Sum.inr '' A₂.accept
  step
    | .inl q, a => Sum.inl '' A₁.step q a
    | .inr q, a => Sum.inr '' A₂.step q a
  step_eq_empty_of_mem_tau s a ha := by
    cases s with
    | inl q => simp [A₁.step_eq_empty_of_mem_tau q a ha]
    | inr q => simp [A₂.step_eq_empty_of_mem_tau q a ha]

private theorem NFAwtl.union_steps_inl {α Q₁ Q₂ : Type*} (A₁ : NFAwtl α Q₁) (A₂ : NFAwtl α Q₂)
    (q : Q₁) (w : List α) :
    (A₁.union A₂).Steps (.running (.inl q) w) .accept ↔ A₁.Steps (.running q w) .accept := by
  constructor
  · intro h
    have hback : ∀ c₁ c₂, (A₁.union A₂).Steps c₁ c₂ →
        ∀ q₁ u, c₁ = .running (.inl q₁) u → c₂ = .accept → A₁.Steps (.running q₁ u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₁ u heq h2; subst heq
        cases h1 with
        | read hw hu ha hs' =>
          obtain ⟨q', hq', rfl⟩ := hs'
          exact Relation.ReflTransGen.head (.read hw hu ha hq') (ih q' _ rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) (A₁.union A₂).not_steps_reject_accept
        | accept hw hf =>
          rcases hf with ⟨p, hp, hpe⟩ | ⟨_, _, hpe⟩
          · cases hpe; exact Relation.ReflTransGen.single (.accept hw hp)
          · cases hpe
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) (A₁.union A₂).not_steps_reject_accept
    exact hback _ _ h q w rfl rfl
  · intro h
    have hfwd : ∀ c₁ c₂, A₁.Steps c₁ c₂ →
        ∀ q₁ u, c₁ = .running q₁ u → c₂ = .accept →
        (A₁.union A₂).Steps (.running (.inl q₁) u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₁ u heq h2; subst heq
        cases h1 with
        | read hw hu ha hq' =>
          exact Relation.ReflTransGen.head (.read hw hu ha ⟨_, hq', rfl⟩) (ih _ _ rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A₁.not_steps_reject_accept
        | accept hw hf => exact Relation.ReflTransGen.single (.accept hw (Or.inl ⟨_, hf, rfl⟩))
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) A₁.not_steps_reject_accept
    exact hfwd _ _ h q w rfl rfl

private theorem NFAwtl.union_steps_inr {α Q₁ Q₂ : Type*} (A₁ : NFAwtl α Q₁) (A₂ : NFAwtl α Q₂)
    (q : Q₂) (w : List α) :
    (A₁.union A₂).Steps (.running (.inr q) w) .accept ↔ A₂.Steps (.running q w) .accept := by
  constructor
  · intro h
    have hback : ∀ c₁ c₂, (A₁.union A₂).Steps c₁ c₂ →
        ∀ q₂ u, c₁ = .running (.inr q₂) u → c₂ = .accept → A₂.Steps (.running q₂ u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₂ u heq h2; subst heq
        cases h1 with
        | read hw hu ha hs' =>
          obtain ⟨q', hq', rfl⟩ := hs'
          exact Relation.ReflTransGen.head (.read hw hu ha hq') (ih q' _ rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) (A₁.union A₂).not_steps_reject_accept
        | accept hw hf =>
          rcases hf with ⟨_, _, hpe⟩ | ⟨p, hp, hpe⟩
          · cases hpe
          · cases hpe; exact Relation.ReflTransGen.single (.accept hw hp)
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) (A₁.union A₂).not_steps_reject_accept
    exact hback _ _ h q w rfl rfl
  · intro h
    have hfwd : ∀ c₁ c₂, A₂.Steps c₁ c₂ →
        ∀ q₂ u, c₁ = .running q₂ u → c₂ = .accept →
        (A₁.union A₂).Steps (.running (.inr q₂) u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₂ u heq h2; subst heq
        cases h1 with
        | read hw hu ha hq' =>
          exact Relation.ReflTransGen.head (.read hw hu ha ⟨_, hq', rfl⟩) (ih _ _ rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A₂.not_steps_reject_accept
        | accept hw hf => exact Relation.ReflTransGen.single (.accept hw (Or.inr ⟨_, hf, rfl⟩))
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) A₂.not_steps_reject_accept
    exact hfwd _ _ h q w rfl rfl

/-- `L(A₁.union A₂) = L(A₁) + L(A₂)`. -/
theorem NFAwtl.union_language {α Q₁ Q₂ : Type*} (A₁ : NFAwtl α Q₁) (A₂ : NFAwtl α Q₂) :
    (A₁.union A₂).language = A₁.language + A₂.language := by
  ext w
  simp only [NFAwtl.mem_language_iff, Language.mem_add, NFAwtl.union]
  constructor
  · rintro ⟨s, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, hsteps⟩
    · exact Or.inl ⟨q, hq, (A₁.union_steps_inl A₂ q w).mp hsteps⟩
    · exact Or.inr ⟨q, hq, (A₁.union_steps_inr A₂ q w).mp hsteps⟩
  · rintro (⟨q, hq, hsteps⟩ | ⟨q, hq, hsteps⟩)
    · exact ⟨.inl q, Or.inl ⟨q, hq, rfl⟩, (A₁.union_steps_inl A₂ q w).mpr hsteps⟩
    · exact ⟨.inr q, Or.inr ⟨q, hq, rfl⟩, (A₁.union_steps_inr A₂ q w).mpr hsteps⟩

/-- `L_∨` is accepted by an `NFAwtl`. -/
theorem isNFAwtlLang_langLvee : IsNFAwtlLang langLvee := by
  rw [isNFAwtlLang_iff]
  refine ⟨EqState ⊕ TwoEqState, inferInstance, dfaEq.union dfaTwoEq, ?_⟩
  rw [NFAwtl.union_language]
  have h1 : dfaEq.language = langEq := by
    ext w
    simp only [NFAwtl.mem_language_iff, dfaEq, Set.mem_singleton_iff, exists_eq_left,
      mem_langEq_iff]
    exact dfaEq_q0_iff w
  have h2 : dfaTwoEq.language = langTwoEq := by
    ext w
    simp only [NFAwtl.mem_language_iff, dfaTwoEq, Set.mem_singleton_iff, exists_eq_left,
      mem_langTwoEq_iff]
    exact dfaTwoEq_q4_iff w
  rw [h1, h2, langLvee]

private inductive LveeRowState : Type where
  | e0 | e1 | t0 | t1 | t2
deriving DecidableEq

private instance : Fintype LveeRowState where
  elems := {.e0, .e1, .t0, .t1, .t2}
  complete x := by cases x <;> simp

private def nrowjfaLvee : NROWJFA Alpha2 LveeRowState where
  start := {.e0, .t0}
  accept := {.e0, .t0}
  step
    | .e0, .a => {.e1}
    | .e1, .b => {.e0}
    | .t0, .a => {.t1}
    | .t1, .b => {.t2}
    | .t2, .b => {.t0}
    | _, _ => ∅

private theorem count_ab_of_jump {w₀ u v : List Alpha2} {ch : Alpha2}
    (hw : w₀ = u ++ ch :: v) :
    w₀.count .a = (v ++ u).count .a + (if ch = .a then 1 else 0) ∧
      w₀.count .b = (v ++ u).count .b + (if ch = .b then 1 else 0) := by
  subst hw
  cases ch <;> constructor <;> simp [List.count_append] <;> omega

private theorem nrowjfaLvee_e0_iff (w : List Alpha2) :
    (∃ qf ∈ nrowjfaLvee.accept, nrowjfaLvee.Steps (.e0, w) (qf, [])) ↔
      w.count .a = w.count .b := by
  constructor
  · rintro ⟨qf, hqf, hsteps⟩
    have hinv : ∀ c₁ c₂, nrowjfaLvee.Steps c₁ c₂ →
        ((c₁.1 = .e0 → c₂.1 = .e0 ∧ c₂.2 = [] → c₁.2.count .a = c₁.2.count .b) ∧
         (c₁.1 = .e1 → c₂.1 = .e0 ∧ c₂.2 = [] → c₁.2.count .a + 1 = c₁.2.count .b) ∧
         (c₁.1 = .e0 ∨ c₁.1 = .e1 → c₂.1 = .e0 ∨ c₂.1 = .e1)) := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨fun _ h2 => (by rw [h2.2]; rfl), fun h1 h2 => (by rw [h1] at h2; cases h2.1), id⟩
      | @head x y hstep _ ih =>
        obtain ⟨ih0, ih1, ihc⟩ := ih
        cases hstep with
        | @jump q q' w₀ u v ch hw _ hq' =>
          obtain ⟨hca, hcb⟩ := count_ab_of_jump hw
          refine ⟨fun hq h2 => ?_, fun hq h2 => ?_, fun hq => ?_⟩
          · subst hq
            cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
            subst hq'
            have hih := ih1 rfl h2
            dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb
            omega
          · subst hq
            cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
            subst hq'
            have hih := ih0 rfl h2
            dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb
            omega
          · rcases hq with rfl | rfl <;>
              cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq' <;>
              subst hq'
            · exact ihc (Or.inr rfl)
            · exact ihc (Or.inl rfl)
    have hqfe : qf = .e0 := by
      have h1 := (hinv _ _ hsteps).2.2 (Or.inl rfl)
      rcases hqf with rfl | rfl
      · rfl
      · rcases h1 with h | h <;> cases h
    exact (hinv _ _ hsteps).1 rfl ⟨hqfe, rfl⟩
  · intro hcnt
    generalize hn : w.count .a = k
    induction k generalizing w with
    | zero =>
      have hw0 : w = [] := by
        cases w with
        | nil => rfl
        | cons x xs =>
          cases x with
          | a => simp at hn
          | b => simp at hn hcnt; omega
      subst hw0
      exact ⟨.e0, Or.inl rfl, .refl⟩
    | succ k ih =>
      have ham : Alpha2.a ∈ w := List.count_pos_iff.mp (by omega)
      rcases exists_split_or_all_mem (nrowjfaLvee.readable .e0)ᶜ w with
        hall | ⟨u, d, v, hw, hu, hd⟩
      · exact absurd ((nrowjfaLvee.mem_readable_iff .e0 .a).mpr ⟨.e1, rfl⟩) (hall .a ham)
      · have hd_eq : d = .a := by
          cases d with
          | a => rfl
          | b =>
            exfalso
            have hr : Alpha2.b ∈ nrowjfaLvee.readable .e0 := not_not.mp hd
            rw [nrowjfaLvee.mem_readable_iff] at hr
            obtain ⟨q', hq'⟩ := hr
            simp [nrowjfaLvee] at hq'
        subst hd_eq
        have hstep1 : nrowjfaLvee.Step (.e0, w) (.e1, v ++ u) :=
          .jump hw hu (by simp [nrowjfaLvee])
        have hbm : Alpha2.b ∈ v ++ u := by
          apply List.count_pos_iff.mp
          have : w.count .b = (v ++ u).count .b := by rw [hw]; simp [List.count_append]; omega
          omega
        rcases exists_split_or_all_mem (nrowjfaLvee.readable .e1)ᶜ (v ++ u) with
          hall2 | ⟨u₂, d₂, v₂, hw₂, hu₂, hd₂⟩
        · exact absurd ((nrowjfaLvee.mem_readable_iff .e1 .b).mpr ⟨.e0, rfl⟩) (hall2 .b hbm)
        · have hd₂_eq : d₂ = .b := by
            cases d₂ with
            | b => rfl
            | a =>
              exfalso
              have hr : Alpha2.a ∈ nrowjfaLvee.readable .e1 := not_not.mp hd₂
              rw [nrowjfaLvee.mem_readable_iff] at hr
              obtain ⟨q', hq'⟩ := hr
              simp [nrowjfaLvee] at hq'
          subst hd₂_eq
          have hstep2 : nrowjfaLvee.Step (.e1, v ++ u) (.e0, v₂ ++ u₂) :=
            .jump hw₂ hu₂ (by simp [nrowjfaLvee])
          have hca2 : (v₂ ++ u₂).count .a = k := by
            have h1 : w.count .a = (v ++ u).count .a + 1 := by
              rw [hw]; simp [List.count_append]; omega
            have h2 : (v ++ u).count .a = (v₂ ++ u₂).count .a := by
              rw [hw₂]; simp [List.count_append]; omega
            omega
          have hcb2 : (v₂ ++ u₂).count .b = k := by
            have h1 : w.count .b = (v ++ u).count .b := by
              rw [hw]; simp [List.count_append]; omega
            have h2 : (v ++ u).count .b = (v₂ ++ u₂).count .b + 1 := by
              rw [hw₂]; simp [List.count_append]; omega
            omega
          obtain ⟨qf, hqf, htail⟩ := ih (v₂ ++ u₂) (by omega) hca2
          exact ⟨qf, hqf, Relation.ReflTransGen.head hstep1
            (Relation.ReflTransGen.head hstep2 htail)⟩

private theorem nrowjfaLvee_t0_iff (w : List Alpha2) :
    (∃ qf ∈ nrowjfaLvee.accept, nrowjfaLvee.Steps (.t0, w) (qf, [])) ↔
      2 * w.count .a = w.count .b := by
  constructor
  · rintro ⟨qf, hqf, hsteps⟩
    have hinv : ∀ c₁ c₂, nrowjfaLvee.Steps c₁ c₂ →
        ((c₁.1 = .t0 → c₂.1 = .t0 ∧ c₂.2 = [] → 2 * c₁.2.count .a = c₁.2.count .b) ∧
         (c₁.1 = .t1 → c₂.1 = .t0 ∧ c₂.2 = [] → 2 * c₁.2.count .a + 2 = c₁.2.count .b) ∧
         (c₁.1 = .t2 → c₂.1 = .t0 ∧ c₂.2 = [] → 2 * c₁.2.count .a + 1 = c₁.2.count .b) ∧
         (c₁.1 = .t0 ∨ c₁.1 = .t1 ∨ c₁.1 = .t2 → c₂.1 = .t0 ∨ c₂.1 = .t1 ∨ c₂.1 = .t2)) := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨fun _ h2 => (by rw [h2.2]; simp),
          fun h1 h2 => (by rw [h1] at h2; cases h2.1),
          fun h1 h2 => (by rw [h1] at h2; cases h2.1), id⟩
      | @head x y hstep _ ih =>
        obtain ⟨ih0, ih1, ih2, ihc⟩ := ih
        cases hstep with
        | @jump q q' w₀ u v ch hw _ hq' =>
          obtain ⟨hca, hcb⟩ := count_ab_of_jump hw
          refine ⟨fun hq h2 => ?_, fun hq h2 => ?_, fun hq h2 => ?_, fun hq => ?_⟩
          · subst hq
            cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
            subst hq'
            have hih := ih1 rfl h2
            dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
          · subst hq
            cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
            subst hq'
            have hih := ih2 rfl h2
            dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
          · subst hq
            cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
            subst hq'
            have hih := ih0 rfl h2
            dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
          · rcases hq with rfl | rfl | rfl <;>
              cases ch <;>
              simp only [nrowjfaLvee, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq' <;>
              subst hq'
            · exact ihc (Or.inr (Or.inl rfl))
            · exact ihc (Or.inr (Or.inr rfl))
            · exact ihc (Or.inl rfl)
    have hqft : qf = .t0 := by
      have h1 := (hinv _ _ hsteps).2.2.2 (Or.inl rfl)
      rcases hqf with rfl | rfl
      · rcases h1 with h | h | h <;> cases h
      · rfl
    exact (hinv _ _ hsteps).1 rfl ⟨hqft, rfl⟩
  · intro hcnt
    generalize hn : w.count .a = k
    induction k generalizing w with
    | zero =>
      have hw0 : w = [] := by
        cases w with
        | nil => rfl
        | cons x xs =>
          cases x with
          | a => simp at hn
          | b => simp at hn hcnt; omega
      subst hw0
      exact ⟨.t0, Or.inr rfl, .refl⟩
    | succ k ih =>
      have hdel_b : ∀ (q q' : LveeRowState) (z : List Alpha2),
          nrowjfaLvee.step q .b = {q'} → nrowjfaLvee.step q .a = ∅ → 0 < z.count .b →
          ∃ z', nrowjfaLvee.Step (q, z) (q', z') ∧
            z'.count .a = z.count .a ∧ z'.count .b + 1 = z.count .b := by
        intro q q' z hsb hsa hbz
        have hbm : Alpha2.b ∈ z := List.count_pos_iff.mp hbz
        rcases exists_split_or_all_mem (nrowjfaLvee.readable q)ᶜ z with
          hall | ⟨u, d, v, hz, hu, hd⟩
        · exact absurd ((nrowjfaLvee.mem_readable_iff q .b).mpr ⟨q', by simp [hsb]⟩) (hall .b hbm)
        · have hd_eq : d = .b := by
            cases d with
            | b => rfl
            | a =>
              exfalso
              have hr : Alpha2.a ∈ nrowjfaLvee.readable q := not_not.mp hd
              rw [nrowjfaLvee.mem_readable_iff, hsa] at hr
              exact hr.ne_empty rfl
          subst hd_eq
          refine ⟨v ++ u, .jump hz hu (by simp [hsb]), ?_, ?_⟩
          · rw [hz]; simp [List.count_append]; omega
          · rw [hz]; simp [List.count_append]; omega
      have ham : Alpha2.a ∈ w := List.count_pos_iff.mp (by omega)
      rcases exists_split_or_all_mem (nrowjfaLvee.readable .t0)ᶜ w with
        hall | ⟨u, d, v, hw, hu, hd⟩
      · exact absurd ((nrowjfaLvee.mem_readable_iff .t0 .a).mpr ⟨.t1, rfl⟩) (hall .a ham)
      · have hd_eq : d = .a := by
          cases d with
          | a => rfl
          | b =>
            exfalso
            have hr : Alpha2.b ∈ nrowjfaLvee.readable .t0 := not_not.mp hd
            rw [nrowjfaLvee.mem_readable_iff] at hr
            obtain ⟨q', hq'⟩ := hr; simp [nrowjfaLvee] at hq'
        subst hd_eq
        have hs1 : nrowjfaLvee.Step (.t0, w) (.t1, v ++ u) :=
          .jump hw hu (by simp [nrowjfaLvee])
        have ha1 : (v ++ u).count .a = k := by
          have : w.count .a = (v ++ u).count .a + 1 := by rw [hw]; simp [List.count_append]; omega
          omega
        have hb1 : (v ++ u).count .b = 2 * k + 2 := by
          have : w.count .b = (v ++ u).count .b := by rw [hw]; simp [List.count_append]; omega
          omega
        obtain ⟨z₁, hs2, ha2, hb2⟩ := hdel_b .t1 .t2 (v ++ u) rfl rfl (by omega)
        obtain ⟨z₂, hs3, ha3, hb3⟩ := hdel_b .t2 .t0 z₁ rfl rfl (by omega)
        obtain ⟨qf, hqf, htail⟩ := ih z₂ (by omega) (by omega)
        exact ⟨qf, hqf,
          Relation.ReflTransGen.head hs1
            (Relation.ReflTransGen.head hs2 (Relation.ReflTransGen.head hs3 htail))⟩

/-- `L_∨` is accepted by an `NROWJFA`. -/
theorem isNROWJFALang_langLvee : IsNROWJFALang langLvee := by
  rw [isNROWJFALang_iff]
  refine ⟨LveeRowState, inferInstance, nrowjfaLvee, ?_⟩
  ext w
  rw [NROWJFA.mem_language_iff, mem_langLvee_iff]
  constructor
  · rintro ⟨q₀, rfl | rfl, qf, hqf, hsteps⟩
    · exact Or.inl ((nrowjfaLvee_e0_iff w).mp ⟨qf, hqf, hsteps⟩)
    · exact Or.inr ((nrowjfaLvee_t0_iff w).mp ⟨qf, hqf, hsteps⟩)
  · rintro (h | h)
    · obtain ⟨qf, hqf, hsteps⟩ := (nrowjfaLvee_e0_iff w).mpr h
      exact ⟨.e0, Or.inl rfl, qf, hqf, hsteps⟩
    · obtain ⟨qf, hqf, hsteps⟩ := (nrowjfaLvee_t0_iff w).mpr h
      exact ⟨.t0, Or.inr rfl, qf, hqf, hsteps⟩

/-! ### `L_2 = {aⁿ bⁿ | n ≥ 0}`: `nr-DFAwtl` -/

/-- `L_2 = {aⁿ bⁿ | n ≥ 0}` (`main.tex:238`, `892`, `983`). -/
def langAnBn : Language Alpha2 :=
  {w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b}

/-- Membership in `langAnBn`. -/
theorem mem_langAnBn_iff (w : List Alpha2) :
    w ∈ langAnBn ↔ ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b := Iff.rfl

private inductive AnBnState : Type where
  | q0 | q1 | q2
deriving DecidableEq

private instance : Fintype AnBnState where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

private def nrDfaAnBn : NRNFAwtl Alpha2 AnBnState where
  tau
    | .q0 => ∅
    | .q1 => {.a}
    | .q2 => {.b}
  start := {.q0}
  step
    | .q0, .a => {.q1}
    | .q1, .b => {.q2}
    | _, _ => ∅
  endStep
    | .q0 => .accept
    | .q1 => .states ∅
    | .q2 => .states {.q0}
  step_eq_empty_of_mem_tau q ch h := by cases q <;> cases ch <;> simp_all

private theorem nrDfaAnBn_isDeterministic : nrDfaAnBn.IsDeterministic := by
  refine ⟨⟨.q0, rfl⟩, fun q ch => ?_, fun q S hend => ?_⟩
  · cases q <;> cases ch <;> simp [nrDfaAnBn]
  · cases q <;> simp only [nrDfaAnBn] at hend <;> cases hend <;> simp

private theorem nrDfaAnBn_q0_iff (w : List Alpha2) :
    nrDfaAnBn.Steps (.running [] .q0 w) .accept ↔
      ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b := by
  generalize hk : w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    cases w with
    | nil =>
      refine ⟨fun _ => ⟨0, rfl⟩, fun _ =>
        Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)⟩
    | cons x xs =>
      cases x with
      | b =>
        have h1 : nrDfaAnBn.Step (.running [] .q0 (.b :: xs)) .reject :=
          .rejectLetter (u := []) rfl (fun _ h => nomatch h) (by simp [nrDfaAnBn])
            (by simp [nrDfaAnBn])
        rw [nrDfaAnBn.steps_accept_iff_of_step nrDfaAnBn_isDeterministic h1]
        simp only [nrDfaAnBn.not_steps_reject_accept, false_iff, not_exists]
        intro n hn
        cases n with
        | zero => simp at hn
        | succ m => simp [List.replicate_succ] at hn
      | a =>
        have h1 : nrDfaAnBn.Step (.running [] .q0 (.a :: xs)) (.running [] .q1 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [nrDfaAnBn]) (by simp [nrDfaAnBn])
        rw [nrDfaAnBn.steps_accept_iff_of_step nrDfaAnBn_isDeterministic h1]
        rcases exists_split_or_all_mem (nrDfaAnBn.tau .q1) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
        · have h2 : nrDfaAnBn.Step (.running [] .q1 xs) .reject := .rejectEnd hall rfl
          rw [nrDfaAnBn.steps_accept_iff_of_step nrDfaAnBn_isDeterministic h2]
          simp only [nrDfaAnBn.not_steps_reject_accept, false_iff, not_exists]
          intro n hn
          cases n with
          | zero => simp at hn
          | succ m =>
            have hbm : Alpha2.b ∈ xs := by
              have hxs' : xs = List.replicate m .a ++ List.replicate (m + 1) .b := by
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hn
                exact hn.2
              rw [hxs']; simp
            have := hall .b hbm; simp [nrDfaAnBn] at this
        · have hd_eq : d = .b := by
            cases d with
            | b => rfl
            | a => exact absurd (by simp [nrDfaAnBn] : Alpha2.a ∈ nrDfaAnBn.tau .q1) hd
          subst hd_eq
          have hu_rep : u = List.replicate u.length .a := by
            apply List.eq_replicate_iff.mpr
            refine ⟨rfl, fun y hy => ?_⟩
            exact hu y hy
          have h2 : nrDfaAnBn.Step (.running [] .q1 xs) (.running ([] ++ u) .q2 v) :=
            .read hxs hu hd (by simp [nrDfaAnBn])
          rw [nrDfaAnBn.steps_accept_iff_of_step nrDfaAnBn_isDeterministic h2]
          rcases exists_split_or_all_mem (nrDfaAnBn.tau .q2) v with
            hallv | ⟨u', d', v', hv, hu', hd'⟩
          · have hv_rep : v = List.replicate v.length .b := by
              apply List.eq_replicate_iff.mpr
              refine ⟨rfl, fun y hy => ?_⟩
              exact hallv y hy
            have h3 : nrDfaAnBn.Step (.running ([] ++ u) .q2 v) (.running [] .q0 (u ++ v)) := by
              simpa using NRNFAwtl.Step.repeatEnd (A := nrDfaAnBn) (S := {.q0}) hallv rfl rfl
            rw [nrDfaAnBn.steps_accept_iff_of_step nrDfaAnBn_isDeterministic h3]
            have hlt : (u ++ v).length < k := by rw [← hk, List.length_cons, hxs]; simp; omega
            rw [ih _ hlt _ rfl]
            have hne1 : (Alpha2.b == Alpha2.a) = false := rfl
            have hne2 : (Alpha2.a == Alpha2.b) = false := rfl
            have hu_cnt : (u ++ v).count .a = u.length ∧ (u ++ v).count .b = v.length := by
              rw [hu_rep, hv_rep]
              exact ⟨by simp [List.count_append, List.count_replicate, hne1],
                by simp [List.count_append, List.count_replicate, hne2]⟩
            constructor
            · rintro ⟨m, hm⟩
              refine ⟨m + 1, ?_⟩
              have hlen : u.length = m ∧ v.length = m := by
                have hca : (u ++ v).count .a = m := by
                  rw [hm]; simp [List.count_append, List.count_replicate, hne1]
                have hcb : (u ++ v).count .b = m := by
                  rw [hm]; simp [List.count_append, List.count_replicate, hne2]
                omega
              rw [hxs, hu_rep, hv_rep, hlen.1, hlen.2, List.replicate_succ, List.replicate_succ]
              simp
            · rintro ⟨n, hn⟩
              cases n with
              | zero => simp at hn
              | succ m =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hn
                have hxs' : xs = List.replicate m .a ++ List.replicate (m + 1) .b := hn.2
                have hca : (u ++ v).count .a = m := by
                  have h1 := congrArg (List.count Alpha2.a) (hxs.symm.trans hxs')
                  simp only [List.count_append, List.count_cons, List.count_replicate,
                    beq_self_eq_true, hne1, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at h1 ⊢
                  exact h1
                have hcb : (u ++ v).count .b = m := by
                  have h1 := congrArg (List.count Alpha2.b) (hxs.symm.trans hxs')
                  simp only [List.count_append, List.count_cons, List.count_replicate,
                    beq_self_eq_true, hne2, ↓reduceIte, Bool.false_eq_true, Nat.zero_add] at h1 ⊢
                  omega
                have hulen : u.length = m := by omega
                have hvlen : v.length = m := by omega
                exact ⟨m, by rw [hu_rep, hv_rep, hulen, hvlen]⟩
          · have hd'_eq : d' = .a := by
              cases d' with
              | a => rfl
              | b => exact absurd (by simp [nrDfaAnBn] : Alpha2.b ∈ nrDfaAnBn.tau .q2) hd'
            subst hd'_eq
            have h3 : nrDfaAnBn.Step (.running ([] ++ u) .q2 v) .reject :=
              .rejectLetter hv hu' hd' (by simp [nrDfaAnBn])
            rw [nrDfaAnBn.steps_accept_iff_of_step nrDfaAnBn_isDeterministic h3]
            simp only [nrDfaAnBn.not_steps_reject_accept, false_iff, not_exists]
            intro n hn
            have hbad : ∃ p₁ p₂ p₃, Alpha2.a :: xs = p₁ ++ .b :: p₂ ++ .a :: p₃ :=
              ⟨.a :: u, u', v', by rw [hxs, hv]; simp [List.append_assoc]⟩
            rcases hbad with ⟨p₁, p₂, p₃, hp⟩
            rw [hn] at hp
            have hidx_b :
                (List.replicate n Alpha2.a ++ List.replicate n Alpha2.b)[p₁.length]? =
                  some Alpha2.b := by
              rw [hp]; simp
            have hidx_a :
                (List.replicate n Alpha2.a ++ List.replicate n Alpha2.b)[
                  p₁.length + p₂.length + 1]? = some Alpha2.a := by
              rw [hp]
              have hlen1 : (p₁ ++ .b :: p₂).length = p₁.length + p₂.length + 1 := by simp; omega
              rw [List.append_assoc, ← hlen1]
              simp
            have hle : n ≤ p₁.length := by
              by_contra hlt
              have hlt' : p₁.length < n := Nat.lt_of_not_ge hlt
              rw [List.getElem?_append_left (by simp [hlt']),
                List.getElem?_replicate_of_lt hlt'] at hidx_b
              cases hidx_b
            have hge : n ≤ p₁.length + p₂.length + 1 := by omega
            rw [List.getElem?_append_right (by simp [hge])] at hidx_a
            have hmem_a : Alpha2.a ∈ List.replicate n Alpha2.b := List.mem_of_getElem? hidx_a
            simp at hmem_a

/-- `L_2 = {aⁿ bⁿ | n ≥ 0}` is accepted by an `nr-DFAwtl`. -/
theorem isNRDFAwtlLang_langAnBn : IsNRDFAwtlLang langAnBn := by
  rw [isNRDFAwtlLang_iff]
  refine ⟨AnBnState, inferInstance, nrDfaAnBn, nrDfaAnBn_isDeterministic, ?_⟩
  ext w
  simp only [NRNFAwtl.mem_language_iff, nrDfaAnBn, Set.mem_singleton_iff, exists_eq_left,
    mem_langAnBn_iff]
  exact nrDfaAnBn_q0_iff w

/-! ### `ROWJFA` witness separating `ROWJFA` from `NFAwtl` -/

private inductive RowSepState : Type where
  | q0 | q1 | q2 | q3 | dead
deriving DecidableEq

private instance : Fintype RowSepState where
  elems := {.q0, .q1, .q2, .q3, .dead}
  complete x := by cases x <;> simp

private def rowjfaSep : NROWJFA Alpha2 RowSepState where
  start := {.q0}
  accept := {.q0, .q2}
  step
    | .q0, .a => {.q1}
    | .q0, .b => {.dead}
    | .q1, .b => {.q2}
    | .q2, .b => {.q3}
    | .q2, .a => {.dead}
    | .q3, .a => {.q0}
    | _, _ => ∅

/-- Language `L(rowjfaSep)` accepted by the 5-state `ROWJFA` witness. -/
def langRowSep : Language Alpha2 := rowjfaSep.language

private theorem rowjfaSep_isDeterministic : rowjfaSep.IsDeterministic := by
  refine ⟨⟨.q0, rfl⟩, fun q ch => ?_⟩
  cases q <;> cases ch <;> simp [rowjfaSep]

/-- `langRowSep` is accepted by a `ROWJFA`. -/
theorem isROWJFALang_langRowSep : IsROWJFALang langRowSep := by
  rw [isROWJFALang_iff]
  exact ⟨RowSepState, inferInstance, rowjfaSep, rowjfaSep_isDeterministic, rfl⟩

private theorem rowjfaSep_dead_not_steps (w : List Alpha2) (qf : RowSepState)
    (hqf : qf ∈ rowjfaSep.accept) : ¬ rowjfaSep.Steps (.dead, w) (qf, []) := by
  intro h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rcases hqf with h | h <;> cases h
  | head hs _ =>
    cases hs with
    | @jump _ _ _ _ _ ch _ _ hq' => cases ch <;> simp [rowjfaSep] at hq'

/-- Every `aⁿ bⁿ` belongs to `langRowSep`. -/
theorem anbn_mem_langRowSep (n : ℕ) :
    List.replicate n .a ++ List.replicate n .b ∈ langRowSep := by
  have hboth : ∀ m,
      (∃ qf ∈ rowjfaSep.accept,
        rowjfaSep.Steps (.q0, List.replicate m .a ++ List.replicate m .b) (qf, [])) ∧
      (∃ qf ∈ rowjfaSep.accept,
        rowjfaSep.Steps (.q2, List.replicate m .b ++ List.replicate m .a) (qf, [])) := by
    intro m
    induction m with
    | zero => exact ⟨⟨.q0, Or.inl rfl, .refl⟩, ⟨.q2, Or.inr rfl, .refl⟩⟩
    | succ m ih =>
      obtain ⟨⟨qf0, hqf0, hs0⟩, ⟨qf2, hqf2, hs2⟩⟩ := ih
      constructor
      · have h1 : rowjfaSep.Step (.q0, List.replicate (m + 1) .a ++ List.replicate (m + 1) .b)
            (.q1, List.replicate m .a ++ List.replicate (m + 1) .b) := by
          simpa [List.replicate_succ] using
            NROWJFA.Step.jump (J := rowjfaSep) (q := .q0) (q' := .q1) (x := []) (a := .a)
              (y := List.replicate m .a ++ List.replicate (m + 1) .b) rfl
              (fun _ h => nomatch h) (by simp [rowjfaSep])
        have h2 : rowjfaSep.Step (.q1, List.replicate m .a ++ List.replicate (m + 1) .b)
            (.q2, List.replicate m .b ++ List.replicate m .a) := by
          refine NROWJFA.Step.jump (J := rowjfaSep) (q := .q1) (q' := .q2)
            (x := List.replicate m Alpha2.a) (a := Alpha2.b) (y := List.replicate m Alpha2.b)
            (by rw [List.replicate_succ]) (fun c hc => ?_) (by simp [rowjfaSep])
          have hca : c = .a := List.eq_of_mem_replicate hc
          subst hca
          rw [rowjfaSep.mem_readable_iff]
          rintro ⟨q', hq'⟩; simp [rowjfaSep] at hq'
        exact ⟨qf2, hqf2, Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 hs2)⟩
      · have h1 : rowjfaSep.Step (.q2, List.replicate (m + 1) .b ++ List.replicate (m + 1) .a)
            (.q3, List.replicate m .b ++ List.replicate (m + 1) .a) := by
          simpa [List.replicate_succ] using
            NROWJFA.Step.jump (J := rowjfaSep) (q := .q2) (q' := .q3) (x := []) (a := .b)
              (y := List.replicate m .b ++ List.replicate (m + 1) .a) rfl
              (fun _ h => nomatch h) (by simp [rowjfaSep])
        have h2 : rowjfaSep.Step (.q3, List.replicate m .b ++ List.replicate (m + 1) .a)
            (.q0, List.replicate m .a ++ List.replicate m .b) := by
          refine NROWJFA.Step.jump (J := rowjfaSep) (q := .q3) (q' := .q0)
            (x := List.replicate m Alpha2.b) (a := Alpha2.a) (y := List.replicate m Alpha2.a)
            (by rw [List.replicate_succ]) (fun c hc => ?_) (by simp [rowjfaSep])
          have hcb : c = .b := List.eq_of_mem_replicate hc
          subst hcb
          rw [rowjfaSep.mem_readable_iff]
          rintro ⟨q', hq'⟩; simp [rowjfaSep] at hq'
        exact ⟨qf0, hqf0, Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 hs0)⟩
  obtain ⟨qf, hqf, hsteps⟩ := (hboth n).1
  rw [langRowSep, NROWJFA.mem_language_iff]
  exact ⟨.q0, rfl, qf, hqf, hsteps⟩

/-- Every word accepted by `rowjfaSep` has equal numbers of `a`'s and `b`'s. -/
theorem count_eq_of_mem_langRowSep {w : List Alpha2} (hw : w ∈ langRowSep) :
    w.count .a = w.count .b := by
  rw [langRowSep, NROWJFA.mem_language_iff] at hw
  obtain ⟨q₀, hq₀, qf, hqf, hsteps⟩ := hw
  have hq0 : q₀ = .q0 := hq₀
  subst hq0
  have hinv : ∀ c₁ c₂, rowjfaSep.Steps c₁ c₂ → c₂.1 ∈ rowjfaSep.accept → c₂.2 = [] →
      ((c₁.1 = .q0 → c₁.2.count .a = c₁.2.count .b) ∧
       (c₁.1 = .q1 → c₁.2.count .a + 1 = c₁.2.count .b) ∧
       (c₁.1 = .q2 → c₁.2.count .a = c₁.2.count .b) ∧
       (c₁.1 = .q3 → c₁.2.count .a = c₁.2.count .b + 1)) := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hacc hnil
      refine ⟨fun _ => (by rw [hnil]; rfl), fun h1 => ?_,
        fun _ => (by rw [hnil]; rfl), fun h1 => ?_⟩
      · rw [h1] at hacc; rcases hacc with h | h <;> cases h
      · rw [h1] at hacc; rcases hacc with h | h <;> cases h
    | @head x y hstep hrest ih =>
      intro hacc hnil
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih hacc hnil
      cases hstep with
      | @jump q q' w₀ u v ch hw _ hq' =>
        obtain ⟨hca, hcb⟩ := count_ab_of_jump hw
        refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
        · subst hq
          cases ch <;>
            simp only [rowjfaSep, Set.mem_singleton_iff] at hq'
          · subst hq'
            have hih := ih1 rfl; dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
          · subst hq'
            have hbad : rowjfaSep.Steps (.dead, v ++ u) (c₂.1, []) := hnil ▸ hrest
            exact absurd hbad (rowjfaSep_dead_not_steps _ _ hacc)
        · subst hq
          cases ch <;>
            simp only [rowjfaSep, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          subst hq'
          have hih := ih2 rfl; dsimp only at hih ⊢
          simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
        · subst hq
          cases ch <;>
            simp only [rowjfaSep, Set.mem_singleton_iff] at hq'
          · subst hq'
            have hbad : rowjfaSep.Steps (.dead, v ++ u) (c₂.1, []) := hnil ▸ hrest
            exact absurd hbad (rowjfaSep_dead_not_steps _ _ hacc)
          · subst hq'
            have hih := ih3 rfl; dsimp only at hih ⊢
            simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
        · subst hq
          cases ch <;>
            simp only [rowjfaSep, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          subst hq'
          have hih := ih0 rfl; dsimp only at hih ⊢
          simp only [↓reduceIte, reduceCtorEq] at hca hcb; omega
  exact (hinv _ _ hsteps hqf rfl).1 rfl

/-- No word `a^{n-x} b a^x b^{n-1}` (`1 ≤ x`) belongs to `langRowSep`. -/
theorem misplaced_notMem_langRowSep {n x : ℕ} (hx1 : 1 ≤ x) :
    List.replicate (n - x) .a ++ .b :: List.replicate x .a ++ List.replicate (n - 1) .b ∉
      langRowSep := by
  rw [langRowSep, NROWJFA.mem_language_iff]
  rintro ⟨q₀, hq₀, qf, hqf, hsteps⟩
  have hq0 : q₀ = .q0 := hq₀
  subst hq0
  have hq0_read : ∀ c : Alpha2, c ∈ rowjfaSep.readable .q0 := by
    intro c; rw [rowjfaSep.mem_readable_iff]
    cases c
    · exact ⟨.q1, rfl⟩
    · exact ⟨.dead, rfl⟩
  have hq2_read : ∀ c : Alpha2, c ∈ rowjfaSep.readable .q2 := by
    intro c; rw [rowjfaSep.mem_readable_iff]
    cases c
    · exact ⟨.dead, rfl⟩
    · exact ⟨.q3, rfl⟩
  by_cases hnx : n - x = 0
  · rw [hnx, List.replicate_zero, List.nil_append] at hsteps
    cases hsteps using Relation.ReflTransGen.head_induction_on with
    | head hs hr =>
      cases hs with
      | @jump _ q' _ u v ch hw hu hq' =>
        have hu0 : u = [] := by
          cases u with
          | nil => rfl
          | cons c _ => exact absurd (hq0_read c) (hu c List.mem_cons_self)
        subst hu0
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hq'd : q' = .dead := hq'
        subst hq'd
        exact rowjfaSep_dead_not_steps _ _ hqf hr
  · obtain ⟨k, hk⟩ : ∃ k, n - x = k + 1 := Nat.exists_eq_succ_of_ne_zero hnx
    rw [hk, List.replicate_succ, List.cons_append, List.cons_append] at hsteps
    cases hsteps using Relation.ReflTransGen.head_induction_on with
    | head hs1 hr1 =>
      cases hs1 with
      | @jump _ q1' _ u₁ v₁ ch₁ hw₁ hu₁ hq1' =>
        have hu10 : u₁ = [] := by
          cases u₁ with
          | nil => rfl
          | cons c _ => exact absurd (hq0_read c) (hu₁ c List.mem_cons_self)
        subst hu10
        simp only [List.nil_append, List.cons.injEq] at hw₁
        obtain ⟨rfl, rfl⟩ := hw₁
        have hq1_eq : q1' = .q1 := hq1'
        subst hq1_eq
        simp only [List.append_nil] at hr1
        rcases Relation.ReflTransGen.cases_head hr1 with heq | ⟨_, hs2, hr2⟩
        · have hlen := congrArg (fun p : RowSepState × List Alpha2 => p.2.length) heq
          simp at hlen
        · cases hs2 with
          | @jump _ q2' _ u₂ v₂ ch₂ hw₂ hu₂ hq2' =>
            have hch2 : ch₂ = .b := by cases ch₂ <;> simp [rowjfaSep] at hq2' ⊢
            subst hch2
            have hq2_eq : q2' = .q2 := hq2'
            subst hq2_eq
            have hu2_all_a : ∀ c ∈ u₂, c = .a := by
              intro c hc
              cases c with
              | a => rfl
              | b => exact absurd ((rowjfaSep.mem_readable_iff .q1 .b).mpr ⟨.q2, rfl⟩) (hu₂ .b hc)
            have hsplit := split_translucent_unique (τ := {.a})
              (show List.replicate k .a ++
                    .b :: (List.replicate x .a ++ List.replicate (n - 1) .b) =
                    u₂ ++ .b :: v₂ by simpa [List.append_assoc] using hw₂)
              (fun c hc => List.eq_of_mem_replicate hc) (by simp)
              (fun c hc => hu2_all_a c hc) (by simp)
            obtain ⟨rfl, _, rfl⟩ := hsplit
            obtain ⟨x', hx'⟩ : ∃ x', x = x' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
            rw [hx', List.replicate_succ, List.cons_append, List.cons_append] at hr2
            rcases Relation.ReflTransGen.cases_head hr2 with heq3 | ⟨_, hs3, hr3⟩
            · have hlen := congrArg (fun p : RowSepState × List Alpha2 => p.2.length) heq3
              simp at hlen
            · cases hs3 with
              | @jump _ q3' _ u₃ v₃ ch₃ hw₃ hu₃ hq3' =>
                have hu30 : u₃ = [] := by
                  cases u₃ with
                  | nil => rfl
                  | cons c _ => exact absurd (hq2_read c) (hu₃ c List.mem_cons_self)
                subst hu30
                simp only [List.nil_append, List.cons.injEq] at hw₃
                obtain ⟨rfl, rfl⟩ := hw₃
                have hq3_eq : q3' = .dead := hq3'
                subst hq3_eq
                exact rowjfaSep_dead_not_steps _ _ hqf hr3

/-! ### `DFAwtl` witness on `{a, b, c}` separating `DFAwtl` from `NROWJFA` -/

private inductive DfaSepState : Type where
  | q0 | q1 | q2
deriving DecidableEq

private instance : Fintype DfaSepState where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

private def dfaSep : NFAwtl Alpha3 DfaSepState where
  tau
    | .q0 => ∅
    | .q1 => {.a, .b}
    | .q2 => ∅
  start := {.q0}
  accept := {.q0, .q2}
  step
    | .q0, .a => {.q1}
    | .q0, .b => {.q2}
    | .q1, .c => {.q0}
    | .q2, .b => {.q2}
    | _, _ => ∅
  step_eq_empty_of_mem_tau q ch h := by cases q <;> cases ch <;> simp_all

/-- Language `L(dfaSep)` accepted by the 3-state `DFAwtl` witness. -/
def langDfaSep : Language Alpha3 := dfaSep.language

private theorem dfaSep_isDeterministic : dfaSep.IsDeterministic := by
  refine ⟨⟨.q0, rfl⟩, fun q ch => ?_⟩
  cases q <;> cases ch <;> simp [dfaSep]

/-- `langDfaSep` is accepted by a `DFAwtl`. -/
theorem isDFAwtlLang_langDfaSep : IsDFAwtlLang langDfaSep := by
  rw [isDFAwtlLang_iff]
  exact ⟨DfaSepState, inferInstance, dfaSep, dfaSep_isDeterministic, rfl⟩

/-- `aᵐ b cᵐ ∈ langDfaSep` for every `m : ℕ`. -/
theorem ambcm_mem_langDfaSep (m : ℕ) :
    List.replicate m .a ++ .b :: List.replicate m .c ∈ langDfaSep := by
  rw [langDfaSep, NFAwtl.mem_language_iff]
  refine ⟨.q0, rfl, ?_⟩
  induction m with
  | zero =>
    have h1 : dfaSep.Step (.running .q0 [.b]) (.running .q2 []) :=
      .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaSep]) (by simp [dfaSep])
    have h2 : dfaSep.Step (.running .q2 []) .accept :=
      .accept (fun _ h => nomatch h) (Or.inr rfl)
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
  | succ m ih =>
    have h1 : dfaSep.Step
        (.running .q0 (List.replicate (m + 1) .a ++ .b :: List.replicate (m + 1) .c))
        (.running .q1 (List.replicate m .a ++ .b :: List.replicate (m + 1) .c)) := by
      simpa [List.replicate_succ] using
        NFAwtl.Step.read (A := dfaSep) (q := .q0) (q' := .q1) (u := []) (a := .a)
          (v := List.replicate m .a ++ .b :: List.replicate (m + 1) .c) rfl
          (fun _ h => nomatch h) (by simp [dfaSep]) (by simp [dfaSep])
    have h2 : dfaSep.Step
        (.running .q1 (List.replicate m .a ++ .b :: List.replicate (m + 1) .c))
        (.running .q0 (List.replicate m .a ++ .b :: List.replicate m .c)) := by
      have h2' : dfaSep.Step
          (.running .q1 (List.replicate m .a ++ .b :: List.replicate (m + 1) .c))
          (.running .q0 ((List.replicate m .a ++ [.b]) ++ List.replicate m .c)) := by
        refine NFAwtl.Step.read (A := dfaSep) (q := .q1) (q' := .q0)
          (u := List.replicate m Alpha3.a ++ [Alpha3.b]) (a := Alpha3.c)
          (v := List.replicate m Alpha3.c)
          (by simp [List.replicate_succ, List.append_assoc]) (fun x hx => ?_)
          (by simp [dfaSep]) (by simp [dfaSep])
        rcases List.mem_append.mp hx with hxa | hxb
        · rw [List.eq_of_mem_replicate hxa]; simp [dfaSep]
        · rw [List.mem_singleton] at hxb; subst hxb; simp [dfaSep]
      simpa [List.append_assoc] using h2'
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 ih)

/-- Every word in `langDfaSep` has `|w|_a = |w|_c` and never contains an `a` after a `b`. -/
theorem props_of_mem_langDfaSep {w : List Alpha3} (hw : w ∈ langDfaSep) :
    w.count .a = w.count .c ∧ ∀ p₁ p₂ p₃, w ≠ p₁ ++ .b :: p₂ ++ .a :: p₃ := by
  rw [langDfaSep, NFAwtl.mem_language_iff] at hw
  obtain ⟨q₀, hq₀, hsteps⟩ := hw
  have hq0 : q₀ = .q0 := hq₀
  subst hq0
  have hinv : ∀ c₁ c₂, dfaSep.Steps c₁ c₂ → c₂ = .accept →
      ∀ q u, c₁ = .running q u →
        ((q = .q0 → u.count .a = u.count .c ∧ ∀ p₁ p₂ p₃, u ≠ p₁ ++ .b :: p₂ ++ .a :: p₃) ∧
         (q = .q1 → u.count .a + 1 = u.count .c ∧ ∀ p₁ p₂ p₃, u ≠ p₁ ++ .b :: p₂ ++ .a :: p₃) ∧
         (q = .q2 → ∀ x ∈ u, x = .b)) := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro h2 _ _ h1; rw [h1] at h2; cases h2
    | @head a b hstep hrest ih =>
      intro h2 q u haeq; subst haeq
      cases hstep with
      | @read _ q' _ x y ch hu hx hnot hq' =>
        obtain ⟨ih0, ih1, ih2⟩ := ih h2 q' (x ++ y) rfl
        have hca : u.count .a = (x ++ y).count .a + (if ch = .a then 1 else 0) := by
          rw [hu]; cases ch <;> simp [List.count_append]
          omega
        have hcc : u.count .c = (x ++ y).count .c + (if ch = .c then 1 else 0) := by
          rw [hu]; cases ch <;> simp [List.count_append]
          omega
        have hnobad_cons : ∀ (ch' : Alpha3) (ys : List Alpha3),
            (∀ p₁ p₂ p₃, ys ≠ p₁ ++ .b :: p₂ ++ .a :: p₃) → ch' ≠ .b →
            ∀ p₁ p₂ p₃, ch' :: ys ≠ p₁ ++ .b :: p₂ ++ .a :: p₃ := by
          intro ch' ys hys hcne p₁ p₂ p₃ heq
          cases p₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact hcne heq.1
          | cons d p₁' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact hys p₁' p₂ p₃ heq.2
        have hnobad_ins_c : ∀ (p₁ p₂ p₃ : List Alpha3),
            (∀ q₁ q₂ q₃, x ++ y ≠ q₁ ++ .b :: q₂ ++ .a :: q₃) →
            x ++ .c :: y ≠ p₁ ++ .b :: p₂ ++ .a :: p₃ := by
          intro p₁ p₂ p₃ hxy heq
          have hdel : ∀ (l₁ l₂ : List Alpha3),
              (∃ q₁ q₂ q₃, l₁ ++ .c :: l₂ = q₁ ++ .b :: q₂ ++ .a :: q₃) →
              ∃ q₁ q₂ q₃, l₁ ++ l₂ = q₁ ++ .b :: q₂ ++ .a :: q₃ := by
            intro l₁ l₂ ⟨q₁, q₂, q₃, hl⟩
            induction l₁ generalizing q₁ q₂ q₃ with
            | nil =>
              cases q₁ with
              | nil => simp at hl
              | cons d q₁' =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
                exact ⟨q₁', q₂, q₃, hl.2⟩
            | cons d l₁' ih₁ =>
              cases q₁ with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
                obtain ⟨rfl, hl2⟩ := hl
                have ham : Alpha3.a ∈ l₁' ++ l₂ := by
                  have h1 : Alpha3.a ∈ l₁' ++ .c :: l₂ := by rw [hl2]; simp
                  simp only [List.mem_append, List.mem_cons] at h1 ⊢
                  rcases h1 with h | h | h
                  · exact Or.inl h
                  · cases h
                  · exact Or.inr h
                obtain ⟨r₂, r₃, hr⟩ := List.append_of_mem ham
                exact ⟨[], r₂, r₃, by simp [hr]⟩
              | cons e q₁' =>
                simp only [List.cons_append, List.cons.injEq] at hl
                obtain ⟨rfl, hl2⟩ := hl
                obtain ⟨r₁, r₂, r₃, hr⟩ := ih₁ q₁' q₂ q₃ hl2
                exact ⟨d :: r₁, r₂, r₃, by simp [hr]⟩
          obtain ⟨q₁, q₂, q₃, hq⟩ := hdel x y ⟨p₁, p₂, p₃, heq⟩
          exact hxy q₁ q₂ q₃ hq
        refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
        · subst hq
          have hx0 : x = [] := by
            cases x with
            | nil => rfl
            | cons d _ => exact (hx d List.mem_cons_self).elim
          subst hx0
          simp only [List.nil_append] at hu hca hcc ih0 ih1 ih2
          cases ch <;>
            simp only [dfaSep, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          · subst hq'
            obtain ⟨hcnt, hnb⟩ := ih1 rfl
            refine ⟨by simp only [↓reduceIte, reduceCtorEq] at hca hcc; omega, ?_⟩
            rw [hu]
            exact hnobad_cons .a y hnb (by decide)
          · subst hq'
            have hallb := ih2 rfl
            have hy_a : y.count .a = 0 := List.count_eq_zero.mpr fun hm => by
              have := hallb .a hm; cases this
            have hy_c : y.count .c = 0 := List.count_eq_zero.mpr fun hm => by
              have := hallb .c hm; cases this
            refine ⟨by rw [hu]; simp [hy_a, hy_c], ?_⟩
            intro p₁ p₂ p₃ heq
            have ham : Alpha3.a ∈ u := by rw [heq]; simp
            rw [hu] at ham
            rcases List.mem_cons.mp ham with h | h
            · cases h
            · have := hallb .a h; cases this
        · subst hq
          cases ch <;>
            simp only [dfaSep, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          subst hq'
          obtain ⟨hcnt, hnb⟩ := ih0 rfl
          refine ⟨by simp only [↓reduceIte, reduceCtorEq] at hca hcc; omega, ?_⟩
          rw [hu]
          intro p₁ p₂ p₃ heq
          exact hnobad_ins_c p₁ p₂ p₃ hnb heq
        · subst hq
          have hx0 : x = [] := by
            cases x with
            | nil => rfl
            | cons d _ => exact (hx d List.mem_cons_self).elim
          subst hx0
          cases ch <;>
            simp only [dfaSep, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          subst hq'
          have hallb := ih2 rfl
          intro z hz
          rw [hu] at hz
          rcases List.mem_cons.mp hz with rfl | hzy
          · rfl
          · exact hallb z (by simpa using hzy)
      | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hrest) dfaSep.not_steps_reject_accept
      | accept hw hf =>
        refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
        · subst hq
          have hu0 : u = [] := by
            cases u with
            | nil => rfl
            | cons d _ => exact (hw d List.mem_cons_self).elim
          subst hu0
          exact ⟨rfl, fun p₁ p₂ p₃ h => by cases p₁ <;> simp at h⟩
        · subst hq; rcases hf with h | h <;> cases h
        · subst hq
          intro z hz; exact (hw z hz).elim
      | rejectEnd _ _ => exact absurd (h2 ▸ hrest) dfaSep.not_steps_reject_accept
  exact (hinv _ _ hsteps rfl .q0 w rfl).1 rfl

end Papers.arxiv_2409_06975

end
