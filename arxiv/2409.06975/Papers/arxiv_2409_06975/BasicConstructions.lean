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

public import Papers.arxiv_2409_06975.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Count

/-!
# Basic Constructions, Example `A_{∨,c}`, and Section 1–2 Simulations

This module formalizes Proposition `PropNFAinRNFA`, Example `ExLveec`, Theorem `ThmNrNFAwtl`,
and Lemma `LemRDFAinnrDFA` from František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

## Main definitions

* `Papers.arxiv_2409_06975.Alpha2`, `Papers.arxiv_2409_06975.Alpha3`: two- and
  three-letter alphabets `{a, b}` and `{a, b, c}`.
* `Papers.arxiv_2409_06975.exRDFAwtl`, `Papers.arxiv_2409_06975.langLveec`
  (Example `ExLveec`): the 8-state `RDFAwtl` `A_{∨,c}` and its language `L_{∨,c}`.

## Main results

* `isDFAwtlLang_subset_isRDFAwtlLang`, `isNFAwtlLang_subset_isRNFAwtlLang`
  (Proposition `PropNFAinRNFA`).
* `exRDFAwtl_language`, `exRDFAwtl_accepts_aabbcba`, `exRDFAwtl_accepts_bbaabb`
  (Example `ExLveec`).
* `NRNRNFAwtl.toNFA_accepts`, `NRNRNFAwtl.toDFA_accepts`, `isNRNRNFAwtlLang_iff_isRegular`,
  `isNRNRDFAwtlLang_iff_isRegular` (Theorem `ThmNrNFAwtl`).
* `RNFAwtl.toNRNFAwtl_language`, `RNFAwtl.toNRNFAwtl_isDeterministic` (Lemma `LemRDFAinnrDFA`).
-/

public section

namespace Papers.arxiv_2409_06975

universe u v

/-! ### Standard small alphabets `{a, b}` and `{a, b, c}` -/

/-- Two-letter alphabet `{a, b}` used in separation and closure witnesses. -/
inductive Alpha2 : Type where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
deriving DecidableEq

instance : Fintype Alpha2 where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- Three-letter alphabet `{a, b, c}` used in `ExLveec`, `LemLveec`, and `LemLc`. -/
inductive Alpha3 : Type where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
deriving DecidableEq

instance : Fintype Alpha3 where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-! ### Proposition 3 (`PropNFAinRNFA`): `L(DFAwtl) ⊆ L(RDFAwtl)` and `L(NFAwtl) ⊆ L(RNFAwtl)` -/

namespace NFAwtl

variable {α : Type u} {Q : Type v}

/-- Embed an `NFAwtl` as an `RNFAwtl` by setting `δ'(q, ◁) = Accept` for `q ∈ F` and `∅`
otherwise (Proposition `PropNFAinRNFA`). -/
noncomputable def toRNFAwtl (A : NFAwtl α Q) : RNFAwtl α Q where
  tau := A.tau
  start := A.start
  step := A.step
  endStep q := by
    classical
    exact if q ∈ A.accept then .accept else .states ∅
  step_eq_empty_of_mem_tau := A.step_eq_empty_of_mem_tau

/-- The single-step relations of `A` and `A.toRNFAwtl` coincide identically. -/
theorem toRNFAwtl_step_iff (A : NFAwtl α Q) (c₁ c₂ : Config α Q) :
    A.toRNFAwtl.Step c₁ c₂ ↔ A.Step c₁ c₂ := by
  classical
  constructor
  · intro h
    cases h with
    | read hw hu ha hq' => exact .read hw hu ha hq'
    | rejectLetter hw hu ha hstep => exact .rejectLetter hw hu ha hstep
    | accept hw hend =>
      simp only [toRNFAwtl] at hend
      split_ifs at hend with hf
      · exact .accept hw hf
    | rejectEnd hw hend =>
      simp only [toRNFAwtl] at hend
      split_ifs at hend with hf
      · exact .rejectEnd hw hf
    | repeatEnd _ hend hq' =>
      simp only [toRNFAwtl] at hend
      split_ifs at hend with hf
      · cases hend; exact hq'.elim
  · intro h
    cases h with
    | read hw hu ha hq' => exact .read hw hu ha hq'
    | rejectLetter hw hu ha hstep => exact .rejectLetter hw hu ha hstep
    | accept hw hf => exact .accept hw (by simp [toRNFAwtl, hf])
    | rejectEnd hw hf => exact .rejectEnd hw (by simp [toRNFAwtl, hf])

/-- `A.toRNFAwtl` accepts the exact same language as `A`. -/
theorem toRNFAwtl_language (A : NFAwtl α Q) : A.toRNFAwtl.language = A.language := by
  have hsteps : ∀ c₁ c₂, A.toRNFAwtl.Steps c₁ c₂ ↔ A.Steps c₁ c₂ := by
    intro c₁ c₂
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((A.toRNFAwtl_step_iff _ _).mp hs)
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((A.toRNFAwtl_step_iff _ _).mpr hs)
  ext w
  simp only [RNFAwtl.mem_language_iff, NFAwtl.mem_language_iff, toRNFAwtl]
  exact exists_congr fun q₀ => and_congr_right fun _ => hsteps (.running q₀ w) .accept

/-- `toRNFAwtl` preserves determinism. -/
theorem toRNFAwtl_isDeterministic {A : NFAwtl α Q} (hdet : A.IsDeterministic) :
    A.toRNFAwtl.IsDeterministic := by
  classical
  refine ⟨hdet.start_singleton, hdet.step_subsingleton, fun q S hend => ?_⟩
  simp only [toRNFAwtl] at hend
  split_ifs at hend with hf
  · cases hend; exact Set.subsingleton_empty

end NFAwtl

/-- Proposition `PropNFAinRNFA` (part 1): `L(DFAwtl) ⊆ L(RDFAwtl)`. -/
theorem isDFAwtlLang_subset_isRDFAwtlLang {α : Type u} {L : Language α}
    (h : IsDFAwtlLang L) : IsRDFAwtlLang L := by
  rw [isDFAwtlLang_iff] at h
  rw [isRDFAwtlLang_iff]
  obtain ⟨Q, _, A, hdet, rfl⟩ := h
  exact ⟨Q, inferInstance, A.toRNFAwtl, A.toRNFAwtl_isDeterministic hdet, A.toRNFAwtl_language⟩

/-- Proposition `PropNFAinRNFA` (part 2): `L(NFAwtl) ⊆ L(RNFAwtl)`. -/
theorem isNFAwtlLang_subset_isRNFAwtlLang {α : Type u} {L : Language α}
    (h : IsNFAwtlLang L) : IsRNFAwtlLang L := by
  rw [isNFAwtlLang_iff] at h
  rw [isRNFAwtlLang_iff]
  obtain ⟨Q, _, A, rfl⟩ := h
  exact ⟨Q, inferInstance, A.toRNFAwtl, A.toRNFAwtl_language⟩

/-! ### Example 4 (`ExLveec`): The RDFAwtl `A_{∨,c}` and language `L_{∨,c}` -/

/-- The language
`L_{∨,c} = {w ∈ {a,b,c}* | |w|_c = 1 ∧ |w|_a = |w|_b} ∪ {w ∈ {a,b}* | 2|w|_a = |w|_b}`
from Example `ExLveec` (`main.tex:472-473`). -/
def langLveec : Language Alpha3 :=
  {w | (w.count .c = 1 ∧ w.count .a = w.count .b) ∨
       (w.count .c = 0 ∧ 2 * w.count .a = w.count .b)}

/-- Membership in `langLveec`. -/
theorem mem_langLveec_iff (w : List Alpha3) :
    w ∈ langLveec ↔
      (w.count .c = 1 ∧ w.count .a = w.count .b) ∨
      (w.count .c = 0 ∧ 2 * w.count .a = w.count .b) := Iff.rfl

/-- State set `{q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇}` of the RDFAwtl `A_{∨,c}` (Example `ExLveec`). -/
inductive ExLveecState : Type where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7
deriving DecidableEq

instance : Fintype ExLveecState where
  elems := {.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7}
  complete x := by cases x <;> simp

/-- The 8-state RDFAwtl `A_{∨,c}` from Example `ExLveec` (`main.tex:415-437`). -/
def exRDFAwtl : RNFAwtl Alpha3 ExLveecState where
  tau
    | .q0 => {.a, .b}
    | .q1 => ∅
    | .q2 => {.a}
    | .q3 => {.b}
    | .q4 => ∅
    | .q5 => {.a}
    | .q6 => {.a}
    | .q7 => {.b}
  start := {.q0}
  step
    | .q0, .c => {.q1}
    | .q1, .a => {.q2}
    | .q1, .b => {.q3}
    | .q2, .b => {.q1}
    | .q3, .a => {.q1}
    | .q4, .a => {.q5}
    | .q4, .b => {.q7}
    | .q5, .b => {.q6}
    | .q6, .b => {.q4}
    | .q7, .a => {.q6}
    | _, _ => ∅
  endStep
    | .q0 => .states {.q4}
    | .q1 => .accept
    | .q4 => .accept
    | _ => .states ∅
  step_eq_empty_of_mem_tau q ch ha := by
    cases q <;> cases ch <;> simp_all

/-- `A_{∨,c}` is deterministic (an `RDFAwtl`). -/
theorem exRDFAwtl_isDeterministic : exRDFAwtl.IsDeterministic := by
  refine ⟨⟨.q0, rfl⟩, fun q ch => ?_, fun q S hend => ?_⟩
  · cases q <;> cases ch <;> simp [exRDFAwtl]
  · cases q <;> simp only [exRDFAwtl] at hend <;> cases hend <;> simp

private theorem exRDFAwtl_not_accept_of_mem_c {q : ExLveecState}
    (hq : q ≠ .q0) {w : List Alpha3} (hc : Alpha3.c ∈ w) :
    ¬ exRDFAwtl.Steps (.running q w) .accept := by
  intro h
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing q w with
  | ind n ih =>
    cases h using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      cases hstep with
      | @read _ q' _ u v ch hw _ _ hq' =>
        have hq'0 : q' ≠ .q0 := by
          cases q <;> cases ch <;>
            simp only [exRDFAwtl, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq' <;>
            (subst hq'; decide)
        have ha_ne_c : ch ≠ .c := by
          intro hce; subst hce
          cases q <;> simp [exRDFAwtl] at hq'
          exact hq rfl
        have hc' : Alpha3.c ∈ u ++ v := by
          rw [hw] at hc
          simp only [List.mem_append, List.mem_cons] at hc ⊢
          rcases hc with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd rfl ha_ne_c
          · exact Or.inr h2
        have hlen : (u ++ v).length < n := by
          rw [← hn, hw]; simp
        exact ih _ hlen hq'0 hc' hrest rfl
      | rejectLetter _ _ _ _ => exact exRDFAwtl.not_steps_reject_accept hrest
      | accept hw _ =>
        have hctau : Alpha3.c ∈ exRDFAwtl.tau q := hw .c hc
        cases q <;> simp [exRDFAwtl] at hctau
      | rejectEnd _ _ => exact exRDFAwtl.not_steps_reject_accept hrest
      | repeatEnd hw _ _ =>
        have hctau : Alpha3.c ∈ exRDFAwtl.tau q := hw .c hc
        cases q <;> simp [exRDFAwtl] at hctau

private theorem exRDFAwtl_step_del_b {q q' : ExLveecState}
    (htau : exRDFAwtl.tau q = {.a}) (hstep : exRDFAwtl.step q .b = {q'})
    (hend : exRDFAwtl.endStep q = .states ∅) {w : List Alpha3} (hc : w.count .c = 0) :
    (w.count .b = 0 → exRDFAwtl.Step (.running q w) .reject) ∧
    (0 < w.count .b → ∃ w', exRDFAwtl.Step (.running q w) (.running q' w') ∧
      w'.length + 1 = w.length ∧ w'.count .c = 0 ∧
      w'.count .a = w.count .a ∧ w'.count .b + 1 = w.count .b) := by
  constructor
  · intro hb0
    have hall : ∀ y ∈ w, y ∈ exRDFAwtl.tau q := by
      intro y hy
      have hne_c : y ≠ .c := fun h => by
        subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
      have hne_b : y ≠ .b := fun h => by
        subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
      cases y <;> simp_all
    exact .rejectEnd hall hend
  · intro hbpos
    have hbm : Alpha3.b ∈ w := List.count_pos_iff.mp hbpos
    rcases exists_split_or_all_mem (exRDFAwtl.tau q) w with hall | ⟨u, d, v, hw, hu, hd⟩
    · exact absurd (hall .b hbm) (by simp [htau])
    · have hd_eq : d = .b := by
        have hdm : d ∈ w := by rw [hw]; simp
        have hne_c : d ≠ .c := fun h => by
          subst h; exact absurd (List.count_pos_iff.mpr hdm) (by omega)
        cases d <;> simp_all
      subst hd_eq
      refine ⟨u ++ v, .read hw hu hd (by simp [hstep]), ?_, ?_, ?_, ?_⟩
      · rw [hw]; simp; omega
      · have : w.count .c = u.count .c + v.count .c := by
          rw [hw]; simp [List.count_append]
        rw [List.count_append]; omega
      · rw [hw]; simp [List.count_append]
      · rw [hw]; simp [List.count_append]; omega

private theorem exRDFAwtl_q1_iff {w : List Alpha3} (hc : w.count .c = 0) :
    exRDFAwtl.Steps (.running .q1 w) .accept ↔ w.count .a = w.count .b := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      simp only [List.count_nil, iff_true]
      exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)
    | cons x xs =>
      have hx_ne_c : x ≠ .c := fun h => by subst h; simp at hc
      have hxs_c : xs.count .c = 0 := by
        rw [List.count_cons] at hc; omega
      cases x with
      | c => exact absurd rfl hx_ne_c
      | a =>
        have h1 : exRDFAwtl.Step (.running .q1 (.a :: xs)) (.running .q2 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [exRDFAwtl]) (by simp [exRDFAwtl])
        rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h1]
        have hq2 := exRDFAwtl_step_del_b (q := .q2) (q' := .q1) rfl rfl rfl hxs_c
        by_cases hb0 : xs.count .b = 0
        · rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic (hq2.1 hb0)]
          simp [exRDFAwtl.not_steps_reject_accept, hb0]
        · obtain ⟨w', h2, hlen', hc', ha', hb'⟩ := hq2.2 (Nat.pos_of_ne_zero hb0)
          rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h2]
          have hlt : w'.length < n := by rw [← hn, List.length_cons]; omega
          rw [ih _ hlt hc' rfl]
          simp only [List.count_cons]
          have h1' : (Alpha3.a == Alpha3.a) = true := rfl
          have h2' : (Alpha3.a == Alpha3.b) = false := rfl
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
          omega
      | b =>
        have h1 : exRDFAwtl.Step (.running .q1 (.b :: xs)) (.running .q3 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [exRDFAwtl]) (by simp [exRDFAwtl])
        rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h1]
        by_cases ha0 : xs.count .a = 0
        · have hall : ∀ y ∈ xs, y ∈ exRDFAwtl.tau .q3 := by
            intro y hy
            have hne_c : y ≠ .c := fun h => by
              subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
            have hne_a : y ≠ .a := fun h => by
              subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
            cases y <;> simp_all [exRDFAwtl]
          have h2 : exRDFAwtl.Step (.running .q3 xs) .reject := .rejectEnd hall rfl
          rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h2]
          simp [exRDFAwtl.not_steps_reject_accept, ha0]
        · have ham : Alpha3.a ∈ xs := List.count_pos_iff.mp (Nat.pos_of_ne_zero ha0)
          rcases exists_split_or_all_mem (exRDFAwtl.tau .q3) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
          · exact absurd (hall .a ham) (by simp [exRDFAwtl])
          · have hd_eq : d = .a := by
              have hdm : d ∈ xs := by rw [hxs]; simp
              have hne_c : d ≠ .c := fun h => by
                subst h; exact absurd (List.count_pos_iff.mpr hdm) (by omega)
              cases d <;> simp_all [exRDFAwtl]
            subst hd_eq
            have h2 : exRDFAwtl.Step (.running .q3 xs) (.running .q1 (u ++ v)) :=
              .read hxs hu hd (by simp [exRDFAwtl])
            rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h2]
            have huv_c : (u ++ v).count .c = 0 := by
              have : xs.count .c = u.count .c + v.count .c := by
                rw [hxs]; simp [List.count_append]
              rw [List.count_append]; omega
            have hlt : (u ++ v).length < n := by
              rw [← hn, List.length_cons, hxs]; simp; omega
            rw [ih _ hlt huv_c rfl]
            have ha_eq : (Alpha3.b :: xs).count .a = (u ++ v).count .a + 1 := by
              rw [List.count_cons, hxs, List.count_append, List.count_cons, List.count_append]
              simp; omega
            have hb_eq : (Alpha3.b :: xs).count .b = (u ++ v).count .b + 1 := by
              rw [List.count_cons, hxs, List.count_append, List.count_cons, List.count_append]
              simp
            omega

private theorem exRDFAwtl_q4_iff {w : List Alpha3} (hc : w.count .c = 0) :
    exRDFAwtl.Steps (.running .q4 w) .accept ↔ 2 * w.count .a = w.count .b := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      simp only [List.count_nil, mul_zero, iff_true]
      exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) rfl)
    | cons x xs =>
      have hx_ne_c : x ≠ .c := fun h => by subst h; simp at hc
      have hxs_c : xs.count .c = 0 := by
        rw [List.count_cons] at hc; omega
      cases x with
      | c => exact absurd rfl hx_ne_c
      | a =>
        have h1 : exRDFAwtl.Step (.running .q4 (.a :: xs)) (.running .q5 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [exRDFAwtl]) (by simp [exRDFAwtl])
        rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h1]
        have hq5 := exRDFAwtl_step_del_b (q := .q5) (q' := .q6) rfl rfl rfl hxs_c
        by_cases hb1 : xs.count .b = 0
        · rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic (hq5.1 hb1)]
          simp [exRDFAwtl.not_steps_reject_accept, hb1]
        · obtain ⟨w₁, h2, hlen₁, hc₁, ha₁, hb₁⟩ := hq5.2 (Nat.pos_of_ne_zero hb1)
          rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h2]
          have hq6 := exRDFAwtl_step_del_b (q := .q6) (q' := .q4) rfl rfl rfl hc₁
          by_cases hb2 : w₁.count .b = 0
          · rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic (hq6.1 hb2)]
            simp only [exRDFAwtl.not_steps_reject_accept, false_iff, List.count_cons]
            have h1' : (Alpha3.a == Alpha3.a) = true := rfl
            have h2' : (Alpha3.a == Alpha3.b) = false := rfl
            simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
            omega
          · obtain ⟨w₂, h3, hlen₂, hc₂, ha₂, hb₂⟩ := hq6.2 (Nat.pos_of_ne_zero hb2)
            rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h3]
            have hlt : w₂.length < n := by rw [← hn, List.length_cons]; omega
            rw [ih _ hlt hc₂ rfl]
            simp only [List.count_cons]
            have h1' : (Alpha3.a == Alpha3.a) = true := rfl
            have h2' : (Alpha3.a == Alpha3.b) = false := rfl
            simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
            omega
      | b =>
        have h1 : exRDFAwtl.Step (.running .q4 (.b :: xs)) (.running .q7 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [exRDFAwtl]) (by simp [exRDFAwtl])
        rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h1]
        by_cases ha0 : xs.count .a = 0
        · have hall : ∀ y ∈ xs, y ∈ exRDFAwtl.tau .q7 := by
            intro y hy
            have hne_c : y ≠ .c := fun h => by
              subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
            have hne_a : y ≠ .a := fun h => by
              subst h; exact absurd (List.count_pos_iff.mpr hy) (by omega)
            cases y <;> simp_all [exRDFAwtl]
          have h2 : exRDFAwtl.Step (.running .q7 xs) .reject := .rejectEnd hall rfl
          rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h2]
          simp [exRDFAwtl.not_steps_reject_accept, ha0]
        · have ham : Alpha3.a ∈ xs := List.count_pos_iff.mp (Nat.pos_of_ne_zero ha0)
          rcases exists_split_or_all_mem (exRDFAwtl.tau .q7) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
          · exact absurd (hall .a ham) (by simp [exRDFAwtl])
          · have hd_eq : d = .a := by
              have hdm : d ∈ xs := by rw [hxs]; simp
              have hne_c : d ≠ .c := fun h => by
                subst h; exact absurd (List.count_pos_iff.mpr hdm) (by omega)
              cases d <;> simp_all [exRDFAwtl]
            subst hd_eq
            have h2 : exRDFAwtl.Step (.running .q7 xs) (.running .q6 (u ++ v)) :=
              .read hxs hu hd (by simp [exRDFAwtl])
            rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h2]
            have huv_c : (u ++ v).count .c = 0 := by
              have : xs.count .c = u.count .c + v.count .c := by
                rw [hxs]; simp [List.count_append]
              rw [List.count_append]; omega
            have huv_a : (u ++ v).count .a + 1 = xs.count .a := by
              rw [hxs]; simp [List.count_append]; omega
            have huv_b : (u ++ v).count .b = xs.count .b := by
              rw [hxs]; simp [List.count_append]
            have huv_len : (u ++ v).length + 1 = xs.length := by
              rw [hxs]; simp; omega
            have hq6 := exRDFAwtl_step_del_b (q := .q6) (q' := .q4) rfl rfl rfl huv_c
            by_cases hb2 : (u ++ v).count .b = 0
            · rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic (hq6.1 hb2)]
              simp only [exRDFAwtl.not_steps_reject_accept, false_iff, List.count_cons]
              have h1' : (Alpha3.b == Alpha3.a) = false := rfl
              have h2' : (Alpha3.b == Alpha3.b) = true := rfl
              simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
              omega
            · obtain ⟨w₂, h3, hlen₂, hc₂, ha₂, hb₂⟩ := hq6.2 (Nat.pos_of_ne_zero hb2)
              rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h3]
              have hlt : w₂.length < n := by rw [← hn, List.length_cons]; omega
              rw [ih _ hlt hc₂ rfl]
              simp only [List.count_cons]
              have h1' : (Alpha3.b == Alpha3.a) = false := rfl
              have h2' : (Alpha3.b == Alpha3.b) = true := rfl
              simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
              omega

/-- Example `ExLveec` (`main.tex:472-473`): `L(A_{∨,c}) = L_{∨,c}`. -/
theorem exRDFAwtl_language : exRDFAwtl.language = langLveec := by
  ext w
  simp only [RNFAwtl.mem_language_iff, exRDFAwtl, Set.mem_singleton_iff, exists_eq_left,
    mem_langLveec_iff]
  change exRDFAwtl.Steps (.running .q0 w) .accept ↔ _
  by_cases hc : Alpha3.c ∈ w
  · rcases exists_split_or_all_mem (exRDFAwtl.tau .q0) w with hall | ⟨u, d, v, hw, hu, hd⟩
    · exact absurd (hall .c hc) (by simp [exRDFAwtl])
    · have hd_eq : d = .c := by cases d <;> simp_all [exRDFAwtl]
      subst hd_eq
      have h1 : exRDFAwtl.Step (.running .q0 w) (.running .q1 (u ++ v)) :=
        .read hw hu hd (by simp [exRDFAwtl])
      rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h1]
      have hwc : w.count .c = (u ++ v).count .c + 1 := by
        rw [hw]; simp [List.count_append]; omega
      have hwa : w.count .a = (u ++ v).count .a := by
        rw [hw]; simp [List.count_append]
      have hwb : w.count .b = (u ++ v).count .b := by
        rw [hw]; simp [List.count_append]
      by_cases huvc : (u ++ v).count .c = 0
      · rw [exRDFAwtl_q1_iff huvc, hwc, huvc, hwa, hwb]
        omega
      · have hcm : Alpha3.c ∈ u ++ v := List.count_pos_iff.mp (Nat.pos_of_ne_zero huvc)
        have hnot := exRDFAwtl_not_accept_of_mem_c (q := .q1) (by decide) hcm
        simp only [hnot, false_iff]
        omega
  · have hwc : w.count .c = 0 := List.count_eq_zero.mpr hc
    have hall : ∀ y ∈ w, y ∈ exRDFAwtl.tau .q0 := by
      intro y hy
      have hne : y ≠ .c := fun h => hc (h ▸ hy)
      cases y <;> simp_all [exRDFAwtl]
    have h1 : exRDFAwtl.Step (.running .q0 w) (.running .q4 w) :=
      .repeatEnd hall rfl rfl
    rw [exRDFAwtl.steps_accept_iff_of_step exRDFAwtl_isDeterministic h1, exRDFAwtl_q4_iff hwc]
    omega

/-- The language `L_{∨,c}` is accepted by an `RDFAwtl`. -/
theorem isRDFAwtlLang_langLveec : IsRDFAwtlLang langLveec := by
  rw [isRDFAwtlLang_iff]
  exact ⟨ExLveecState, inferInstance, exRDFAwtl, exRDFAwtl_isDeterministic, exRDFAwtl_language⟩

/-- First sample accepting computation from Example `ExLveec`: `aabbcba ∈ L(A_{∨,c})`. -/
theorem exRDFAwtl_accepts_aabbcba :
    [.a, .a, .b, .b, .c, .b, .a] ∈ exRDFAwtl.language := by
  rw [exRDFAwtl_language, mem_langLveec_iff]
  left; decide

/-- Second sample accepting computation from Example `ExLveec`: `bbaabb ∈ L(A_{∨,c})`. -/
theorem exRDFAwtl_accepts_bbaabb :
    [.b, .b, .a, .a, .b, .b] ∈ exRDFAwtl.language := by
  rw [exRDFAwtl_language, mem_langLveec_iff]
  right; decide

/-! ### Theorem 6 (`ThmNrNFAwtl`): Equivalence of `nr-nr-NFAwtl` (`nr-nr-DFAwtl`) with NFA (DFA) -/

namespace NRNRNFAwtl

variable {α : Type u} {Q : Type v}

/-- Construct an equivalent Mathlib `NFA` from an `nr-nr-NFAwtl` `A` (Theorem `ThmNrNFAwtl`,
`main.tex:539-544`): `δ_B(q, a) = {q}` if `a ∈ τ(q)`, else `δ(q, a)`. -/
noncomputable def toNFA (A : NRNRNFAwtl α Q) : NFA α Q where
  step q a := by
    classical
    exact if a ∈ A.tau q then {q} else A.step q a
  start := A.start
  accept := A.accept

private theorem toNFA_evalFrom_all_tau (A : NRNRNFAwtl α Q) {q : Q} {u : List α}
    (hu : ∀ c ∈ u, c ∈ A.tau q) :
    A.toNFA.evalFrom {q} u = {q} := by
  classical
  induction u with
  | nil => simp
  | cons a us ih =>
    have ha : a ∈ A.tau q := hu a List.mem_cons_self
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep : A.toNFA.step q a = {q} := by simp [toNFA, ha]
    rw [hstep]
    exact ih (fun c hc => hu c (List.mem_cons_of_mem _ hc))

private theorem not_steps_reject_accept (A : NRNRNFAwtl α Q) : ¬ A.Steps .reject .accept := by
  intro h
  cases h using Relation.ReflTransGen.head_induction_on with
  | head hs _ => cases hs

private theorem steps_prefix_irrel (A : NRNRNFAwtl α Q) {c₁ c₂ : NRConfig α Q}
    (h : A.Steps c₁ c₂) :
    ∀ x₁ q₁ w₁, c₁ = .running x₁ q₁ w₁ → c₂ = .accept →
      ∀ x₂, A.Steps (.running x₂ q₁ w₁) .accept := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ h1 h2; rw [h1] at h2; cases h2
  | head hs htail ih =>
    intro x₁ q₁ w₁ h1 h2 x₂
    subst h1
    cases hs with
    | read hw hu ha hq' =>
      exact Relation.ReflTransGen.head (.read hw hu ha hq') (ih _ _ _ rfl h2 _)
    | rejectLetter _ _ _ _ => exact absurd (h2 ▸ htail) A.not_steps_reject_accept
    | accept hw hf => exact Relation.ReflTransGen.single (.accept hw hf)
    | rejectEnd _ _ => exact absurd (h2 ▸ htail) A.not_steps_reject_accept

private theorem steps_accept_iff_toNFA (A : NRNRNFAwtl α Q) (q : Q) (w : List α) :
    (∀ x : List α, A.Steps (.running x q w) .accept) ↔ w ∈ A.toNFA.acceptsFrom {q} := by
  classical
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing q w with
  | ind n ih =>
    rcases exists_split_or_all_mem (A.tau q) w with hw | ⟨u, a, v, hw, hu, ha⟩
    · constructor
      · intro hsteps
        specialize hsteps []
        cases hsteps using Relation.ReflTransGen.head_induction_on with
        | head hstep hrest =>
          cases hstep with
          | read hw' _ ha' _ =>
            rw [hw'] at hw; exact absurd hw (not_all_mem_of_split ha')
          | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
          | accept _ hf =>
            rw [NFA.mem_acceptsFrom, A.toNFA_evalFrom_all_tau hw]
            exact ⟨q, hf, rfl⟩
          | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
      · intro hmem x
        rw [NFA.mem_acceptsFrom, A.toNFA_evalFrom_all_tau hw] at hmem
        obtain ⟨s, hf, hs⟩ := hmem
        have hsq : s = q := hs
        subst hsq
        exact Relation.ReflTransGen.single (.accept hw hf)
    · have heval : A.toNFA.evalFrom {q} w = A.toNFA.evalFrom (A.step q a) v := by
        rw [hw, NFA.evalFrom_append, A.toNFA_evalFrom_all_tau hu, NFA.evalFrom_cons,
          NFA.stepSet_singleton]
        have hstep : A.toNFA.step q a = A.step q a := by simp [toNFA, ha]
        rw [hstep]
      have hvlen : v.length < n := by
        rw [← hn, hw]; simp; omega
      constructor
      · intro hsteps
        specialize hsteps []
        cases hsteps using Relation.ReflTransGen.head_induction_on with
        | head hstep hrest =>
          cases hstep with
          | @read _ q' _ _ u' v' ch' hw' hu' ha' hq' =>
            obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hw') hu ha hu' ha'
            have hnext : ∀ x', A.Steps (.running x' q' v) .accept :=
              A.steps_prefix_irrel hrest _ q' v rfl rfl
            have hvmem := (ih _ hvlen q' v rfl).mp hnext
            rw [NFA.mem_acceptsFrom, heval]
            rw [NFA.mem_acceptsFrom] at hvmem
            obtain ⟨s, hsf, hs⟩ := hvmem
            refine ⟨s, hsf, ?_⟩
            rw [NFA.mem_evalFrom_iff_exists] at hs ⊢
            obtain ⟨t, ht, hst⟩ := hs
            have hteq : t = q' := ht
            exact ⟨q', hq', hteq ▸ hst⟩
          | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
          | accept hw' _ => rw [hw] at hw'; exact absurd hw' (not_all_mem_of_split ha)
          | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
      · intro hmem x
        rw [NFA.mem_acceptsFrom, heval] at hmem
        obtain ⟨s, hsf, hs⟩ := hmem
        rw [NFA.mem_evalFrom_iff_exists] at hs
        obtain ⟨q', hq', hsq'⟩ := hs
        have hvmem : v ∈ A.toNFA.acceptsFrom {q'} := by
          rw [NFA.mem_acceptsFrom]
          exact ⟨s, hsf, hsq'⟩
        exact Relation.ReflTransGen.head (.read hw hu ha hq')
          ((ih _ hvlen q' v rfl).mpr hvmem (x ++ u))

/-- Theorem `ThmNrNFAwtl` (nondeterministic case, `main.tex:527-530`): `L(B) = L(A)`. -/
theorem toNFA_accepts (A : NRNRNFAwtl α Q) : A.toNFA.accepts = A.language := by
  ext w
  rw [NFA.accepts_eq_acceptsFrom_start, NFA.mem_acceptsFrom, mem_language_iff]
  constructor
  · rintro ⟨s, hsf, hs⟩
    rw [NFA.mem_evalFrom_iff_exists] at hs
    obtain ⟨q₀, hq₀, hsq₀⟩ := hs
    have hmem : w ∈ A.toNFA.acceptsFrom {q₀} := by
      rw [NFA.mem_acceptsFrom]; exact ⟨s, hsf, hsq₀⟩
    exact ⟨q₀, hq₀, (A.steps_accept_iff_toNFA q₀ w).mpr hmem []⟩
  · rintro ⟨q₀, hq₀, hsteps⟩
    have hall : ∀ x, A.Steps (.running x q₀ w) .accept :=
      A.steps_prefix_irrel hsteps [] q₀ w rfl rfl
    have hmem := (A.steps_accept_iff_toNFA q₀ w).mp hall
    rw [NFA.mem_acceptsFrom] at hmem
    obtain ⟨s, hsf, hs⟩ := hmem
    refine ⟨s, hsf, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨q₀, hq₀, hs⟩

/-- When an `nr-nr-NFAwtl` `A` is deterministic, `A.toNFA` compiles directly to a total `DFA`
over `Option Q` (adding one sink dead state `none`). -/
noncomputable def toDFA (A : NRNRNFAwtl α Q) (hdet : A.IsDeterministic) : DFA α (Option Q) := by
  classical
  exact
    { start := some hdet.start_singleton.choose
      accept := {o | ∃ q ∈ A.accept, o = some q}
      step := fun o a =>
        match o with
        | none => none
        | some q =>
          if a ∈ A.tau q then some q
          else if h : (A.step q a).Nonempty then some h.choose else none }

private theorem toDFA_evalFrom_none (A : NRNRNFAwtl α Q) (hdet : A.IsDeterministic) (w : List α) :
    (A.toDFA hdet).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a ws ih => simpa [DFA.evalFrom_cons, toDFA] using ih

private theorem nfa_evalFrom_empty (M : NFA α Q) (w : List α) : M.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a ws ih => rw [NFA.evalFrom_cons, NFA.stepSet_empty, ih]

private theorem toDFA_evalFrom_some_iff (A : NRNRNFAwtl α Q) (hdet : A.IsDeterministic)
    (q : Q) (w : List α) (s : Q) :
    (A.toDFA hdet).evalFrom (some q) w = some s ↔ s ∈ A.toNFA.evalFrom {q} w := by
  classical
  induction w generalizing q with
  | nil => simp [DFA.evalFrom_nil, NFA.evalFrom_nil, eq_comm]
  | cons a ws ih =>
    rw [DFA.evalFrom_cons, NFA.evalFrom_cons, NFA.stepSet_singleton]
    by_cases ha : a ∈ A.tau q
    · have hd : (A.toDFA hdet).step (some q) a = some q := by simp [toDFA, ha]
      have hn : A.toNFA.step q a = {q} := by simp [toNFA, ha]
      rw [hd, hn, ih q]
    · have hn : A.toNFA.step q a = A.step q a := by simp [toNFA, ha]
      rw [hn]
      by_cases hne : (A.step q a).Nonempty
      · have hd : (A.toDFA hdet).step (some q) a = some hne.choose := by simp [toDFA, ha, hne]
        have hsing : A.step q a = {hne.choose} := by
          ext p
          exact ⟨fun hp => hdet.step_subsingleton q a hp hne.choose_spec,
            fun hp => hp ▸ hne.choose_spec⟩
        have heq : A.toNFA.evalFrom (A.step q a) ws = A.toNFA.evalFrom {hne.choose} ws :=
          congrArg (A.toNFA.evalFrom · ws) hsing
        rw [hd, heq, ih hne.choose]
      · have hd : (A.toDFA hdet).step (some q) a = none := by simp [toDFA, ha, hne]
        have hemp : A.step q a = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        rw [hd, toDFA_evalFrom_none, hemp, nfa_evalFrom_empty]
        simp

/-- Theorem `ThmNrNFAwtl` (deterministic case, `main.tex:529`): when `A` is deterministic,
`A.toDFA hdet` is a `DFA` accepting `L(A)`. -/
theorem toDFA_accepts (A : NRNRNFAwtl α Q) (hdet : A.IsDeterministic) :
    (A.toDFA hdet).accepts = A.language := by
  rw [← A.toNFA_accepts]
  ext w
  rw [DFA.mem_accepts, NFA.mem_accepts]
  have hstart : A.start = {hdet.start_singleton.choose} := hdet.start_singleton.choose_spec
  have heq : A.toNFA.evalFrom A.start w = A.toNFA.evalFrom {hdet.start_singleton.choose} w :=
    congrArg (A.toNFA.evalFrom · w) hstart
  change (∃ s ∈ A.accept, (A.toDFA hdet).evalFrom (some hdet.start_singleton.choose) w = some s) ↔
    ∃ s ∈ A.accept, s ∈ A.toNFA.evalFrom A.start w
  rw [heq]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  exact toDFA_evalFrom_some_iff A hdet hdet.start_singleton.choose w s

end NRNRNFAwtl

/-- View any Mathlib `DFA` as a `DFAwtl` with empty translucency mapping `τ(q) = ∅`. -/
def dfaToNFAwtl {α : Type u} {Q : Type v} (M : DFA α Q) : NFAwtl α Q where
  tau _ := ∅
  start := {M.start}
  accept := M.accept
  step q a := {M.step q a}
  step_eq_empty_of_mem_tau _ _ h := h.elim

/-- `dfaToNFAwtl M` is deterministic. -/
theorem dfaToNFAwtl_isDeterministic {α : Type u} {Q : Type v} (M : DFA α Q) :
    (dfaToNFAwtl M).IsDeterministic :=
  ⟨⟨M.start, rfl⟩, fun _ _ => Set.subsingleton_singleton⟩

private theorem dfaToNFAwtl_steps_iff {α : Type u} {Q : Type v} (M : DFA α Q)
    (q : Q) (w : List α) :
    (dfaToNFAwtl M).Steps (.running q w) .accept ↔ M.evalFrom q w ∈ M.accept := by
  induction w generalizing q with
  | nil =>
    constructor
    · intro h
      cases h using Relation.ReflTransGen.head_induction_on with
      | head hs hr =>
        cases hs with
        | @read _ _ _ u _ _ hw _ _ _ => simp at hw
        | @rejectLetter _ _ u _ _ hw _ _ _ => simp at hw
        | accept _ hf => exact hf
        | rejectEnd _ _ => exact absurd hr (dfaToNFAwtl M).not_steps_reject_accept
    · intro hf
      exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) hf)
  | cons a ws ih =>
    have h1 : (dfaToNFAwtl M).Step (.running q (a :: ws)) (.running (M.step q a) ws) :=
      .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaToNFAwtl]) rfl
    rw [(dfaToNFAwtl M).steps_accept_iff_of_step (dfaToNFAwtl_isDeterministic M) h1,
      ih, DFA.evalFrom_cons]

/-- `dfaToNFAwtl M` accepts the exact same language as `M`. -/
theorem dfaToNFAwtl_language {α : Type u} {Q : Type v} (M : DFA α Q) :
    (dfaToNFAwtl M).language = M.accepts := by
  ext w
  rw [NFAwtl.mem_language_iff, DFA.mem_accepts]
  simp only [dfaToNFAwtl, Set.mem_singleton_iff, exists_eq_left]
  exact dfaToNFAwtl_steps_iff M M.start w

/-- Every regular language is accepted by a `DFAwtl`: `REG ⊆ L(DFAwtl)`. -/
theorem isRegular_subset_isDFAwtlLang {α : Type u} {L : Language α}
    (h : L.IsRegular) : IsDFAwtlLang L := by
  rw [isDFAwtlLang_iff]
  obtain ⟨Q, _, M, rfl⟩ := Language.isRegular_iff.mp h
  exact ⟨Q, inferInstance, dfaToNFAwtl M, dfaToNFAwtl_isDeterministic M, dfaToNFAwtl_language M⟩

/-- View any Mathlib `DFA` as an `nr-nr-DFAwtl` with empty translucency mapping `τ(q) = ∅`. -/
def dfaToNRNRNFAwtl {α : Type u} {Q : Type v} (M : DFA α Q) : NRNRNFAwtl α Q :=
  ⟨dfaToNFAwtl M⟩

/-- `dfaToNRNRNFAwtl M` accepts the exact same language as `M`. -/
theorem dfaToNRNRNFAwtl_language {α : Type u} {Q : Type v} (M : DFA α Q) :
    (dfaToNRNRNFAwtl M).language = M.accepts := by
  rw [← (dfaToNRNRNFAwtl M).toNFA_accepts]
  have h : (dfaToNRNRNFAwtl M).toNFA = M.toNFA := by
    cases M
    simp only [dfaToNRNRNFAwtl, dfaToNFAwtl, NRNRNFAwtl.toNFA, DFA.toNFA]
    congr 1
    funext q a
    simp
  rw [h, DFA.toNFA_correct]

/-- `L(nr-nr-NFAwtl) = REG` (consequence of Theorem `ThmNrNFAwtl`). -/
theorem isNRNRNFAwtlLang_iff_isRegular {α : Type u} (L : Language α) :
    IsNRNRNFAwtlLang L ↔ L.IsRegular := by
  rw [isNRNRNFAwtlLang_iff]
  constructor
  · rintro ⟨Q, _, A, rfl⟩
    rw [← A.toNFA_accepts, ← A.toNFA.toDFA_correct]
    exact Language.isRegular_iff.mpr ⟨Set Q, inferInstance, A.toNFA.toDFA, rfl⟩
  · intro h
    obtain ⟨Q, _, M, rfl⟩ := Language.isRegular_iff.mp h
    exact ⟨Q, inferInstance, dfaToNRNRNFAwtl M, dfaToNRNRNFAwtl_language M⟩

/-- `L(nr-nr-DFAwtl) = REG` (consequence of Theorem `ThmNrNFAwtl`). -/
theorem isNRNRDFAwtlLang_iff_isRegular {α : Type u} (L : Language α) :
    IsNRNRDFAwtlLang L ↔ L.IsRegular := by
  rw [isNRNRDFAwtlLang_iff]
  constructor
  · rintro ⟨Q, _, A, hdet, rfl⟩
    exact Language.isRegular_iff.mpr ⟨Option Q, inferInstance, A.toDFA hdet, A.toDFA_accepts hdet⟩
  · intro h
    obtain ⟨Q, _, M, rfl⟩ := Language.isRegular_iff.mp h
    exact ⟨Q, inferInstance, dfaToNRNRNFAwtl M, dfaToNFAwtl_isDeterministic M,
      dfaToNRNRNFAwtl_language M⟩

/-! ### Lemma 11 (`LemRDFAinnrDFA`): Simulating an `RNFAwtl` (`RDFAwtl`) by an `nr-NFAwtl`
(`nr-DFAwtl`) -/

namespace RNFAwtl

variable {α : Type u} {Q : Type v}

/-- Simulate an `RNFAwtl` `A` by an `nr-NFAwtl` `B` over `Q ⊕ Q` (Lemma `LemRDFAinnrDFA`,
`main.tex:709-760`), where `.inl q` represents `q` and `.inr q` represents the auxiliary return
state `q'` with `τ_B(q') = α` and `δ_B(q', ◁) = {q}`. Note `δ_B(.inl q, ◁)` preserves
`δ_A(q, ◁)` (including continuing states) so repetitive sentinel transitions of `A` are
faithfully simulated. -/
def toNRNFAwtl (A : RNFAwtl α Q) : NRNFAwtl α (Q ⊕ Q) where
  tau
    | .inl q => A.tau q
    | .inr _ => Set.univ
  start := Sum.inl '' A.start
  step
    | .inl q, a => Sum.inr '' A.step q a
    | .inr _, _ => ∅
  endStep
    | .inl q => EndAction.map Sum.inl (A.endStep q)
    | .inr q => .states {.inl q}
  step_eq_empty_of_mem_tau s a ha := by
    cases s with
    | inl q => simp [A.step_eq_empty_of_mem_tau q a ha]
    | inr _ => rfl

/-- `toNRNFAwtl` preserves determinism (Lemma `LemRDFAinnrDFA`). -/
theorem toNRNFAwtl_isDeterministic {A : RNFAwtl α Q} (hdet : A.IsDeterministic) :
    A.toNRNFAwtl.IsDeterministic := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.start_singleton
    exact ⟨.inl q₀, by simp [toNRNFAwtl, hq₀]⟩
  · intro s a x hx y hy
    cases s with
    | inl q =>
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [hdet.step_subsingleton q a hp₁ hp₂]
    | inr _ => exact hx.elim
  · intro s S hend x hx y hy
    cases s with
    | inl q =>
      simp only [toNRNFAwtl] at hend
      cases hend₀ : A.endStep q with
      | accept => rw [hend₀] at hend; cases hend
      | states S₀ =>
        rw [hend₀, EndAction.map_states] at hend
        cases hend
        obtain ⟨p₁, hp₁, rfl⟩ := hx
        obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hdet.endStep_subsingleton q S₀ hend₀ hp₁ hp₂]
    | inr q =>
      simp only [toNRNFAwtl] at hend
      cases hend
      exact Set.subsingleton_singleton hx hy

/-- Lemma `LemRDFAinnrDFA` (`main.tex:709-712`): `L(B) = L(A)`. -/
theorem toNRNFAwtl_language (A : RNFAwtl α Q) : A.toNRNFAwtl.language = A.language := by
  ext w
  simp only [NRNFAwtl.mem_language_iff, RNFAwtl.mem_language_iff]
  constructor
  · rintro ⟨s₀, ⟨q₀, hq₀, rfl⟩, hsteps⟩
    refine ⟨q₀, hq₀, ?_⟩
    let proj : NRConfig α (Q ⊕ Q) → Config α Q
      | .running x (.inl q) y => .running q (x ++ y)
      | .running x (.inr q) y => .running q (x ++ y)
      | .accept => .accept
      | .reject => .reject
    have hsim : ∀ c₁ c₂, A.toNRNFAwtl.Steps c₁ c₂ →
        (∀ x q y, c₁ = .running x (.inl q) y → x = []) →
        c₂ = .accept → A.Steps (proj c₁) .accept := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ h2; subst h2; exact .refl
      | @head a b hstep hrest ih =>
        intro hx h2
        cases hstep with
        | @read s s' x w₀ u v ch hw hu ha hs' =>
          cases s with
          | inl q =>
            have hx0 : x = [] := hx x q w₀ rfl
            subst hx0
            obtain ⟨p, hp, rfl⟩ := hs'
            have hstepA : A.Step (.running q w₀) (.running p (u ++ v)) :=
              .read hw hu ha hp
            have hnext : A.Steps (proj (.running ([] ++ u) (.inr p) v)) .accept :=
              ih (fun _ _ _ h => by cases h) h2
            simpa [proj] using Relation.ReflTransGen.head hstepA hnext
          | inr _ => exact absurd (Set.mem_univ ch) ha
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hrest) A.toNRNFAwtl.not_steps_reject_accept
        | @accept s x w₀ hw hend =>
          cases s with
          | inl q =>
            have hx0 : x = [] := hx x q w₀ rfl
            subst hx0
            simp only [toNRNFAwtl] at hend
            cases hend₀ : A.endStep q with
            | accept => simpa [proj] using Relation.ReflTransGen.single (.accept hw hend₀)
            | states _ => rw [hend₀] at hend; cases hend
          | inr _ => simp [toNRNFAwtl] at hend
        | rejectEnd _ _ =>
          exact absurd (h2 ▸ hrest) A.toNRNFAwtl.not_steps_reject_accept
        | @repeatEnd s s' x w₀ S hw hend hs' =>
          cases s with
          | inl q =>
            have hx0 : x = [] := hx x q w₀ rfl
            subst hx0
            simp only [toNRNFAwtl] at hend
            cases hend₀ : A.endStep q with
            | accept => rw [hend₀] at hend; cases hend
            | states S₀ =>
              rw [hend₀, EndAction.map_states] at hend
              cases hend
              obtain ⟨p, hp, rfl⟩ := hs'
              have hstepA : A.Step (.running q w₀) (.running p w₀) :=
                .repeatEnd hw hend₀ hp
              have hnext := ih (fun _ _ _ h => by cases h; rfl) h2
              simpa [proj] using Relation.ReflTransGen.head hstepA hnext
          | inr q =>
            simp only [toNRNFAwtl] at hend
            cases hend
            have hs'eq : s' = .inl q := hs'
            subst hs'eq
            have hnext := ih (fun _ _ _ h => by cases h; rfl) h2
            simpa [proj] using hnext
    exact hsim _ _ hsteps (fun _ _ _ h => by cases h; rfl) rfl
  · rintro ⟨q₀, hq₀, hsteps⟩
    refine ⟨.inl q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    let lift : Config α Q → NRConfig α (Q ⊕ Q)
      | .running q w => .running [] (.inl q) w
      | .accept => .accept
      | .reject => .reject
    have hsim : ∀ c₁ c₂, A.Steps c₁ c₂ → A.toNRNFAwtl.Steps (lift c₁) (lift c₂) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine ih.trans ?_
        cases hstep with
        | @read q q' w₀ u v ch hw hu ha hq' =>
          have hs1 : A.toNRNFAwtl.Step (.running [] (.inl q) w₀)
              (.running ([] ++ u) (.inr q') v) :=
            .read hw hu ha ⟨q', hq', rfl⟩
          have hs2 : A.toNRNFAwtl.Step (.running ([] ++ u) (.inr q') v)
              (.running [] (.inl q') (([] ++ u) ++ v)) :=
            .repeatEnd (fun _ _ => Set.mem_univ _) rfl rfl
          simpa [lift] using Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.single hs2)
        | rejectLetter hw hu ha hstep =>
          exact Relation.ReflTransGen.single (.rejectLetter hw hu ha (by simp [toNRNFAwtl, hstep]))
        | accept hw hend =>
          exact Relation.ReflTransGen.single (.accept hw (by simp [toNRNFAwtl, hend]))
        | rejectEnd hw hend =>
          exact Relation.ReflTransGen.single (.rejectEnd hw (by simp [toNRNFAwtl, hend]))
        | repeatEnd hw hend hq' =>
          simpa [lift] using Relation.ReflTransGen.single
            (.repeatEnd (S := Sum.inl '' _) hw (by simp [toNRNFAwtl, hend]) ⟨_, hq', rfl⟩)
    exact hsim (.running q₀ w) .accept hsteps

end RNFAwtl

/-- `L(RNFAwtl) ⊆ L(nr-NFAwtl)` (from Lemma `LemRDFAinnrDFA`). -/
theorem isRNFAwtlLang_subset_isNRNFAwtlLang {α : Type u} {L : Language α}
    (h : IsRNFAwtlLang L) : IsNRNFAwtlLang L := by
  rw [isRNFAwtlLang_iff] at h
  rw [isNRNFAwtlLang_iff]
  obtain ⟨Q, _, A, rfl⟩ := h
  exact ⟨Q ⊕ Q, inferInstance, A.toNRNFAwtl, A.toNRNFAwtl_language⟩

/-- `L(RDFAwtl) ⊆ L(nr-DFAwtl)` (from Lemma `LemRDFAinnrDFA`). -/
theorem isRDFAwtlLang_subset_isNRDFAwtlLang {α : Type u} {L : Language α}
    (h : IsRDFAwtlLang L) : IsNRDFAwtlLang L := by
  rw [isRDFAwtlLang_iff] at h
  rw [isNRDFAwtlLang_iff]
  obtain ⟨Q, _, A, hdet, rfl⟩ := h
  exact ⟨Q ⊕ Q, inferInstance, A.toNRNFAwtl, A.toNRNFAwtl_isDeterministic hdet,
    A.toNRNFAwtl_language⟩

end Papers.arxiv_2409_06975

end
