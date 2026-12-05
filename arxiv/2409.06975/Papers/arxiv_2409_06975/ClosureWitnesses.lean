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

public import Papers.arxiv_2409_06975.WitnessLanguages

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Count

/-!
# Concrete Witness Languages for Closure Proofs

This module constructs the concrete witness languages and `DFAwtl`s used for the Section 3
non-closure results (`CorUnion`, `LemLc`, `CorProduct`) in František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

## Main definitions

* `Alpha4`: four-letter alphabet `{a, b, c, d}`.
* `langGe3`, `langLc`, `langLcRev`: `{w ∈ {a, b}* | |w|_a ≥ |w|_b}`, `L_c = L_≥ · {c}`, and
  `L_c^R = {c} · L_≥`.
* `langDisjUnion4`: disjoint-alphabet union `L_= ∪ L'_{2=}` over `{a, b, c, d}`.

## Main results

* `isDFAwtlLang_langGe3`, `isDFAwtlLang_langLcRev`, `isDFAwtlLang_langDisjUnion4`.
-/

public section

namespace Papers.arxiv_2409_06975

/-! ### Four-letter alphabet `{a, b, c, d}` for alphabetic morphism witness (`CorUnion`) -/

/-- Four-letter alphabet `{a, b, c, d}` used in the alphabetic morphism non-closure witness
(`main.tex:978-982`). -/
inductive Alpha4 : Type where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  /-- Letter `d`. -/
  | d
deriving DecidableEq

instance : Fintype Alpha4 where
  elems := {.a, .b, .c, .d}
  complete x := by cases x <;> simp

/-! ### `L_≥`, `L_c`, `L_c^R` -/

/-- `L_≥ = {w ∈ {a, b}* | |w|_a ≥ |w|_b}` embedded in `Alpha3` (i.e., `|w|_c = 0 ∧ |w|_a ≥ |w|_b`,
`main.tex:1226`). -/
def langGe3 : Language Alpha3 :=
  {w | w.count .c = 0 ∧ w.count .b ≤ w.count .a}

/-- `L_c = {w c | w ∈ {a, b}*, |w|_a ≥ |w|_b}` (`main.tex:1125`). -/
def langLc : Language Alpha3 :=
  langGe3 * {[.c]}

/-- `L_c^R = {c w | w ∈ {a, b}*, |w|_a ≥ |w|_b}` (`main.tex:1224`). -/
def langLcRev : Language Alpha3 :=
  langLc.reverse

/-- Membership in `langGe3`. -/
theorem mem_langGe3_iff (w : List Alpha3) :
    w ∈ langGe3 ↔ w.count .c = 0 ∧ w.count .b ≤ w.count .a := Iff.rfl

/-- Membership in `langLc`. -/
theorem mem_langLc_iff (z : List Alpha3) :
    z ∈ langLc ↔ ∃ w : List Alpha3, w.count .c = 0 ∧ w.count .b ≤ w.count .a ∧ z = w ++ [.c] := by
  simp only [langLc, Language.mem_mul, mem_langGe3_iff]
  constructor
  · rintro ⟨w, ⟨hc, hle⟩, _, rfl, rfl⟩; exact ⟨w, hc, hle, rfl⟩
  · rintro ⟨w, hc, hle, rfl⟩; exact ⟨w, ⟨hc, hle⟩, [.c], rfl, rfl⟩

/-- Membership in `langLcRev`. -/
theorem mem_langLcRev_iff (z : List Alpha3) :
    z ∈ langLcRev ↔ ∃ w : List Alpha3, w.count .c = 0 ∧ w.count .b ≤ w.count .a ∧ z = .c :: w := by
  rw [langLcRev, Language.mem_reverse, mem_langLc_iff]
  constructor
  · rintro ⟨w, hc, hle, hz⟩
    refine ⟨w.reverse, by simpa using hc, by simpa using hle, ?_⟩
    have := congrArg List.reverse hz
    simpa using this
  · rintro ⟨w, hc, hle, rfl⟩
    exact ⟨w.reverse, by simpa using hc, by simpa using hle, by simp⟩

private inductive GeState : Type where
  | q0 | q1 | q2
deriving DecidableEq

private instance : Fintype GeState where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

private def dfaGe3 : NFAwtl Alpha3 GeState where
  tau
    | .q0 => ∅
    | .q1 => {.a}
    | .q2 => {.b}
  start := {.q0}
  accept := {.q0, .q1}
  step
    | .q0, .a => {.q1}
    | .q0, .b => {.q2}
    | .q1, .b => {.q0}
    | .q2, .a => {.q0}
    | _, _ => ∅
  step_eq_empty_of_mem_tau q ch h := by cases q <;> cases ch <;> simp_all

private theorem dfaGe3_isDeterministic : dfaGe3.IsDeterministic := by
  refine ⟨⟨.q0, rfl⟩, fun q ch => ?_⟩
  cases q <;> cases ch <;> simp [dfaGe3]

private theorem dfaGe3_q0_iff (w : List Alpha3) :
    dfaGe3.Steps (.running .q0 w) .accept ↔ w.count .c = 0 ∧ w.count .b ≤ w.count .a := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      simp only [List.count_nil, le_refl, and_self, iff_true]
      exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) (Or.inl rfl))
    | cons x xs =>
      cases x with
      | c =>
        have h1 : dfaGe3.Step (.running .q0 (.c :: xs)) .reject :=
          .rejectLetter (u := []) rfl (fun _ h => nomatch h) (by simp [dfaGe3]) (by simp [dfaGe3])
        rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h1]
        simp [dfaGe3.not_steps_reject_accept]
      | a =>
        have h1 : dfaGe3.Step (.running .q0 (.a :: xs)) (.running .q1 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaGe3]) (by simp [dfaGe3])
        rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h1]
        rcases exists_split_or_all_mem (dfaGe3.tau .q1) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
        · have h2 : dfaGe3.Step (.running .q1 xs) .accept := .accept hall (Or.inr rfl)
          rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h2]
          have hxc : xs.count .c = 0 := List.count_eq_zero.mpr fun hcm => by
            have := hall .c hcm; simp [dfaGe3] at this
          have hxb : xs.count .b = 0 := List.count_eq_zero.mpr fun hbm => by
            have := hall .b hbm; simp [dfaGe3] at this
          exact ⟨fun _ => ⟨by simp [hxc], by simp [hxb]⟩, fun _ => .refl⟩
        · cases d with
          | a => exact absurd (by simp [dfaGe3] : Alpha3.a ∈ dfaGe3.tau .q1) hd
          | c =>
            have h2 : dfaGe3.Step (.running .q1 xs) .reject :=
              .rejectLetter hxs hu hd (by simp [dfaGe3])
            rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h2]
            have hcm : Alpha3.c ∈ Alpha3.a :: xs := by rw [hxs]; simp
            have hcp : 0 < (Alpha3.a :: xs).count .c := List.count_pos_iff.mpr hcm
            simp only [dfaGe3.not_steps_reject_accept, false_iff]
            omega
          | b =>
            have h2 : dfaGe3.Step (.running .q1 xs) (.running .q0 (u ++ v)) :=
              .read hxs hu hd (by simp [dfaGe3])
            rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h2]
            have hlt : (u ++ v).length < n := by rw [← hn, List.length_cons, hxs]; simp; omega
            rw [ih _ hlt _ rfl]
            have hc_eq : (Alpha3.a :: xs).count .c = (u ++ v).count .c := by
              rw [hxs]; simp [List.count_append]
            have ha_eq : (Alpha3.a :: xs).count .a = (u ++ v).count .a + 1 := by
              rw [hxs]; simp [List.count_append]
            have hb_eq : (Alpha3.a :: xs).count .b = (u ++ v).count .b + 1 := by
              rw [hxs]; simp [List.count_append]; omega
            omega
      | b =>
        have h1 : dfaGe3.Step (.running .q0 (.b :: xs)) (.running .q2 xs) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [dfaGe3]) (by simp [dfaGe3])
        rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h1]
        rcases exists_split_or_all_mem (dfaGe3.tau .q2) xs with hall | ⟨u, d, v, hxs, hu, hd⟩
        · have h2 : dfaGe3.Step (.running .q2 xs) .reject :=
            .rejectEnd hall (by simp [dfaGe3])
          rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h2]
          have hxa : xs.count .a = 0 := List.count_eq_zero.mpr fun ham => by
            have := hall .a ham; simp [dfaGe3] at this
          simp [dfaGe3.not_steps_reject_accept, hxa]
        · cases d with
          | b => exact absurd (by simp [dfaGe3] : Alpha3.b ∈ dfaGe3.tau .q2) hd
          | c =>
            have h2 : dfaGe3.Step (.running .q2 xs) .reject :=
              .rejectLetter hxs hu hd (by simp [dfaGe3])
            rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h2]
            have hcm : Alpha3.c ∈ Alpha3.b :: xs := by rw [hxs]; simp
            have hcp : 0 < (Alpha3.b :: xs).count .c := List.count_pos_iff.mpr hcm
            simp only [dfaGe3.not_steps_reject_accept, false_iff]
            omega
          | a =>
            have h2 : dfaGe3.Step (.running .q2 xs) (.running .q0 (u ++ v)) :=
              .read hxs hu hd (by simp [dfaGe3])
            rw [dfaGe3.steps_accept_iff_of_step dfaGe3_isDeterministic h2]
            have hlt : (u ++ v).length < n := by rw [← hn, List.length_cons, hxs]; simp; omega
            rw [ih _ hlt _ rfl]
            have hc_eq : (Alpha3.b :: xs).count .c = (u ++ v).count .c := by
              rw [hxs]; simp [List.count_append]
            have ha_eq : (Alpha3.b :: xs).count .a = (u ++ v).count .a + 1 := by
              rw [hxs]; simp [List.count_append]; omega
            have hb_eq : (Alpha3.b :: xs).count .b = (u ++ v).count .b + 1 := by
              rw [hxs]; simp [List.count_append]
            omega

/-- `L_≥` (over `{a, b, c}`, using only `{a, b}`) is accepted by a `DFAwtl`. -/
theorem isDFAwtlLang_langGe3 : IsDFAwtlLang langGe3 := by
  rw [isDFAwtlLang_iff]
  refine ⟨GeState, inferInstance, dfaGe3, dfaGe3_isDeterministic, ?_⟩
  ext w
  simp only [NFAwtl.mem_language_iff, dfaGe3, Set.mem_singleton_iff, exists_eq_left,
    mem_langGe3_iff]
  exact dfaGe3_q0_iff w

/-- `L_c^R` is accepted by a `DFAwtl` (`main.tex:1224-1227`). -/
theorem isDFAwtlLang_langLcRev : IsDFAwtlLang langLcRev := by
  let A : NFAwtl Alpha3 (Option GeState) :=
    { tau
        | none => ∅
        | some q => dfaGe3.tau q
      start := {none}
      accept := Option.some '' dfaGe3.accept
      step
        | none, .c => {some .q0}
        | none, _ => ∅
        | some q, ch => Option.some '' dfaGe3.step q ch
      step_eq_empty_of_mem_tau s ch h := by
        cases s with
        | none => exact h.elim
        | some q => simp [dfaGe3.step_eq_empty_of_mem_tau q ch h] }
  have hdet : A.IsDeterministic := by
    refine ⟨⟨none, rfl⟩, fun s ch => ?_⟩
    cases s with
    | none => cases ch <;> simp [A]
    | some q =>
      intro x hx y hy
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [dfaGe3_isDeterministic.step_subsingleton q ch hp₁ hp₂]
  have hsome : ∀ q w,
      A.Steps (.running (some q) w) .accept ↔ dfaGe3.Steps (.running q w) .accept := by
    intro q w
    constructor
    · intro h
      have hb : ∀ c₁ c₂, A.Steps c₁ c₂ →
          ∀ q₁ u, c₁ = .running (some q₁) u → c₂ = .accept →
            dfaGe3.Steps (.running q₁ u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ u heq h2; subst heq
          cases h1 with
          | read hw hu ha hs' =>
            obtain ⟨q', hq', rfl⟩ := hs'
            exact Relation.ReflTransGen.head (.read hw hu ha hq') (ih q' _ rfl h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
          | accept hw hf =>
            obtain ⟨p, hp, hpe⟩ := hf
            cases hpe
            exact Relation.ReflTransGen.single (.accept hw hp)
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
      exact hb _ _ h q w rfl rfl
    · intro h
      have hf : ∀ c₁ c₂, dfaGe3.Steps c₁ c₂ →
          ∀ q₁ u, c₁ = .running q₁ u → c₂ = .accept →
            A.Steps (.running (some q₁) u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ u heq h2; subst heq
          cases h1 with
          | read hw hu ha hq' =>
            exact Relation.ReflTransGen.head (.read hw hu ha ⟨_, hq', rfl⟩) (ih _ _ rfl h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) dfaGe3.not_steps_reject_accept
          | accept hw hacc => exact Relation.ReflTransGen.single (.accept hw ⟨_, hacc, rfl⟩)
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) dfaGe3.not_steps_reject_accept
      exact hf _ _ h q w rfl rfl
  have hlang : A.language = langLcRev := by
    ext z
    simp only [NFAwtl.mem_language_iff, mem_langLcRev_iff]
    change (∃ q₀ ∈ ({none} : Set (Option GeState)), A.Steps (.running q₀ z) .accept) ↔ _
    simp only [Set.mem_singleton_iff, exists_eq_left]
    cases z with
    | nil =>
      have h1 : A.Step (.running none []) .reject :=
        .rejectEnd (fun _ h => nomatch h) (by simp [A])
      rw [A.steps_accept_iff_of_step hdet h1]
      simp [A.not_steps_reject_accept]
    | cons ch ws =>
      cases ch with
      | c =>
        have h1 : A.Step (.running none (.c :: ws)) (.running (some .q0) ws) :=
          .read (u := []) rfl (fun _ h => nomatch h) (by simp [A]) (by simp [A])
        rw [A.steps_accept_iff_of_step hdet h1, hsome, dfaGe3_q0_iff]
        constructor
        · rintro ⟨hc, hle⟩; exact ⟨ws, hc, hle, rfl⟩
        · rintro ⟨w, hc, hle, hw⟩; cases hw; exact ⟨hc, hle⟩
      | a =>
        have h1 : A.Step (.running none (.a :: ws)) .reject :=
          .rejectLetter (u := []) rfl (fun _ h => nomatch h) (by simp [A]) (by simp [A])
        rw [A.steps_accept_iff_of_step hdet h1]
        simp [A.not_steps_reject_accept]
      | b =>
        have h1 : A.Step (.running none (.b :: ws)) .reject :=
          .rejectLetter (u := []) rfl (fun _ h => nomatch h) (by simp [A]) (by simp [A])
        rw [A.steps_accept_iff_of_step hdet h1]
        simp [A.not_steps_reject_accept]
  rw [← hlang]
  exact isDFAwtlLang_of_finite A hdet

/-! ### Disjoint-alphabet union of `DFAwtl`s and `L_= ∪ L'_{2=}` over `{a, b, c, d}` -/

/-- `L_= ∪ L_{2=}'` over `{a, b, c, d}` (`main.tex:978-982`), where
`L_{2=}' = {w ∈ {c, d}* | 2|w|_c = |w|_d}`. -/
def langDisjUnion4 : Language Alpha4 :=
  {w | (w.count .c = 0 ∧ w.count .d = 0 ∧ w.count .a = w.count .b) ∨
       (w.count .a = 0 ∧ w.count .b = 0 ∧ 2 * w.count .c = w.count .d)}

/-- Membership in `langDisjUnion4`. -/
theorem mem_langDisjUnion4_iff (w : List Alpha4) :
    w ∈ langDisjUnion4 ↔
      (w.count .c = 0 ∧ w.count .d = 0 ∧ w.count .a = w.count .b) ∨
      (w.count .a = 0 ∧ w.count .b = 0 ∧ 2 * w.count .c = w.count .d) := Iff.rfl

/-- Membership in the image of a language under an alphabetic morphism `Language.map f`. -/
theorem mem_language_map {α β : Type*} {f : α → β} {L : Language α} {w : List β} :
    w ∈ Language.map f L ↔ ∃ u ∈ L, u.map f = w := Iff.rfl

/-- Transport an `NFAwtl` along a bijection on the input alphabet. -/
private def NFAwtl.mapAlpha {α β Q : Type*} (e : α ≃ β) (A : NFAwtl α Q) : NFAwtl β Q where
  tau q := e '' A.tau q
  start := A.start
  accept := A.accept
  step q b := A.step q (e.symm b)
  step_eq_empty_of_mem_tau q b hb := by
    obtain ⟨a, ha, rfl⟩ := hb
    simpa using A.step_eq_empty_of_mem_tau q a ha

private theorem NFAwtl.mapAlpha_isDeterministic {α β Q : Type*} (e : α ≃ β) {A : NFAwtl α Q}
    (hdet : A.IsDeterministic) : (A.mapAlpha e).IsDeterministic :=
  ⟨hdet.1, fun q b => hdet.2 q (e.symm b)⟩

private theorem NFAwtl.mapAlpha_language {α β Q : Type*} (e : α ≃ β) (A : NFAwtl α Q) :
    (A.mapAlpha e).language = Language.map e A.language := by
  have htau : ∀ q b, b ∈ (A.mapAlpha e).tau q ↔ e.symm b ∈ A.tau q := by
    intro q b
    simp only [NFAwtl.mapAlpha, Set.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨e.symm b, h, e.apply_symm_apply b⟩
  have hstep : ∀ (q : Q) (w : List β),
      (A.mapAlpha e).Steps (.running q w) .accept ↔
        A.Steps (.running q (w.map e.symm)) .accept := by
    intro q w
    constructor
    · intro h
      have hb : ∀ c₁ c₂, (A.mapAlpha e).Steps c₁ c₂ →
          ∀ q₁ u, c₁ = .running q₁ u → c₂ = .accept →
            A.Steps (.running q₁ (u.map e.symm)) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ u heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y b hu hx hb hq' =>
            have hu' : u.map e.symm = x.map e.symm ++ e.symm b :: y.map e.symm := by
              rw [hu]; simp
            have hx' : ∀ a ∈ x.map e.symm, a ∈ A.tau q₁ := by
              intro a ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
              exact (htau q₁ c).mp (hx c hc)
            have hb' : e.symm b ∉ A.tau q₁ := (htau q₁ b).not.mp hb
            have hstep' : A.Step (.running q₁ (u.map e.symm))
                (.running q' ((x ++ y).map e.symm)) := by
              simpa [List.map_append] using NFAwtl.Step.read hu' hx' hb' hq'
            exact Relation.ReflTransGen.head hstep' (ih q' (x ++ y) rfl h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) (A.mapAlpha e).not_steps_reject_accept
          | accept hw hf =>
            refine Relation.ReflTransGen.single (.accept (fun a ha => ?_) hf)
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
            exact (htau q₁ c).mp (hw c hc)
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) (A.mapAlpha e).not_steps_reject_accept
      exact hb _ _ h q w rfl rfl
    · intro h
      have hf : ∀ c₁ c₂, A.Steps c₁ c₂ →
          ∀ q₁ u, c₁ = .running q₁ (u.map e.symm) → c₂ = .accept →
            (A.mapAlpha e).Steps (.running q₁ u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ u heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y a hu hx ha hq' =>
            have hu' : u = x.map e ++ e a :: y.map e := by
              have := congrArg (List.map e) hu
              simpa [List.map_map, Function.comp_def] using this
            have hx' : ∀ b ∈ x.map e, b ∈ (A.mapAlpha e).tau q₁ := by
              intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
              exact (htau q₁ (e c)).mpr (by simpa using hx c hc)
            have ha' : e a ∉ (A.mapAlpha e).tau q₁ := (htau q₁ (e a)).not.mpr (by simpa using ha)
            have hstep' : (A.mapAlpha e).Step (.running q₁ u) (.running q' (x.map e ++ y.map e)) :=
              .read hu' hx' ha' (by simpa [NFAwtl.mapAlpha] using hq')
            have hxy : (x.map e ++ y.map e).map e.symm = x ++ y := by
              simp [List.map_append, List.map_map, Function.comp_def]
            exact Relation.ReflTransGen.head hstep' (ih q' (x.map e ++ y.map e) (by rw [hxy]) h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
          | accept hw hf =>
            refine Relation.ReflTransGen.single (.accept (fun b hb => ?_) hf)
            exact (htau q₁ b).mpr (hw (e.symm b) (List.mem_map_of_mem hb))
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
      exact hf _ _ h q w rfl rfl
  ext w
  simp only [NFAwtl.mem_language_iff, mem_language_map]
  constructor
  · rintro ⟨q₀, hq₀, hs⟩
    exact ⟨w.map e.symm, ⟨q₀, hq₀, (hstep q₀ w).mp hs⟩, by simp [List.map_map, Function.comp_def]⟩
  · rintro ⟨v, ⟨q₀, hq₀, hs⟩, rfl⟩
    refine ⟨q₀, hq₀, (hstep q₀ (v.map e)).mpr ?_⟩
    simpa [List.map_map, Function.comp_def] using hs

/-- Disjoint-alphabet union of two deterministic `DFAwtl`s whose start states have empty
translucency sets and accept the empty word. -/
private def NFAwtl.disjSum {α₁ α₂ Q₁ Q₂ : Type*}
    (A₁ : NFAwtl α₁ Q₁) (A₂ : NFAwtl α₂ Q₂) (q₁₀ : Q₁) (q₂₀ : Q₂) :
    NFAwtl (α₁ ⊕ α₂) (Option (Q₁ ⊕ Q₂)) where
  tau
    | none => ∅
    | some (.inl q) => Sum.inl '' A₁.tau q
    | some (.inr q) => Sum.inr '' A₂.tau q
  start := {none}
  accept :=
    {none} ∪ (Option.some ∘ Sum.inl) '' A₁.accept ∪ (Option.some ∘ Sum.inr) '' A₂.accept
  step
    | none, .inl a => (Option.some ∘ Sum.inl) '' A₁.step q₁₀ a
    | none, .inr b => (Option.some ∘ Sum.inr) '' A₂.step q₂₀ b
    | some (.inl q), .inl a => (Option.some ∘ Sum.inl) '' A₁.step q a
    | some (.inr q), .inr b => (Option.some ∘ Sum.inr) '' A₂.step q b
    | _, _ => ∅
  step_eq_empty_of_mem_tau s ch h := by
    rcases s with _ | q | q
    · exact h.elim
    · rcases ch with a | b
      · obtain ⟨a', ha', heq⟩ := h
        cases heq
        simp [A₁.step_eq_empty_of_mem_tau q a ha']
      · rfl
    · rcases ch with a | b
      · rfl
      · obtain ⟨b', hb', heq⟩ := h
        cases heq
        simp [A₂.step_eq_empty_of_mem_tau q b hb']

private theorem NFAwtl.disjSum_isDeterministic {α₁ α₂ Q₁ Q₂ : Type*}
    {A₁ : NFAwtl α₁ Q₁} {A₂ : NFAwtl α₂ Q₂} {q₁₀ : Q₁} {q₂₀ : Q₂}
    (h1 : A₁.IsDeterministic) (h2 : A₂.IsDeterministic) :
    (A₁.disjSum A₂ q₁₀ q₂₀).IsDeterministic := by
  refine ⟨⟨none, rfl⟩, fun s ch x hx y hy => ?_⟩
  rcases s with _ | q | q <;> rcases ch with a | b <;>
    simp only [NFAwtl.disjSum, Set.mem_image, Set.mem_empty_iff_false] at hx hy
  · obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [h1.2 q₁₀ a hp₁ hp₂]
  · obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [h2.2 q₂₀ b hp₁ hp₂]
  · obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [h1.2 q a hp₁ hp₂]
  · obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [h2.2 q b hp₁ hp₂]

private theorem NFAwtl.disjSum_steps_inl {α₁ α₂ Q₁ Q₂ : Type*}
    (A₁ : NFAwtl α₁ Q₁) (A₂ : NFAwtl α₂ Q₂) (q₁₀ : Q₁) (q₂₀ : Q₂) (q : Q₁)
    (w : List (α₁ ⊕ α₂)) :
    (A₁.disjSum A₂ q₁₀ q₂₀).Steps (.running (some (.inl q)) w) .accept ↔
      ∃ u : List α₁, w = u.map Sum.inl ∧ A₁.Steps (.running q u) .accept := by
  constructor
  · intro h
    have hb : ∀ c₁ c₂, (A₁.disjSum A₂ q₁₀ q₂₀).Steps c₁ c₂ →
        ∀ q₁ u, c₁ = .running (some (.inl q₁)) u → c₂ = .accept →
          ∃ v : List α₁, u = v.map Sum.inl ∧ A₁.Steps (.running q₁ v) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₁ u heq h2; subst heq
        cases h1 with
        | @read _ s' _ x y ch hu hx hch hs' =>
          cases ch with
          | inr b => simp [NFAwtl.disjSum] at hs'
          | inl a =>
            obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨v, hxy, hacc⟩ := ih q' (x ++ y) rfl h2
            have hx_lift : ∃ x₁ : List α₁, x = x₁.map Sum.inl := by
              clear hu hxy hacc hr ih
              induction x with
              | nil => exact ⟨[], rfl⟩
              | cons c xs ihx =>
                obtain ⟨a', _, rfl⟩ := hx c List.mem_cons_self
                obtain ⟨xs₁, rfl⟩ := ihx (fun d hd => hx d (List.mem_cons_of_mem _ hd))
                exact ⟨a' :: xs₁, rfl⟩
            obtain ⟨x₁, rfl⟩ := hx_lift
            have hy_lift : ∃ y₁ : List α₁, y = y₁.map Sum.inl := by
              have : ∀ c ∈ y, ∃ a' : α₁, c = Sum.inl a' := by
                intro c hc
                have hm : c ∈ v.map Sum.inl := by rw [← hxy]; exact List.mem_append_right _ hc
                obtain ⟨a', _, rfl⟩ := List.mem_map.mp hm
                exact ⟨a', rfl⟩
              clear hu hxy hacc hr ih
              induction y with
              | nil => exact ⟨[], rfl⟩
              | cons c ys ihy =>
                obtain ⟨a', rfl⟩ := this c List.mem_cons_self
                obtain ⟨ys₁, rfl⟩ := ihy (fun d hd => this d (List.mem_cons_of_mem _ hd))
                exact ⟨a' :: ys₁, rfl⟩
            obtain ⟨y₁, rfl⟩ := hy_lift
            have hveq : v = x₁ ++ y₁ := by
              apply List.map_injective_iff.mpr Sum.inl_injective
              rw [List.map_append, ← hxy]
            subst hveq
            refine ⟨x₁ ++ a :: y₁, by rw [hu]; simp,
              Relation.ReflTransGen.head (.read rfl (fun a' ha' => ?_) (fun ha => hch ⟨a, ha, rfl⟩)
                hq') hacc⟩
            obtain ⟨a'', ha'', heq⟩ := hx (Sum.inl a') (List.mem_map_of_mem ha')
            cases heq; exact ha''
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hr) (A₁.disjSum A₂ q₁₀ q₂₀).not_steps_reject_accept
        | accept hw hf =>
          have hq1_acc : q₁ ∈ A₁.accept := by
            rcases hf with (hnone | ⟨p, hp, hpe⟩) | ⟨_, _, hpe⟩
            · cases hnone
            · cases hpe; exact hp
            · cases hpe
          have hu_lift : ∃ v : List α₁, u = v.map Sum.inl ∧ ∀ a ∈ v, a ∈ A₁.tau q₁ := by
            clear hq1_acc hf h2
            induction u with
            | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
            | cons c cs ihu =>
              obtain ⟨a', ha', rfl⟩ := hw c List.mem_cons_self
              obtain ⟨vs, rfl, hvs⟩ := ihu (fun d hd => hw d (List.mem_cons_of_mem _ hd))
              refine ⟨a' :: vs, rfl, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hxv
              · exact ha'
              · exact hvs x hxv
          obtain ⟨v, rfl, hv⟩ := hu_lift
          exact ⟨v, rfl, Relation.ReflTransGen.single (.accept hv hq1_acc)⟩
        | rejectEnd _ _ =>
          exact absurd (h2 ▸ hr) (A₁.disjSum A₂ q₁₀ q₂₀).not_steps_reject_accept
    exact hb _ _ h q w rfl rfl
  · rintro ⟨u, rfl, h⟩
    have hf : ∀ c₁ c₂, A₁.Steps c₁ c₂ →
        ∀ q₁ v, c₁ = .running q₁ v → c₂ = .accept →
          (A₁.disjSum A₂ q₁₀ q₂₀).Steps (.running (some (.inl q₁)) (v.map Sum.inl)) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₁ v heq h2; subst heq
        cases h1 with
        | @read _ q' _ x y a hv hx ha hq' =>
          have hstep : (A₁.disjSum A₂ q₁₀ q₂₀).Step (.running (some (.inl q₁)) (v.map Sum.inl))
              (.running (some (.inl q')) ((x ++ y).map Sum.inl)) := by
            simpa [List.map_append] using NFAwtl.Step.read
              (A := A₁.disjSum A₂ q₁₀ q₂₀) (q := some (.inl q₁)) (q' := some (.inl q'))
              (u := x.map Sum.inl) (a := Sum.inl a) (v := y.map Sum.inl)
              (by rw [hv]; simp)
              (fun b hb => by
                obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hb; exact ⟨a', hx a' ha', rfl⟩)
              (by rintro ⟨a', ha', heq⟩; cases heq; exact ha ha')
              ⟨q', hq', rfl⟩
          exact Relation.ReflTransGen.head hstep (ih q' (x ++ y) rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A₁.not_steps_reject_accept
        | accept hv hf =>
          refine Relation.ReflTransGen.single (.accept (fun b hb => ?_) (Or.inl (Or.inr ⟨q₁, hf,
            rfl⟩)))
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hb
          exact ⟨a', hv a' ha', rfl⟩
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) A₁.not_steps_reject_accept
    exact hf _ _ h q u rfl rfl

private theorem NFAwtl.disjSum_steps_inr {α₁ α₂ Q₁ Q₂ : Type*}
    (A₁ : NFAwtl α₁ Q₁) (A₂ : NFAwtl α₂ Q₂) (q₁₀ : Q₁) (q₂₀ : Q₂) (q : Q₂)
    (w : List (α₁ ⊕ α₂)) :
    (A₁.disjSum A₂ q₁₀ q₂₀).Steps (.running (some (.inr q)) w) .accept ↔
      ∃ u : List α₂, w = u.map Sum.inr ∧ A₂.Steps (.running q u) .accept := by
  constructor
  · intro h
    have hb : ∀ c₁ c₂, (A₁.disjSum A₂ q₁₀ q₂₀).Steps c₁ c₂ →
        ∀ q₂ u, c₁ = .running (some (.inr q₂)) u → c₂ = .accept →
          ∃ v : List α₂, u = v.map Sum.inr ∧ A₂.Steps (.running q₂ v) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₂ u heq h2; subst heq
        cases h1 with
        | @read _ s' _ x y ch hu hx hch hs' =>
          cases ch with
          | inl a => simp [NFAwtl.disjSum] at hs'
          | inr b =>
            obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨v, hxy, hacc⟩ := ih q' (x ++ y) rfl h2
            have hx_lift : ∃ x₂ : List α₂, x = x₂.map Sum.inr := by
              clear hu hxy hacc hr ih
              induction x with
              | nil => exact ⟨[], rfl⟩
              | cons c xs ihx =>
                obtain ⟨b', _, rfl⟩ := hx c List.mem_cons_self
                obtain ⟨xs₂, rfl⟩ := ihx (fun d hd => hx d (List.mem_cons_of_mem _ hd))
                exact ⟨b' :: xs₂, rfl⟩
            obtain ⟨x₂, rfl⟩ := hx_lift
            have hy_lift : ∃ y₂ : List α₂, y = y₂.map Sum.inr := by
              have : ∀ c ∈ y, ∃ b' : α₂, c = Sum.inr b' := by
                intro c hc
                have hm : c ∈ v.map Sum.inr := by rw [← hxy]; exact List.mem_append_right _ hc
                obtain ⟨b', _, rfl⟩ := List.mem_map.mp hm
                exact ⟨b', rfl⟩
              clear hu hxy hacc hr ih
              induction y with
              | nil => exact ⟨[], rfl⟩
              | cons c ys ihy =>
                obtain ⟨b', rfl⟩ := this c List.mem_cons_self
                obtain ⟨ys₂, rfl⟩ := ihy (fun d hd => this d (List.mem_cons_of_mem _ hd))
                exact ⟨b' :: ys₂, rfl⟩
            obtain ⟨y₂, rfl⟩ := hy_lift
            have hveq : v = x₂ ++ y₂ := by
              apply List.map_injective_iff.mpr Sum.inr_injective
              rw [List.map_append, ← hxy]
            subst hveq
            refine ⟨x₂ ++ b :: y₂, by rw [hu]; simp,
              Relation.ReflTransGen.head (.read rfl (fun b' hb' => ?_) (fun hb => hch ⟨b, hb, rfl⟩)
                hq') hacc⟩
            obtain ⟨b'', hb'', heq⟩ := hx (Sum.inr b') (List.mem_map_of_mem hb')
            cases heq; exact hb''
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hr) (A₁.disjSum A₂ q₁₀ q₂₀).not_steps_reject_accept
        | accept hw hf =>
          have hq2_acc : q₂ ∈ A₂.accept := by
            rcases hf with (hnone | ⟨_, _, hpe⟩) | ⟨p, hp, hpe⟩
            · cases hnone
            · cases hpe
            · cases hpe; exact hp
          have hu_lift : ∃ v : List α₂, u = v.map Sum.inr ∧ ∀ b ∈ v, b ∈ A₂.tau q₂ := by
            clear hq2_acc hf h2
            induction u with
            | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
            | cons c cs ihu =>
              obtain ⟨b', hb', rfl⟩ := hw c List.mem_cons_self
              obtain ⟨vs, rfl, hvs⟩ := ihu (fun d hd => hw d (List.mem_cons_of_mem _ hd))
              refine ⟨b' :: vs, rfl, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hxv
              · exact hb'
              · exact hvs x hxv
          obtain ⟨v, rfl, hv⟩ := hu_lift
          exact ⟨v, rfl, Relation.ReflTransGen.single (.accept hv hq2_acc)⟩
        | rejectEnd _ _ =>
          exact absurd (h2 ▸ hr) (A₁.disjSum A₂ q₁₀ q₂₀).not_steps_reject_accept
    exact hb _ _ h q w rfl rfl
  · rintro ⟨u, rfl, h⟩
    have hf : ∀ c₁ c₂, A₂.Steps c₁ c₂ →
        ∀ q₂ v, c₁ = .running q₂ v → c₂ = .accept →
          (A₁.disjSum A₂ q₁₀ q₂₀).Steps (.running (some (.inr q₂)) (v.map Sum.inr)) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₂ v heq h2; subst heq
        cases h1 with
        | @read _ q' _ x y b hv hx hb hq' =>
          have hstep : (A₁.disjSum A₂ q₁₀ q₂₀).Step (.running (some (.inr q₂)) (v.map Sum.inr))
              (.running (some (.inr q')) ((x ++ y).map Sum.inr)) := by
            simpa [List.map_append] using NFAwtl.Step.read
              (A := A₁.disjSum A₂ q₁₀ q₂₀) (q := some (.inr q₂)) (q' := some (.inr q'))
              (u := x.map Sum.inr) (a := Sum.inr b) (v := y.map Sum.inr)
              (by rw [hv]; simp)
              (fun c hc => by
                obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc; exact ⟨b', hx b' hb', rfl⟩)
              (by rintro ⟨b', hb', heq⟩; cases heq; exact hb hb')
              ⟨q', hq', rfl⟩
          exact Relation.ReflTransGen.head hstep (ih q' (x ++ y) rfl h2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A₂.not_steps_reject_accept
        | accept hv hf =>
          refine Relation.ReflTransGen.single (.accept (fun c hc => ?_) (Or.inr ⟨q₂, hf, rfl⟩))
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc
          exact ⟨b', hv b' hb', rfl⟩
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) A₂.not_steps_reject_accept
    exact hf _ _ h q u rfl rfl

private theorem NFAwtl.disjSum_language {α₁ α₂ Q₁ Q₂ : Type*}
    {A₁ : NFAwtl α₁ Q₁} {A₂ : NFAwtl α₂ Q₂} {q₁₀ : Q₁} {q₂₀ : Q₂}
    (hs1 : A₁.start = {q₁₀}) (hs2 : A₂.start = {q₂₀})
    (ht1 : A₁.tau q₁₀ = ∅) (ht2 : A₂.tau q₂₀ = ∅)
    (hacc1 : q₁₀ ∈ A₁.accept) :
    (A₁.disjSum A₂ q₁₀ q₂₀).language =
      Language.map Sum.inl A₁.language + Language.map Sum.inr A₂.language := by
  ext w
  rw [NFAwtl.mem_language_iff, Language.mem_add, mem_language_map, mem_language_map]
  change (∃ s ∈ ({none} : Set (Option (Q₁ ⊕ Q₂))),
    (A₁.disjSum A₂ q₁₀ q₂₀).Steps (.running s w) .accept) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  cases w with
  | nil =>
    constructor
    · intro _
      left
      refine ⟨[], ?_, rfl⟩
      rw [NFAwtl.mem_language_iff]
      exact ⟨q₁₀, by rw [hs1]; rfl,
        Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) hacc1)⟩
    · intro _
      exact Relation.ReflTransGen.single
        (.accept (fun _ h => nomatch h) (Or.inl (Or.inl rfl)))
  | cons ch ws =>
    constructor
    · intro h
      cases h using Relation.ReflTransGen.head_induction_on with
      | head h1 hr =>
        cases h1 with
        | @read _ s' _ x y c hw hx _ hs' =>
          have hx0 : x = [] := by
            cases x with
            | nil => rfl
            | cons d _ => exact (hx d List.mem_cons_self).elim
          subst hx0
          simp only [List.nil_append, List.cons.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          cases ch with
          | inl a =>
            obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨u, rfl, hu⟩ := (A₁.disjSum_steps_inl A₂ q₁₀ q₂₀ q' ws).mp hr
            left
            refine ⟨a :: u, ?_, rfl⟩
            rw [NFAwtl.mem_language_iff]
            refine ⟨q₁₀, by rw [hs1]; rfl, Relation.ReflTransGen.head ?_ hu⟩
            exact .read (u := []) rfl (fun _ h => nomatch h) (by rw [ht1]; exact id) hq'
          | inr b =>
            obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨u, rfl, hu⟩ := (A₁.disjSum_steps_inr A₂ q₁₀ q₂₀ q' ws).mp hr
            right
            refine ⟨b :: u, ?_, rfl⟩
            rw [NFAwtl.mem_language_iff]
            refine ⟨q₂₀, by rw [hs2]; rfl, Relation.ReflTransGen.head ?_ hu⟩
            exact .read (u := []) rfl (fun _ h => nomatch h) (by rw [ht2]; exact id) hq'
        | rejectLetter _ _ _ _ => exact absurd hr (A₁.disjSum A₂ q₁₀ q₂₀).not_steps_reject_accept
        | accept hw _ => exact (hw ch List.mem_cons_self).elim
        | rejectEnd _ _ => exact absurd hr (A₁.disjSum A₂ q₁₀ q₂₀).not_steps_reject_accept
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
      · cases u with
        | nil => simp at heq
        | cons a us =>
          simp only [List.map_cons, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [NFAwtl.mem_language_iff, hs1] at hu
          obtain ⟨q, hq, hsteps⟩ := hu
          have hqe : q = q₁₀ := hq
          rw [hqe] at hsteps
          cases hsteps using Relation.ReflTransGen.head_induction_on with
          | head h1 hr =>
            cases h1 with
            | @read _ q' _ x y c hw hx _ hq' =>
              have hx0 : x = [] := by
                cases x with
                | nil => rfl
                | cons d _ => have := hx d List.mem_cons_self; rw [ht1] at this; exact this.elim
              subst hx0
              simp only [List.nil_append, List.cons.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              have hs_init : (A₁.disjSum A₂ q₁₀ q₂₀).Step
                  (.running none (Sum.inl a :: us.map Sum.inl))
                  (.running (some (.inl q')) (us.map Sum.inl)) :=
                .read (u := []) rfl (fun _ h => nomatch h) (by simp [NFAwtl.disjSum]) ⟨q', hq', rfl⟩
              exact Relation.ReflTransGen.head hs_init
                ((A₁.disjSum_steps_inl A₂ q₁₀ q₂₀ q' (us.map Sum.inl)).mpr ⟨us, rfl, hr⟩)
            | rejectLetter _ _ _ _ => exact absurd hr A₁.not_steps_reject_accept
            | accept hw _ => have := hw a List.mem_cons_self; rw [ht1] at this; exact this.elim
            | rejectEnd _ _ => exact absurd hr A₁.not_steps_reject_accept
      · cases u with
        | nil => simp at heq
        | cons b us =>
          simp only [List.map_cons, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [NFAwtl.mem_language_iff, hs2] at hu
          obtain ⟨q, hq, hsteps⟩ := hu
          have hqe : q = q₂₀ := hq
          rw [hqe] at hsteps
          cases hsteps using Relation.ReflTransGen.head_induction_on with
          | head h1 hr =>
            cases h1 with
            | @read _ q' _ x y c hw hx _ hq' =>
              have hx0 : x = [] := by
                cases x with
                | nil => rfl
                | cons d _ => have := hx d List.mem_cons_self; rw [ht2] at this; exact this.elim
              subst hx0
              simp only [List.nil_append, List.cons.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              have hs_init : (A₁.disjSum A₂ q₁₀ q₂₀).Step
                  (.running none (Sum.inr b :: us.map Sum.inr))
                  (.running (some (.inr q')) (us.map Sum.inr)) :=
                .read (u := []) rfl (fun _ h => nomatch h) (by simp [NFAwtl.disjSum]) ⟨q', hq', rfl⟩
              exact Relation.ReflTransGen.head hs_init
                ((A₁.disjSum_steps_inr A₂ q₁₀ q₂₀ q' (us.map Sum.inr)).mpr ⟨us, rfl, hr⟩)
            | rejectLetter _ _ _ _ => exact absurd hr A₂.not_steps_reject_accept
            | accept hw _ => have := hw b List.mem_cons_self; rw [ht2] at this; exact this.elim
            | rejectEnd _ _ => exact absurd hr A₂.not_steps_reject_accept

private def alpha2SumEquiv4 : (Alpha2 ⊕ Alpha2) ≃ Alpha4 where
  toFun
    | .inl .a => .a
    | .inl .b => .b
    | .inr .a => .c
    | .inr .b => .d
  invFun
    | .a => .inl .a
    | .b => .inl .b
    | .c => .inr .a
    | .d => .inr .b
  left_inv x := by rcases x with y | y <;> cases y <;> rfl
  right_inv x := by cases x <;> rfl

/-- `L_= ∪ L_{2=}'` over `{a, b, c, d}` is accepted by a `DFAwtl` (`main.tex:978-979`). -/
theorem isDFAwtlLang_langDisjUnion4 : IsDFAwtlLang langDisjUnion4 := by
  obtain ⟨Q₁, _, A₁, q₁₀, hdet₁, hs₁, ht₁, hacc₁, hlang₁⟩ := exists_dfawtl_empty_tau_langEq
  obtain ⟨Q₂, _, A₂, q₂₀, hdet₂, hs₂, ht₂, _, hlang₂⟩ := exists_dfawtl_empty_tau_langTwoEq
  let D := (A₁.disjSum A₂ q₁₀ q₂₀).mapAlpha alpha2SumEquiv4
  have hdet : D.IsDeterministic :=
    NFAwtl.mapAlpha_isDeterministic alpha2SumEquiv4 (NFAwtl.disjSum_isDeterministic hdet₁ hdet₂)
  have hlang : D.language = langDisjUnion4 := by
    rw [NFAwtl.mapAlpha_language, NFAwtl.disjSum_language hs₁ hs₂ ht₁ ht₂ hacc₁, hlang₁,
      hlang₂]
    ext w
    simp only [mem_language_map, Language.mem_add, mem_langEq_iff, mem_langTwoEq_iff,
      mem_langDisjUnion4_iff]
    have h_la : alpha2SumEquiv4 (.inl .a) = .a := rfl
    have h_lb : alpha2SumEquiv4 (.inl .b) = .b := rfl
    have h_ra : alpha2SumEquiv4 (.inr .a) = .c := rfl
    have h_rb : alpha2SumEquiv4 (.inr .b) = .d := rfl
    have hcnt_l : ∀ xs : List Alpha2,
        (xs.map (alpha2SumEquiv4 ∘ Sum.inl)).count .a = xs.count .a ∧
        (xs.map (alpha2SumEquiv4 ∘ Sum.inl)).count .b = xs.count .b ∧
        (xs.map (alpha2SumEquiv4 ∘ Sum.inl)).count .c = 0 ∧
        (xs.map (alpha2SumEquiv4 ∘ Sum.inl)).count .d = 0 := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, Function.comp_apply]
        cases x with
        | a => simp [h_la, ih]
        | b => simp [h_lb, ih]
    have hcnt_r : ∀ xs : List Alpha2,
        (xs.map (alpha2SumEquiv4 ∘ Sum.inr)).count .a = 0 ∧
        (xs.map (alpha2SumEquiv4 ∘ Sum.inr)).count .b = 0 ∧
        (xs.map (alpha2SumEquiv4 ∘ Sum.inr)).count .c = xs.count .a ∧
        (xs.map (alpha2SumEquiv4 ∘ Sum.inr)).count .d = xs.count .b := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, Function.comp_apply]
        cases x with
        | a => simp [h_ra, ih]
        | b => simp [h_rb, ih]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩
      · left
        have h := hcnt_l u
        rw [List.map_map]
        exact ⟨h.2.2.1, h.2.2.2, by rw [h.1, h.2.1, hu]⟩
      · right
        have h := hcnt_r u
        rw [List.map_map]
        exact ⟨h.1, h.2.1, by rw [h.2.2.1, h.2.2.2, hu]⟩
    · rintro (⟨hc, hd, hab⟩ | ⟨ha, hb, hcd⟩)
      · have hlift : ∃ u : List Alpha2,
            w = u.map (alpha2SumEquiv4 ∘ Sum.inl) ∧
            u.count .a = w.count .a ∧ u.count .b = w.count .b := by
          clear hab
          induction w with
          | nil => exact ⟨[], rfl, rfl, rfl⟩
          | cons x xs ih =>
            cases x with
            | a =>
              obtain ⟨us, hus, ha', hb'⟩ := ih (by simpa using hc) (by simpa using hd)
              exact ⟨.a :: us, by simp [alpha2SumEquiv4, hus], by simp [ha'], by simp [hb']⟩
            | b =>
              obtain ⟨us, hus, ha', hb'⟩ := ih (by simpa using hc) (by simpa using hd)
              exact ⟨.b :: us, by simp [alpha2SumEquiv4, hus], by simp [ha'], by simp [hb']⟩
            | c => simp at hc
            | d => simp at hd
        obtain ⟨u, hw, hua, hub⟩ := hlift
        refine ⟨u.map Sum.inl, Or.inl ⟨u, by omega, rfl⟩, ?_⟩
        rw [List.map_map, ← hw]
      · have hlift : ∃ u : List Alpha2,
            w = u.map (alpha2SumEquiv4 ∘ Sum.inr) ∧
            u.count .a = w.count .c ∧ u.count .b = w.count .d := by
          clear hcd
          induction w with
          | nil => exact ⟨[], rfl, rfl, rfl⟩
          | cons x xs ih =>
            cases x with
            | a => simp at ha
            | b => simp at hb
            | c =>
              obtain ⟨us, hus, hc', hd'⟩ := ih (by simpa using ha) (by simpa using hb)
              exact ⟨.a :: us, by simp [alpha2SumEquiv4, hus], by simp [hc'], by simp [hd']⟩
            | d =>
              obtain ⟨us, hus, hc', hd'⟩ := ih (by simpa using ha) (by simpa using hb)
              exact ⟨.b :: us, by simp [alpha2SumEquiv4, hus], by simp [hc'], by simp [hd']⟩
        obtain ⟨u, hw, huc, hud⟩ := hlift
        refine ⟨u.map Sum.inr, Or.inr ⟨u, by omega, rfl⟩, ?_⟩
        rw [List.map_map, ← hw]
  rw [← hlang]
  exact isDFAwtlLang_of_finite D hdet

end Papers.arxiv_2409_06975

end
