module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Martens, Anton Wijs, "An Evaluation of
   Massively Parallel Algorithms for DFA Minimization", arXiv:2410.22764,
   https://arxiv.org/abs/2410.22764, DOI: https://doi.org/10.4204/EPTCS.409.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Quotient

/-!
# Core DFA Definitions and Myhill–Nerode Minimization (`arXiv:2410.22764`, Section 2)

This module formalizes the preliminaries of Martens and Wijs, *An Evaluation of Massively Parallel
Algorithms for DFA Minimization* (`arXiv:2410.22764`, Section 2, `main.tex:195-248`) on top of the
canonical `Cslib.Automata.DA.FinAcc` and `Cslib.Computability.Languages.MyhillNerode` carriers.

## Main definitions

* `Papers.arxiv_2410_22764.StateEquiv`: language equivalence (indistinguishability / bisimilarity)
  between states of a DFA (`main.tex:228-238`).
* `Papers.arxiv_2410_22764.KStepEquiv`: bounded-depth state indistinguishability on words of
  length at most `k`.
* `Papers.arxiv_2410_22764.AllReachable`: standing reachability hypothesis (`main.tex:234-236`).
* `Papers.arxiv_2410_22764.IsCongruence`: right-congruence equivalence relations refining the
  accepting/non-accepting partition.
* `Papers.arxiv_2410_22764.quotientBy` and `Papers.arxiv_2410_22764.quotientDFA`: quotient DFAs
  induced by a congruence or by `StateEquiv`.

## Main results

* `Papers.arxiv_2410_22764.isCongruence_le_stateEquiv`: `StateEquiv` is the coarsest congruence
  refining `{F, Q \ F}`.
* `Papers.arxiv_2410_22764.kStepEquiv_card_sub_two_iff_stateEquiv`: Moore's diameter bound — on
  any finite DFA with `n` states, indistinguishability up to length `n - 2` coincides with full
  state equivalence.
* `Papers.arxiv_2410_22764.quotientDFA_isMinimal`: under `AllReachable`, the state-equivalence
  quotient DFA accepts `language A` and satisfies `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`.
* `Papers.arxiv_2410_22764.quotientBy_isMinimal_of_iff_stateEquiv`: any quotient DFA whose
  equivalence agrees with `StateEquiv` is minimal.
-/

public section

namespace Papers.arxiv_2410_22764

open Cslib Cslib.Automata

section BasicDFA

universe u v

variable {Q : Type u} {α : Type v}

/-- One-step unfolding of the extended transition function `δ*(q, a · w) = δ*(δ(q, a), w)`
(`main.tex:218-221`). -/
@[simp]
theorem mtr_cons (A : DA.FinAcc Q α) (q : Q) (a : α) (w : List α) :
    A.mtr q (a :: w) = A.mtr (A.tr q a) w := rfl

/-- Single-letter evaluation of `δ*(q, a) = δ(q, a)`. -/
@[simp]
theorem mtr_singleton (A : DA.FinAcc Q α) (q : Q) (a : α) :
    A.mtr q [a] = A.tr q a := rfl

/-- Evaluating a repeated letter `a^(n+1)` equals one transition after `a^n`. -/
theorem mtr_replicate_succ (A : DA.FinAcc Q α) (q : Q) (a : α) (n : ℕ) :
    A.mtr q (List.replicate (n + 1) a) = A.tr (A.mtr q (List.replicate n a)) a := by
  rw [List.replicate_succ', FLTS.mtr_concat_eq]

/-- Evaluating a repeated letter `a^n` agrees with iterating `fun s ↦ A.tr s a` `n` times. -/
theorem mtr_replicate_eq_iterate (A : DA.FinAcc Q α) (q : Q) (a : α) (n : ℕ) :
    A.mtr q (List.replicate n a) = (fun s ↦ A.tr s a)^[n] q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, mtr_cons, ih, Function.iterate_succ_apply]

/-- Membership in the language of `A` (`main.tex:223-226`). -/
theorem mem_language_iff (A : DA.FinAcc Q α) (w : List α) :
    w ∈ Acceptor.language A ↔ A.mtr A.start w ∈ A.accept := Iff.rfl

/-- Two states of a DFA are language-equivalent (indistinguishable) if every word leads from them
to states with the same acceptance status (`main.tex:228-238`). -/
def StateEquiv (A : DA.FinAcc Q α) (q₁ q₂ : Q) : Prop :=
  ∀ w : List α, A.mtr q₁ w ∈ A.accept ↔ A.mtr q₂ w ∈ A.accept

/-- Characterization of `StateEquiv`. -/
theorem stateEquiv_iff (A : DA.FinAcc Q α) (q₁ q₂ : Q) :
    StateEquiv A q₁ q₂ ↔ ∀ w : List α, A.mtr q₁ w ∈ A.accept ↔ A.mtr q₂ w ∈ A.accept := Iff.rfl

/-- `StateEquiv` is reflexive. -/
theorem StateEquiv.refl (A : DA.FinAcc Q α) (q : Q) : StateEquiv A q q :=
  fun _ ↦ Iff.rfl

/-- `StateEquiv` is symmetric. -/
theorem StateEquiv.symm {A : DA.FinAcc Q α} {q₁ q₂ : Q} (h : StateEquiv A q₁ q₂) :
    StateEquiv A q₂ q₁ :=
  fun w ↦ (h w).symm

/-- `StateEquiv` is transitive. -/
theorem StateEquiv.trans {A : DA.FinAcc Q α} {q₁ q₂ q₃ : Q}
    (h₁₂ : StateEquiv A q₁ q₂) (h₂₃ : StateEquiv A q₂ q₃) : StateEquiv A q₁ q₃ :=
  fun w ↦ (h₁₂ w).trans (h₂₃ w)

/-- `StateEquiv A` is an equivalence relation on `Q`. -/
theorem stateEquiv_equivalence (A : DA.FinAcc Q α) : Equivalence (StateEquiv A) :=
  ⟨StateEquiv.refl A, StateEquiv.symm, StateEquiv.trans⟩

/-- The `Setoid` induced by state equivalence on a DFA `A`. -/
def stateEquivSetoid (A : DA.FinAcc Q α) : Setoid Q where
  r := StateEquiv A
  iseqv := stateEquiv_equivalence A

/-- The relation of `stateEquivSetoid A` is `StateEquiv A`. -/
theorem stateEquivSetoid_r (A : DA.FinAcc Q α) (q₁ q₂ : Q) :
    (stateEquivSetoid A).r q₁ q₂ ↔ StateEquiv A q₁ q₂ := by rfl

/-- Equivalent states agree on acceptance. -/
theorem StateEquiv.accept_iff {A : DA.FinAcc Q α} {q₁ q₂ : Q} (h : StateEquiv A q₁ q₂) :
    q₁ ∈ A.accept ↔ q₂ ∈ A.accept :=
  h []

/-- State equivalence is preserved by every single-letter transition. -/
theorem StateEquiv.tr {A : DA.FinAcc Q α} {q₁ q₂ : Q} (h : StateEquiv A q₁ q₂) (a : α) :
    StateEquiv A (A.tr q₁ a) (A.tr q₂ a) :=
  fun w ↦ h (a :: w)

/-- State equivalence is preserved by every word transition. -/
theorem StateEquiv.mtr {A : DA.FinAcc Q α} {q₁ q₂ : Q} (h : StateEquiv A q₁ q₂) (w : List α) :
    StateEquiv A (A.mtr q₁ w) (A.mtr q₂ w) :=
  fun u ↦ by simpa only [FLTS.mtr_append_eq] using h (w ++ u)

/-- Two states are `k`-step equivalent if no word of length at most `k` distinguishes them. -/
def KStepEquiv (A : DA.FinAcc Q α) (k : ℕ) (q₁ q₂ : Q) : Prop :=
  ∀ w : List α, w.length ≤ k → (A.mtr q₁ w ∈ A.accept ↔ A.mtr q₂ w ∈ A.accept)

/-- Characterization of `KStepEquiv`. -/
theorem kStepEquiv_iff (A : DA.FinAcc Q α) (k : ℕ) (q₁ q₂ : Q) :
    KStepEquiv A k q₁ q₂ ↔
      ∀ w : List α, w.length ≤ k → (A.mtr q₁ w ∈ A.accept ↔ A.mtr q₂ w ∈ A.accept) := Iff.rfl

/-- `KStepEquiv` is reflexive. -/
theorem KStepEquiv.refl (A : DA.FinAcc Q α) (k : ℕ) (q : Q) : KStepEquiv A k q q :=
  fun _ _ ↦ Iff.rfl

/-- `KStepEquiv` is symmetric. -/
theorem KStepEquiv.symm {A : DA.FinAcc Q α} {k : ℕ} {q₁ q₂ : Q} (h : KStepEquiv A k q₁ q₂) :
    KStepEquiv A k q₂ q₁ :=
  fun w hw ↦ (h w hw).symm

/-- `KStepEquiv` is transitive. -/
theorem KStepEquiv.trans {A : DA.FinAcc Q α} {k : ℕ} {q₁ q₂ q₃ : Q}
    (h₁₂ : KStepEquiv A k q₁ q₂) (h₂₃ : KStepEquiv A k q₂ q₃) : KStepEquiv A k q₁ q₃ :=
  fun w hw ↦ (h₁₂ w hw).trans (h₂₃ w hw)

/-- `KStepEquiv A k` is an equivalence relation on `Q`. -/
theorem kStepEquiv_equivalence (A : DA.FinAcc Q α) (k : ℕ) : Equivalence (KStepEquiv A k) :=
  ⟨KStepEquiv.refl A k, KStepEquiv.symm, KStepEquiv.trans⟩

/-- The `Setoid` induced by `k`-step state equivalence. -/
def kStepEquivSetoid (A : DA.FinAcc Q α) (k : ℕ) : Setoid Q where
  r := KStepEquiv A k
  iseqv := kStepEquiv_equivalence A k

/-- `0`-step equivalence is agreement on accepting status. -/
theorem kStepEquiv_zero_iff (A : DA.FinAcc Q α) (q₁ q₂ : Q) :
    KStepEquiv A 0 q₁ q₂ ↔ (q₁ ∈ A.accept ↔ q₂ ∈ A.accept) := by
  constructor
  · intro h
    exact h [] (Nat.le_refl 0)
  · intro h w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    simpa only [hnil, FLTS.mtr_nil_eq] using h

/-- Inductive characterization of `(k + 1)`-step equivalence (Moore's refinement step). -/
theorem kStepEquiv_succ_iff (A : DA.FinAcc Q α) (k : ℕ) (q₁ q₂ : Q) :
    KStepEquiv A (k + 1) q₁ q₂ ↔
      KStepEquiv A k q₁ q₂ ∧ ∀ a : α, KStepEquiv A k (A.tr q₁ a) (A.tr q₂ a) := by
  constructor
  · intro h
    refine ⟨fun w hw ↦ h w (Nat.le_succ_of_le hw), fun a w hw ↦ ?_⟩
    exact h (a :: w) (by simp only [List.length_cons]; omega)
  · rintro ⟨h0, htr⟩ w hw
    cases w with
    | nil => exact h0 [] (Nat.zero_le k)
    | cons a u =>
      exact htr a u (by simp only [List.length_cons] at hw; omega)

/-- `KStepEquiv` is antitone in the step bound `k`. -/
theorem KStepEquiv.antitone {A : DA.FinAcc Q α} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {q₁ q₂ : Q}
    (h : KStepEquiv A k₂ q₁ q₂) : KStepEquiv A k₁ q₁ q₂ :=
  fun w hw ↦ h w (Nat.le_trans hw hle)

/-- Full state equivalence implies `k`-step equivalence for every `k`. -/
theorem StateEquiv.toKStepEquiv {A : DA.FinAcc Q α} {q₁ q₂ : Q} (h : StateEquiv A q₁ q₂) (k : ℕ) :
    KStepEquiv A k q₁ q₂ :=
  fun w _ ↦ h w

/-- Two states are `StateEquiv` iff they are `KStepEquiv` for all `k`. -/
theorem stateEquiv_iff_forall_kStepEquiv (A : DA.FinAcc Q α) (q₁ q₂ : Q) :
    StateEquiv A q₁ q₂ ↔ ∀ k, KStepEquiv A k q₁ q₂ :=
  ⟨fun h k ↦ h.toKStepEquiv k, fun h w ↦ h w.length w (Nat.le_refl _)⟩

/-- A relation `R` on `Q` is a DFA congruence if it is an equivalence relation respecting
acceptance and transitions (`main.tex:236-238`). -/
structure IsCongruence (A : DA.FinAcc Q α) (R : Q → Q → Prop) : Prop where
  /-- `R` is an equivalence relation on `Q`. -/
  iseqv : Equivalence R
  /-- Related states have the same acceptance status. -/
  accept_iff : ∀ q₁ q₂, R q₁ q₂ → (q₁ ∈ A.accept ↔ q₂ ∈ A.accept)
  /-- `R` is preserved by every transition. -/
  tr : ∀ q₁ q₂ a, R q₁ q₂ → R (A.tr q₁ a) (A.tr q₂ a)

/-- `StateEquiv A` is a congruence on `A`. -/
theorem isCongruence_stateEquiv (A : DA.FinAcc Q α) : IsCongruence A (StateEquiv A) :=
  ⟨stateEquiv_equivalence A, fun _ _ h ↦ h.accept_iff, fun _ _ a h ↦ h.tr a⟩

/-- Every congruence on `A` refines `StateEquiv A` (so `StateEquiv A` is the coarsest congruence).
-/
theorem isCongruence_le_stateEquiv {A : DA.FinAcc Q α} {R : Q → Q → Prop} (hR : IsCongruence A R)
    {q₁ q₂ : Q} (h : R q₁ q₂) : StateEquiv A q₁ q₂ := by
  intro w
  induction w generalizing q₁ q₂ with
  | nil => exact hR.accept_iff q₁ q₂ h
  | cons a u ih => exact ih (hR.tr q₁ q₂ a h)

/-- If `KStepEquiv A (k + 1)` coincides with `KStepEquiv A k`, then `KStepEquiv A k` already equals
`StateEquiv A`. -/
theorem kStepEquiv_eq_stateEquiv_of_stable (A : DA.FinAcc Q α) (k : ℕ)
    (hstable : ∀ q₁ q₂, KStepEquiv A k q₁ q₂ → KStepEquiv A (k + 1) q₁ q₂) :
    ∀ q₁ q₂, KStepEquiv A k q₁ q₂ ↔ StateEquiv A q₁ q₂ := by
  have hcong : IsCongruence A (KStepEquiv A k) := by
    refine ⟨kStepEquiv_equivalence A k, ?_, ?_⟩
    · intro q₁ q₂ h
      exact h [] (Nat.zero_le k)
    · intro q₁ q₂ a h
      exact ((kStepEquiv_succ_iff A k q₁ q₂).mp (hstable q₁ q₂ h)).2 a
  intro q₁ q₂
  exact ⟨isCongruence_le_stateEquiv hcong, fun h ↦ h.toKStepEquiv k⟩

/-- Standing reachability assumption from `main.tex:234-236`: every state of `A` is reachable from
the initial state `A.start`. -/
def AllReachable (A : DA.FinAcc Q α) : Prop :=
  ∀ q : Q, ∃ w : List α, A.mtr A.start w = q

/-- Characterization of `AllReachable`. -/
theorem allReachable_iff (A : DA.FinAcc Q α) :
    AllReachable A ↔ ∀ q : Q, ∃ w : List α, A.mtr A.start w = q := Iff.rfl

/-- Extract a reaching word for any state under `AllReachable`. -/
theorem AllReachable.exists_word {A : DA.FinAcc Q α} (hreach : AllReachable A) (q : Q) :
    ∃ w : List α, A.mtr A.start w = q :=
  hreach q

/-- Quotient DFA of `A` with respect to a congruence `R`. -/
def quotientBy (A : DA.FinAcc Q α) (R : Q → Q → Prop) (hR : IsCongruence A R) :
    DA.FinAcc (Quotient ⟨R, hR.iseqv⟩) α where
  tr := Quotient.lift (fun q a ↦ ⟦A.tr q a⟧) (by
    intro q₁ q₂ h
    funext a
    exact Quotient.sound (hR.tr q₁ q₂ a h))
  start := ⟦A.start⟧
  accept := {c | Quotient.lift (fun q ↦ q ∈ A.accept) (by
    intro q₁ q₂ h
    exact propext (hR.accept_iff q₁ q₂ h)) c}

/-- Single-step transition on `quotientBy` commutes with the quotient map. -/
@[simp]
theorem quotientBy_tr (A : DA.FinAcc Q α) (R : Q → Q → Prop) (hR : IsCongruence A R)
    (q : Q) (a : α) :
    (quotientBy A R hR).tr ⟦q⟧ a = ⟦A.tr q a⟧ := by
  rfl

/-- Multistep transition on `quotientBy` commutes with the quotient map. -/
theorem quotientBy_mtr (A : DA.FinAcc Q α) (R : Q → Q → Prop) (hR : IsCongruence A R)
    (q : Q) (w : List α) :
    (quotientBy A R hR).mtr ⟦q⟧ w = ⟦A.mtr q w⟧ := by
  induction w generalizing q with
  | nil => rfl
  | cons a u ih =>
    simpa only [mtr_cons, quotientBy_tr] using ih (A.tr q a)

/-- Accepting membership in `quotientBy` agrees with `A.accept`. -/
@[simp]
theorem quotientBy_mem_accept (A : DA.FinAcc Q α) (R : Q → Q → Prop) (hR : IsCongruence A R)
    (q : Q) :
    (⟦q⟧ : Quotient ⟨R, hR.iseqv⟩) ∈ (quotientBy A R hR).accept ↔ q ∈ A.accept := by
  rfl

/-- Start state of `quotientBy` is the equivalence class of `A.start`. -/
@[simp]
theorem quotientBy_start (A : DA.FinAcc Q α) (R : Q → Q → Prop) (hR : IsCongruence A R) :
    (quotientBy A R hR).start = ⟦A.start⟧ := by
  rfl

/-- Taking the quotient of `A` by any congruence preserves its recognized language. -/
theorem quotientBy_language_eq (A : DA.FinAcc Q α) (R : Q → Q → Prop) (hR : IsCongruence A R) :
    Acceptor.language (quotientBy A R hR) = Acceptor.language A := by
  ext w
  simp only [mem_language_iff, quotientBy_start, quotientBy_mtr, quotientBy_mem_accept]

/-- Canonical state-equivalence quotient DFA `A / ~_A`. -/
def quotientDFA (A : DA.FinAcc Q α) : DA.FinAcc (Quotient (stateEquivSetoid A)) α :=
  quotientBy A (StateEquiv A) (isCongruence_stateEquiv A)

/-- The state-equivalence quotient DFA accepts the same language as `A`. -/
theorem quotientDFA_language_eq (A : DA.FinAcc Q α) :
    Acceptor.language (quotientDFA A) = Acceptor.language A :=
  quotientBy_language_eq A (StateEquiv A) (isCongruence_stateEquiv A)

end BasicDFA

section MooreDiameter

universe u v

variable {Q : Type u} {α : Type v}

/-- Surjection from `(k + 1)`-step equivalence classes onto `k`-step equivalence classes. -/
private def kStepProj (A : DA.FinAcc Q α) (k : ℕ) :
    Quotient (kStepEquivSetoid A (k + 1)) → Quotient (kStepEquivSetoid A k) :=
  Quotient.map id (fun _ _ h ↦ h.antitone (Nat.le_succ k))

private theorem kStepProj_surjective (A : DA.FinAcc Q α) (k : ℕ) :
    Function.Surjective (kStepProj A k) := by
  intro c
  induction c using Quotient.inductionOn with
  | h q => exact ⟨⟦q⟧, rfl⟩

/-- If the number of `(k + 1)`-step equivalence classes equals the number of `k`-step equivalence
classes, then `KStepEquiv A (k + 1)` equals `KStepEquiv A k`. -/
private theorem kStepEquiv_stable_of_card_eq [Finite Q] (A : DA.FinAcc Q α) (k : ℕ)
    (hcard : Nat.card (Quotient (kStepEquivSetoid A (k + 1))) =
      Nat.card (Quotient (kStepEquivSetoid A k))) :
    ∀ q₁ q₂, KStepEquiv A k q₁ q₂ → KStepEquiv A (k + 1) q₁ q₂ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (Quotient (kStepEquivSetoid A (k + 1))) := Quotient.fintype _
  have : Fintype (Quotient (kStepEquivSetoid A k)) := Quotient.fintype _
  have hsurj : Function.Surjective (kStepProj A k) := kStepProj_surjective A k
  have hcard' : Fintype.card (Quotient (kStepEquivSetoid A (k + 1))) =
      Fintype.card (Quotient (kStepEquivSetoid A k)) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hinj : Function.Injective (kStepProj A k) :=
    (Fintype.bijective_iff_surjective_and_card (kStepProj A k)).mpr ⟨hsurj, hcard'⟩ |>.1
  intro q₁ q₂ h
  have hq : kStepProj A k ⟦q₁⟧ = kStepProj A k ⟦q₂⟧ := Quotient.sound h
  exact Quotient.exact (hinj hq)

private theorem kStepCard_le_succ [Finite Q] (A : DA.FinAcc Q α) (k : ℕ) :
    Nat.card (Quotient (kStepEquivSetoid A k)) ≤
      Nat.card (Quotient (kStepEquivSetoid A (k + 1))) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (Quotient (kStepEquivSetoid A (k + 1))) := Quotient.fintype _
  have : Fintype (Quotient (kStepEquivSetoid A k)) := Quotient.fintype _
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (kStepProj A k) (kStepProj_surjective A k)

private theorem kStepCard_le_card [Fintype Q] (A : DA.FinAcc Q α) (k : ℕ) :
    Nat.card (Quotient (kStepEquivSetoid A k)) ≤ Fintype.card Q := by
  classical
  have : Fintype (Quotient (kStepEquivSetoid A k)) := Quotient.fintype _
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (Quotient.mk (kStepEquivSetoid A k)) Quotient.mk_surjective

private theorem two_le_kStepCard_zero [Finite Q] (A : DA.FinAcc Q α)
    (hacc : ∃ q, q ∈ A.accept) (hrej : ∃ q, q ∉ A.accept) :
    2 ≤ Nat.card (Quotient (kStepEquivSetoid A 0)) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (Quotient (kStepEquivSetoid A 0)) := Quotient.fintype _
  simp only [Nat.card_eq_fintype_card]
  obtain ⟨qf, hqf⟩ := hacc
  obtain ⟨qn, hqn⟩ := hrej
  have hne : (⟦qf⟧ : Quotient (kStepEquivSetoid A 0)) ≠ ⟦qn⟧ := by
    intro heq
    have h0 : KStepEquiv A 0 qf qn := Quotient.exact heq
    exact hqn ((kStepEquiv_zero_iff A qf qn).mp h0 |>.mp hqf)
  exact Fintype.one_lt_card_iff.mpr ⟨⟦qf⟧, ⟦qn⟧, hne⟩

/-- Moore's diameter bound: on any finite DFA `A` with `n = Fintype.card Q` states, two states are
language-equivalent if and only if no word of length at most `n - 2` distinguishes them. -/
theorem kStepEquiv_card_sub_two_iff_stateEquiv [Fintype Q] (A : DA.FinAcc Q α) (q₁ q₂ : Q) :
    KStepEquiv A (Fintype.card Q - 2) q₁ q₂ ↔ StateEquiv A q₁ q₂ := by
  classical
  by_cases htriv : (∀ q, q ∈ A.accept) ∨ (∀ q, q ∉ A.accept)
  · constructor
    · intro _ w
      rcases htriv with hall | hnone
      · exact ⟨fun _ ↦ hall _, fun _ ↦ hall _⟩
      · exact ⟨fun h ↦ (hnone _ h).elim, fun h ↦ (hnone _ h).elim⟩
    · intro h
      exact h.toKStepEquiv _
  · push Not at htriv
    obtain ⟨⟨qn, hqn⟩, ⟨qf, hqf⟩⟩ := htriv
    have h2 : 2 ≤ Nat.card (Quotient (kStepEquivSetoid A 0)) :=
      two_le_kStepCard_zero A ⟨qf, hqf⟩ ⟨qn, hqn⟩
    have hn : 2 ≤ Fintype.card Q := Nat.le_trans h2 (kStepCard_le_card A 0)
    -- If every step k < n - 1 strictly increased class count, step n - 1 has ≥ n + 1 classes.
    have hex : ∃ k ≤ Fintype.card Q - 2,
        Nat.card (Quotient (kStepEquivSetoid A (k + 1))) =
          Nat.card (Quotient (kStepEquivSetoid A k)) := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ j ≤ Fintype.card Q - 1,
          2 + j ≤ Nat.card (Quotient (kStepEquivSetoid A j)) := by
        intro j hj
        induction j with
        | zero => simpa only [Nat.add_zero] using h2
        | succ j ih =>
          have hlt : Nat.card (Quotient (kStepEquivSetoid A j)) <
              Nat.card (Quotient (kStepEquivSetoid A (j + 1))) :=
            lt_of_le_of_ne (kStepCard_le_succ A j) (Ne.symm (hno j (by omega)))
          have hih := ih (by omega)
          omega
      have htop := hgrow (Fintype.card Q - 1) (Nat.le_refl _)
      have hbound := kStepCard_le_card A (Fintype.card Q - 1)
      omega
    obtain ⟨k, hk, hcard⟩ := hex
    have hst := kStepEquiv_eq_stateEquiv_of_stable A k (kStepEquiv_stable_of_card_eq A k hcard)
    constructor
    · intro h
      exact (hst q₁ q₂).mp (h.antitone hk)
    · intro h
      exact h.toKStepEquiv _

/-- Every pair of inequivalent states in a finite `n`-state DFA has a distinguishing word of length
at most `n - 2`. -/
theorem exists_distinguishing_word_le_card_sub_two [Fintype Q] (A : DA.FinAcc Q α)
    {q₁ q₂ : Q} (hne : ¬ StateEquiv A q₁ q₂) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 2 ∧
      (A.mtr q₁ w ∈ A.accept ↔ A.mtr q₂ w ∉ A.accept) := by
  have hk : ¬ KStepEquiv A (Fintype.card Q - 2) q₁ q₂ := by
    rwa [kStepEquiv_card_sub_two_iff_stateEquiv]
  rw [kStepEquiv_iff] at hk
  push Not at hk
  obtain ⟨w, hlen, hdiff⟩ := hk
  refine ⟨w, hlen, ?_⟩
  by_cases h1 : A.mtr q₁ w ∈ A.accept <;> by_cases h2 : A.mtr q₂ w ∈ A.accept <;>
    simp_all

end MooreDiameter

section Minimality

variable {Q : Type} {α : Type}

/-- Under `AllReachable`, the state-equivalence quotient of `A` is canonically bijective with
`Cslib`'s `NerodeQuotient` of `language A`. -/
noncomputable def quotientDFAEquivNerode (A : DA.FinAcc Q α) (hreach : AllReachable A) :
    Quotient (stateEquivSetoid A) ≃ (Acceptor.language A).NerodeQuotient where
  toFun := Quotient.lift (fun q ↦ ⟦Classical.choose (hreach.exists_word q)⟧) (by
    intro q₁ q₂ h
    apply Quotient.sound
    change ((Acceptor.language A).NerodeCongruence).r _ _
    rw [Language.da_nerodeCongruence_iff]
    rw [Classical.choose_spec (hreach.exists_word q₁),
      Classical.choose_spec (hreach.exists_word q₂)]
    exact h)
  invFun := Quotient.lift (fun w ↦ ⟦A.mtr A.start w⟧) (by
    intro w₁ w₂ h
    apply Quotient.sound
    exact (Language.da_nerodeCongruence_iff A w₁ w₂).mp h)
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h q =>
      change ⟦A.mtr A.start (Classical.choose (hreach.exists_word q))⟧ = ⟦q⟧
      rw [Classical.choose_spec (hreach.exists_word q)]
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h w =>
      change ⟦Classical.choose (hreach.exists_word (A.mtr A.start w))⟧ = ⟦w⟧
      apply Quotient.sound
      change ((Acceptor.language A).NerodeCongruence).r _ _
      rw [Language.da_nerodeCongruence_iff,
        Classical.choose_spec (hreach.exists_word (A.mtr A.start w))]
      exact StateEquiv.refl A _

/-- Under `AllReachable`, `quotientDFA A` is a minimal DFA for `language A` in the sense of
`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton` (`main.tex:228-238`). -/
theorem quotientDFA_isMinimal (A : DA.FinAcc Q α) (hreach : AllReachable A) :
    (quotientDFA A).IsMinimalAutomaton (Acceptor.language A) := by
  refine ⟨quotientDFA_language_eq A, ?_⟩
  exact Nat.card_congr (quotientDFAEquivNerode A hreach)

/-- Under `AllReachable`, every finite DFA accepting `language A` has at least as many states as
`quotientDFA A` (`main.tex:228-230`). -/
theorem quotientDFA_card_le (A : DA.FinAcc Q α) (hreach : AllReachable A)
    {Q' : Type} [Finite Q'] (B : DA.FinAcc Q' α)
    (hlang : Acceptor.language B = Acceptor.language A) :
    Nat.card (Quotient (stateEquivSetoid A)) ≤ Nat.card Q' := by
  rw [(quotientDFA_isMinimal A hreach).2, ← hlang]
  exact Language.dfa_num_state_min

/-- Any quotient DFA whose equivalence relation coincides with `StateEquiv A` is minimal under
`AllReachable`. -/
theorem quotientBy_isMinimal_of_iff_stateEquiv (A : DA.FinAcc Q α) (hreach : AllReachable A)
    (R : Q → Q → Prop) (hR : IsCongruence A R) (hiff : ∀ q₁ q₂, R q₁ q₂ ↔ StateEquiv A q₁ q₂) :
    (quotientBy A R hR).IsMinimalAutomaton (Acceptor.language A) := by
  refine ⟨quotientBy_language_eq A R hR, ?_⟩
  have heq : Quotient ⟨R, hR.iseqv⟩ ≃ Quotient (stateEquivSetoid A) :=
    { toFun := Quotient.map id (fun _ _ h ↦ (hiff _ _).mp h)
      invFun := Quotient.map id (fun _ _ h ↦ (hiff _ _).mpr h)
      left_inv := fun c ↦ Quotient.inductionOn c (fun _ ↦ rfl)
      right_inv := fun c ↦ Quotient.inductionOn c (fun _ ↦ rfl) }
  exact (Nat.card_congr heq).trans (quotientDFA_isMinimal A hreach).2

/-- A reachable DFA whose `StateEquiv` is equality is already minimal (`main.tex:228-238`). -/
theorem isMinimal_of_stateEquiv_eq (A : DA.FinAcc Q α) (hreach : AllReachable A)
    (hmin : ∀ q₁ q₂, StateEquiv A q₁ q₂ → q₁ = q₂) :
    A.IsMinimalAutomaton (Acceptor.language A) := by
  refine ⟨rfl, ?_⟩
  have heq : Q ≃ Quotient (stateEquivSetoid A) :=
    { toFun := Quotient.mk (stateEquivSetoid A)
      invFun := Quotient.lift id (fun _ _ h ↦ hmin _ _ h)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ Quotient.inductionOn c (fun _ ↦ rfl) }
  exact (Nat.card_congr heq).trans (quotientDFA_isMinimal A hreach).2

/-- Congruence induced by a block-labeling function `b : Q → β` whose fibers coincide with
`StateEquiv A`. -/
theorem isCongruence_of_block_iff_stateEquiv {β : Type*} (A : DA.FinAcc Q α) (b : Q → β)
    (hiff : ∀ q₁ q₂, b q₁ = b q₂ ↔ StateEquiv A q₁ q₂) :
    IsCongruence A (fun q₁ q₂ ↦ b q₁ = b q₂) := by
  refine ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, ?_, ?_⟩
  · intro q₁ q₂ h
    exact ((hiff q₁ q₂).mp h).accept_iff
  · intro q₁ q₂ a h
    exact (hiff _ _).mpr (((hiff q₁ q₂).mp h).tr a)

/-- Minimality of the quotient DFA represented by a block-labeling array `b` whenever
`b q₁ = b q₂ ↔ StateEquiv A q₁ q₂`. -/
theorem block_quotient_isMinimal {β : Type*} (A : DA.FinAcc Q α) (hreach : AllReachable A)
    (b : Q → β) (hiff : ∀ q₁ q₂, b q₁ = b q₂ ↔ StateEquiv A q₁ q₂) :
    (quotientBy A (fun q₁ q₂ ↦ b q₁ = b q₂)
      (isCongruence_of_block_iff_stateEquiv A b hiff)).IsMinimalAutomaton
      (Acceptor.language A) :=
  quotientBy_isMinimal_of_iff_stateEquiv A hreach _ _ hiff

end Minimality

end Papers.arxiv_2410_22764
