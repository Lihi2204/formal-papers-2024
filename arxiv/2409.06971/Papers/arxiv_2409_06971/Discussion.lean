module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Carolina Haase, Stefan
   Hoffmann, Mikhail Volkov, "Winning Strategies for the Synchronization Game on Subclasses of
   Finite Automata", arXiv:2409.06971, https://arxiv.org/abs/2409.06971, DOI:
   https://doi.org/10.4204/EPTCS.407.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Prod
public import Mathlib.Computability.Language
public import Papers.arxiv_2409_06971.Corollaries
public import Papers.arxiv_2409_06971.Pseudovariety

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Discussion, Closure Properties, the Automaton `M`, Černý Automata, and Open Questions

This module formalizes Section 4.2 of Fernau, Haase, Hoffmann, and Volkov, *Winning Strategies for
the Synchronization Game on Subclasses of Finite Automata* (`arXiv:2409.06971`, DOI
`10.4204/EPTCS.407.6`).

## Main definitions

* `addResetLetter`: adjoining a letter `none` acting as a fixed reset word `w₀` (preserving the
  transition monoid while turning any synchronizing DFA into an A-automaton).
* `subautomaton`, `piAutomaton`: subautomata and indexed direct products of DFAs.
* `minimalAutomatonABStar`: the 3-state minimal automaton `M` of the language `(ab)*`.
* `cernyAutomaton`, `cernyResetWord`: the `n`-state Černý automata `C_n` and their reset words
  of length `(n - 1)²`.
* `Question1Pseudovariety` (Question 1, `que:pseudo`) and `Question2ResetLength` (Question 2,
  `que:length`): formal `Prop` statements of the two open questions of Section 4.2.
* `nonDegenerateDSWitness`: a concrete 3-state, 2-letter non-commutative, non-definite
  synchronizing DS-automaton witnessing joint non-vacuity of Theorem 1.

## Main results

* `transitionMonoid_addResetLetter`, `isAAutomaton_addResetLetter`,
  `exists_same_transitionMonoid_aAutomaton_and_not`: being an A-automaton is not a property of
  the transition monoid alone.
* `isAAutomaton_subautomaton`, `isAAutomaton_of_surjective_hom`, `isAAutomaton_prod`,
  `isAAutomaton_pi`: closure of A-automata under subautomata, homomorphic images, and finite
  direct products.
* `minimalAutomatonABStar_accepts_eq_kstar`,
  `transitionMonoid_minimalAutomatonABStar_mulEquiv_brandtB2One`,
  `not_isDSAutomaton_minimalAutomatonABStar`, `isAAutomaton_minimalAutomatonABStar`:
  complete verification of `M` (language `(ab)*`, transition monoid `B₂¹ ∉ DS`, reset by `a²` and
  `b²` of length 2, and winning for Alice).
* `cernyAutomaton_isSyncTrace_cernyResetWord`, `exists_bobWinningStrategy_cernyAutomaton`,
  `not_isAAutomaton_cernyAutomaton`: for every `n ≥ 3`, `C_n` is synchronizing (via a word of
  length `(n - 1)²`) and Bob has a winning strategy.
* `theorem1_nondegenerate_witness`: intended-domain non-vacuity witness for Theorem 1.
-/

public section

namespace Papers.arxiv_2409_06971

universe u v

/-! ### Non-Monoid-Invariance of A-Automata (Section 4.2) -/

section NonMonoidInvariance

variable {Q : Type u} {α : Type v}

/-- Adjoin a fresh letter `none` acting as a fixed word `w₀` to a DFA `A`. -/
def addResetLetter (A : Cslib.FLTS Q α) (w₀ : List α) : Cslib.FLTS Q (Option α) where
  tr q
    | some a => A.tr q a
    | none => A.mtr q w₀

/-- Adjoining a letter whose action agrees with an existing word `w₀` preserves the transition
monoid: `T(A') = T(A)`. -/
theorem transitionMonoid_addResetLetter (A : Cslib.FLTS Q α) (w₀ : List α) :
    transitionMonoid (addResetLetter A w₀) = transitionMonoid A := by
  apply le_antisymm
  · rw [transitionMonoid_le_iff]
    intro x
    cases x with
    | none =>
      have h : letterTransformation (addResetLetter A w₀) none = wordTransformation A w₀ := by
        apply MulOpposite.unop_injective
        funext q
        simp only [letterTransformation_unop, wordTransformation_unop]
        rfl
      rw [h]
      exact wordTransformation_mem_transitionMonoid A w₀
    | some a =>
      have h : letterTransformation (addResetLetter A w₀) (some a) =
          letterTransformation A a := by
        apply MulOpposite.unop_injective
        funext q
        simp only [letterTransformation_unop]
        rfl
      rw [h]
      exact letterTransformation_mem_transitionMonoid A a
  · rw [transitionMonoid_le_iff]
    intro a
    have h : letterTransformation A a = letterTransformation (addResetLetter A w₀) (some a) := by
      apply MulOpposite.unop_injective
      funext q
      simp only [letterTransformation_unop]
      rfl
    rw [h]
    exact letterTransformation_mem_transitionMonoid (addResetLetter A w₀) (some a)

/-- If `w₀` is a reset word for `A`, then Alice wins `addResetLetter A w₀` in one move by playing
`none`. -/
theorem isAAutomaton_addResetLetter (A : Cslib.FLTS Q α) {w₀ : List α} (hw₀ : A.IsSyncTrace w₀) :
    IsAAutomaton (addResetLetter A w₀) := by
  refine (isAAutomaton_iff _).mpr (Or.inr ⟨fun _ ↦ none, (aliceWinningStrategy_iff _ _).mpr ?_⟩)
  intro σB
  refine ⟨1, ?_⟩
  have h1 : playWord (fun _ ↦ (none : Option α)) σB 1 = [none] := by
    simp [playWord_succ, playWord_zero]
  rw [h1]
  intro q₁ q₂
  exact hw₀ q₁ q₂

/-- Being an A-automaton is not a property of the transition monoid alone: there exist two
synchronizing DFAs on the same 3-element state set with identical transition monoids, one an
A-automaton and the other not. -/
theorem exists_same_transitionMonoid_aAutomaton_and_not :
    ∃ (A' : Cslib.FLTS (Fin 3) (Option (Fin 2))),
      transitionMonoid A' = transitionMonoid section3Example ∧
      IsAAutomaton A' ∧
      ¬ IsAAutomaton section3Example :=
  ⟨addResetLetter section3Example [0, 1, 0],
    transitionMonoid_addResetLetter section3Example [0, 1, 0],
    isAAutomaton_addResetLetter section3Example section3Example_isSyncTrace_aba,
    not_isAAutomaton_section3Example⟩

end NonMonoidInvariance

/-! ### Closure of A-Automata Under Subautomata, Homomorphic Images, and Products -/

section ClosureProperties

variable {Q Q₁ Q₂ : Type*} {α : Type*}

/-- The subautomaton induced on a transition-closed subset `P ⊆ Q`. -/
def subautomaton (A : Cslib.FLTS Q α) (P : Set Q) (hP : ∀ q ∈ P, ∀ a : α, A.tr q a ∈ P) :
    Cslib.FLTS P α where
  tr q a := ⟨A.tr q.1 a, hP q.1 q.2 a⟩

private theorem subautomaton_mtr_val (A : Cslib.FLTS Q α) (P : Set Q)
    (hP : ∀ q ∈ P, ∀ a : α, A.tr q a ∈ P) (q : P) (w : List α) :
    ((subautomaton A P hP).mtr q w).1 = A.mtr q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    change ((subautomaton A P hP).mtr ((subautomaton A P hP).tr q a) rest).1 =
      A.mtr (A.tr q.1 a) rest
    exact ih ((subautomaton A P hP).tr q a)

/-- The property of being an A-automaton is inherited by subautomata (Section 4.2). -/
theorem isAAutomaton_subautomaton (A : Cslib.FLTS Q α) (P : Set Q)
    (hP : ∀ q ∈ P, ∀ a : α, A.tr q a ∈ P) (hA : IsAAutomaton A) :
    IsAAutomaton (subautomaton A P hP) := by
  have hsync_sub : ∀ w : List α, A.IsSyncTrace w → (subautomaton A P hP).IsSyncTrace w := by
    intro w hw q₁ q₂
    apply Subtype.ext
    rw [subautomaton_mtr_val, subautomaton_mtr_val]
    exact hw q₁.1 q₂.1
  rcases (isAAutomaton_iff A).mp hA with h0 | ⟨σA, hσA⟩
  · exact (isAAutomaton_iff _).mpr (Or.inl (hsync_sub [] h0))
  · refine (isAAutomaton_iff _).mpr (Or.inr ⟨σA, (aliceWinningStrategy_iff _ σA).mpr fun σB ↦ ?_⟩)
    obtain ⟨n, hn⟩ := (aliceWinningStrategy_iff A σA).mp hσA σB
    exact ⟨n, hsync_sub _ hn⟩

private theorem hom_mtr (A₁ : Cslib.FLTS Q₁ α) (A₂ : Cslib.FLTS Q₂ α) (f : Q₁ → Q₂)
    (hf : ∀ q a, f (A₁.tr q a) = A₂.tr (f q) a) (q : Q₁) (w : List α) :
    f (A₁.mtr q w) = A₂.mtr (f q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    change f (A₁.mtr (A₁.tr q a) rest) = A₂.mtr (A₂.tr (f q) a) rest
    rw [ih, hf]

/-- The property of being an A-automaton is inherited by homomorphic images (Section 4.2). -/
theorem isAAutomaton_of_surjective_hom (A₁ : Cslib.FLTS Q₁ α) (A₂ : Cslib.FLTS Q₂ α)
    (f : Q₁ → Q₂) (hsurj : Function.Surjective f)
    (hhom : ∀ q a, f (A₁.tr q a) = A₂.tr (f q) a) (hA₁ : IsAAutomaton A₁) :
    IsAAutomaton A₂ := by
  have hsync_hom : ∀ w : List α, A₁.IsSyncTrace w → A₂.IsSyncTrace w := by
    intro w hw p₁ p₂
    obtain ⟨q₁, rfl⟩ := hsurj p₁
    obtain ⟨q₂, rfl⟩ := hsurj p₂
    rw [← hom_mtr A₁ A₂ f hhom, ← hom_mtr A₁ A₂ f hhom, hw q₁ q₂]
  rcases (isAAutomaton_iff A₁).mp hA₁ with h0 | ⟨σA, hσA⟩
  · exact (isAAutomaton_iff A₂).mpr (Or.inl (hsync_hom [] h0))
  · refine (isAAutomaton_iff A₂).mpr (Or.inr ⟨σA, (aliceWinningStrategy_iff A₂ σA).mpr fun σB ↦ ?_⟩)
    obtain ⟨n, hn⟩ := (aliceWinningStrategy_iff A₁ σA).mp hσA σB
    exact ⟨n, hsync_hom _ hn⟩

private theorem playWord_eq_of_eq_on_prefixes (σ₁ σ₂ σB : List α → α) (m : ℕ)
    (h : ∀ k < m, k % 2 = 0 → σ₁ (playWord σ₁ σB k) = σ₂ (playWord σ₁ σB k)) :
    playWord σ₁ σB m = playWord σ₂ σB m := by
  induction m with
  | zero => simp [playWord_zero]
  | succ k ih =>
    have hk : playWord σ₁ σB k = playWord σ₂ σB k := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    rw [playWord_succ, playWord_succ, ← hk]
    by_cases he : k % 2 = 0
    · simp [he, h k (Nat.lt_succ_self k) he]
    · simp [he]

private theorem playWord_shift (σA σ₂ σB : List α → α) (t₀ : ℕ)
    (hshift : ∀ k : ℕ, k % 2 = 0 →
      σA (playWord σA σB (2 * t₀) ++ playWord σ₂ (fun u ↦ σB (playWord σA σB (2 * t₀) ++ u)) k) =
        σ₂ (playWord σ₂ (fun u ↦ σB (playWord σA σB (2 * t₀) ++ u)) k)) :
    ∀ k : ℕ,
      playWord σA σB (2 * t₀ + k) =
        playWord σA σB (2 * t₀) ++
          playWord σ₂ (fun u ↦ σB (playWord σA σB (2 * t₀) ++ u)) k := by
  set w₀ := playWord σA σB (2 * t₀)
  set σB₂ : List α → α := fun u ↦ σB (w₀ ++ u)
  intro k
  induction k with
  | zero => simp [w₀, playWord_zero]
  | succ k ih =>
    have hmod : (2 * t₀ + k) % 2 = k % 2 := by omega
    rw [← Nat.add_assoc, playWord_succ, ih, playWord_succ, List.append_assoc, hmod]
    by_cases he : k % 2 = 0
    · simp [he, hshift k he]
    · simp [he, σB₂]

/-- The property of being an A-automaton is closed under binary direct products `Cslib.FLTS.prod`
(Section 4.2). -/
theorem isAAutomaton_prod (A₁ : Cslib.FLTS Q₁ α) (A₂ : Cslib.FLTS Q₂ α)
    (h₁ : IsAAutomaton A₁) (h₂ : IsAAutomaton A₂) :
    IsAAutomaton (A₁.prod A₂) := by
  classical
  have hsync_prod : ∀ w : List α, A₁.IsSyncTrace w → A₂.IsSyncTrace w →
      (A₁.prod A₂).IsSyncTrace w := by
    intro w hw₁ hw₂ ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    rw [Cslib.FLTS.prod_mtr_eq, Cslib.FLTS.prod_mtr_eq]
    exact Prod.ext (hw₁ p₁ q₁) (hw₂ p₂ q₂)
  rcases (isAAutomaton_iff A₁).mp h₁ with h10 | ⟨σ₁, hσ₁⟩
  · rcases (isAAutomaton_iff A₂).mp h₂ with h20 | ⟨σ₂, hσ₂⟩
    · exact (isAAutomaton_iff _).mpr (Or.inl (hsync_prod [] h10 h20))
    · refine (isAAutomaton_iff _).mpr (Or.inr ⟨σ₂, (aliceWinningStrategy_iff _ σ₂).mpr fun σB ↦ ?_⟩)
      obtain ⟨n, hn⟩ := (aliceWinningStrategy_iff A₂ σ₂).mp hσ₂ σB
      exact ⟨n, hsync_prod _ (isSyncTrace_append_right A₁ h10 _) hn⟩
  · rcases (isAAutomaton_iff A₂).mp h₂ with h20 | ⟨σ₂, hσ₂⟩
    · refine (isAAutomaton_iff _).mpr (Or.inr ⟨σ₁, (aliceWinningStrategy_iff _ σ₁).mpr fun σB ↦ ?_⟩)
      obtain ⟨n, hn⟩ := (aliceWinningStrategy_iff A₁ σ₁).mp hσ₁ σB
      exact ⟨n, hsync_prod _ hn (isSyncTrace_append_right A₂ h20 _)⟩
    · -- Phase 1: play `σ₁` until the first even-length prefix synchronizes `A₁`.
      -- Phase 2: thereafter play `σ₂` on the suffix past that prefix.
      let hasEvenSync : List α → Prop := fun w ↦
        ∃ t : ℕ, 2 * t ≤ w.length ∧ A₁.IsSyncTrace (w.take (2 * t))
      let σA : List α → α := fun w ↦
        if h : hasEvenSync w then
          let t₀ := Nat.find h
          σ₂ (w.drop (2 * t₀))
        else
          σ₁ w
      refine (isAAutomaton_iff _).mpr (Or.inr ⟨σA, (aliceWinningStrategy_iff _ σA).mpr fun σB ↦ ?_⟩)
      have hex_even : ∃ t : ℕ, A₁.IsSyncTrace (playWord σ₁ σB (2 * t)) := by
        obtain ⟨n, hn⟩ := (aliceWinningStrategy_iff A₁ σ₁).mp hσ₁ σB
        rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t, by simpa [two_mul] using hn⟩
        · refine ⟨t + 1, ?_⟩
          have hstep : playWord σ₁ σB (2 * (t + 1)) =
              playWord σ₁ σB (2 * t + 1) ++ [σB (playWord σ₁ σB (2 * t + 1))] := by
            have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
            rw [h2, playWord_succ]
            simp
          rw [hstep]
          exact isSyncTrace_append_right A₁ hn _
      let t₀ : ℕ := Nat.find hex_even
      have ht₀_sync : A₁.IsSyncTrace (playWord σ₁ σB (2 * t₀)) := Nat.find_spec hex_even
      have ht₀_min : ∀ t < t₀, ¬ A₁.IsSyncTrace (playWord σ₁ σB (2 * t)) :=
        fun t ht ↦ Nat.find_min hex_even ht
      have hplay_take : ∀ (σA' : List α → α) (m n : ℕ), m ≤ n →
          (playWord σA' σB n).take m = playWord σA' σB m := by
        intro σA' m n hmn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, playWord_succ, List.take_append_of_le_length (by simp)]
          exact ih (by omega)
      have hagree : playWord σ₁ σB (2 * t₀) = playWord σA σB (2 * t₀) := by
        apply playWord_eq_of_eq_on_prefixes
        intro k hk _
        have hnot : ¬ hasEvenSync (playWord σ₁ σB k) := by
          rintro ⟨t, htlen, htsync⟩
          have htlen' : 2 * t ≤ k := by simpa [playWord_length] using htlen
          rw [hplay_take σ₁ (2 * t) k htlen'] at htsync
          exact ht₀_min t (by omega) htsync
        simp [σA, hnot]
      set w₀ := playWord σA σB (2 * t₀)
      have hw₀_sync : A₁.IsSyncTrace w₀ := hagree ▸ ht₀_sync
      have hshift_step : ∀ k : ℕ, k % 2 = 0 →
          σA (w₀ ++ playWord σ₂ (fun u ↦ σB (w₀ ++ u)) k) =
            σ₂ (playWord σ₂ (fun u ↦ σB (w₀ ++ u)) k) := by
        intro k _
        set u := playWord σ₂ (fun v ↦ σB (w₀ ++ v)) k
        have hw₀_len : w₀.length = 2 * t₀ := playWord_length σA σB (2 * t₀)
        have hhas : hasEvenSync (w₀ ++ u) := by
          refine ⟨t₀, by simp [hw₀_len], ?_⟩
          rw [List.take_append_of_le_length (by omega), ← hw₀_len, List.take_length]
          exact hw₀_sync
        have hfind_eq : Nat.find hhas = t₀ := by
          apply le_antisymm
          · exact Nat.find_min' hhas ⟨by simp [hw₀_len], by
              rw [List.take_append_of_le_length (by omega), ← hw₀_len, List.take_length]
              exact hw₀_sync⟩
          · by_contra hlt
            push Not at hlt
            have hspec := Nat.find_spec hhas
            have hle : 2 * Nat.find hhas ≤ w₀.length := by omega
            have htake : (w₀ ++ u).take (2 * Nat.find hhas) =
                playWord σ₁ σB (2 * Nat.find hhas) := by
              set m := Nat.find hhas
              calc
                (w₀ ++ u).take (2 * m)
                    = w₀.take (2 * m) := List.take_append_of_le_length hle
                _ = (playWord σ₁ σB (2 * t₀)).take (2 * m) :=
                    congrArg (List.take (2 * m)) hagree.symm
                _ = playWord σ₁ σB (2 * m) :=
                    hplay_take σ₁ (2 * m) (2 * t₀) (by omega)
            have hsync' : A₁.IsSyncTrace (playWord σ₁ σB (2 * Nat.find hhas)) := by
              rw [← htake]
              exact hspec.2
            exact ht₀_min (Nat.find hhas) hlt hsync'
        simp only [σA, hhas, ↓reduceDIte, hfind_eq]
        have hdrop : (w₀ ++ u).drop (2 * t₀) = u := by
          rw [← hw₀_len, List.drop_left]
        rw [hdrop]
      have hshift := playWord_shift σA σ₂ σB t₀ hshift_step
      obtain ⟨k, hk⟩ := (aliceWinningStrategy_iff A₂ σ₂).mp hσ₂ (fun u ↦ σB (w₀ ++ u))
      refine ⟨2 * t₀ + k, ?_⟩
      rw [hshift k]
      exact hsync_prod _ (isSyncTrace_append_right A₁ hw₀_sync _)
        (isSyncTrace_append_left A₂ w₀ hk)

/-- The indexed direct product of a family of DFAs over the same alphabet `α`. -/
def piAutomaton {ι : Type*} {Q : ι → Type*} (F : ∀ i, Cslib.FLTS (Q i) α) :
    Cslib.FLTS (∀ i, Q i) α where
  tr q a i := (F i).tr (q i) a

private theorem piAutomaton_mtr {ι : Type*} {Q : ι → Type*} (F : ∀ i, Cslib.FLTS (Q i) α)
    (q : ∀ i, Q i) (w : List α) (i : ι) :
    (piAutomaton F).mtr q w i = (F i).mtr (q i) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    change (piAutomaton F).mtr ((piAutomaton F).tr q a) rest i = (F i).mtr ((F i).tr (q i) a) rest
    exact ih ((piAutomaton F).tr q a)

/-- The property of being an A-automaton is closed under arbitrary finite direct products
(Section 4.2). -/
theorem isAAutomaton_pi {ι : Type*} [Finite ι] {Q : ι → Type*}
    (F : ∀ i, Cslib.FLTS (Q i) α) (hF : ∀ i, IsAAutomaton (F i)) :
    IsAAutomaton (piAutomaton F) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ (s : Finset ι), IsAAutomaton (piAutomaton (fun i : s ↦ F i.1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine (isAAutomaton_iff _).mpr (Or.inl fun q₁ q₂ ↦ ?_)
      funext ⟨i, hi⟩
      exact absurd hi (Finset.notMem_empty i)
    | insert a s ha ih =>
      let Aprod := (F a).prod (piAutomaton (fun i : s ↦ F i.1))
      have hprod : IsAAutomaton Aprod := isAAutomaton_prod (F a) _ (hF a) ih
      let f : (Q a × ∀ i : s, Q i.1) → (∀ i : (insert a s : Finset ι), Q i.1) :=
        fun ⟨qa, qs⟩ ⟨i, hi⟩ ↦
          if hia : i = a then hia ▸ qa
          else qs ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩
      have hf_surj : Function.Surjective f := by
        intro q
        refine ⟨(q ⟨a, Finset.mem_insert_self a s⟩,
          fun ⟨i, hi⟩ ↦ q ⟨i, Finset.mem_insert_of_mem hi⟩), ?_⟩
        funext ⟨i, hi⟩
        by_cases hia : i = a
        · subst hia; simp [f]
        · simp [f, hia]
      have hf_hom : ∀ p x, f (Aprod.tr p x) = (piAutomaton (fun i : (insert a s : Finset ι) ↦
          F i.1)).tr (f p) x := by
        rintro ⟨qa, qs⟩ x
        funext ⟨i, hi⟩
        have htr : Aprod.tr (qa, qs) x =
            ((F a).tr qa x, (piAutomaton (fun j : s ↦ F j.1)).tr qs x) := rfl
        rw [htr]
        by_cases hia : i = a
        · subst hia; simp [f, piAutomaton]
        · simp [f, hia, piAutomaton]
      exact isAAutomaton_of_surjective_hom Aprod _ f hf_surj hf_hom hprod
  let g : (∀ i : (Finset.univ : Finset ι), Q i.1) → (∀ i : ι, Q i) :=
    fun q i ↦ q ⟨i, Finset.mem_univ i⟩
  exact isAAutomaton_of_surjective_hom _ (piAutomaton F) g
    (fun q ↦ ⟨fun i ↦ q i.1, rfl⟩) (fun _ _ ↦ rfl) (hfin Finset.univ)

end ClosureProperties

/-! ### The Minimal Automaton `M` of `(ab)*` (Section 4.2) -/

section MinimalAutomatonM

/-- The 3-state minimal automaton `M` of the language `(ab)*` from Section 4.2 (`a = 0`, `b = 1`:
`0 · a = 0`, `0 · b = 0`, `1 · a = 2`, `1 · b = 0`, `2 · a = 0`, `2 · b = 1`). -/
def minimalAutomatonABStar : Cslib.FLTS (Fin 3) (Fin 2) where
  tr q x :=
    match q.1, x.1 with
    | 1, 0 => 2
    | 2, 1 => 1
    | _, _ => 0

/-- The language accepted by `M` from start state `1` with accepting state `{1}` is `(ab)*`. -/
theorem minimalAutomatonABStar_accepts_eq_kstar :
    ({w : List (Fin 2) | minimalAutomatonABStar.mtr 1 w = 1} : Language (Fin 2)) =
      KStar.kstar ({[0, 1]} : Language (Fin 2)) := by
  apply Language.ext
  intro w
  rw [Language.mem_kstar]
  change minimalAutomatonABStar.mtr 1 w = 1 ↔ _
  constructor
  · intro hw
    induction w using List.twoStepInduction with
    | nil => exact ⟨[], rfl, by simp⟩
    | singleton a =>
      fin_cases a
      · exact absurd hw (by decide)
      · exact absurd hw (by decide)
    | cons_cons a b rest ih =>
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have h0 : ∀ u : List (Fin 2), minimalAutomatonABStar.mtr 0 u = 0 := by
          intro u; induction u with | nil => rfl | cons x xs ihu => exact ihu
        have hstep : minimalAutomatonABStar.mtr 1 (0 :: 0 :: rest) =
            minimalAutomatonABStar.mtr 0 rest := rfl
        rw [hstep, h0] at hw
        exact absurd hw (by decide)
      · have hstep : minimalAutomatonABStar.mtr 1 (0 :: 1 :: rest) =
            minimalAutomatonABStar.mtr 1 rest := rfl
        rw [hstep] at hw
        obtain ⟨L, rfl, hL⟩ := ih hw
        refine ⟨[0, 1] :: L, rfl, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Set.mem_singleton _
        · exact hL y hy
      · have h0 : ∀ u : List (Fin 2), minimalAutomatonABStar.mtr 0 u = 0 := by
          intro u; induction u with | nil => rfl | cons x xs ihu => exact ihu
        have hstep : minimalAutomatonABStar.mtr 1 (1 :: 0 :: rest) =
            minimalAutomatonABStar.mtr 0 rest := rfl
        rw [hstep, h0] at hw
        exact absurd hw (by decide)
      · have h0 : ∀ u : List (Fin 2), minimalAutomatonABStar.mtr 0 u = 0 := by
          intro u; induction u with | nil => rfl | cons x xs ihu => exact ihu
        have hstep : minimalAutomatonABStar.mtr 1 (1 :: 1 :: rest) =
            minimalAutomatonABStar.mtr 0 rest := rfl
        rw [hstep, h0] at hw
        exact absurd hw (by decide)
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => rfl
    | cons y L ih =>
      have hy : y = [0, 1] := Set.mem_singleton_iff.mp (hL y (List.mem_cons_self ..))
      subst hy
      have hstep : minimalAutomatonABStar.mtr 1 ([0, 1] ++ L.flatten) =
          minimalAutomatonABStar.mtr 1 L.flatten := by
        rw [Cslib.FLTS.mtr_append_eq]
        rfl
      rw [List.flatten_cons, hstep]
      exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz))

/-- Helper: map each of the 6 elements of `B₂¹` to its corresponding transformation on `Fin 3`. -/
private def brandtOneToEnd (m : Matrix (Fin 2) (Fin 2) ℕ) : (Function.End (Fin 3))ᵐᵒᵖ :=
  MulOpposite.op fun q ↦
    match q.1 with
    | 1 => if m 0 0 = 1 then 1 else if m 0 1 = 1 then 2 else 0
    | 2 => if m 1 0 = 1 then 1 else if m 1 1 = 1 then 2 else 0
    | _ => 0

private theorem brandtOneToEnd_unop (m : Matrix (Fin 2) (Fin 2) ℕ) (q : Fin 3) :
    (brandtOneToEnd m).unop q =
      match q.1 with
      | 1 => if m 0 0 = 1 then 1 else if m 0 1 = 1 then 2 else 0
      | 2 => if m 1 0 = 1 then 1 else if m 1 1 = 1 then 2 else 0
      | _ => 0 := rfl

private theorem brandtOneToEnd_mem (x : brandtB2One) :
    brandtOneToEnd x.1 ∈ transitionMonoid minimalAutomatonABStar := by
  rcases x with ⟨m, hm⟩
  rcases mem_brandtB2One_iff.mp hm with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : brandtOneToEnd brandtE00 = wordTransformation minimalAutomatonABStar [0, 1] := by
      apply MulOpposite.unop_injective; funext q; fin_cases q <;>
        (simp only [brandtOneToEnd_unop, wordTransformation_unop, brandtE00_apply]; rfl)
    rw [h]; exact wordTransformation_mem_transitionMonoid _ _
  · have h : brandtOneToEnd brandtE01 = wordTransformation minimalAutomatonABStar [0] := by
      apply MulOpposite.unop_injective; funext q; fin_cases q <;>
        (simp only [brandtOneToEnd_unop, wordTransformation_unop, brandtE01_apply]; rfl)
    rw [h]; exact wordTransformation_mem_transitionMonoid _ _
  · have h : brandtOneToEnd brandtE10 = wordTransformation minimalAutomatonABStar [1] := by
      apply MulOpposite.unop_injective; funext q; fin_cases q <;>
        (simp only [brandtOneToEnd_unop, wordTransformation_unop, brandtE10_apply]; rfl)
    rw [h]; exact wordTransformation_mem_transitionMonoid _ _
  · have h : brandtOneToEnd brandtE11 = wordTransformation minimalAutomatonABStar [1, 0] := by
      apply MulOpposite.unop_injective; funext q; fin_cases q <;>
        (simp only [brandtOneToEnd_unop, wordTransformation_unop, brandtE11_apply]; rfl)
    rw [h]; exact wordTransformation_mem_transitionMonoid _ _
  · have h : brandtOneToEnd brandtZero = wordTransformation minimalAutomatonABStar [0, 0] := by
      apply MulOpposite.unop_injective; funext q; fin_cases q <;>
        (simp only [brandtOneToEnd_unop, wordTransformation_unop, brandtZero_apply]; rfl)
    rw [h]; exact wordTransformation_mem_transitionMonoid _ _
  · have h : brandtOneToEnd brandtOne = wordTransformation minimalAutomatonABStar [] := by
      apply MulOpposite.unop_injective; funext q; fin_cases q <;>
        (simp only [brandtOneToEnd_unop, wordTransformation_unop, brandtOne_apply]; rfl)
    rw [h]; exact wordTransformation_mem_transitionMonoid _ _

/-- The transition monoid of `M` is isomorphic to the 6-element monoid `B₂¹` (Section 4.2). -/
noncomputable def transitionMonoid_minimalAutomatonABStar_mulEquiv_brandtB2One :
    transitionMonoid minimalAutomatonABStar ≃* brandtB2One := by
  let toTM : brandtB2One → transitionMonoid minimalAutomatonABStar :=
    fun x ↦ ⟨brandtOneToEnd x.1, brandtOneToEnd_mem x⟩
  have hmul : ∀ x y : brandtB2One, toTM (x * y) = toTM x * toTM y := by
    have ht := brandt_mul_table_public
    have hzL : ∀ m : Matrix (Fin 2) (Fin 2) ℕ, brandtZero * m = brandtZero := by
      intro m; rw [brandtZero_eq_zero, zero_mul]
    have hzR : ∀ m : Matrix (Fin 2) (Fin 2) ℕ, m * brandtZero = brandtZero := by
      intro m; rw [brandtZero_eq_zero, mul_zero]
    have hoL : ∀ m : Matrix (Fin 2) (Fin 2) ℕ, brandtOne * m = m := by
      intro m; rw [brandtOne_eq_one, one_mul]
    have hoR : ∀ m : Matrix (Fin 2) (Fin 2) ℕ, m * brandtOne = m := by
      intro m; rw [brandtOne_eq_one, mul_one]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    apply MulOpposite.unop_injective
    funext q
    change (brandtOneToEnd (a * b)).unop q = (brandtOneToEnd b).unop ((brandtOneToEnd a).unop q)
    rcases mem_brandtB2One_iff.mp ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_brandtB2One_iff.mp hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases q <;>
      simp [brandtOneToEnd_unop, ht, hzL, hzR, hoL, hoR]
  have hinj : Function.Injective toTM := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hq := congrArg (fun t : transitionMonoid minimalAutomatonABStar ↦ t.1.unop) h
    have h1 := congrFun hq 1
    have h2 := congrFun hq 2
    apply Subtype.ext
    rcases mem_brandtB2One_iff.mp ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_brandtB2One_iff.mp hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso
         simp only [toTM, brandtOneToEnd_unop, brandtE00_apply, brandtE01_apply,
           brandtE10_apply, brandtE11_apply, brandtZero_apply, brandtOne_apply] at h1 h2
         revert h1 h2; decide)
  have hsurj : Function.Surjective toTM := by
    intro τ
    have hmem : τ.1 ∈ Set.range (fun x : brandtB2One ↦ (toTM x).1) := by
      refine transitionMonoid_induction minimalAutomatonABStar ?_ ?_ ?_ τ.2
      · intro a
        fin_cases a
        · refine ⟨⟨brandtE01, mem_brandtB2One_iff.mpr (by simp)⟩, ?_⟩
          apply MulOpposite.unop_injective; funext q; fin_cases q <;>
            (simp only [toTM, brandtOneToEnd_unop, letterTransformation_unop,
              brandtE01_apply]; rfl)
        · refine ⟨⟨brandtE10, mem_brandtB2One_iff.mpr (by simp)⟩, ?_⟩
          apply MulOpposite.unop_injective; funext q; fin_cases q <;>
            (simp only [toTM, brandtOneToEnd_unop, letterTransformation_unop,
              brandtE10_apply]; rfl)
      · refine ⟨⟨brandtOne, mem_brandtB2One_iff.mpr (by simp)⟩, ?_⟩
        apply MulOpposite.unop_injective; funext q; fin_cases q <;>
          (simp only [toTM, brandtOneToEnd_unop, MulOpposite.unop_one, brandtOne_apply]; rfl)
      · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, congrArg Subtype.val (hmul x y)⟩
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, Subtype.ext hx⟩
  exact (MulEquiv.ofBijective (MulHom.mk toTM hmul) ⟨hinj, hsurj⟩).symm

/-- `M` is not a DS-automaton (since `T(M) ≃* B₂¹ ∉ DS`). -/
theorem not_isDSAutomaton_minimalAutomatonABStar :
    ¬ IsDSAutomaton minimalAutomatonABStar := by
  intro hDS
  have h : IsDS (transitionMonoid minimalAutomatonABStar) :=
    (isDSAutomaton_iff minimalAutomatonABStar).mp hDS
  have : Finite (Function.End (Fin 3))ᵐᵒᵖ :=
    Finite.of_equiv (Fin 3 → Fin 3) MulOpposite.opEquiv
  exact not_isDS_brandtB2One
    (isPseudovariety_isDS.of_mulEquiv h
      transitionMonoid_minimalAutomatonABStar_mulEquiv_brandtB2One)

/-- The word `a² = [0, 0]` of length `2 = 3 - 1` resets `M`. -/
theorem minimalAutomatonABStar_isSyncTrace_aa :
    minimalAutomatonABStar.IsSyncTrace [0, 0] := by
  intro q₁ q₂
  fin_cases q₁ <;> fin_cases q₂ <;> rfl

/-- The word `b² = [1, 1]` of length `2 = 3 - 1` resets `M`. -/
theorem minimalAutomatonABStar_isSyncTrace_bb :
    minimalAutomatonABStar.IsSyncTrace [1, 1] := by
  intro q₁ q₂
  fin_cases q₁ <;> fin_cases q₂ <;> rfl

/-- Alice wins the synchronization game on `M` (Section 4.2): she plays `a` (`0`) on move 1; if
Bob replies `a`, `a²` already resets `M`, and if Bob replies `b`, Alice plays `b` (`1`) to finish
with the reset word `a b²`. -/
theorem isAAutomaton_minimalAutomatonABStar :
    IsAAutomaton minimalAutomatonABStar := by
  let σA : List (Fin 2) → Fin 2 := fun w ↦ if w = [] then 0 else 1
  refine (isAAutomaton_iff _).mpr (Or.inr ⟨σA, (aliceWinningStrategy_iff _ σA).mpr fun σB ↦ ?_⟩)
  have h1 : playWord σA σB 1 = [0] := by simp [playWord_succ, playWord_zero, σA]
  have h2 : playWord σA σB 2 = [0, σB [0]] := by
    rw [playWord_succ, playWord_succ, playWord_zero]
    simp [σA]
  generalize hb : σB [0] = b
  fin_cases b
  · refine ⟨2, ?_⟩
    have h2' : playWord σA σB 2 = [0, 0] := by rw [h2, hb]; rfl
    rw [h2']
    exact minimalAutomatonABStar_isSyncTrace_aa
  · refine ⟨3, ?_⟩
    have h3 : playWord σA σB 3 = [0, 1, 1] := by
      have h2' : playWord σA σB 2 = [0, 1] := by rw [h2, hb]; rfl
      rw [playWord_succ, h2']
      simp [σA]
    rw [h3]
    intro q₁ q₂
    fin_cases q₁ <;> fin_cases q₂ <;> rfl

end MinimalAutomatonM

/-! ### Černý Automata `C_n` (`n ≥ 3`, Section 4.2) -/

section CernyAutomata

/-- The `n`-state Černý automaton `C_n` over `{a, b}` (`a = 0`, `b = 1`): `a` maps `0 ↦ 1` and
fixes all states `≥ 1`, while `b` performs the cyclic shift `i ↦ (i + 1) mod n`. -/
def cernyAutomaton (n : ℕ) [NeZero n] : Cslib.FLTS (Fin n) (Fin 2) where
  tr q x :=
    if x = 0 then
      if q.1 = 0 then ⟨1 % n, Nat.mod_lt _ (NeZero.pos n)⟩ else q
    else
      ⟨(q.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Černý's reset word `(a b^(n-1))^(n-2) a` of length `(n - 1)²` for `C_n`. -/
def cernyResetWord (n : ℕ) : List (Fin 2) :=
  (List.replicate (n - 2) (0 :: List.replicate (n - 1) 1)).flatten ++ [0]

/-- For `n ≥ 2`, `cernyResetWord n` has length `(n - 1)²`. -/
theorem cernyResetWord_length {n : ℕ} (hn : 2 ≤ n) :
    (cernyResetWord n).length = (n - 1) ^ 2 := by
  simp only [cernyResetWord, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, List.length_cons, List.length_nil, List.length_replicate,
    smul_eq_mul, zero_add]
  have h1 : n - 1 + 1 = n := by omega
  rw [h1]
  have h2 : (n - 2) * n + 1 = (n - 1) * (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel_left]
    have hsub : 2 + k - 1 = k + 1 := by omega
    rw [hsub]
    ring
  rw [sq, h2]

private theorem cernyAutomaton_mtr_b_pow {n : ℕ} [NeZero n] (q : Fin n) (k : ℕ) :
    ((cernyAutomaton n).mtr q (List.replicate k 1)).1 = (q.1 + k) % n := by
  induction k generalizing q with
  | zero => simp [Nat.mod_eq_of_lt q.2]
  | succ k ih =>
    rw [List.replicate_succ, show (1 : Fin 2) :: List.replicate k 1 = [1] ++ List.replicate k 1
      from rfl, Cslib.FLTS.mtr_append_eq, ih]
    change (((q.1 + 1) % n) + k) % n = (q.1 + (k + 1)) % n
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-- For every `n ≥ 2`, `cernyResetWord n` synchronizes `cernyAutomaton n`. -/
theorem cernyAutomaton_isSyncTrace_cernyResetWord {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (cernyAutomaton n).IsSyncTrace (cernyResetWord n) := by
  let step : List (Fin 2) := 0 :: List.replicate (n - 1) 1
  have hstep : ∀ q : Fin n, ((cernyAutomaton n).mtr q step).1 ≤ q.1 - 1 := by
    intro q
    change ((cernyAutomaton n).mtr ((cernyAutomaton n).tr q 0) (List.replicate (n - 1) 1)).1 ≤
      q.1 - 1
    rw [cernyAutomaton_mtr_b_pow]
    by_cases hq0 : q = 0
    · have htr : ((cernyAutomaton n).tr q 0).1 = 1 := by
        simp [cernyAutomaton, hq0, Nat.mod_eq_of_lt (show 1 < n by omega)]
      rw [htr, show 1 + (n - 1) = n by omega, Nat.mod_self]
      omega
    · have hq_ne : q.1 ≠ 0 := fun h ↦ hq0 (Fin.ext h)
      have htr : ((cernyAutomaton n).tr q 0).1 = q.1 := by
        simp [cernyAutomaton, hq0]
      rw [htr]
      have hmod : (q.1 + (n - 1)) % n = q.1 - 1 := by
        have hqlt : q.1 < n := q.2
        have heq : q.1 + (n - 1) = (q.1 - 1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
  have hiter : ∀ (k : ℕ) (q : Fin n),
      ((cernyAutomaton n).mtr q (List.replicate k step).flatten).1 ≤ q.1 - k := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [List.replicate_succ, List.flatten_cons, Cslib.FLTS.mtr_append_eq]
      have h1 := ih ((cernyAutomaton n).mtr q step)
      have h2 := hstep q
      omega
  intro q₁ q₂
  simp only [cernyResetWord, Cslib.FLTS.mtr_append_eq]
  have hle : ∀ q : Fin n,
      (cernyAutomaton n).tr ((cernyAutomaton n).mtr q (List.replicate (n - 2) step).flatten) 0 =
        ⟨1 % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
    intro q
    have hbnd := hiter (n - 2) q
    have hlt : q.1 < n := q.2
    set r := (cernyAutomaton n).mtr q (List.replicate (n - 2) step).flatten
    have hr_le : r.1 ≤ 1 := by omega
    apply Fin.ext
    by_cases hr0 : r = 0
    · simp [cernyAutomaton, hr0]
    · have hr_ne : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hr1 : r.1 = 1 := by omega
      simp [cernyAutomaton, hr0, hr1, Nat.mod_eq_of_lt (show 1 < n by omega)]
  exact (hle q₁).trans (hle q₂).symm

/-- For every `n ≥ 3`, Bob has a winning strategy in the synchronization game on `cernyAutomaton n`
(Section 4.2, line 345). -/
theorem exists_bobWinningStrategy_cernyAutomaton {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ σB : List (Fin 2) → Fin 2, BobWinningStrategy (cernyAutomaton n) σB := by
  classical
  let A := cernyAutomaton n
  let s0 : Fin n := ⟨0, by omega⟩
  let s1 : Fin n := ⟨1, by omega⟩
  let s2 : Fin n := ⟨2, by omega⟩
  let sn1 : Fin n := ⟨n - 1, by omega⟩
  let hasSafePair : List (Fin 2) → Prop := fun w ↦
    ∃ q₁ q₂ : Fin n,
      let r₁ := A.mtr q₁ w
      let r₂ := A.mtr q₂ w
      r₁ ≠ r₂ ∧ ¬ ({r₁, r₂} = ({s0, s1} : Set (Fin n)))
  let σB : List (Fin 2) → Fin 2 := fun w ↦
    if ∃ q₁ q₂ : Fin n, A.mtr q₁ w ≠ A.mtr q₂ w ∧
        ({A.mtr q₁ w, A.mtr q₂ w} : Set (Fin n)) ≠ {sn1, s0} then 1 else 0
  have hb_bij : Function.Bijective (fun q : Fin n ↦ A.tr q 1) := by
    refine Finite.injective_iff_bijective.mp fun x y hxy ↦ Fin.ext ?_
    have hval := congrArg Fin.val hxy
    change (x.1 + 1) % n = (y.1 + 1) % n at hval
    have hx := x.2
    have hy := y.2
    by_cases hx1 : x.1 + 1 = n <;> by_cases hy1 : y.1 + 1 = n
    · omega
    · rw [hx1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hy1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hb_pre0 : ∀ q : Fin n, A.tr q 1 = s0 ↔ q = sn1 := by
    intro q
    constructor
    · intro h
      have hval := congrArg Fin.val h
      change (q.1 + 1) % n = 0 at hval
      have hq := q.2
      by_cases hqn : q.1 + 1 = n
      · exact Fin.ext (show q.1 = n - 1 by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rintro rfl
      apply Fin.ext
      change (n - 1 + 1) % n = 0
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  have hb_pre1 : ∀ q : Fin n, A.tr q 1 = s1 ↔ q = s0 := by
    intro q
    constructor
    · intro h
      have hval := congrArg Fin.val h
      change (q.1 + 1) % n = 1 at hval
      have hq := q.2
      by_cases hqn : q.1 + 1 = n
      · rw [hqn, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval
        exact Fin.ext (show q.1 = 0 by omega)
    · rintro rfl
      apply Fin.ext
      change (0 + 1) % n = 1
      exact Nat.mod_eq_of_lt (by omega)
  have ha_val : ∀ q : Fin n, (A.tr q 0).1 = if q.1 = 0 then 1 else q.1 := by
    intro q
    by_cases hq0 : q = 0
    · subst hq0
      simp [A, cernyAutomaton, Nat.mod_eq_of_lt (show 1 < n by omega)]
    · have hq_ne : q.1 ≠ 0 := fun h ↦ hq0 (Fin.ext h)
      simp [A, cernyAutomaton, hq0, hq_ne]
  have ha_inj_of_not_01 : ∀ {p q : Fin n}, p ≠ q →
      ({p, q} : Set (Fin n)) ≠ {s0, s1} → A.tr p 0 ≠ A.tr q 0 := by
    intro p q hpq hnot heq
    have hval := congrArg Fin.val heq
    rw [ha_val p, ha_val q] at hval
    by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0
    · exact hpq (Fin.ext (hp0.trans hq0.symm))
    · simp only [hp0, hq0, ↓reduceIte] at hval
      apply hnot
      have hp' : p = s0 := Fin.ext hp0
      have hq' : q = s1 := Fin.ext hval.symm
      rw [hp', hq']
    · simp only [hp0, hq0, ↓reduceIte] at hval
      apply hnot
      have hp' : p = s1 := Fin.ext hval
      have hq' : q = s0 := Fin.ext hq0
      rw [hp', hq', Set.pair_comm]
    · simp only [hp0, hq0, ↓reduceIte] at hval
      exact hpq (Fin.ext hval)
  refine ⟨σB, (bobWinningStrategy_iff A σB).mpr fun σA ↦ ?_⟩
  have heven : ∀ t : ℕ, hasSafePair (playWord σA σB (2 * t)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨s1, s2, ?_, ?_⟩
      · simp only [Nat.mul_zero, playWord_zero, Cslib.FLTS.mtr_nil_eq]
        intro h
        have := congrArg Fin.val h
        simp [s1, s2] at this
      · simp only [Nat.mul_zero, playWord_zero, Cslib.FLTS.mtr_nil_eq]
        intro heq
        have hmem : s2 ∈ ({s0, s1} : Set (Fin n)) := by
          rw [← heq]
          exact Set.mem_insert_of_mem _ (Set.mem_singleton s2)
        rcases hmem with h | h
        · have := congrArg Fin.val h; simp [s2, s0] at this
        · have := congrArg Fin.val h; simp [s2, s1] at this
    | succ t ih =>
      obtain ⟨q₁, q₂, hne, hnot01⟩ := ih
      have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [h2, playWord_two_mul_add_two]
      set w := playWord σA σB (2 * t)
      set a := σA w
      set w₁ := w ++ [a]
      have hw₁_ne : A.mtr q₁ w₁ ≠ A.mtr q₂ w₁ := by
        rw [show A.mtr q₁ w₁ = A.tr (A.mtr q₁ w) a from Cslib.FLTS.mtr_concat_eq,
          show A.mtr q₂ w₁ = A.tr (A.mtr q₂ w) a from Cslib.FLTS.mtr_concat_eq]
        generalize a = a'
        fin_cases a'
        · exact ha_inj_of_not_01 hne hnot01
        · exact fun h ↦ hne (hb_bij.1 h)
      have hpair : w ++ [a, σB w₁] = w₁ ++ [σB w₁] := by simp [w₁]
      rw [hpair]
      by_cases hcond : ∃ p₁ p₂ : Fin n, A.mtr p₁ w₁ ≠ A.mtr p₂ w₁ ∧
          ({A.mtr p₁ w₁, A.mtr p₂ w₁} : Set (Fin n)) ≠ {sn1, s0}
      · have hσB : σB w₁ = 1 := by simp [σB, hcond]
        rw [hσB]
        obtain ⟨p₁, p₂, hpne, hpnot⟩ := hcond
        refine ⟨p₁, p₂, ?_, ?_⟩
        · rw [Cslib.FLTS.mtr_concat_eq (μs := w₁), Cslib.FLTS.mtr_concat_eq (μs := w₁)]
          exact fun h ↦ hpne (hb_bij.1 h)
        · rw [Cslib.FLTS.mtr_concat_eq (μs := w₁), Cslib.FLTS.mtr_concat_eq (μs := w₁)]
          intro heq
          apply hpnot
          ext r
          constructor
          · rintro (rfl | rfl)
            · have hmem : A.tr (A.mtr p₁ w₁) 1 ∈ ({s0, s1} : Set (Fin n)) := by
                rw [← heq]; exact Set.mem_insert _ _
              rcases hmem with h0 | h1
              · exact Or.inl ((hb_pre0 _).mp h0)
              · exact Or.inr ((hb_pre1 _).mp h1)
            · have hmem : A.tr (A.mtr p₂ w₁) 1 ∈ ({s0, s1} : Set (Fin n)) := by
                rw [← heq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
              rcases hmem with h0 | h1
              · exact Or.inl ((hb_pre0 _).mp h0)
              · exact Or.inr ((hb_pre1 _).mp h1)
          · rintro (rfl | rfl)
            · have hmem : s0 ∈ ({A.tr (A.mtr p₁ w₁) 1, A.tr (A.mtr p₂ w₁) 1} : Set (Fin n)) := by
                rw [heq]; exact Set.mem_insert _ _
              rcases hmem with h | h
              · exact Or.inl ((hb_pre0 _).mp h.symm).symm
              · exact Or.inr ((hb_pre0 _).mp h.symm).symm
            · have hmem : s1 ∈ ({A.tr (A.mtr p₁ w₁) 1, A.tr (A.mtr p₂ w₁) 1} : Set (Fin n)) := by
                rw [heq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
              rcases hmem with h | h
              · exact Or.inl ((hb_pre1 _).mp h.symm).symm
              · exact Or.inr ((hb_pre1 _).mp h.symm).symm
      · have hσB : σB w₁ = 0 := by simp [σB, hcond]
        rw [hσB]
        have hqeq : ({A.mtr q₁ w₁, A.mtr q₂ w₁} : Set (Fin n)) = {sn1, s0} := by
          by_contra hne_set
          exact hcond ⟨q₁, q₂, hw₁_ne, hne_set⟩
        have hsn1_mem : sn1 ∈ ({A.mtr q₁ w₁, A.mtr q₂ w₁} : Set (Fin n)) := by
          rw [hqeq]; exact Set.mem_insert _ _
        have hs0_mem : s0 ∈ ({A.mtr q₁ w₁, A.mtr q₂ w₁} : Set (Fin n)) := by
          rw [hqeq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Fin n, A.mtr p₁ w₁ = sn1 := by
          rcases hsn1_mem with h | h
          · exact ⟨q₁, h.symm⟩
          · exact ⟨q₂, h.symm⟩
        obtain ⟨p₂, hp₂⟩ : ∃ p₂ : Fin n, A.mtr p₂ w₁ = s0 := by
          rcases hs0_mem with h | h
          · exact ⟨q₁, h.symm⟩
          · exact ⟨q₂, h.symm⟩
        have htr_sn1 : A.tr sn1 0 = sn1 := by
          apply Fin.ext
          rw [ha_val sn1]
          simp [sn1, show n - 1 ≠ 0 by omega]
        have htr_s0 : A.tr s0 0 = s1 := by
          apply Fin.ext
          rw [ha_val s0]
          simp [s0, s1]
        refine ⟨p₁, p₂, ?_, ?_⟩
        · rw [Cslib.FLTS.mtr_concat_eq (μs := w₁), Cslib.FLTS.mtr_concat_eq (μs := w₁),
            hp₁, hp₂, htr_sn1, htr_s0]
          intro h
          have := congrArg Fin.val h
          simp [sn1, s1] at this
          omega
        · rw [Cslib.FLTS.mtr_concat_eq (μs := w₁), Cslib.FLTS.mtr_concat_eq (μs := w₁),
            hp₁, hp₂, htr_sn1, htr_s0]
          intro heq
          have hmem : sn1 ∈ ({s0, s1} : Set (Fin n)) := by
            rw [← heq]; exact Set.mem_insert _ _
          rcases hmem with h | h
          · have := congrArg Fin.val h; simp [sn1, s0] at this; omega
          · have := congrArg Fin.val h; simp [sn1, s1] at this; omega
  intro k hsync
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h2t : t + t = 2 * t := by omega
    rw [h2t] at hsync
    obtain ⟨q₁, q₂, hne, _⟩ := heven t
    exact hne (hsync q₁ q₂)
  · rw [playWord_two_mul_add_one] at hsync
    obtain ⟨q₁, q₂, hne, hnot01⟩ := heven t
    have h12 := hsync q₁ q₂
    rw [Cslib.FLTS.mtr_concat_eq, Cslib.FLTS.mtr_concat_eq] at h12
    generalize σA (playWord σA σB (2 * t)) = a at h12
    fin_cases a
    · exact ha_inj_of_not_01 hne hnot01 h12
    · exact hne (hb_bij.1 h12)

/-- For every `n ≥ 3`, the Černý automaton `cernyAutomaton n` is not an A-automaton. -/
theorem not_isAAutomaton_cernyAutomaton {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsAAutomaton (cernyAutomaton n) := by
  obtain ⟨σB, hσB⟩ := exists_bobWinningStrategy_cernyAutomaton hn
  exact not_isAAutomaton_of_bobWinningStrategy hσB

end CernyAutomata

/-! ### Formal Statements of the Open Questions (Section 4.2) -/

section OpenQuestions

/-- **Question 1 (`que:pseudo`)**: Is there a pseudovariety `P` of finite semigroups that
strictly contains `DS` while all synchronizing DFAs with transition monoids in `P` are
A-automata? -/
def Question1Pseudovariety : Prop :=
  ∃ P : ∀ (S : Type u) [Semigroup S], Prop,
    IsPseudovariety P ∧
    (∀ (S : Type u) [Semigroup S] [Finite S], IsDS S → P S) ∧
    (∃ (S : Type u) (_ : Semigroup S) (_ : Finite S), P S ∧ ¬ IsDS S) ∧
    (∀ (Q α : Type u) [Finite Q] [Finite α] (A : Cslib.FLTS Q α),
      A.HasSyncTrace → P (transitionMonoid A) → IsAAutomaton A)

/-- **Question 2 (`que:length`)**: Is each A-automaton with `n` states reset by a word of length
at most `n - 1`? -/
def Question2ResetLength : Prop :=
  ∀ (Q α : Type u) [Finite Q] [Finite α] [Nonempty Q] (A : Cslib.FLTS Q α),
    IsAAutomaton A → ∃ w : List α, A.IsSyncTrace w ∧ w.length ≤ Nat.card Q - 1

/-- Over a nonempty alphabet, admitting a reset word of length at most `m` is equivalent to
admitting a reset word of length exactly `m`. -/
theorem exists_isSyncTrace_length_eq_iff_le {Q : Type u} {α : Type v} [Nonempty α]
    (A : Cslib.FLTS Q α) (m : ℕ) :
    (∃ w : List α, A.IsSyncTrace w ∧ w.length = m) ↔
      (∃ w : List α, A.IsSyncTrace w ∧ w.length ≤ m) := by
  constructor
  · rintro ⟨w, hw, hlen⟩
    exact ⟨w, hw, hlen.le⟩
  · rintro ⟨w, hw, hlen⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨w ++ List.replicate (m - w.length) a₀, isSyncTrace_append_right A hw _, ?_⟩
    simp only [List.length_append, List.length_replicate]
    omega

end OpenQuestions

/-! ### Joint-Hypothesis Non-Vacuity Witness for Theorem 1 -/

section NonVacuityWitness

/-- A concrete 3-state, 2-letter weakly acyclic (hence DS), synchronizing, non-commutative,
non-definite DFA witnessing joint satisfiability of Theorem 1 on a non-degenerate domain:
`0 · a = 0`, `0 · b = 0`, `1 · a = 0`, `1 · b = 1`, `2 · a = 2`, `2 · b = 1`. -/
def nonDegenerateDSWitness : Cslib.FLTS (Fin 3) (Fin 2) where
  tr q x :=
    match q.1, x.1 with
    | 0, _ => 0
    | 1, 0 => 0
    | 1, _ => 1
    | _, 0 => 2
    | _, _ => 1

/-- Joint non-vacuity witness for Theorem 1 (`thm:main`): `nonDegenerateDSWitness` is a
synchronizing DS-automaton (and thus an A-automaton by Theorem 1) that is neither definite nor
commutative. -/
theorem theorem1_nondegenerate_witness :
    nonDegenerateDSWitness.HasSyncTrace ∧
    IsDSAutomaton nonDegenerateDSWitness ∧
    ¬ IsDefinite nonDegenerateDSWitness ∧
    ¬ IsCommutativeAutomaton nonDegenerateDSWitness ∧
    IsAAutomaton nonDegenerateDSWitness := by
  have hsync : nonDegenerateDSWitness.HasSyncTrace := by
    refine ⟨[1, 0], fun q₁ q₂ ↦ ?_⟩
    fin_cases q₁ <;> fin_cases q₂ <;> rfl
  have hwa : IsWeaklyAcyclic nonDegenerateDSWitness := by
    have hmono : ∀ (q : Fin 3) (w : List (Fin 2)), (nonDegenerateDSWitness.mtr q w).1 ≤ q.1 := by
      intro q w
      induction w generalizing q with
      | nil => exact le_rfl
      | cons a rest ih =>
        have hstep : (nonDegenerateDSWitness.tr q a).1 ≤ q.1 := by
          fin_cases q <;> fin_cases a <;> decide
        exact le_trans (ih (nonDegenerateDSWitness.tr q a)) hstep
    rw [isWeaklyAcyclic_iff]
    intro p q hpq hqp
    obtain ⟨u, rfl⟩ := (reachable_iff nonDegenerateDSWitness p q).mp hpq
    obtain ⟨v, hv⟩ := (reachable_iff nonDegenerateDSWitness _ p).mp hqp
    have h1 : (nonDegenerateDSWitness.mtr p u).1 ≤ p.1 := hmono p u
    have h2 : p.1 ≤ (nonDegenerateDSWitness.mtr p u).1 :=
      calc
        p.1 = (nonDegenerateDSWitness.mtr (nonDegenerateDSWitness.mtr p u) v).1 :=
          congrArg Fin.val hv.symm
        _ ≤ (nonDegenerateDSWitness.mtr p u).1 := hmono _ v
    exact Fin.ext (le_antisymm h2 h1)
  have hDS : IsDSAutomaton nonDegenerateDSWitness :=
    isDSAutomaton_of_isWeaklyAcyclic nonDegenerateDSWitness hwa
  have hnotDef : ¬ IsDefinite nonDegenerateDSWitness := by
    intro hdef
    obtain ⟨k, hk⟩ := (isDefinite_iff_exists_weaklyKDefinite nonDegenerateDSWitness).mp hdef
    have hfix0 : ∀ m : ℕ, nonDegenerateDSWitness.mtr 0 (List.replicate m 0) = 0 := by
      intro m; induction m with | zero => rfl | succ m ih => exact ih
    have hfix2 : ∀ m : ℕ, nonDegenerateDSWitness.mtr 2 (List.replicate m 0) = 2 := by
      intro m; induction m with | zero => rfl | succ m ih => exact ih
    have h02 := (isWeaklyKDefinite_iff _ k).mp hk (List.replicate k 0) (by simp) 0 2
    rw [hfix0 k, hfix2 k] at h02
    exact absurd h02 (by decide)
  have hnotComm : ¬ IsCommutativeAutomaton nonDegenerateDSWitness := by
    intro hcomm
    have h1 := (isCommutativeAutomaton_iff _).mp hcomm
      ⟨letterTransformation nonDegenerateDSWitness 0,
        letterTransformation_mem_transitionMonoid _ 0⟩
      ⟨letterTransformation nonDegenerateDSWitness 1,
        letterTransformation_mem_transitionMonoid _ 1⟩
    have h2 := congrFun (congrArg (fun t : transitionMonoid nonDegenerateDSWitness ↦ t.1.unop) h1) 2
    rw [Submonoid.coe_mul, Submonoid.coe_mul, MulOpposite.unop_mul, MulOpposite.unop_mul] at h2
    change (letterTransformation nonDegenerateDSWitness 1).unop
        ((letterTransformation nonDegenerateDSWitness 0).unop 2) =
      (letterTransformation nonDegenerateDSWitness 0).unop
        ((letterTransformation nonDegenerateDSWitness 1).unop 2) at h2
    simp only [letterTransformation_unop] at h2
    exact absurd h2 (by decide)
  exact ⟨hsync, hDS, hnotDef, hnotComm, isAAutomaton_of_isDSAutomaton _ hsync hDS⟩

end NonVacuityWitness

end Papers.arxiv_2409_06971
