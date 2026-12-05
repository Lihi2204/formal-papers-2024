module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22761.Defs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tracking DFA and Size Comparisons (Section 4)

This module formalizes Section 4 of `arXiv:2410.22761`:

- Definition 4 (`def:tracking-dfa`): the tracking DFA `DSA.trackingDFA` of a DSA, together with
  the state-count bound `DSA.card_trackingState_le` (`|Q^M| ≤ 2|A|`).
- Lemma 1 (`lem:tracking-dfa-language-equivalent`):
  - `trackingDFA_not_language_equiv_of_not_wellFormed`: public counterexample showing that the
    literal tracking DFA of Definition 4 need not preserve the language for non-well-formed DSAs.
  - `DSA.trackingDFA_accepts`: sharp repair proving `L(M_A) = L(A)` for every well-formed DSA.
  - `DSA.exists_equiv_dfa_card_le` and `isRegular_iff_exists_dsa`: unconditional equivalence
    between DSAs and regular languages (via `DSA.toWellFormed`).
- Lemma 2 (`lem:dsa-small`): the family `L_n = Σ* a₁…aₙ` admits a DSA of size `4 + 2n` while
  every complete or trim DFA has size at least `n²`.
- Theorem 1 (`thm:comparing-dsa-with-dfa-dga`):
  - Part 1: `n_F^{cmp} / (2(1 + 2|Σ|)) ≤ n_S ≤ n_F^{cmp}`.
  - Part 2: `n_S` is incomparable with `n_F^{trim}` and `n_G^{trim}` (witnessed by explicit
    regular languages where `n_S` is strictly smallest and strictly largest).
-/

public section

namespace Papers.arxiv_2410_22761

universe u v

namespace DSA

variable {α : Type u} {σ : Type v}

/-! ### Prefix closure `outPrefixes` and Tracking DFA (Definition 4) -/

/-- The prefix closure `\overline{Out}(q)` of outgoing labels from `q` (including `[]`),
Definition 4 (`def:tracking-dfa`). -/
def outPrefixes [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) : Finset (List α) :=
  insert [] ((A.out q).biUnion fun l => l.inits.toFinset)

theorem mem_outPrefixes [DecidableEq α] [DecidableEq σ] (A : DSA α σ) {q : σ} {b : List α} :
    b ∈ A.outPrefixes q ↔ b = [] ∨ ∃ l ∈ A.out q, b <+: l := by
  simp only [outPrefixes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

theorem nil_mem_outPrefixes [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    [] ∈ A.outPrefixes q :=
  (A.mem_outPrefixes).mpr (Or.inl rfl)

theorem mem_outPrefixes_of_mem_out [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q : σ} {l : List α} (hl : l ∈ A.out q) : l ∈ A.outPrefixes q :=
  (A.mem_outPrefixes).mpr (Or.inr ⟨l, hl, List.prefix_refl l⟩)

theorem mem_outPrefixes_of_isPrefix [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q : σ} {b₁ b₂ : List α} (hpre : b₁ <+: b₂) (hb₂ : b₂ ∈ A.outPrefixes q) :
    b₁ ∈ A.outPrefixes q := by
  rw [mem_outPrefixes] at hb₂ ⊢
  rcases hb₂ with rfl | ⟨l, hl, hpre₂⟩
  · left
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hpre.length_le)
  · exact Or.inr ⟨l, hl, hpre.trans hpre₂⟩

/-- Proper prefixes in `\overline{Out}(q)` that are not themselves complete outgoing labels
in `Out(q)` (including `[]`). -/
def outProperPrefixes [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) : Finset (List α) :=
  (A.outPrefixes q).filter fun b => b ∉ A.out q

theorem mem_outProperPrefixes [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q : σ} {b : List α} :
    b ∈ A.outProperPrefixes q ↔ b ∈ A.outPrefixes q ∧ b ∉ A.out q := by
  simp [outProperPrefixes]

theorem nil_mem_outProperPrefixes [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    [] ∈ A.outProperPrefixes q := by
  rw [mem_outProperPrefixes]
  refine ⟨A.nil_mem_outPrefixes q, ?_⟩
  intro h
  obtain ⟨q', ht⟩ := (A.mem_out).mp h
  exact A.nonempty_label _ ht rfl

/-- Cardinality bound `|outProperPrefixes q| ≤ 1 + |Out(q)|`. -/
theorem card_outProperPrefixes_le [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    (A.outProperPrefixes q).card ≤ 1 + A.outSize q := by
  have hsub : A.outProperPrefixes q ⊆
      insert [] ((A.out q).biUnion fun l =>
        (l.inits.filter fun p => decide (p ≠ [])).toFinset) := by
    intro b hb
    have hb' := (A.mem_outPrefixes).mp ((A.mem_outProperPrefixes).mp hb).1
    simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, List.mem_filter,
      List.mem_inits, decide_eq_true_eq]
    by_cases hnil : b = []
    · exact Or.inl hnil
    · rcases hb' with rfl | ⟨l, hl, hpre⟩
      · exact absurd rfl hnil
      · exact Or.inr ⟨l, hl, hpre, hnil⟩
  calc (A.outProperPrefixes q).card
      ≤ (insert [] ((A.out q).biUnion fun l =>
          (l.inits.filter fun p => decide (p ≠ [])).toFinset)).card := Finset.card_le_card hsub
    _ ≤ 1 + ((A.out q).biUnion fun l =>
          (l.inits.filter fun p => decide (p ≠ [])).toFinset).card := by
        have := Finset.card_insert_le [] ((A.out q).biUnion fun l =>
          (l.inits.filter fun p => decide (p ≠ [])).toFinset)
        omega
    _ ≤ 1 + ∑ l ∈ A.out q, ((l.inits.filter fun p => decide (p ≠ [])).toFinset).card := by
        exact Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ l ∈ A.out q, l.length := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun l _ => ?_) 1
        have hlen : (l.inits.filter fun p => decide (p ≠ [])).length ≤ l.length := by
          have hin : l.inits = [] :: l.inits.tail := by
            cases l <;> simp [List.inits]
          have hcard : l.inits.length = l.length + 1 := List.length_inits l
          rw [hin]
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          have hle := List.length_filter_le (fun p : List α => decide (p ≠ [])) l.inits.tail
          have htail : l.inits.tail.length = l.length := by
            rw [List.length_tail, hcard]
            omega
          exact hle.trans htail.le
        exact (List.toFinset_card_le _).trans hlen
    _ = 1 + A.outSize q := by rw [A.outSize_eq]

/-- The longest word in `\overline{Out}(q)` that is a suffix of `w`. -/
noncomputable def longestPrefixSuffix [DecidableEq α] [DecidableEq σ]
    (A : DSA α σ) (q : σ) (w : List α) : List α :=
  let S := (A.outPrefixes q).filter fun b => b <:+ w
  have hne : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨A.nil_mem_outPrefixes q, List.nil_suffix⟩⟩
  (S.exists_max_image List.length hne).choose

theorem longestPrefixSuffix_mem [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ)
    (w : List α) : A.longestPrefixSuffix q w ∈ A.outPrefixes q := by
  let S := (A.outPrefixes q).filter fun b => b <:+ w
  have hne : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨A.nil_mem_outPrefixes q, List.nil_suffix⟩⟩
  exact (Finset.mem_filter.mp (S.exists_max_image List.length hne).choose_spec.1).1

theorem longestPrefixSuffix_isSuffix [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ)
    (w : List α) : A.longestPrefixSuffix q w <:+ w := by
  let S := (A.outPrefixes q).filter fun b => b <:+ w
  have hne : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨A.nil_mem_outPrefixes q, List.nil_suffix⟩⟩
  exact (Finset.mem_filter.mp (S.exists_max_image List.length hne).choose_spec.1).2

theorem longestPrefixSuffix_max [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ)
    (w : List α) {b : List α} (hb : b ∈ A.outPrefixes q) (hsuf : b <:+ w) :
    b.length ≤ (A.longestPrefixSuffix q w).length := by
  let S := (A.outPrefixes q).filter fun b => b <:+ w
  have hne : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨A.nil_mem_outPrefixes q, List.nil_suffix⟩⟩
  exact (S.exists_max_image List.length hne).choose_spec.2 b (Finset.mem_filter.mpr ⟨hb, hsuf⟩)

theorem longestPrefixSuffix_eq_of_spec [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ)
    (w b : List α) (hb : b ∈ A.outPrefixes q) (hsuf : b <:+ w)
    (hmax : ∀ b' ∈ A.outPrefixes q, b' <:+ w → b'.length ≤ b.length) :
    A.longestPrefixSuffix q w = b :=
  eq_of_isSuffix_of_length_eq (A.longestPrefixSuffix_isSuffix q w) hsuf
    (le_antisymm (hmax _ (A.longestPrefixSuffix_mem q w) (A.longestPrefixSuffix_isSuffix q w))
      (A.longestPrefixSuffix_max q w hb hsuf))

@[simp]
theorem longestPrefixSuffix_nil [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    A.longestPrefixSuffix q [] = [] := by
  exact List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_le_zero (A.longestPrefixSuffix_isSuffix q []).length_le)

/-- Key Aho–Corasick prefix-closure invariant: the longest suffix of `w ++ [a]` in
`\overline{Out}(q)` equals the longest suffix of `longestPrefixSuffix q w ++ [a]` in
`\overline{Out}(q)`. -/
theorem longestPrefixSuffix_append_singleton [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (q : σ) (w : List α) (a : α) :
    A.longestPrefixSuffix q (w ++ [a]) =
      A.longestPrefixSuffix q (A.longestPrefixSuffix q w ++ [a]) := by
  set β := A.longestPrefixSuffix q w
  set β' := A.longestPrefixSuffix q (β ++ [a])
  refine A.longestPrefixSuffix_eq_of_spec q (w ++ [a]) β'
    (A.longestPrefixSuffix_mem q (β ++ [a])) ?_ ?_
  · have h1 : β' <:+ β ++ [a] := A.longestPrefixSuffix_isSuffix q (β ++ [a])
    have h2 : β ++ [a] <:+ w ++ [a] := by
      obtain ⟨p, hp⟩ := A.longestPrefixSuffix_isSuffix q w
      exact ⟨p, by rw [← List.append_assoc, hp]⟩
    exact h1.trans h2
  · intro b hb hsuf
    cases hlast : b.reverse with
    | nil =>
      have : b = [] := List.reverse_eq_nil_iff.mp hlast
      simp [this]
    | cons c r =>
      have hbeq : b = r.reverse ++ [c] := by
        have := congrArg List.reverse hlast
        simpa using this
      have hc : c = a := by
        obtain ⟨p, hp⟩ := hsuf
        rw [hbeq, ← List.append_assoc] at hp
        exact (List.cons.inj (List.append_inj_right' hp rfl)).1
      subst hc
      have hrpre : r.reverse <+: b := ⟨[c], hbeq.symm⟩
      have hrmem : r.reverse ∈ A.outPrefixes q := A.mem_outPrefixes_of_isPrefix hrpre hb
      have hrsuf : r.reverse <:+ w := by
        obtain ⟨p, hp⟩ := hsuf
        rw [hbeq, ← List.append_assoc] at hp
        exact ⟨p, List.append_cancel_right hp⟩
      have hrle : r.reverse.length ≤ β.length := A.longestPrefixSuffix_max q w hrmem hrsuf
      have hrβ : r.reverse <:+ β :=
        isSuffix_of_isSuffix_of_length_le hrsuf (A.longestPrefixSuffix_isSuffix q w) hrle
      have hbβ : b <:+ β ++ [c] := by
        obtain ⟨p, hp⟩ := hrβ
        exact ⟨p, by rw [hbeq, ← List.append_assoc, hp]⟩
      exact A.longestPrefixSuffix_max q (β ++ [c]) hb hbβ

/-- State space of the tracking DFA `M_A` (Definition 4 / `def:tracking-dfa`):
states `(q, β)` for `β ∈ \overline{Out}(q) \ Out(q)` plus a non-accepting copy `q_{copy}` for
each state `q ∈ Q^A`. -/
inductive TrackingState [DecidableEq α] [DecidableEq σ] (A : DSA α σ) : Type (max u v)
  | main (q : σ) (β : { b // b ∈ A.outProperPrefixes q }) : TrackingState A
  | copy (q : σ) : TrackingState A

/-- Canonical equivalence between `TrackingState A` and the disjoint union of proper-prefix
pairs and copy states. -/
def trackingStateEquiv [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    TrackingState A ≃ (Σ q : σ, { b // b ∈ A.outProperPrefixes q }) ⊕ σ where
  toFun
    | .main q b => Sum.inl ⟨q, b⟩
    | .copy q => Sum.inr q
  invFun
    | Sum.inl ⟨q, b⟩ => .main q b
    | Sum.inr q => .copy q
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨q, b⟩ | q <;> rfl

instance instDecidableEqTrackingState [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    DecidableEq (TrackingState A) :=
  (A.trackingStateEquiv).decidableEq

instance instFintypeTrackingState [DecidableEq α] [DecidableEq σ] [Fintype σ] (A : DSA α σ) :
    Fintype (TrackingState A) :=
  Fintype.ofEquiv _ (A.trackingStateEquiv).symm

/-- State-count bound `|Q^{M_A}| ≤ 2 · |A|` (Section 4, before Theorem 1). -/
theorem card_trackingState_le [DecidableEq α] [DecidableEq σ] [Fintype σ] (A : DSA α σ) :
    Fintype.card (TrackingState A) ≤ 2 * A.size := by
  have hcard : Fintype.card (TrackingState A) =
      (∑ q : σ, (A.outProperPrefixes q).card) + Fintype.card σ := by
    rw [Fintype.card_congr A.trackingStateEquiv, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_coe]
  rw [hcard, A.size_eq_sum_outSize]
  have hsum : ∑ q : σ, (A.outProperPrefixes q).card ≤ ∑ q : σ, (1 + A.outSize q) :=
    Finset.sum_le_sum fun q _ => A.card_outProperPrefixes_le q
  have hsplit : ∑ q : σ, (1 + A.outSize q) = Fintype.card σ + ∑ q : σ, A.outSize q := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_id]
  omega

/-- Helper to construct the `(q, ε)` state of `M_A`. -/
def trackingMainNil [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) : TrackingState A :=
  .main q ⟨[], A.nil_mem_outProperPrefixes q⟩

theorem trackingMainNil_eq [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    A.trackingMainNil q = .main q ⟨[], A.nil_mem_outProperPrefixes q⟩ := by
  rfl

theorem trackingMainNil_injective [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    Function.Injective A.trackingMainNil := by
  intro q₁ q₂ h
  cases h
  rfl

/-- Transition step of the tracking DFA `M_A` from state `q` with tracked prefix `β` on letter `a`
(Definition 4 / `def:tracking-dfa`). -/
noncomputable def trackingStep [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (q : σ) (β : List α) (a : α) : TrackingState A := by
  classical
  let β' := A.longestPrefixSuffix q (β ++ [a])
  exact if h : ∃ q', (q, β', q') ∈ A.transitions then
    A.trackingMainNil h.choose
  else if hnil : β' = [] then
    .copy q
  else
    .main q ⟨β', (A.mem_outProperPrefixes).mpr
      ⟨A.longestPrefixSuffix_mem q (β ++ [a]), fun hm => h ((A.mem_out).mp hm)⟩⟩

/-- The tracking DFA `M_A` of a DSA `A` (Definition 4 / `def:tracking-dfa`). -/
noncomputable def trackingDFA [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    DFA α (TrackingState A) where
  step
    | .main q b, a => A.trackingStep q b.1 a
    | .copy q, a => A.trackingStep q [] a
  start := A.trackingMainNil A.start
  accept := { s | ∃ q ∈ A.accept, s = A.trackingMainNil q }

theorem trackingDFA_start [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    A.trackingDFA.start = A.trackingMainNil A.start := by
  rfl

theorem trackingDFA_step_main [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (q : σ) (b : { b // b ∈ A.outProperPrefixes q }) (a : α) :
    A.trackingDFA.step (.main q b) a = A.trackingStep q b.1 a := by
  rfl

theorem trackingDFA_step_copy [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) (a : α) :
    A.trackingDFA.step (.copy q) a = A.trackingStep q [] a := by
  rfl

theorem mem_trackingDFA_accept [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (s : TrackingState A) :
    s ∈ A.trackingDFA.accept ↔ ∃ q ∈ A.accept, s = A.trackingMainNil q :=
  Iff.rfl

theorem trackingStep_of_transition [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q q' : σ} {β : List α} {a : α}
    (ht : (q, A.longestPrefixSuffix q (β ++ [a]), q') ∈ A.transitions) :
    A.trackingStep q β a = A.trackingMainNil q' := by
  classical
  unfold trackingStep
  have hex : ∃ r, (q, A.longestPrefixSuffix q (β ++ [a]), r) ∈ A.transitions := ⟨q', ht⟩
  simp only [dite_eq_left hex]
  congr 1
  exact A.deterministic q _ hex.choose q' hex.choose_spec ht

theorem trackingStep_of_eq_nil [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q : σ} {β : List α} {a : α}
    (hnil : A.longestPrefixSuffix q (β ++ [a]) = []) :
    A.trackingStep q β a = .copy q := by
  classical
  unfold trackingStep
  have hno : ¬ ∃ r, (q, A.longestPrefixSuffix q (β ++ [a]), r) ∈ A.transitions := by
    rintro ⟨r, hr⟩
    exact A.nonempty_label _ hr hnil
  simp only [dite_eq_right hno, dite_eq_left hnil]

theorem trackingStep_of_not_out_ne_nil [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q : σ} {β : List α} {a : α}
    (hnot : A.longestPrefixSuffix q (β ++ [a]) ∉ A.out q)
    (hne : A.longestPrefixSuffix q (β ++ [a]) ≠ []) :
    A.trackingStep q β a = .main q ⟨A.longestPrefixSuffix q (β ++ [a]),
      (A.mem_outProperPrefixes).mpr ⟨A.longestPrefixSuffix_mem q (β ++ [a]), hnot⟩⟩ := by
  classical
  unfold trackingStep
  have hno : ¬ ∃ r, (q, A.longestPrefixSuffix q (β ++ [a]), r) ∈ A.transitions :=
    fun ⟨r, hr⟩ => hnot ((A.mem_out).mpr ⟨r, hr⟩)
  simp only [dite_eq_right hno, dite_eq_right hne]

/-- Extract the underlying tracked prefix `β` of a `TrackingState` (with `[]` for `copy q`). -/
def TrackingState.trackedWord [DecidableEq α] [DecidableEq σ] {A : DSA α σ} :
    TrackingState A → List α
  | .main _ b => b.1
  | .copy _ => []

theorem trackedWord_main [DecidableEq α] [DecidableEq σ] {A : DSA α σ}
    (q : σ) (b : { b // b ∈ A.outProperPrefixes q }) :
    (TrackingState.main q b).trackedWord = b.1 := by
  rfl

theorem trackedWord_copy [DecidableEq α] [DecidableEq σ] {A : DSA α σ} (q : σ) :
    (TrackingState.copy (A := A) q).trackedWord = [] := by
  rfl

theorem trackedWord_trackingMainNil [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    (A.trackingMainNil q).trackedWord = [] := by
  rfl

/-- Extract the underlying DSA state `q` of a `TrackingState`. -/
def TrackingState.baseState [DecidableEq α] [DecidableEq σ] {A : DSA α σ} :
    TrackingState A → σ
  | .main q _ => q
  | .copy q => q

/-- Predicate identifying the `S`-states `{(q, ε) | q ∈ Q^A}` in `M_A`. -/
def TrackingState.isMainNil [DecidableEq α] [DecidableEq σ] {A : DSA α σ} :
    TrackingState A → Prop
  | .main _ b => b.1 = []
  | .copy _ => False

theorem trackingMainNil_isMainNil [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    (A.trackingMainNil q).isMainNil := by
  rfl

/-- Running `M_A` from `(q, ε)` on a nonempty word `w` with `NoMovePrefix A q w` stays inside the
non-`(·, ε)` states of component `q` and tracks `longestPrefixSuffix q w`. -/
theorem trackingDFA_evalFrom_of_noMovePrefix [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {q : σ} {w : List α} (hne : w ≠ []) (hno : A.NoMovePrefix q w) :
    A.trackingDFA.evalFrom (A.trackingMainNil q) w =
      if _h0 : A.longestPrefixSuffix q w = [] then .copy q
      else .main q ⟨A.longestPrefixSuffix q w, (A.mem_outProperPrefixes).mpr
        ⟨A.longestPrefixSuffix_mem q w, fun hm => by
          obtain ⟨q', ht⟩ := (A.mem_out).mp hm
          exact (noMovePrefix_iff.mp hno) w (List.prefix_refl w) _ q' ht
            (A.longestPrefixSuffix_isSuffix q w)⟩⟩ := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton u a ih =>
    have hstep_eq : A.trackingDFA.evalFrom (A.trackingMainNil q) (u ++ [a]) =
        A.trackingDFA.step (A.trackingDFA.evalFrom (A.trackingMainNil q) u) a := by
      simp [DFA.evalFrom_append_singleton]
    rw [hstep_eq]
    have hnot_out : A.longestPrefixSuffix q (u ++ [a]) ∉ A.out q := by
      intro hm
      obtain ⟨q', ht⟩ := (A.mem_out).mp hm
      exact (noMovePrefix_iff.mp hno) (u ++ [a]) (List.prefix_refl _) _ q' ht
        (A.longestPrefixSuffix_isSuffix q (u ++ [a]))
    have hprev : (A.trackingDFA.evalFrom (A.trackingMainNil q) u).baseState = q ∧
        (A.trackingDFA.evalFrom (A.trackingMainNil q) u).trackedWord =
          A.longestPrefixSuffix q u := by
      by_cases hu : u = []
      · subst hu
        simp [trackingMainNil, TrackingState.baseState, TrackingState.trackedWord]
      · have hno_u : A.NoMovePrefix q u := noMovePrefix_iff.mpr fun x hx =>
          (noMovePrefix_iff.mp hno) x (hx.trans (List.prefix_append u [a]))
        have hih := ih hu hno_u
        rw [hih]
        split_ifs with h0
        · exact ⟨rfl, h0.symm⟩
        · exact ⟨rfl, rfl⟩
    have hstep_reduce : A.trackingDFA.step (A.trackingDFA.evalFrom (A.trackingMainNil q) u) a =
        A.trackingStep q (A.longestPrefixSuffix q u) a := by
      cases hs : A.trackingDFA.evalFrom (A.trackingMainNil q) u with
      | main q₁ b =>
        rw [hs] at hprev
        have hq : q₁ = q := hprev.1
        have hb : b.1 = A.longestPrefixSuffix q u := hprev.2
        subst hq
        rw [trackingDFA_step_main, hb]
      | copy q₁ =>
        rw [hs] at hprev
        have hq : q₁ = q := hprev.1
        have hb : [] = A.longestPrefixSuffix q u := hprev.2
        subst hq
        rw [trackingDFA_step_copy, ← hb]
    rw [hstep_reduce]
    have hlps := A.longestPrefixSuffix_append_singleton q u a
    by_cases h0 : A.longestPrefixSuffix q (u ++ [a]) = []
    · rw [dite_eq_left h0]
      exact A.trackingStep_of_eq_nil (hlps.symm.trans h0)
    · rw [dite_eq_right h0]
      have h1 := A.trackingStep_of_not_out_ne_nil (q := q) (β := A.longestPrefixSuffix q u) (a := a)
        (hlps ▸ hnot_out) (hlps ▸ h0)
      rw [h1]
      congr 1
      exact Subtype.ext hlps.symm

/-- On a well-formed DSA `A`, if `w` has a suffix in `Out(q)`, then `longestPrefixSuffix q w`
belongs to `Out(q)` (it cannot be a strict proper prefix of another outgoing label). -/
theorem longestPrefixSuffix_mem_out_of_isWellFormed [DecidableEq α] [DecidableEq σ]
    {A : DSA α σ} (hwf : A.IsWellFormed) {q : σ} {w l : List α} {q' : σ}
    (ht : (q, l, q') ∈ A.transitions) (hsuf : l <:+ w) :
    A.longestPrefixSuffix q w ∈ A.out q := by
  set β := A.longestPrefixSuffix q w
  have hl_mem : l ∈ A.out q := (A.mem_out).mpr ⟨q', ht⟩
  have hle : l.length ≤ β.length :=
    A.longestPrefixSuffix_max q w (A.mem_outPrefixes_of_mem_out hl_mem) hsuf
  have hlsufβ : l <:+ β :=
    isSuffix_of_isSuffix_of_length_le hsuf (A.longestPrefixSuffix_isSuffix q w) hle
  have hβne : β ≠ [] := by
    intro h
    rw [h] at hlsufβ
    exact A.nonempty_label _ ht
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlsufβ.length_le))
  by_contra hnot
  rcases (A.mem_outPrefixes).mp (A.longestPrefixSuffix_mem q w) with hnil | ⟨l₂, hl₂, hpre⟩
  · exact hβne hnil
  · obtain ⟨q₂, ht₂⟩ := (A.mem_out).mp hl₂
    have hne : β ≠ l₂ := fun heq => hnot (heq ▸ hl₂)
    exact (isWellFormed_iff.mp hwf) q l q' l₂ q₂ ht ht₂ β hpre hne hlsufβ

/-- On a well-formed DSA `A`, a move `A.IsMove q l w q'` takes `M_A` from `(q, ε)` to `(q', ε)`. -/
theorem trackingDFA_evalFrom_of_isMove [DecidableEq α] [DecidableEq σ]
    {A : DSA α σ} (hwf : A.IsWellFormed) {q q' : σ} {l w : List α}
    (hmove : A.IsMove q l w q') :
    A.trackingDFA.evalFrom (A.trackingMainNil q) w = A.trackingMainNil q' := by
  cases hw : w using List.reverseRecOn with
  | nil => exact absurd hw hmove.word_ne_nil
  | append_singleton u a =>
    subst hw
    have hno_u : A.NoMovePrefix q u := noMovePrefix_iff.mpr fun x hx l' q'' ht' =>
      hmove.no_proper_prefix x (hx.trans (List.prefix_append u [a]))
        (fun h => by
          have := hx.length_le
          have := congrArg List.length h
          simp at this
          omega)
        l' q'' ht'
    have hprev : (A.trackingDFA.evalFrom (A.trackingMainNil q) u).baseState = q ∧
        (A.trackingDFA.evalFrom (A.trackingMainNil q) u).trackedWord =
          A.longestPrefixSuffix q u := by
      by_cases hu : u = []
      · subst hu
        simp [trackingMainNil, TrackingState.baseState, TrackingState.trackedWord]
      · rw [A.trackingDFA_evalFrom_of_noMovePrefix hu hno_u]
        split_ifs with h0
        · exact ⟨rfl, h0.symm⟩
        · exact ⟨rfl, rfl⟩
    have hlps_eq_l : A.longestPrefixSuffix q (u ++ [a]) = l := by
      have hmem_out :=
        A.longestPrefixSuffix_mem_out_of_isWellFormed hwf hmove.mem_transitions hmove.isSuffix
      obtain ⟨q'', ht''⟩ := (A.mem_out).mp hmem_out
      have h1 := hmove.longest _ q'' ht'' (A.longestPrefixSuffix_isSuffix q (u ++ [a]))
      have h2 := A.longestPrefixSuffix_max q (u ++ [a])
        (A.mem_outPrefixes_of_mem_out ((A.mem_out).mpr ⟨q', hmove.mem_transitions⟩))
        hmove.isSuffix
      exact eq_of_isSuffix_of_length_eq (A.longestPrefixSuffix_isSuffix q (u ++ [a]))
        hmove.isSuffix (le_antisymm h1 h2)
    rw [DFA.evalFrom_append_singleton]
    have hstep_reduce : A.trackingDFA.step (A.trackingDFA.evalFrom (A.trackingMainNil q) u) a =
        A.trackingStep q (A.longestPrefixSuffix q u) a := by
      cases hs : A.trackingDFA.evalFrom (A.trackingMainNil q) u with
      | main q₁ b =>
        rw [hs] at hprev
        have hq : q₁ = q := hprev.1
        have hb : b.1 = A.longestPrefixSuffix q u := hprev.2
        subst hq
        rw [trackingDFA_step_main, hb]
      | copy q₁ =>
        rw [hs] at hprev
        have hq : q₁ = q := hprev.1
        have hb : [] = A.longestPrefixSuffix q u := hprev.2
        subst hq
        rw [trackingDFA_step_copy, ← hb]
    rw [hstep_reduce]
    have htrans : (q, A.longestPrefixSuffix q (A.longestPrefixSuffix q u ++ [a]), q') ∈
        A.transitions := by
      rw [← A.longestPrefixSuffix_append_singleton q u a, hlps_eq_l]
      exact hmove.mem_transitions
    exact A.trackingStep_of_transition htrans

/-- **Sharp repair of Lemma 1 (`lem:tracking-dfa-language-equivalent`)**:
For every **well-formed** DSA `A`, its tracking DFA `M_A` accepts the exact same language as `A`.
(See `trackingDFA_not_language_equiv_of_not_wellFormed` for a counterexample without
well-formedness.) -/
theorem trackingDFA_accepts [DecidableEq α] [DecidableEq σ] {A : DSA α σ} (hwf : A.IsWellFormed) :
    A.trackingDFA.accepts = A.accepts := by
  have hrun : ∀ q w q' rem, A.RunFrom q w q' rem →
      (A.trackingDFA.evalFrom (A.trackingMainNil q) w ∈ A.trackingDFA.accept ↔
        q' ∈ A.accept ∧ rem = []) := by
    intro q w q' rem h
    induction h with
    | stop q rem hno =>
      by_cases hrem : rem = []
      · subst hrem
        simp only [DFA.evalFrom_nil, mem_trackingDFA_accept, and_true]
        constructor
        · rintro ⟨r, hr, heq⟩
          cases heq
          exact hr
        · intro hq
          exact ⟨q, hq, rfl⟩
      · rw [A.trackingDFA_evalFrom_of_noMovePrefix hrem hno]
        simp only [hrem, and_false, iff_false, mem_trackingDFA_accept]
        split_ifs with h0
        · rintro ⟨r, _, heq⟩
          unfold trackingMainNil at heq
          cases heq
        · rintro ⟨r, _, heq⟩
          have htw := congrArg TrackingState.trackedWord heq
          exact h0 htw
    | step hmove hrest ih =>
      rw [DFA.evalFrom_of_append, A.trackingDFA_evalFrom_of_isMove hwf hmove]
      exact ih
  ext w
  obtain ⟨q', rem, h⟩ := A.exists_runFrom A.start w
  rw [DFA.mem_accepts, DFA.eval, trackingDFA_start, hrun A.start w q' rem h, mem_accepts]
  constructor
  · rintro ⟨hq', rfl⟩
    exact ⟨q', hq', h⟩
  · rintro ⟨q₂, hq₂, h₂⟩
    obtain ⟨rfl, rfl⟩ := h.unique h₂
    exact ⟨hq₂, rfl⟩

/-- **Unconditional DSA-to-DFA conversion (Section 4)**: every DSA `A` (even non-well-formed)
has a language-equivalent complete DFA with at most `2 · |A|` states (namely the tracking DFA of
`A.toWellFormed`). -/
theorem exists_equiv_dfa_card_le [Fintype σ] (A : DSA α σ) :
    ∃ (τ : Type (max u v)) (_ : Fintype τ) (M : DFA α τ),
      M.accepts = A.accepts ∧ Fintype.card τ ≤ 2 * A.size := by
  classical
  refine ⟨TrackingState A.toWellFormed, inferInstance, A.toWellFormed.trackingDFA, ?_, ?_⟩
  · rw [A.toWellFormed.trackingDFA_accepts A.isWellFormed_toWellFormed, A.accepts_toWellFormed]
  · exact (A.toWellFormed.card_trackingState_le).trans
      (Nat.mul_le_mul_left 2 A.size_toWellFormed_le)

/-- Every DSA accepts a regular language (Section 4). -/
theorem accepts_isRegular [Finite σ] (A : DSA α σ) : A.accepts.IsRegular := by
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨τ, hfin, M, hM, _⟩ := A.exists_equiv_dfa_card_le
  exact Language.isRegular_iff.mpr ⟨τ, hfin, M, hM⟩

end DSA

/-- DSAs recognize exactly the regular languages (Section 4). -/
theorem isRegular_iff_exists_dsa {α : Type u} [Finite α] (L : Language α) :
    L.IsRegular ↔ ∃ (σ : Type) (_ : Fintype σ) (A : DSA α σ), A.accepts = L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro hL
    obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.mp hL
    exact ⟨σ, hfin, DSA.ofDFA M, by rw [DSA.ofDFA_accepts, hM]⟩
  · rintro ⟨σ, hfin, A, rfl⟩
    exact A.accepts_isRegular

/-! ### Counterexample to unconditioned Lemma 1 (`lem:tracking-dfa-language-equivalent`) -/

/-- Counterexample DSA for Lemma 1 (`lem:tracking-dfa-language-equivalent`) without well-formedness:
over `Σ = {a, b}` (`0 = a`, `1 = b`), `Q = {0, 1}`, `start = 0`, `accept = {1}`, and
`Δ = {(0, [b], 1), (0, [a, b, a], 0)}`. -/
def nonWellFormedCounterexampleDSA : DSA (Fin 2) (Fin 2) where
  start := 0
  accept := {1}
  transitions := {(0, [1], 1), (0, [0, 1, 0], 0)}
  nonempty_label := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨_, hl, hq⟩ | ⟨_, hl, hq⟩ <;>
      simp_all

/-- **Counterexample to unconditioned Lemma 1 (`lem:tracking-dfa-language-equivalent`,
`main.tex:794-798`)**: `nonWellFormedCounterexampleDSA` is a valid DSA (Definition 1) that accepts
`ab = [0, 1]` via the move `0 --[b / ab]--> 1`, whereas its literal tracking DFA (Definition 4)
transitions `(0, ε) --a--> (0, a) --b--> (0, ab)` because `ab ∈ \overline{Out}(0)` is a longer
suffix of `ab` than `b ∈ Out(0)`, and hence rejects `[0, 1]`. -/
theorem trackingDFA_not_language_equiv_of_not_wellFormed :
    ∃ (A : DSA (Fin 2) (Fin 2)),
      [0, 1] ∈ A.accepts ∧ [0, 1] ∉ A.trackingDFA.accepts ∧
      A.trackingDFA.accepts ≠ A.accepts := by
  let A := nonWellFormedCounterexampleDSA
  have hmemA : [0, 1] ∈ A.accepts := by
    rw [DSA.mem_accepts]
    refine ⟨1, Set.mem_singleton 1, ?_⟩
    have hmove : A.IsMove 0 [1] [0, 1] 1 := by
      rw [DSA.isMove_iff]
      refine ⟨by simp [A, nonWellFormedCounterexampleDSA], ⟨[0], rfl⟩, ?_, ?_⟩
      · intro l' q'' ht' hsuf'
        simp only [A, nonWellFormedCounterexampleDSA, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at ht'
        rcases ht' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact le_rfl
        · have := hsuf'.length_le
          simp at this
      · intro u hu hne l' q'' ht' hsuf'
        simp only [A, nonWellFormedCounterexampleDSA, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at ht'
        have hulen : u.length < 2 := length_lt_of_isPrefix_ne hu hne
        rcases u with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · rcases ht' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
            exact absurd hsuf'.length_le (by simp)
        · obtain ⟨r, hr⟩ := hu
          have hx : x = 0 := (List.cons.inj hr).1
          subst hx
          rcases ht' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · obtain ⟨p, hp⟩ := hsuf'
            cases p with
            | nil => simp at hp
            | cons z zs =>
              have := congrArg List.length hp
              simp at this
          · exact absurd hsuf'.length_le (by simp)
        · simp only [List.length_cons] at hulen
          omega
    have hstep := DSA.RunFrom.step hmove (DSA.RunFrom.stop 1 [] (A.noMovePrefix_nil 1))
    change A.RunFrom 0 [0, 1] 1 []
    simpa using hstep
  have hnotM : [0, 1] ∉ A.trackingDFA.accepts := by
    have hout0 : A.out 0 = {[1], [0, 1, 0]} := by
      ext l
      simp only [A, nonWellFormedCounterexampleDSA, DSA.mem_out, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, true_and, exists_or, exists_and_left, exists_eq]
      tauto
    have ha_pre : [0] ∈ A.outPrefixes 0 := by
      rw [A.mem_outPrefixes]
      exact Or.inr ⟨[0, 1, 0], by simp [hout0], ⟨[1, 0], rfl⟩⟩
    have hab_pre : [0, 1] ∈ A.outPrefixes 0 := by
      rw [A.mem_outPrefixes]
      exact Or.inr ⟨[0, 1, 0], by simp [hout0], ⟨[0], rfl⟩⟩
    have hlps_a : A.longestPrefixSuffix 0 [0] = [0] := by
      refine A.longestPrefixSuffix_eq_of_spec 0 [0] [0] ha_pre (List.suffix_refl _) ?_
      intro b' _ hsuf'
      exact hsuf'.length_le
    have hlps_ab : A.longestPrefixSuffix 0 [0, 1] = [0, 1] := by
      refine A.longestPrefixSuffix_eq_of_spec 0 [0, 1] [0, 1] hab_pre (List.suffix_refl _) ?_
      intro b' _ hsuf'
      exact hsuf'.length_le
    have ha_not_out : [0] ∉ A.out 0 := by simp [hout0]
    have hab_not_out : [0, 1] ∉ A.out 0 := by simp [hout0]
    have hstep1 : A.trackingDFA.step (A.trackingMainNil 0) 0 =
        .main 0 ⟨[0], (A.mem_outProperPrefixes).mpr ⟨ha_pre, ha_not_out⟩⟩ := by
      rw [DSA.trackingMainNil, DSA.trackingDFA_step_main]
      have := A.trackingStep_of_not_out_ne_nil (q := 0) (β := []) (a := 0)
        (by simpa [hlps_a] using ha_not_out) (by simp [hlps_a])
      rw [this]
      congr 1
      exact Subtype.ext hlps_a
    have hstep2 : A.trackingDFA.step
        (.main 0 ⟨[0], (A.mem_outProperPrefixes).mpr ⟨ha_pre, ha_not_out⟩⟩) 1 =
        .main 0 ⟨[0, 1], (A.mem_outProperPrefixes).mpr ⟨hab_pre, hab_not_out⟩⟩ := by
      rw [DSA.trackingDFA_step_main]
      have := A.trackingStep_of_not_out_ne_nil (q := 0) (β := [0]) (a := 1)
        (by simpa [hlps_ab] using hab_not_out) (by simp [hlps_ab])
      rw [this]
      congr 1
      exact Subtype.ext hlps_ab
    intro hacc
    rw [DFA.mem_accepts, DFA.eval] at hacc
    have heval : A.trackingDFA.evalFrom A.trackingDFA.start [0, 1] =
        .main 0 ⟨[0, 1], (A.mem_outProperPrefixes).mpr ⟨hab_pre, hab_not_out⟩⟩ := by
      rw [DSA.trackingDFA_start]
      change A.trackingDFA.step (A.trackingDFA.step (A.trackingMainNil 0) 0) 1 = _
      rw [hstep1, hstep2]
    rw [heval, DSA.mem_trackingDFA_accept] at hacc
    obtain ⟨r, _, heq⟩ := hacc
    unfold DSA.trackingMainNil at heq
    cases heq
  exact ⟨A, hmemA, hnotM, fun heq => hnotM (heq.symm ▸ hmemA)⟩

/-! ### Lemma 2 (`lem:dsa-small`): Family `L_n = Σ* a₁…aₙ` -/

/-- The language `L_n = Σ* a₁ a₂ … aₙ` over `Σ = Fin n` (Lemma 2 / `lem:dsa-small`). -/
def suffixPatternLang (n : ℕ) : Language (Fin n) :=
  { w | List.finRange n <:+ w }

theorem mem_suffixPatternLang (n : ℕ) (w : List (Fin n)) :
    w ∈ suffixPatternLang n ↔ List.finRange n <:+ w :=
  Iff.rfl

/-- The 2-state DSA for `L_n = Σ* a₁…aₙ` (`n ≥ 1`), with transitions `(0, a₁…aₙ, 1)` and
`(1, a₁…aₙ, 1)`. -/
def suffixPatternDSA (n : ℕ) (hn : 1 ≤ n) : DSA (Fin n) (Fin 2) where
  start := 0
  accept := {1}
  transitions := {(0, List.finRange n, 1), (1, List.finRange n, 1)}
  nonempty_label := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
    · intro h
      have := congrArg List.length h
      simp at this
      omega
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ <;> rfl

/-- No nonempty proper suffix of `List.finRange n` is a prefix of `List.finRange n` (all letters
are pairwise distinct). -/
private theorem finRange_no_overlap (n : ℕ) {v : List (Fin n)} (hvne : v ≠ [])
    (hpre : v <+: List.finRange n) (hsuf : v <:+ List.finRange n) : v = List.finRange n := by
  by_contra hne
  have hlt : v.length < n := by
    have := length_lt_of_isPrefix_ne hpre hne
    simpa using this
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hvne
  obtain ⟨r, hr⟩ := hpre
  obtain ⟨p, hp⟩ := hsuf
  have hplen : p.length = n - v.length := by
    have := congrArg List.length hp
    simp only [List.length_append, List.length_finRange] at this
    omega
  have h0 : v[0] = (List.finRange n)[0]'(by simp only [List.length_finRange]; omega) := by
    have hget := congrArg (fun l : List (Fin n) => l[0]?) hr
    rw [List.getElem?_append_left hvpos, List.getElem?_eq_getElem hvpos,
      List.getElem?_eq_getElem (by simp; omega)] at hget
    exact Option.some.inj hget
  have hp0 : v[0] = (List.finRange n)[p.length]'(by simp; omega) := by
    have hget := congrArg (fun l : List (Fin n) => l[p.length]?) hp
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem hvpos,
      List.getElem?_eq_getElem (by simp; omega)] at hget
    exact Option.some.inj hget
  rw [h0] at hp0
  have hval := congrArg Fin.val hp0
  simp at hval
  omega

/-- **Lemma 2 (`lem:dsa-small`, Part 1)**: `L_n = Σ* a₁…aₙ` (`n ≥ 1`) has a DSA of size `4 + 2n`. -/
theorem dsa_small_exists_dsa (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : DSA (Fin n) (Fin 2), A.accepts = suffixPatternLang n ∧ A.size = 4 + 2 * n := by
  let A := suffixPatternDSA n hn
  let pat := List.finRange n
  have hrun_acc : ∀ (q : Fin 2) (w : List (Fin n)),
      w ∈ A.acceptsFrom q ↔ (w = [] ∧ q = 1) ∨ pat <:+ w := by
    intro q w
    induction hlen : w.length using Nat.strong_induction_on generalizing q w with
    | _ m ih =>
      constructor
      · intro hacc
        obtain ⟨q', hq', hrun⟩ := (A.mem_acceptsFrom q w).mp hacc
        have hq'1 : q' = 1 := hq'
        subst hq'1
        cases hrun with
        | stop _ _ _ => exact Or.inl ⟨rfl, rfl⟩
        | @step _ q₁ _ l w₁ w₂ _ hmove hrest =>
          have ht := hmove.mem_transitions
          simp only [A, suffixPatternDSA, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at ht
          have hl : l = pat := by rcases ht with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
          have hq₁ : q₁ = 1 := by rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          subst hl hq₁
          by_cases hw₂ : w₂ = []
          · subst hw₂
            simp only [List.append_nil]
            exact Or.inr hmove.isSuffix
          · have hw₂lt : w₂.length < m := by
              have hpos : 0 < w₁.length := List.length_pos_of_ne_nil hmove.word_ne_nil
              simp only [List.length_append] at hlen
              omega
            have hrec := (ih w₂.length hw₂lt 1 w₂ rfl).mp
              ((A.mem_acceptsFrom 1 w₂).mpr ⟨1, rfl, hrest⟩)
            rcases hrec with ⟨h0, _⟩ | hsuf₂
            · exact absurd h0 hw₂
            · exact Or.inr (hsuf₂.trans (List.suffix_append w₁ w₂))
      · rintro (⟨rfl, rfl⟩ | hsuf)
        · exact (A.mem_acceptsFrom 1 []).mpr ⟨1, rfl, DSA.RunFrom.stop 1 [] (A.noMovePrefix_nil 1)⟩
        · have hnot : ¬ A.NoMovePrefix q w := by
            intro hno
            have ht : (q, pat, 1) ∈ A.transitions := by
              fin_cases q <;> simp [A, suffixPatternDSA, pat]
            exact (DSA.noMovePrefix_iff.mp hno) w (List.prefix_refl w) pat 1 ht hsuf
          obtain ⟨u, v, l, q₁, rfl, hmove⟩ := A.exists_isMove_prefix_of_not_noMovePrefix hnot
          have ht := hmove.mem_transitions
          simp only [A, suffixPatternDSA, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at ht
          have hq₁ : q₁ = 1 := by rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          have hl : l = pat := by rcases ht with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
          subst hq₁ hl
          rw [DSA.acceptsFrom_step_iff hmove]
          have hvlt : v.length < m := by
            have hpos : 0 < u.length := List.length_pos_of_ne_nil hmove.word_ne_nil
            simp only [List.length_append] at hlen
            omega
          rw [ih v.length hvlt 1 v rfl]
          by_cases hv : v = []
          · exact Or.inl ⟨hv, rfl⟩
          · right
            by_cases hvlen : pat.length ≤ v.length
            · exact isSuffix_of_isSuffix_append_of_length_le hsuf hvlen
            · exfalso
              obtain ⟨x, hxne, hpat_eq, hxsuf⟩ :=
                exists_split_of_isSuffix_append_of_length_gt hsuf (Nat.lt_of_not_ge hvlen)
              have hxpre : x <+: pat := ⟨v, hpat_eq.symm⟩
              have hxlen_lt : x.length < pat.length := by
                have := congrArg List.length hpat_eq
                have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
                simp only [List.length_append] at this
                omega
              have hxsufl : x <:+ pat :=
                isSuffix_of_isSuffix_of_length_le hxsuf hmove.isSuffix hxlen_lt.le
              have heq : x = pat := finRange_no_overlap n hxne hxpre hxsufl
              rw [heq] at hxlen_lt
              exact lt_irrefl _ hxlen_lt
  refine ⟨A, ?_, ?_⟩
  · ext w
    have hst : A.start = 0 := rfl
    rw [DSA.accepts_eq_acceptsFrom, hst, hrun_acc 0 w, mem_suffixPatternLang]
    simp [pat]
  · have hne : ((0 : Fin 2), pat, (1 : Fin 2)) ≠ (1, pat, 1) := fun h =>
      absurd (Prod.mk.inj h).1 (by decide)
    rw [DSA.size_eq]
    simp only [A, suffixPatternDSA, Fintype.card_fin,
      Finset.card_pair hne, Finset.sum_pair hne, pat, List.length_finRange]
    omega

/-- **Lemma 2 (`lem:dsa-small`, Part 2 — trim DFA lower bound)**: every trim DFA accepting
`L_n = Σ* a₁…aₙ` (`n ≥ 1`) has size at least `n²` (in fact at least `(n + 1)(2n + 1)`). -/
theorem dsa_small_trim_dfa_size_ge (n : ℕ) (hn : 1 ≤ n) {σ : Type v} [Fintype σ]
    (M : TrimDFA (Fin n) σ) (hM : M.accepts = suffixPatternLang n) :
    n ^ 2 ≤ M.size := by
  classical
  let pat := List.finRange n
  have heval_exists : ∀ i : Fin (n + 1), ∃ q : σ, M.eval (pat.take i.1) = some q := by
    intro i
    have hmem : pat ∈ M.accepts := by
      rw [hM, mem_suffixPatternLang]
    obtain ⟨qacc, _, hpat⟩ := (M.mem_accepts pat).mp hmem
    have hsplit : pat.take i.1 ++ pat.drop i.1 = pat := List.take_append_drop i.1 pat
    rw [TrimDFA.eval_eq, ← hsplit, TrimDFA.evalFrom_append] at hpat
    cases h : M.evalFrom M.start (pat.take i.1) with
    | none => simp [h] at hpat
    | some q => exact ⟨q, by rw [TrimDFA.eval_eq]; exact h⟩
  let f : Fin (n + 1) → σ := fun i => (heval_exists i).choose
  have hf_spec : ∀ i : Fin (n + 1), M.eval (pat.take i.1) = some (f i) :=
    fun i => (heval_exists i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hacc_j : pat.take j.1 ++ pat.drop j.1 ∈ M.accepts := by
      rw [List.take_append_drop, hM, mem_suffixPatternLang]
    have hacc_i : pat.take i.1 ++ pat.drop j.1 ∈ M.accepts := by
      obtain ⟨qacc, hqacc, hev⟩ := (M.mem_accepts _).mp hacc_j
      rw [TrimDFA.eval_eq, TrimDFA.evalFrom_append, ← TrimDFA.eval_eq, hf_spec j,
        Option.bind_some] at hev
      refine (M.mem_accepts _).mpr ⟨qacc, hqacc, ?_⟩
      rw [TrimDFA.eval_eq, TrimDFA.evalFrom_append, ← TrimDFA.eval_eq, hf_spec i, hij,
        Option.bind_some]
      exact hev
    rw [hM, mem_suffixPatternLang] at hacc_i
    have hlen := hacc_i.length_le
    simp only [List.length_append, List.length_take, List.length_drop, pat,
      List.length_finRange] at hlen
    omega
  have hcard_states : n + 1 ≤ Fintype.card σ := by
    simpa using Fintype.card_le_of_injective f hf_inj
  have hstep_some : ∀ (i : Fin (n + 1)) (a : Fin n), (M.step (f i) a).isSome = true := by
    intro i a
    have hmem : pat.take i.1 ++ (a :: pat) ∈ M.accepts := by
      rw [hM, mem_suffixPatternLang]
      exact (List.suffix_cons a pat).trans (List.suffix_append _ _)
    obtain ⟨qacc, _, hev⟩ := (M.mem_accepts _).mp hmem
    rw [TrimDFA.eval_eq, TrimDFA.evalFrom_append, ← TrimDFA.eval_eq, hf_spec i, Option.bind_some,
      TrimDFA.evalFrom_cons] at hev
    cases hs : M.step (f i) a with
    | none => simp [hs] at hev
    | some _ => simp
  have hedge : (n + 1) * n ≤ M.edgeCount := by
    let g : Fin (n + 1) × Fin n → σ × Fin n := fun p => (f p.1, p.2)
    have hginj : Function.Injective g := fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h => by
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext (hf_inj h.1) h.2
    have hsub : Finset.univ.image g ⊆
        Finset.univ.filter fun p : σ × Fin n => (M.step p.1 p.2).isSome := by
      intro p hp
      obtain ⟨⟨i, a⟩, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep_some i a⟩
    rw [TrimDFA.edgeCount_eq]
    calc (n + 1) * n = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
      _ ≤ (Finset.univ.filter fun p : σ × Fin n => (M.step p.1 p.2).isSome).card :=
          Finset.card_le_card hsub
  rw [TrimDFA.size_eq]
  nlinarith

/-- **Lemma 2 (`lem:dsa-small`, Part 2 — complete DFA lower bound)**: every complete DFA accepting
`L_n = Σ* a₁…aₙ` (`n ≥ 1`) has size at least `n²`. -/
theorem dsa_small_complete_dfa_size_ge (n : ℕ) (hn : 1 ≤ n) {σ : Type v} [Fintype σ]
    (M : DFA (Fin n) σ) (hM : M.accepts = suffixPatternLang n) :
    n ^ 2 ≤ completeDFASize M := by
  let M' : TrimDFA (Fin n) σ := ⟨fun s a => some (M.step s a), M.start, M.accept⟩
  have hM' : M'.accepts = suffixPatternLang n := by
    have hev : ∀ s w, M'.evalFrom s w = some (M.evalFrom s w) := by
      intro s w
      induction w generalizing s with
      | nil => simp [TrimDFA.evalFrom_nil]
      | cons a w ih => simp [TrimDFA.evalFrom_cons, M', ih]
    ext w
    rw [TrimDFA.mem_accepts, TrimDFA.eval_eq, ← hM, DFA.mem_accepts, DFA.eval]
    have hs : M'.start = M.start := rfl
    have ha : M'.accept = M.accept := rfl
    rw [hs, ha, hev]
    simp
  have hsize : M'.size = completeDFASize M := by
    have hedge : M'.edgeCount = Fintype.card σ * Fintype.card (Fin n) := by
      rw [TrimDFA.edgeCount_eq]
      simp [M', Fintype.card_prod]
    rw [TrimDFA.size_eq, completeDFASize_eq_sum, hedge]
  rw [← hsize]
  exact dsa_small_trim_dfa_size_ge n hn M' hM'

/-! ### Theorem 1 (`thm:comparing-dsa-with-dfa-dga`) -/

/-- **Theorem 1, Part 1 (`thm:comparing-dsa-with-dfa-dga`, natural-number form)**:
for every regular language `L` over finite alphabet `Σ`,
`n_F^{cmp} ≤ 2 · (1 + 2·|Σ|) · n_S` and `n_S ≤ n_F^{cmp}`. -/
theorem comparing_dsa_with_complete_dfa {α : Type u} [Fintype α] {L : Language α}
    (hL : L.IsRegular) :
    minCompleteDFASize L ≤ 2 * (1 + 2 * Fintype.card α) * minDSASize L ∧
    minDSASize L ≤ minCompleteDFASize L := by
  classical
  constructor
  · obtain ⟨σ, hfin, A, hA, hsize⟩ := exists_minDSA hL
    obtain ⟨τ, hfinτ, M, hM, hcard⟩ := A.exists_equiv_dfa_card_le
    have hle := minCompleteDFASize_le M (hM.trans hA)
    rw [completeDFASize_eq] at hle
    calc minCompleteDFASize L
        ≤ Fintype.card τ * (1 + 2 * Fintype.card α) := hle
      _ ≤ (2 * A.size) * (1 + 2 * Fintype.card α) := Nat.mul_le_mul_right _ hcard
      _ = 2 * (1 + 2 * Fintype.card α) * minDSASize L := by rw [hsize]; ring
  · obtain ⟨σ, hfin, M, hM, hsize⟩ := exists_minCompleteDFA hL
    calc minDSASize L
        ≤ (DSA.ofDFA M).size := minDSASize_le (DSA.ofDFA M) (by rw [DSA.ofDFA_accepts, hM])
      _ = completeDFASize M := DSA.ofDFA_size M
      _ = minCompleteDFASize L := hsize

/-- **Theorem 1, Part 1 (`thm:comparing-dsa-with-dfa-dga`, rational inequality form)**:
`n_F^{cmp} / (2 · (1 + 2·|Σ|)) ≤ n_S ≤ n_F^{cmp}`. -/
theorem comparing_dsa_with_complete_dfa_rat {α : Type u} [Fintype α] {L : Language α}
    (hL : L.IsRegular) :
    (minCompleteDFASize L : ℚ) / (2 * (1 + 2 * Fintype.card α)) ≤ minDSASize L ∧
    (minDSASize L : ℚ) ≤ minCompleteDFASize L := by
  obtain ⟨h1, h2⟩ := comparing_dsa_with_complete_dfa hL
  refine ⟨?_, by exact_mod_cast h2⟩
  have hpos : (0 : ℚ) < 2 * (1 + 2 * (Fintype.card α : ℚ)) := by positivity
  rw [div_le_iff₀ hpos]
  have h1q : (minCompleteDFASize L : ℚ) ≤
      (2 * (1 + 2 * Fintype.card α) * minDSASize L : ℕ) := by exact_mod_cast h1
  push_cast at h1q
  linarith

/-- **Theorem 1, Part 2a (`thm:comparing-dsa-with-dfa-dga`)**: there exists a regular language
for which the minimal DSA is strictly smaller than both the minimal trim DFA and the minimal
trim DGA (`L = (Fin 3)* · 0`, where `n_S ≤ 6 < 8 ≤ n_G^{trim} ≤ n_F^{trim}`). -/
theorem exists_lang_dsa_strictly_smallest :
    ∃ (L : Language (Fin 3)), L.IsRegular ∧
      minDSASize L < minTrimDFASize L ∧ minDSASize L < minTrimDGASize L := by
  let L : Language (Fin 3) := { w | [0] <:+ w }
  let A : DSA (Fin 3) (Fin 2) :=
    { start := 0
      accept := {1}
      transitions := {(0, [0], 1), (1, [0], 1)}
      nonempty_label := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp
      deterministic := by
        intro q l q₁ q₂ h₁ h₂
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases h₂ with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ <;> rfl }
  have hA_acc : A.accepts = L := by
    have hrun : ∀ (q : Fin 2) (w : List (Fin 3)),
        w ∈ A.acceptsFrom q ↔ (w = [] ∧ q = 1) ∨ [0] <:+ w := by
      intro q w
      induction hlen : w.length using Nat.strong_induction_on generalizing q w with
      | _ m ih =>
        constructor
        · intro hacc
          obtain ⟨q', hq', hrun⟩ := (A.mem_acceptsFrom q w).mp hacc
          have hq'1 : q' = 1 := hq'
          subst hq'1
          cases hrun with
          | stop _ _ _ => exact Or.inl ⟨rfl, rfl⟩
          | @step _ q₁ _ l w₁ w₂ _ hmove hrest =>
            have ht := hmove.mem_transitions
            simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
            have hl : l = [0] := by rcases ht with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
            have hq₁ : q₁ = 1 := by rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
            subst hl hq₁
            by_cases hw₂ : w₂ = []
            · subst hw₂; simpa using Or.inr hmove.isSuffix
            · have hw₂lt : w₂.length < m := by
                have hpos : 0 < w₁.length := List.length_pos_of_ne_nil hmove.word_ne_nil
                simp only [List.length_append] at hlen; omega
              rcases (ih w₂.length hw₂lt 1 w₂ rfl).mp
                  ((A.mem_acceptsFrom 1 w₂).mpr ⟨1, rfl, hrest⟩) with ⟨h0, _⟩ | hsuf₂
              · exact absurd h0 hw₂
              · exact Or.inr (hsuf₂.trans (List.suffix_append w₁ w₂))
        · rintro (⟨rfl, rfl⟩ | hsuf)
          · exact (A.mem_acceptsFrom 1 []).mpr
              ⟨1, rfl, DSA.RunFrom.stop 1 [] (A.noMovePrefix_nil 1)⟩
          · have hnot : ¬ A.NoMovePrefix q w := by
              intro hno
              have ht : (q, [0], 1) ∈ A.transitions := by fin_cases q <;> simp [A]
              exact (DSA.noMovePrefix_iff.mp hno) w (List.prefix_refl w) [0] 1 ht hsuf
            obtain ⟨u, v, l, q₁, rfl, hmove⟩ := A.exists_isMove_prefix_of_not_noMovePrefix hnot
            have ht := hmove.mem_transitions
            simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
            have hq₁ : q₁ = 1 := by rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
            subst hq₁
            rw [DSA.acceptsFrom_step_iff hmove]
            have hvlt : v.length < m := by
              have hpos : 0 < u.length := List.length_pos_of_ne_nil hmove.word_ne_nil
              simp only [List.length_append] at hlen; omega
            rw [ih v.length hvlt 1 v rfl]
            by_cases hv : v = []
            · exact Or.inl ⟨hv, rfl⟩
            · right
              exact isSuffix_of_isSuffix_append_of_length_le hsuf
                (by simpa using Nat.succ_le_of_lt (List.length_pos_of_ne_nil hv))
    ext w
    have hst : A.start = 0 := rfl
    rw [DSA.accepts_eq_acceptsFrom, hst, hrun 0 w]
    change (w = [] ∧ (0 : Fin 2) = 1) ∨ [0] <:+ w ↔ [0] <:+ w
    simp
  have hLreg : L.IsRegular := hA_acc ▸ A.accepts_isRegular
  have hAsize : A.size = 6 := by
    have hne : ((0 : Fin 2), [(0 : Fin 3)], (1 : Fin 2)) ≠ (1, [0], 1) := by decide
    rw [DSA.size_eq]
    simp [A, Finset.card_pair hne, Finset.sum_pair hne]
  have hnS : minDSASize L ≤ 6 := hAsize ▸ minDSASize_le A hA_acc
  have hDGA_ge : ∀ (σ : Type) (_ : Fintype σ) (H : DGA (Fin 3) σ), H.accepts = L → 8 ≤ H.size := by
    intro σ hfin H hH
    classical
    have hnil : [] ∉ H.accepts := by
      rw [hH]
      intro h
      have := h.length_le
      simp at this
    have hstart_not_acc : H.start ∉ H.accept := fun h =>
      hnil ((H.mem_accepts []).mpr ⟨H.start, h, DGA.RunFrom.nil _⟩)
    have h0_mem : [0] ∈ H.accepts := by rw [hH]; exact List.suffix_refl [0]
    obtain ⟨qacc, hqacc, _⟩ := (H.mem_accepts [0]).mp h0_mem
    have hq_ne : qacc ≠ H.start := fun h => hstart_not_acc (h ▸ hqacc)
    have hcard_Q : 2 ≤ Fintype.card σ := by
      have hpair : ({H.start, qacc} : Finset σ).card = 2 := Finset.card_pair hq_ne.symm
      exact hpair ▸ Finset.card_le_univ _
    have hex_edge : ∀ c : Fin 3, ∃ t ∈ H.transitions, t.1 = H.start ∧ t.2.1.head? = some c := by
      intro c
      have hc : [c, 0] ∈ H.accepts := by rw [hH]; exact ⟨[c], rfl⟩
      obtain ⟨q', _, hrun⟩ := (H.mem_accepts [c, 0]).mp hc
      generalize hw : ([c, 0] : List (Fin 3)) = w at hrun
      cases hrun with
      | nil => simp at hw
      | @cons _ q₁ _ l v ht _ =>
        have hlne := H.nonempty_label _ ht
        cases l with
        | nil => exact absurd rfl hlne
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hw
          exact ⟨(H.start, x :: xs, q₁), ht, rfl, by simp [hw.1]⟩
    let pick : Fin 3 → σ × List (Fin 3) × σ := fun c => (hex_edge c).choose
    have hpick_inj : Function.Injective pick := by
      intro c₁ c₂ h
      have h1 : (pick c₁).2.1.head? = some c₁ := (hex_edge c₁).choose_spec.2.2
      have h2 : (pick c₂).2.1.head? = some c₂ := (hex_edge c₂).choose_spec.2.2
      rw [h] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hsub : Finset.univ.image pick ⊆ H.transitions := by
      intro t ht
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
      exact (hex_edge c).choose_spec.1
    have hcard_E : 3 ≤ H.transitions.card := by
      calc 3 = (Finset.univ.image pick).card := by
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ H.transitions.card := Finset.card_le_card hsub
    have hsum_len : 3 ≤ H.transitions.sum (fun t => t.2.1.length) := by
      calc 3 ≤ H.transitions.card := hcard_E
        _ = H.transitions.sum (fun _ => 1) := by simp
        _ ≤ H.transitions.sum (fun t => t.2.1.length) :=
            Finset.sum_le_sum fun t ht => List.length_pos_of_ne_nil (H.nonempty_label t ht)
    rw [DGA.size_eq]
    omega
  obtain ⟨σG, hfinG, HG, hHG, hGsize⟩ := exists_minTrimDGA hLreg
  obtain ⟨σF, hfinF, MF, hMF, hFsize⟩ := exists_minTrimDFA hLreg
  classical
  have hG8 : 8 ≤ minTrimDGASize L := hGsize ▸ hDGA_ge σG hfinG HG hHG
  have hF8 : 8 ≤ minTrimDFASize L := by
    have := hDGA_ge σF hfinF MF.toDGA (by rw [MF.toDGA_accepts, hMF])
    rw [MF.toDGA_size, hFsize] at this
    exact this
  exact ⟨L, hLreg, by omega, by omega⟩

/-- **Theorem 1, Part 2b (`thm:comparing-dsa-with-dfa-dga`)**: there exists a regular language
for which the minimal DSA is strictly larger than both the minimal trim DFA and the minimal
trim DGA (`L = {[0]}` over `Fin 2`, where `n_G^{trim} ≤ n_F^{trim} ≤ 4 < 6 ≤ n_S`). -/
theorem exists_lang_dsa_strictly_largest :
    ∃ (L : Language (Fin 2)), L.IsRegular ∧
      minTrimDFASize L < minDSASize L ∧ minTrimDGASize L < minDSASize L := by
  let L : Language (Fin 2) := {[0]}
  have hLmem : ∀ w : List (Fin 2), w ∈ L ↔ w = [0] := fun _ => Iff.rfl
  let M_cmp : DFA (Fin 2) (Fin 3) :=
    { step := fun q a => if q = 0 ∧ a = 0 then 1 else 2
      start := 0
      accept := {1} }
  have hM_cmp : M_cmp.accepts = L := by
    ext w
    rw [DFA.mem_accepts, DFA.eval, hLmem]
    cases w with
    | nil => simp [M_cmp]
    | cons a w =>
      cases w with
      | nil => fin_cases a <;> simp [M_cmp]
      | cons b w =>
        have hstep2 : M_cmp.evalFrom 2 w = 2 := by
          induction w with
          | nil => rfl
          | cons c ws ih => simpa [M_cmp] using ih
        have h1 : M_cmp.evalFrom M_cmp.start (a :: b :: w) = 2 := by
          fin_cases a <;> fin_cases b <;> simpa [M_cmp] using hstep2
        rw [h1]
        simp [M_cmp]
  have hLreg : L.IsRegular := Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, M_cmp, hM_cmp⟩
  let M_trim : TrimDFA (Fin 2) (Fin 2) :=
    { step := fun q a => if q = 0 ∧ a = 0 then some 1 else none
      start := 0
      accept := {1} }
  have hM_trim : M_trim.accepts = L := by
    ext w
    rw [TrimDFA.mem_accepts, TrimDFA.eval_eq, hLmem]
    cases w with
    | nil => simp [M_trim]
    | cons a w =>
      cases w with
      | nil => fin_cases a <;> simp [M_trim]
      | cons b w =>
        have hnone : M_trim.evalFrom 0 (a :: b :: w) = none := by
          fin_cases a <;> fin_cases b <;> simp [M_trim]
        simp [M_trim, hnone]
  have hM_trim_size : M_trim.size = 4 := by
    have hedge : M_trim.edgeCount = 1 := by
      rw [TrimDFA.edgeCount_eq]
      have : (Finset.univ.filter fun p : Fin 2 × Fin 2 => (M_trim.step p.1 p.2).isSome) =
          {(0, 0)} := by
        ext ⟨q, a⟩
        fin_cases q <;> fin_cases a <;> simp [M_trim]
      rw [this, Finset.card_singleton]
    rw [TrimDFA.size_eq, hedge]
    simp
  have hnF : minTrimDFASize L ≤ 4 := hM_trim_size ▸ minTrimDFASize_le M_trim hM_trim
  have hnG : minTrimDGASize L ≤ 4 := by
    have := minTrimDGASize_le M_trim.toDGA (by rw [M_trim.toDGA_accepts, hM_trim])
    rw [M_trim.toDGA_size, hM_trim_size] at this
    exact this
  have hDSA_ge : ∀ (σ : Type) (_ : Fintype σ) (A : DSA (Fin 2) σ), A.accepts = L → 6 ≤ A.size := by
    intro σ hfin A hA
    classical
    have hnil : [] ∉ A.accepts := by rw [hA, hLmem]; simp
    have hstart_not_acc : A.start ∉ A.accept :=
      fun h => hnil (A.accepts_eq_acceptsFrom ▸ (A.nil_mem_acceptsFrom_iff A.start).mpr h)
    have h0_mem : [0] ∈ A.accepts := by rw [hA, hLmem]
    obtain ⟨q₁, hq₁, hrun0⟩ := (A.mem_accepts [0]).mp h0_mem
    have hq_ne : q₁ ≠ A.start := fun h => hstart_not_acc (h ▸ hq₁)
    have hcard_Q : 2 ≤ Fintype.card σ := by
      have hpair : ({A.start, q₁} : Finset σ).card = 2 := Finset.card_pair hq_ne.symm
      exact hpair ▸ Finset.card_le_univ _
    have ht0 : (A.start, [0], q₁) ∈ A.transitions := by
      generalize hw : ([0] : List (Fin 2)) = w at hrun0
      cases hrun0 with
      | stop _ _ _ => simp at hw
      | @step _ q_mid _ l w₁ w₂ _ hmove hrest =>
        have hw₁ne := hmove.word_ne_nil
        have hw₁ : w₁ = [0] ∧ w₂ = [] := by
          cases w₁ with
          | nil => exact absurd rfl hw₁ne
          | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hw
            rcases hw with ⟨rfl, htail⟩
            have hxs : xs = [] := (List.append_eq_nil_iff.mp htail.symm).1
            have hw₂ : w₂ = [] := (List.append_eq_nil_iff.mp htail.symm).2
            exact ⟨by simp [hxs], hw₂⟩
        rcases hw₁ with ⟨rfl, rfl⟩
        have hl : l = [0] := by
          have hsuf := hmove.isSuffix
          have hlne : l ≠ [] := A.nonempty_label _ hmove.mem_transitions
          have hlen := hsuf.length_le
          have hlpos := List.length_pos_of_ne_nil hlne
          exact hsuf.eq_of_length (by simp only [List.length_singleton] at hlen ⊢; omega)
        subst hl
        have hqmid : q_mid = q₁ :=
          ((DSA.RunFrom.stop q_mid [] (A.noMovePrefix_nil q_mid)).unique hrest).1
        subst hqmid
        exact hmove.mem_transitions
    have hex_b : ∃ l q', (A.start, l, q') ∈ A.transitions ∧ l ≠ [0] := by
      by_contra hno
      push Not at hno
      have hmove10 : A.IsMove A.start [0] [1, 0] q₁ := by
        rw [DSA.isMove_iff]
        refine ⟨ht0, ⟨[1], rfl⟩, ?_, ?_⟩
        · intro l' q'' ht' _
          rw [hno l' q'' ht']
        · intro u hu hne l' q'' ht' hsuf'
          rw [hno l' q'' ht'] at hsuf'
          have hult : u.length < 2 := length_lt_of_isPrefix_ne hu hne
          rcases u with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · exact absurd hsuf'.length_le (by simp)
          · obtain ⟨r, hr⟩ := hu
            have hx : x = 1 := (List.cons.inj hr).1
            subst hx
            obtain ⟨p, hp⟩ := hsuf'
            cases p with
            | nil => simp at hp
            | cons z zs =>
              have := congrArg List.length hp
              simp at this
          · simp only [List.length_cons] at hult
            omega
      have h10 : [1, 0] ∈ A.accepts := by
        rw [DSA.mem_accepts]
        refine ⟨q₁, hq₁, ?_⟩
        have := DSA.RunFrom.step hmove10 (DSA.RunFrom.stop q₁ [] (A.noMovePrefix_nil q₁))
        simpa using this
      rw [hA, hLmem] at h10
      simp at h10
    obtain ⟨lb, qb, htb, hlbne⟩ := hex_b
    have hne_tr : (A.start, [0], q₁) ≠ (A.start, lb, qb) := by
      intro h
      exact hlbne ((Prod.mk.inj (Prod.mk.inj h).2).1).symm
    have hcard_E : 2 ≤ A.transitions.card := by
      have hsub : ({(A.start, [0], q₁), (A.start, lb, qb)} : Finset _) ⊆ A.transitions := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      calc 2 = ({(A.start, [0], q₁), (A.start, lb, qb)} : Finset _).card :=
            (Finset.card_pair hne_tr).symm
        _ ≤ A.transitions.card := Finset.card_le_card hsub
    have hsum_len : 2 ≤ A.transitions.sum (fun t => t.2.1.length) := by
      calc 2 ≤ A.transitions.card := hcard_E
        _ = A.transitions.sum (fun _ => 1) := by simp
        _ ≤ A.transitions.sum (fun t => t.2.1.length) :=
            Finset.sum_le_sum fun t ht => List.length_pos_of_ne_nil (A.nonempty_label t ht)
    rw [DSA.size_eq]
    omega
  obtain ⟨σS, hfinS, AS, hAS, hSsize⟩ := exists_minDSA hLreg
  have hnS : 6 ≤ minDSASize L := hSsize ▸ hDSA_ge σS hfinS AS hAS
  exact ⟨L, hLreg, by omega, by omega⟩

end Papers.arxiv_2410_22761
