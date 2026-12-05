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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Suffix-Tracking Sets and Induced DSAs (Section 5, Part 1)

This module formalizes the first part of Section 5 of `arXiv:2410.22761`:

- Definition 5 (`def:simple-words`): simple words `SP(p ⇝ q, S)`, `SP(p, S)`, and `Out(p, S)`,
  together with length and finiteness bounds.
- Definition 6 (`def:induced-dsa`): the induced DSA `inducedDSA M S` of a complete DFA `M` on a
  state subset `S` containing `M.start` and `M.accept`.
- Definition 7 (`def:suffix-compatibility`): suffix-compatible transitions.
- Definition 8 (`def:well-formed-set`): well-formed state subsets.
- Definition 9 (`def:suffix-tracking-set`): suffix-tracking sets.
- Lemma 3 (`lem:sfx-compatibility-dfa-paths-to-words`):
  - Bullet 2 (`sfx_compatibility_dfa_paths_to_words_longest_suffix`) proved from
    suffix-compatibility alone.
  - Public counterexample (`sfx_compatibility_dfa_paths_to_words_prefix_counterexample`, based on
    Figure 9 of the paper) showing Bullet 1 fails without well-formedness of `S`.
  - Sharp repair (`sfx_compatibility_dfa_paths_to_words`) proving both bullets under
    suffix-compatibility and well-formedness.
- Lemma 4 (`lem:sfx-compatibility-words-to-paths`): proved as stated from suffix-compatibility.
- Theorem 2 (`thm:suffix-tracking-is-correct`): `L(A_S) = L(M)` for every suffix-tracking set `S`.
-/

public section

namespace Papers.arxiv_2410_22761

universe u v

/-! ### Simple words modulo `S` (Definition 5 / `def:simple-words`) -/

/-- A word `w ∈ Σ⁺` is a simple word from `p` to `q` modulo `S` (`w ∈ SP(p ⇝ q, S)`,
Definition 5 / `def:simple-words`) if the run of `M` from `p` on `w` ends at `q`, visits no
intermediate state in `S`, and has no intermediate cycle. -/
def IsSimpleWord {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) (p q : σ)
    (w : List α) : Prop :=
  w ≠ [] ∧
  M.evalFrom p w = q ∧
  (∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) ∧
  (∀ i j, i < j → j ≤ w.length →
    M.evalFrom p (w.take i) = M.evalFrom p (w.take j) → i = 0 ∧ j = w.length)

theorem isSimpleWord_iff {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p q : σ}
    {w : List α} :
    IsSimpleWord M S p q w ↔
      w ≠ [] ∧
      M.evalFrom p w = q ∧
      (∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) ∧
      (∀ i j, i < j → j ≤ w.length →
        M.evalFrom p (w.take i) = M.evalFrom p (w.take j) → i = 0 ∧ j = w.length) :=
  Iff.rfl

theorem IsSimpleWord.ne_nil {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p q : σ}
    {w : List α} (h : IsSimpleWord M S p q w) : w ≠ [] :=
  h.1

theorem IsSimpleWord.evalFrom_eq {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p q : σ}
    {w : List α} (h : IsSimpleWord M S p q w) : M.evalFrom p w = q :=
  h.2.1

theorem IsSimpleWord.mid_not_mem {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p q : σ}
    {w : List α} (h : IsSimpleWord M S p q w) :
    ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S :=
  h.2.2.1

theorem IsSimpleWord.no_cycle {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p q : σ}
    {w : List α} (h : IsSimpleWord M S p q w) :
    ∀ i j, i < j → j ≤ w.length →
      M.evalFrom p (w.take i) = M.evalFrom p (w.take j) → i = 0 ∧ j = w.length :=
  h.2.2.2

/-- Set of simple words `SP(p ⇝ q, S)` from `p` to `q` modulo `S`. -/
def simpleWords {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) (p q : σ) : Set (List α) :=
  { w | IsSimpleWord M S p q w }

/-- Set of all simple words `SP(p, S) = ⋃_{q ∈ Q} SP(p ⇝ q, S)` emanating from `p`. -/
def simpleWordsFrom {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) (p : σ) :
    Set (List α) :=
  { w | ∃ q, IsSimpleWord M S p q w }

/-- Set of simple words `Out(p, S) = ⋃_{r ∈ S} SP(p ⇝ r, S)` from `p` ending in `S`. -/
def outSimpleWords {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) (p : σ) :
    Set (List α) :=
  { w | ∃ r ∈ S, IsSimpleWord M S p r w }

theorem mem_simpleWords {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p q : σ}
    {w : List α} : w ∈ simpleWords M S p q ↔ IsSimpleWord M S p q w :=
  Iff.rfl

theorem mem_simpleWordsFrom {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p : σ}
    {w : List α} : w ∈ simpleWordsFrom M S p ↔ ∃ q, IsSimpleWord M S p q w :=
  Iff.rfl

theorem mem_outSimpleWords {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} {p : σ}
    {w : List α} : w ∈ outSimpleWords M S p ↔ ∃ r ∈ S, IsSimpleWord M S p r w :=
  Iff.rfl

/-- Every single-letter word `[a]` is a simple word from `p` to `M.step p a`. -/
theorem isSimpleWord_singleton {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ)
    (p : σ) (a : α) : IsSimpleWord M S p (M.step p a) [a] := by
  refine ⟨List.cons_ne_nil a [], rfl, fun i hi hlt => ?_, fun i j hij hj _ => ?_⟩
  · simp only [List.length_singleton] at hlt
    omega
  · simp only [List.length_singleton] at hj ⊢
    omega

/-- Every nonempty proper prefix of a simple word is a simple word to a state outside `S`. -/
theorem isSimpleWord_take_of_lt {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ}
    {p q : σ} {w : List α} (h : IsSimpleWord M S p q w) {k : ℕ} (hk0 : 0 < k)
    (hkl : k < w.length) :
    IsSimpleWord M S p (M.evalFrom p (w.take k)) (w.take k) ∧ M.evalFrom p (w.take k) ∉ S := by
  rcases h with ⟨_, _, hmid, hcyc⟩
  have hlen : (w.take k).length = k := List.length_take_of_le hkl.le
  refine ⟨⟨?_, rfl, ?_, ?_⟩, hmid k hk0 hkl⟩
  · intro hnil
    have := congrArg List.length hnil
    rw [hlen, List.length_nil] at this
    omega
  · intro i hi hilt
    rw [hlen] at hilt
    rw [List.take_take, Nat.min_eq_left hilt.le]
    exact hmid i hi (hilt.trans hkl)
  · intro i j hij hj heq
    rw [hlen] at hj
    rw [List.take_take, Nat.min_eq_left (hij.le.trans hj),
      List.take_take, Nat.min_eq_left hj] at heq
    have ⟨_, hjw⟩ := hcyc i j hij (hj.trans hkl.le) heq
    omega

/-- Extending a simple word from `p ∈ S` to `q ∉ S` by a transition `q --a--> r ∈ S` always
produces a simple word in `SP(p ⇝ r, S)`. -/
theorem isSimpleWord_append_singleton_of_mem {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ}
    {p q : σ} {w : List α} {a : α} (hp : p ∈ S) (hq : q ∉ S) (hr : M.step q a ∈ S)
    (hw : IsSimpleWord M S p q w) :
    IsSimpleWord M S p (M.step q a) (w ++ [a]) := by
  rcases hw with ⟨hwne, hweval, hmid, hcyc⟩
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hwne
  have htake_le : ∀ i, i ≤ w.length → (w ++ [a]).take i = w.take i := fun i hi =>
    List.take_append_of_le_length hi
  refine ⟨List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a []),
    by rw [DFA.evalFrom_append_singleton, hweval], ?_, ?_⟩
  · intro i hi hlt
    simp only [List.length_append, List.length_singleton] at hlt
    rw [htake_le i (by omega)]
    by_cases hiw : i < w.length
    · exact hmid i hi hiw
    · have hi_eq : i = w.length := by omega
      subst hi_eq
      rw [List.take_length, hweval]
      exact hq
  · intro i j hij hj heq
    simp only [List.length_append, List.length_singleton] at hj ⊢
    by_cases hjw : j ≤ w.length
    · rw [htake_le i (hij.le.trans hjw), htake_le j hjw] at heq
      obtain ⟨rfl, hj_eq⟩ := hcyc i j hij hjw heq
      rw [List.take_zero, DFA.evalFrom_nil, hj_eq, List.take_length, hweval] at heq
      exact absurd (heq ▸ hp) hq
    · have hj_eq : j = w.length + 1 := by omega
      subst hj_eq
      rw [show (w ++ [a]).take (w.length + 1) = w ++ [a] by
        rw [List.take_of_length_le (by simp)], DFA.evalFrom_append_singleton, hweval] at heq
      rw [htake_le i (by omega)] at heq
      by_cases hi0 : i = 0
      · exact ⟨hi0, rfl⟩
      · by_cases hiw : i < w.length
        · exact absurd (heq.symm ▸ hr) (hmid i (Nat.pos_of_ne_zero hi0) hiw)
        · have hi_eq : i = w.length := by omega
          subst hi_eq
          rw [List.take_length, hweval] at heq
          exact absurd (heq.symm ▸ hr) hq

/-- Every simple word has length at most `|Q|`. -/
theorem isSimpleWord_length_le {α : Type u} {σ : Type v} [Fintype σ] {M : DFA α σ} {S : Set σ}
    {p q : σ} {w : List α} (h : IsSimpleWord M S p q w) :
    w.length ≤ Fintype.card σ := by
  let f : Fin w.length → σ := fun i => M.evalFrom p (w.take i.1)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have ⟨_, hjw⟩ := h.2.2.2 i.1 j.1 hlt j.2.le hij
    omega
  simpa using Fintype.card_le_of_injective f hfinj

/-- Every word of length at most `N` over a finite alphabet belongs to a finite list of words. -/
private def wordsOfLengthLe {α : Type u} [Fintype α] [DecidableEq α] :
    ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 =>
    wordsOfLengthLe n ∪
      (Finset.univ.biUnion fun a : α => (wordsOfLengthLe n).image (a :: ·))

private theorem mem_wordsOfLengthLe {α : Type u} [Fintype α] [DecidableEq α] :
    ∀ {n : ℕ} {w : List α}, w ∈ wordsOfLengthLe n ↔ w.length ≤ n
  | 0, w => by
    simp only [wordsOfLengthLe, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | n + 1, w => by
    simp only [wordsOfLengthLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, mem_wordsOfLengthLe]
    constructor
    · rintro (hle | ⟨a, u, hu, rfl⟩)
      · omega
      · simp only [List.length_cons]; omega
    · intro hle
      cases w with
      | nil => exact Or.inl (Nat.zero_le n)
      | cons a u =>
        right
        exact ⟨a, u, by simp only [List.length_cons] at hle; omega, rfl⟩

/-! ### Induced DSA `A_S` (Definition 6 / `def:induced-dsa`) -/

/-- The induced DSA `A_S` of a complete DFA `M` using a subset `S ⊆ Q` containing `M.start`
(Definition 6 / `def:induced-dsa`; when `M.accept ⊆ S`, `A_S` retains all accepting states). -/
noncomputable def inducedDSA {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    (M : DFA α σ) (S : Set σ) (hinit : M.start ∈ S) :
    DSA α { q // q ∈ S } := by
  classical
  let T : Finset ({ q // q ∈ S } × List α × { q // q ∈ S }) :=
    (Finset.univ ×ˢ (wordsOfLengthLe (Fintype.card σ) ×ˢ Finset.univ)).filter fun t =>
      IsSimpleWord M S t.1.1 t.2.2.1 t.2.1
  exact
    { start := ⟨M.start, hinit⟩
      accept := { q | q.1 ∈ M.accept }
      transitions := T
      nonempty_label := fun t ht => (Finset.mem_filter.mp ht).2.1
      deterministic := fun q l q₁ q₂ h₁ h₂ => by
        have hm₁ := (Finset.mem_filter.mp h₁).2.2.1
        have hm₂ := (Finset.mem_filter.mp h₂).2.2.1
        exact Subtype.ext (hm₁.symm.trans hm₂) }

theorem mem_transitions_inducedDSA {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    (M : DFA α σ) (S : Set σ) (hinit : M.start ∈ S)
    {p q : { r // r ∈ S }} {w : List α} :
    (p, w, q) ∈ (inducedDSA M S hinit).transitions ↔ IsSimpleWord M S p.1 q.1 w := by
  classical
  simp only [inducedDSA, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_true, mem_wordsOfLengthLe, and_iff_right_iff_imp]
  exact fun hw => isSimpleWord_length_le hw

theorem inducedDSA_start {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    (M : DFA α σ) (S : Set σ) (hinit : M.start ∈ S) :
    (inducedDSA M S hinit).start = ⟨M.start, hinit⟩ := by
  rfl

theorem mem_inducedDSA_accept {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    (M : DFA α σ) (S : Set σ) (hinit : M.start ∈ S)
    (q : { r // r ∈ S }) :
    q ∈ (inducedDSA M S hinit).accept ↔ q.1 ∈ M.accept :=
  Iff.rfl

/-! ### Suffix-compatible transitions, well-formed sets, and suffix-tracking sets (Defs. 7–9) -/

/-- A transition `q --a--> u` of `M` is suffix-compatible w.r.t. `S`
(Definition 7 / `def:suffix-compatibility`). -/
def IsSuffixCompatibleTransition {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ)
    (q : σ) (a : α) : Prop :=
  q ∈ S ∨ M.step q a ∈ S ∨
  ∀ p ∈ S, ∀ s, IsSimpleWord M S p q s →
    ∃ l, IsSimpleWord M S p (M.step q a) l ∧
      l <:+ s ++ [a] ∧
      (∀ g, g ∈ simpleWordsFrom M S p → g <:+ s ++ [a] → g.length ≤ l.length)

theorem isSuffixCompatibleTransition_iff {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ}
    {q : σ} {a : α} :
    IsSuffixCompatibleTransition M S q a ↔
      q ∈ S ∨ M.step q a ∈ S ∨
      ∀ p ∈ S, ∀ s, IsSimpleWord M S p q s →
        ∃ l, IsSimpleWord M S p (M.step q a) l ∧
          l <:+ s ++ [a] ∧
          (∀ g, g ∈ simpleWordsFrom M S p → g <:+ s ++ [a] → g.length ≤ l.length) :=
  Iff.rfl

/-- Every transition of `M` is suffix-compatible w.r.t. `S`. -/
def AllTransitionsSuffixCompatible {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) : Prop :=
  ∀ q a, IsSuffixCompatibleTransition M S q a

theorem allTransitionsSuffixCompatible_iff {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} :
    AllTransitionsSuffixCompatible M S ↔ ∀ q a, IsSuffixCompatibleTransition M S q a :=
  Iff.rfl

/-- A subset `S ⊆ Q` is well-formed (Definition 8 / `def:well-formed-set`) if no simple word
from `p ∈ S` to `q ∈ S` is a suffix of a simple word from `p ∈ S` to `q' ∉ S`. -/
def IsWellFormedSet {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ q', q' ∉ S →
    ∀ l b, IsSimpleWord M S p q l → IsSimpleWord M S p q' b → ¬ l <:+ b

theorem isWellFormedSet_iff {α : Type u} {σ : Type v} {M : DFA α σ} {S : Set σ} :
    IsWellFormedSet M S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ q', q' ∉ S →
        ∀ l b, IsSimpleWord M S p q l → IsSimpleWord M S p q' b → ¬ l <:+ b :=
  Iff.rfl

/-- A subset `S ⊆ Q` is suffix-tracking (Definition 9 / `def:suffix-tracking-set`). -/
structure IsSuffixTrackingSet {α : Type u} {σ : Type v} (M : DFA α σ) (S : Set σ) : Prop where
  /-- `S` contains the initial state `q^{init}`. -/
  start_mem : M.start ∈ S
  /-- `S` contains all accepting states `F`. -/
  accept_subset : M.accept ⊆ S
  /-- Every transition of `M` is suffix-compatible w.r.t. `S`. -/
  suffix_compatible : AllTransitionsSuffixCompatible M S
  /-- `S` is well-formed. -/
  well_formed : IsWellFormedSet M S

/-- The induced DSA of a well-formed set is a well-formed DSA (Section 5, before Lemma 6). -/
theorem inducedDSA_isWellFormed {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    {M : DFA α σ} {S : Set σ} (hinit : M.start ∈ S) (hwf : IsWellFormedSet M S) :
    (inducedDSA M S hinit).IsWellFormed := by
  rw [DSA.isWellFormed_iff]
  intro p l₁ q₁ l₂ q₂ h₁ h₂ pre hpre hne hsuf
  rw [mem_transitions_inducedDSA] at h₁ h₂
  by_cases hpre0 : pre = []
  · subst hpre0
    exact h₁.1 (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
  · have hlt : pre.length < l₂.length := length_lt_of_isPrefix_ne hpre hne
    have hpos : 0 < pre.length := List.length_pos_of_ne_nil hpre0
    have htake : l₂.take pre.length = pre := by
      obtain ⟨r, rfl⟩ := hpre
      exact List.take_left
    have ⟨hsim, hnotS⟩ := isSimpleWord_take_of_lt h₂ hpos hlt
    rw [htake] at hsim hnotS
    exact hwf p.1 p.2 q₁.1 q₁.2 (M.evalFrom p.1 pre) hnotS l₁ pre h₁ hsim hsuf

/-! ### Lemmas 3 and 4 -/

/-- **Lemma 3, Bullet 2 (unconditional from suffix-compatibility alone)**:
if every transition of `M` is suffix-compatible w.r.t. `S`, `p ∈ S`, and `w ∈ Σ⁺` has all
intermediate states along the run from `p` outside `S`, then there exists
`α ∈ SP(p ⇝ M.evalFrom p w, S)` that is the longest suffix of `w` among `SP(p, S)`. -/
theorem sfx_compatibility_dfa_paths_to_words_longest_suffix {α : Type u} {σ : Type v}
    {M : DFA α σ} {S : Set σ} (hsc : AllTransitionsSuffixCompatible M S)
    {p : σ} (hp : p ∈ S) {w : List α} (hw : w ≠ [])
    (hmid : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) :
    ∃ l, IsSimpleWord M S p (M.evalFrom p w) l ∧
      l <:+ w ∧
      (∀ g, g ∈ simpleWordsFrom M S p → g <:+ w → g.length ≤ l.length) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton u a ih =>
    by_cases hu : u = []
    · subst hu
      refine ⟨[a], isSimpleWord_singleton M S p a, List.suffix_refl [a], ?_⟩
      intro g _ hsuf
      exact hsuf.length_le
    · have hmid_u : ∀ i, 0 < i → i < u.length → M.evalFrom p (u.take i) ∉ S := by
        intro i hi hlt
        have htake : (u ++ [a]).take i = u.take i := List.take_append_of_le_length hlt.le
        rw [← htake]
        exact hmid i hi (by simp only [List.length_append, List.length_singleton]; omega)
      have hu_notS : M.evalFrom p u ∉ S := by
        have htake : (u ++ [a]).take u.length = u := by simp
        rw [← htake]
        exact hmid u.length (List.length_pos_of_ne_nil hu)
          (by simp only [List.length_append, List.length_singleton]; omega)
      obtain ⟨s, hs_sim, hs_suf, hs_max⟩ := ih hu hmid_u
      -- Any `g ∈ SP(p, S)` that is a suffix of `u ++ [a]` is a suffix of `s ++ [a]`.
      have hg_suf : ∀ g, g ∈ simpleWordsFrom M S p → g <:+ u ++ [a] → g <:+ s ++ [a] := by
        intro g hg hgsuf
        obtain ⟨qg, hg_sim⟩ := hg
        cases hrev : g.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hg_sim.1
        | cons c r =>
          have hgeq : g = r.reverse ++ [c] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hc : c = a := by
            obtain ⟨x, hx⟩ := hgsuf
            rw [hgeq, ← List.append_assoc] at hx
            exact (List.cons.inj (List.append_inj_right' hx rfl)).1
          subst hc
          by_cases hr0 : r.reverse = []
          · rw [hgeq, hr0, List.nil_append]
            exact List.suffix_append s [c]
          · have hrlt : r.reverse.length < g.length := by
              rw [hgeq, List.length_append, List.length_singleton]
              omega
            have hrpos : 0 < r.reverse.length := List.length_pos_of_ne_nil hr0
            have htake : g.take r.reverse.length = r.reverse := by
              rw [hgeq, List.take_left]
            have hr_sim : r.reverse ∈ simpleWordsFrom M S p := by
              have ⟨hsim, _⟩ := isSimpleWord_take_of_lt hg_sim hrpos hrlt
              rw [htake] at hsim
              exact ⟨_, hsim⟩
            have hr_suf_u : r.reverse <:+ u := by
              obtain ⟨x, hx⟩ := hgsuf
              rw [hgeq, ← List.append_assoc] at hx
              exact ⟨x, List.append_cancel_right hx⟩
            have hr_le : r.reverse.length ≤ s.length := hs_max r.reverse hr_sim hr_suf_u
            have hr_suf_s : r.reverse <:+ s :=
              isSuffix_of_isSuffix_of_length_le hr_suf_u hs_suf hr_le
            obtain ⟨x, hx⟩ := hr_suf_s
            exact ⟨x, by rw [hgeq, ← List.append_assoc, hx]⟩
      rw [DFA.evalFrom_append_singleton]
      by_cases hnext : M.step (M.evalFrom p u) a ∈ S
      · refine ⟨s ++ [a], isSimpleWord_append_singleton_of_mem hp hu_notS hnext hs_sim, ?_, ?_⟩
        · obtain ⟨x, hx⟩ := hs_suf
          exact ⟨x, by rw [← List.append_assoc, hx]⟩
        · intro g hg hgsuf
          exact (hg_suf g hg hgsuf).length_le
      · rcases hsc (M.evalFrom p u) a with hqS | huS | hcompat
        · exact absurd hqS hu_notS
        · exact absurd huS hnext
        · obtain ⟨l, hl_sim, hl_suf, hl_max⟩ := hcompat p hp s hs_sim
          refine ⟨l, hl_sim, ?_, ?_⟩
          · obtain ⟨x, hx⟩ := hs_suf
            exact hl_suf.trans ⟨x, by rw [← List.append_assoc, hx]⟩
          · intro g hg hgsuf
            exact hl_max g hg (hg_suf g hg hgsuf)

/-- **Sharp repair of Lemma 3 (`lem:sfx-compatibility-dfa-paths-to-words`, `main.tex:1162-1176`)**:
assuming both suffix-compatibility of all transitions AND well-formedness of `S`, both bullets
of Lemma 3 hold. (See `sfx_compatibility_dfa_paths_to_words_prefix_counterexample` for a
counterexample to Bullet 1 when well-formedness is omitted.) -/
theorem sfx_compatibility_dfa_paths_to_words {α : Type u} {σ : Type v}
    {M : DFA α σ} {S : Set σ} (hsc : AllTransitionsSuffixCompatible M S)
    (hwf : IsWellFormedSet M S)
    {p : σ} (hp : p ∈ S) {w : List α} (hw : w ≠ [])
    (hmid : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) :
    (∀ u, u <+: w → u ≠ w → ∀ l ∈ outSimpleWords M S p, ¬ l <:+ u) ∧
    (∃ l, IsSimpleWord M S p (M.evalFrom p w) l ∧
      l <:+ w ∧
      (∀ g, g ∈ simpleWordsFrom M S p → g <:+ w → g.length ≤ l.length)) := by
  refine ⟨?_, sfx_compatibility_dfa_paths_to_words_longest_suffix hsc hp hw hmid⟩
  intro u hu hne l hl hsuf
  obtain ⟨q, hqS, hl_sim⟩ := hl
  by_cases hu0 : u = []
  · subst hu0
    exact hl_sim.1 (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
  · have hult : u.length < w.length := length_lt_of_isPrefix_ne hu hne
    have hupos : 0 < u.length := List.length_pos_of_ne_nil hu0
    have htake_u : w.take u.length = u := by
      obtain ⟨r, rfl⟩ := hu
      exact List.take_left
    have hu_notS : M.evalFrom p u ∉ S := htake_u ▸ hmid u.length hupos hult
    have hmid_u : ∀ i, 0 < i → i < u.length → M.evalFrom p (u.take i) ∉ S := by
      intro i hi hilt
      have ht : w.take i = u.take i := by
        obtain ⟨r, rfl⟩ := hu
        exact List.take_append_of_le_length hilt.le
      rw [← ht]
      exact hmid i hi (hilt.trans hult)
    obtain ⟨b, hb_sim, hb_suf, hb_max⟩ :=
      sfx_compatibility_dfa_paths_to_words_longest_suffix hsc hp hu0 hmid_u
    have hle : l.length ≤ b.length := hb_max l ⟨q, hl_sim⟩ hsuf
    have hlb : l <:+ b := isSuffix_of_isSuffix_of_length_le hsuf hb_suf hle
    exact hwf p hp q hqS (M.evalFrom p u) hu_notS l b hl_sim hb_sim hlb

/-- **Lemma 4 (`lem:sfx-compatibility-words-to-paths`, `main.tex:1179-1194`)**:
if every transition of `M` is suffix-compatible w.r.t. `S`, `p ∈ S`, and `w ∈ Σ⁺` has no proper
prefix ending in a word from `Out(p, S)`, then all intermediate states of the run from `p` on `w`
lie in `Q \ S` and the longest suffix of `w` in `SP(p, S)` lies in `SP(p ⇝ M.evalFrom p w, S)`. -/
theorem sfx_compatibility_words_to_paths {α : Type u} {σ : Type v}
    {M : DFA α σ} {S : Set σ} (hsc : AllTransitionsSuffixCompatible M S)
    {p : σ} (hp : p ∈ S) {w : List α} (hw : w ≠ [])
    (hpre : ∀ u, u <+: w → u ≠ w → ∀ l ∈ outSimpleWords M S p, ¬ l <:+ u) :
    (∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) ∧
    (∃ l, IsSimpleWord M S p (M.evalFrom p w) l ∧
      l <:+ w ∧
      (∀ g, g ∈ simpleWordsFrom M S p → g <:+ w → g.length ≤ l.length)) := by
  classical
  have hmid : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S := by
    by_contra hnot
    push Not at hnot
    have hex : ∃ k : ℕ, 0 < k ∧ k < w.length ∧ M.evalFrom p (w.take k) ∈ S := hnot
    let k := Nat.find hex
    obtain ⟨hk0, hkl, hkS⟩ := Nat.find_spec hex
    have htake_ne : w.take k ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_take_of_le hkl.le, List.length_nil] at this
      omega
    have hmid_k : ∀ i, 0 < i → i < (w.take k).length →
        M.evalFrom p ((w.take k).take i) ∉ S := by
      intro i hi hilt
      rw [List.length_take_of_le hkl.le] at hilt
      rw [List.take_take, Nat.min_eq_left hilt.le]
      intro hiS
      exact Nat.find_min hex hilt ⟨hi, hilt.trans hkl, hiS⟩
    obtain ⟨l, hl_sim, hl_suf, _⟩ :=
      sfx_compatibility_dfa_paths_to_words_longest_suffix hsc hp htake_ne hmid_k
    have hpre_k : w.take k <+: w := List.take_prefix k w
    have hne_k : w.take k ≠ w := by
      intro h
      have := congrArg List.length h
      rw [List.length_take_of_le hkl.le] at this
      omega
    exact hpre (w.take k) hpre_k hne_k l ⟨M.evalFrom p (w.take k), hkS, hl_sim⟩ hl_suf
  exact ⟨hmid, sfx_compatibility_dfa_paths_to_words_longest_suffix hsc hp hw hmid⟩

/-! ### Theorem 2 (`thm:suffix-tracking-is-correct`, `main.tex:1300-1335`) -/

/-- **Theorem 2 (`thm:suffix-tracking-is-correct`)**: if `S` is a suffix-tracking set of complete
DFA `M`, then the induced DSA `A_S` accepts the exact same language as `M`. -/
theorem suffix_tracking_is_correct {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    {M : DFA α σ} {S : Set σ} (hst : IsSuffixTrackingSet M S) :
    (inducedDSA M S hst.start_mem).accepts = M.accepts := by
  classical
  let A := inducedDSA M S hst.start_mem
  have hmain : ∀ (p : { q // q ∈ S }) (w : List α),
      w ∈ A.acceptsFrom p ↔ M.evalFrom p.1 w ∈ M.accept := by
    intro p w
    induction hlen : w.length using Nat.strong_induction_on generalizing p w with
    | _ n ih =>
      by_cases hw : w = []
      · subst hw
        rw [A.nil_mem_acceptsFrom_iff, mem_inducedDSA_accept, DFA.evalFrom_nil]
      · constructor
        · intro hacc
          obtain ⟨qacc, hqacc, hrun⟩ := (A.mem_acceptsFrom p w).mp hacc
          cases hrun with
          | stop _ _ _ => exact absurd rfl hw
          | @step _ p₁ _ l w₁ w₂ _ hmove hrest =>
            have hw₁ne : w₁ ≠ [] := hmove.word_ne_nil
            have hpre : ∀ u, u <+: w₁ → u ≠ w₁ → ∀ g ∈ outSimpleWords M S p.1, ¬ g <:+ u := by
              intro u hu hne g ⟨r, hrS, hg_sim⟩ hsuf
              exact hmove.no_proper_prefix u hu hne g ⟨r, hrS⟩
                ((mem_transitions_inducedDSA M S hst.start_mem).mpr hg_sim) hsuf
            obtain ⟨_, b, hb_sim, hb_suf, hb_max⟩ :=
              sfx_compatibility_words_to_paths hst.suffix_compatible p.2 hw₁ne hpre
            have hl_sim : IsSimpleWord M S p.1 p₁.1 l :=
              (mem_transitions_inducedDSA M S hst.start_mem).mp hmove.mem_transitions
            have hle_lb : l.length ≤ b.length := hb_max l ⟨p₁.1, hl_sim⟩ hmove.isSuffix
            have hl_suf_b : l <:+ b :=
              isSuffix_of_isSuffix_of_length_le hmove.isSuffix hb_suf hle_lb
            have heval_mem : M.evalFrom p.1 w₁ ∈ S := by
              by_contra hnotS
              exact hst.well_formed p.1 p.2 p₁.1 p₁.2 (M.evalFrom p.1 w₁) hnotS l b hl_sim hb_sim
                hl_suf_b
            have hle_bl : b.length ≤ l.length :=
              hmove.longest b ⟨M.evalFrom p.1 w₁, heval_mem⟩
                ((mem_transitions_inducedDSA M S hst.start_mem).mpr hb_sim)
                hb_suf
            have hlb : l = b :=
              eq_of_isSuffix_of_length_eq hmove.isSuffix hb_suf (le_antisymm hle_lb hle_bl)
            have hp₁_eq : M.evalFrom p.1 w₁ = p₁.1 := by
              rw [← hb_sim.2.1, ← hlb, hl_sim.2.1]
            rw [DFA.evalFrom_of_append, hp₁_eq]
            have hw₂lt : w₂.length < n := by
              have hpos : 0 < w₁.length := List.length_pos_of_ne_nil hw₁ne
              simp only [List.length_append] at hlen
              omega
            exact (ih w₂.length hw₂lt p₁ w₂ rfl).mp
              ((A.mem_acceptsFrom p₁ w₂).mpr ⟨qacc, hqacc, hrest⟩)
        · intro hMacc
          have hex : ∃ k : ℕ, 0 < k ∧ k ≤ w.length ∧ M.evalFrom p.1 (w.take k) ∈ S :=
            ⟨w.length, List.length_pos_of_ne_nil hw, le_rfl, by
              rw [List.take_length]; exact hst.accept_subset hMacc⟩
          let k := Nat.find hex
          obtain ⟨hk0, hkle, hkS⟩ := Nat.find_spec hex
          let w₁ := w.take k
          let w₂ := w.drop k
          have hsplit : w = w₁ ++ w₂ := (List.take_append_drop k w).symm
          have hw₁len : w₁.length = k := List.length_take_of_le hkle
          have hw₁ne : w₁ ≠ [] := by
            intro h
            have := congrArg List.length h
            rw [hw₁len, List.length_nil] at this
            omega
          have hmid : ∀ i, 0 < i → i < w₁.length → M.evalFrom p.1 (w₁.take i) ∉ S := by
            intro i hi hilt
            rw [hw₁len] at hilt
            rw [List.take_take, Nat.min_eq_left hilt.le]
            intro hiS
            exact Nat.find_min hex hilt ⟨hi, hilt.le.trans hkle, hiS⟩
          obtain ⟨hno_pre, l, hl_sim, hl_suf, hl_max⟩ :=
            sfx_compatibility_dfa_paths_to_words hst.suffix_compatible hst.well_formed p.2
              hw₁ne hmid
          let p₁ : { q // q ∈ S } := ⟨M.evalFrom p.1 w₁, hkS⟩
          have hmove : A.IsMove p l w₁ p₁ := by
            rw [DSA.isMove_iff]
            refine ⟨(mem_transitions_inducedDSA M S hst.start_mem).mpr hl_sim,
              hl_suf, ?_, ?_⟩
            · intro l' q'' ht' hsuf'
              have hl'_sim := (mem_transitions_inducedDSA M S hst.start_mem).mp ht'
              exact hl_max l' ⟨q''.1, hl'_sim⟩ hsuf'
            · intro u hu hne l' q'' ht' hsuf'
              have hl'_sim := (mem_transitions_inducedDSA M S hst.start_mem).mp ht'
              exact hno_pre u hu hne l' ⟨q''.1, q''.2, hl'_sim⟩ hsuf'
          rw [hsplit, DSA.acceptsFrom_step_iff hmove]
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < w₁.length := List.length_pos_of_ne_nil hw₁ne
            have hlen' : w₁.length + w₂.length = n := by
              rw [← List.length_append, ← hsplit, hlen]
            omega
          rw [ih w₂.length hw₂lt p₁ w₂ rfl]
          rw [hsplit, DFA.evalFrom_of_append] at hMacc
          exact hMacc
  ext w
  rw [DSA.accepts_eq_acceptsFrom, inducedDSA_start, hmain ⟨M.start, hst.start_mem⟩ w,
    DFA.mem_accepts, DFA.eval]

/-! ### Counterexample to Bullet 1 of Lemma 3 without well-formedness (Figure 9) -/

/-- The 5-state complete DFA from Figure 9 (`fig:well-formed-set`, `main.tex:1229-1286`), over
alphabet `Σ = {a, b}` (`0 = a`, `1 = b`) and states `Fin 5` (`0, 1, 2, 3, 4` with `accept = {2}`).
-/
def fig9DFA : DFA (Fin 2) (Fin 5) where
  step
    | 0, 0 => 1
    | 0, 1 => 4
    | 1, 0 => 1
    | 1, 1 => 3
    | 3, 0 => 2
    | 3, 1 => 0
    | 2, _ => 2
    | 4, _ => 4
  start := 0
  accept := {2}

/-- **Counterexample to Bullet 1 of Lemma 3 (`lem:sfx-compatibility-dfa-paths-to-words`,
`main.tex:1162-1176`) without well-formedness of `S`**:
On Figure 9's DFA `fig9DFA` with `S = {0, 2, 4}`, every transition is suffix-compatible w.r.t. `S`,
`0 ∈ S`, and the word `aba = [0, 1, 0]` has run `0 --a--> 1 --b--> 3 --a--> 2` whose intermediate
states `1, 3` lie outside `S`; yet its proper prefix `ab = [0, 1]` ends with `b = [1] ∈ Out(0, S)`.
-/
theorem sfx_compatibility_dfa_paths_to_words_prefix_counterexample :
    let S : Set (Fin 5) := {0, 2, 4}
    AllTransitionsSuffixCompatible fig9DFA S ∧
    (0 : Fin 5) ∈ S ∧
    (∀ i, 0 < i → i < ([0, 1, 0] : List (Fin 2)).length →
      fig9DFA.evalFrom 0 (([0, 1, 0] : List (Fin 2)).take i) ∉ S) ∧
    ∃ u, u <+: ([0, 1, 0] : List (Fin 2)) ∧ u ≠ [0, 1, 0] ∧
      ∃ l ∈ outSimpleWords fig9DFA S 0, l <:+ u := by
  intro S
  have h1_notS : (1 : Fin 5) ∉ S := by simp [S]
  have h3_notS : (3 : Fin 5) ∉ S := by simp [S]
  have h0_mem : (0 : Fin 5) ∈ S := by simp [S]
  have h2_mem : (2 : Fin 5) ∈ S := by simp [S]
  have h4_mem : (4 : Fin 5) ∈ S := by simp [S]
  -- Helper: from states `2` or `4`, `fig9DFA` stays in `2` or `4`, so no simple word reaches `1`.
  have hstay2 : ∀ w : List (Fin 2), fig9DFA.evalFrom 2 w = 2 := by
    intro w
    induction w with
    | nil => rfl
    | cons a ws ih => exact ih
  have hstay4 : ∀ w : List (Fin 2), fig9DFA.evalFrom 4 w = 4 := by
    intro w
    induction w with
    | nil => rfl
    | cons a ws ih => exact ih
  -- Characterize simple words from `0` to `1` modulo `S`: only `[0]`.
  have hsp01 : ∀ s : List (Fin 2), IsSimpleWord fig9DFA S 0 1 s → s = [0] := by
    intro s hs
    cases s with
    | nil => exact absurd rfl hs.1
    | cons a rest =>
      fin_cases a
      · cases rest with
        | nil => rfl
        | cons b rest' =>
          have h1 : fig9DFA.evalFrom 0 ((0 :: b :: rest').take 1) = 1 := rfl
          fin_cases b
          · have h2 : fig9DFA.evalFrom 0 ((0 :: 0 :: rest').take 2) = 1 := rfl
            have ⟨h0, _⟩ := hs.2.2.2 1 2 (by omega) (by simp) (h1.trans h2.symm)
            omega
          · cases rest' with
            | nil =>
              have hev := hs.2.1
              exact absurd hev (by decide)
            | cons c rest'' =>
              have hmid2 : fig9DFA.evalFrom 0 ((0 :: 1 :: c :: rest'').take 2) = 3 := rfl
              have hmid3 : fig9DFA.evalFrom 0 ((0 :: 1 :: c :: rest'').take 3) ∈ S := by
                fin_cases c
                · exact h2_mem
                · exact h0_mem
              cases rest'' with
              | nil =>
                have hev := hs.2.1
                fin_cases c <;> exact absurd hev (by decide)
              | cons d rest''' =>
                exact absurd hmid3 (hs.2.2.1 3 (by omega) (by simp))
      · cases rest with
        | nil =>
          have hev := hs.2.1
          exact absurd hev (by decide)
        | cons b rest' =>
          exact absurd h4_mem (hs.2.2.1 1 (by omega) (by simp))
  -- Also note every word in `SP(0, S)` has length ≤ 3 and starts with `0` or equals `[1]`.
  have hsp0_len_00 : ∀ g, g ∈ simpleWordsFrom fig9DFA S 0 → g <:+ [0, 0] → g.length ≤ 1 := by
    intro g ⟨qg, hg⟩ hsuf
    by_contra hgt
    have hlen : g.length = 2 := by
      have := hsuf.length_le
      simp only [List.length_cons, List.length_nil] at this
      omega
    have hgeq : g = [0, 0] := hsuf.eq_of_length (by simp [hlen])
    subst hgeq
    have h1 : fig9DFA.evalFrom 0 (([0, 0] : List (Fin 2)).take 1) = 1 := rfl
    have h2 : fig9DFA.evalFrom 0 (([0, 0] : List (Fin 2)).take 2) = 1 := rfl
    have ⟨h0, _⟩ := hg.2.2.2 1 2 (by omega) (by simp) (h1.trans h2.symm)
    omega
  have hab_sim : IsSimpleWord fig9DFA S 0 3 [0, 1] := by
    refine ⟨by simp, rfl, fun i hi hlt => ?_, fun i j hij hj heq => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hlt
      have hi1 : i = 1 := by omega
      subst hi1
      exact h1_notS
    · simp only [List.length_cons, List.length_nil] at hj ⊢
      have hi2 : i < 2 := by omega
      interval_cases i <;> interval_cases j <;> simp_all [fig9DFA]
  refine ⟨?_, h0_mem, ?_, [0, 1], ⟨[0], rfl⟩, by decide, [1],
      ⟨4, h4_mem, isSimpleWord_singleton fig9DFA S 0 1⟩, ⟨[0], rfl⟩⟩
  · -- Verify all transitions are suffix-compatible w.r.t. `S = {0, 2, 4}`.
    intro q a
    fin_cases q
    · exact Or.inl h0_mem
    · fin_cases a
      · -- Transition `1 --0--> 1`
        right; right
        intro p hp s hs
        have hp_cases : p = 0 ∨ p = 2 ∨ p = 4 := by simpa [S] using hp
        rcases hp_cases with rfl | rfl | rfl
        · have hs0 : s = [0] := hsp01 s hs
          subst hs0
          refine ⟨[0], isSimpleWord_singleton fig9DFA S 0 0, ⟨[0], rfl⟩, ?_⟩
          intro g hg hgsuf
          exact hsp0_len_00 g hg hgsuf
        · exfalso
          have := hstay2 s
          rw [hs.2.1] at this
          exact absurd this (by decide)
        · exfalso
          have := hstay4 s
          rw [hs.2.1] at this
          exact absurd this (by decide)
      · -- Transition `1 --1--> 3`
        right; right
        intro p hp s hs
        have hp_cases : p = 0 ∨ p = 2 ∨ p = 4 := by simpa [S] using hp
        rcases hp_cases with rfl | rfl | rfl
        · have hs0 : s = [0] := hsp01 s hs
          subst hs0
          refine ⟨[0, 1], hab_sim, List.suffix_refl _, fun g _ hgsuf => hgsuf.length_le⟩
        · exfalso
          have := hstay2 s
          rw [hs.2.1] at this
          exact absurd this (by decide)
        · exfalso
          have := hstay4 s
          rw [hs.2.1] at this
          exact absurd this (by decide)
    · exact Or.inl h2_mem
    · -- From state `3`, both transitions land in `{0, 2} ⊆ S`.
      fin_cases a
      · exact Or.inr (Or.inl h2_mem)
      · exact Or.inr (Or.inl h0_mem)
    · exact Or.inl h4_mem
  · -- Intermediate states of `aba = [0, 1, 0]` from `0` are `1, 3 ∉ S`.
    intro i hi hlt
    simp only [List.length_cons, List.length_nil] at hlt
    interval_cases i
    · exact h1_notS
    · exact h3_notS

end Papers.arxiv_2410_22761
