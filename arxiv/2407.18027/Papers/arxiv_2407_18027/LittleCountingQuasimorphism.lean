module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, Assaf Libman, "Are free groups
   of different ranks bi-invariantly quasi-isometric?", arXiv:2407.18027,
   https://arxiv.org/abs/2407.18027, DOI: https://doi.org/10.1017/s0017089524000429. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The Little Counting Quasimorphism and Separation Lemma

Formalization of Section 2.4 (`\label{subsec:little counting}`, Definition 2.3
`\label{def:small counting}`, bounds `\eqref{eq:little ell(g)/ell(w)}` and
`\eqref{eq:psi_w(w)=1}`) and the Separation Lemma (Lemma 3.3, `\label{L:separation}`) from
Kędra and Libman, *Are free groups of different ranks bi-invariantly quasi-isometric?*, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.18027».disjointSubwordCount`
- `Papers.«arxiv-2407.18027».HasDisjointCopies`
- `Papers.«arxiv-2407.18027».disjointSubwordCount_eq_sSup`
- `Papers.«arxiv-2407.18027».littleCount`
- `Papers.«arxiv-2407.18027».littleCountingQuasimorphism`
- `Papers.«arxiv-2407.18027».isQuasimorphismWith_two_littleCountingQuasimorphism`
- `Papers.«arxiv-2407.18027».abs_homogenize_littleCountingQuasimorphism_le`
- `Papers.«arxiv-2407.18027».homogenize_littleCountingQuasimorphism_self`
- `Papers.«arxiv-2407.18027».exists_isHomogeneousQuasimorphism_ne_of_not_isConj_zpowers`
-/

@[expose] public section

namespace Papers.arxiv_2407_18027

open Filter Topology

section DisjointSubwordCount

/-- Greedy left-to-right non-overlapping subword count of `w` in `u` (returning `0` when
`w = []`). -/
def disjointSubwordCount {β : Type*} [DecidableEq β] (w : List β) : List β → ℕ
  | [] => 0
  | a :: t =>
    if w = [] then 0
    else if w <+: a :: t then 1 + disjointSubwordCount w ((a :: t).drop w.length)
    else disjointSubwordCount w t
termination_by u => u.length
decreasing_by
  · simp_wf
    have hw : 0 < w.length := List.length_pos_iff.mpr ‹w ≠ []›
    have hlen : w.length ≤ (a :: t).length := List.IsPrefix.length_le ‹w <+: a :: t›
    simp only [List.length_cons] at hlen ⊢
    omega
  · simp_wf

/-- Counting occurrences of the empty word returns `0`. -/
@[simp] theorem disjointSubwordCount_nil_left {β : Type*} [DecidableEq β] (u : List β) :
    disjointSubwordCount ([] : List β) u = 0 := by
  cases u <;> simp [disjointSubwordCount]

/-- Counting occurrences in the empty word returns `0`. -/
@[simp] theorem disjointSubwordCount_nil_right {β : Type*} [DecidableEq β] (w : List β) :
    disjointSubwordCount w ([] : List β) = 0 := by
  simp [disjointSubwordCount]

/-- When `w ≠ []` is a prefix of `u`, `disjointSubwordCount w u` consumes `w` and recurses on
`u.drop w.length`. -/
theorem disjointSubwordCount_of_prefix {β : Type*} [DecidableEq β] {w u : List β} (hw : w ≠ [])
    (hpre : w <+: u) :
    disjointSubwordCount w u = 1 + disjointSubwordCount w (u.drop w.length) := by
  cases u with
  | nil => exact absurd (List.prefix_nil.mp hpre) hw
  | cons a t => simp [disjointSubwordCount, hw, hpre]

/-- When `w ≠ []` is not a prefix of `a :: t`, `disjointSubwordCount w (a :: t)` advances by one
letter to `t`. -/
theorem disjointSubwordCount_cons_of_not_prefix {β : Type*} [DecidableEq β] {w : List β}
    (hw : w ≠ []) {a : β} {t : List β} (hnot : ¬ w <+: a :: t) :
    disjointSubwordCount w (a :: t) = disjointSubwordCount w t := by
  simp [disjointSubwordCount, hw, hnot]

/-- Prepending `w ≠ []` increments `disjointSubwordCount w` by `1`. -/
@[simp] theorem disjointSubwordCount_append_left {β : Type*} [DecidableEq β] {w : List β}
    (hw : w ≠ []) (r : List β) :
    disjointSubwordCount w (w ++ r) = 1 + disjointSubwordCount w r := by
  rw [disjointSubwordCount_of_prefix hw (List.prefix_append w r), List.drop_left]

/-- Predicate asserting that `u` contains `k` disjoint contiguous copies of `w`, witnessed by
a list `ps` of `k + 1` separating segments whose interspersal with `w` flattens to `u`. -/
def HasDisjointCopies {β : Type*} (w u : List β) (k : ℕ) : Prop :=
  ∃ ps : List (List β), ps.length = k + 1 ∧ u = (ps.intersperse w).flatten

/-- Definitional unfolding of `HasDisjointCopies`. -/
theorem hasDisjointCopies_def {β : Type*} (w u : List β) (k : ℕ) :
    HasDisjointCopies w u k =
      ∃ ps : List (List β), ps.length = k + 1 ∧ u = (ps.intersperse w).flatten := rfl

private lemma hasDisjointCopies_zero {β : Type*} (w u : List β) : HasDisjointCopies w u 0 :=
  ⟨[u], rfl, by simp⟩

private lemma hasDisjointCopies_succ_iff {β : Type*} {w u : List β} {k : ℕ} :
    HasDisjointCopies w u (k + 1) ↔
      ∃ p₀ u', u = p₀ ++ w ++ u' ∧ HasDisjointCopies w u' k := by
  constructor
  · rintro ⟨ps, hlen, rfl⟩
    rcases ps with _ | ⟨p₀, _ | ⟨p₁, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine ⟨p₀, ((p₁ :: rest).intersperse w).flatten, ?_, p₁ :: rest,
        by simp only [List.length_cons, hlen], rfl⟩
      simp [List.intersperse, List.append_assoc]
  · rintro ⟨p₀, u', rfl, ps', hlen, rfl⟩
    rcases ps' with _ | ⟨p₁, rest⟩
    · simp at hlen
    · refine ⟨p₀ :: p₁ :: rest, by simp only [List.length_cons, hlen], ?_⟩
      simp [List.intersperse, List.append_assoc]

private lemma hasDisjointCopies_prepend {β : Type*} {w u : List β} {k : ℕ} (s : List β)
    (h : HasDisjointCopies w u k) : HasDisjointCopies w (s ++ u) k := by
  obtain ⟨ps, hlen, rfl⟩ := h
  rcases ps with _ | ⟨p₀, rest⟩
  · simp at hlen
  · refine ⟨(s ++ p₀) :: rest, hlen, ?_⟩
    cases rest <;> simp [List.intersperse, List.append_assoc]

private lemma eq_append_of_append_eq_append_of_le {β : Type*} {a b c d : List β}
    (h : a ++ b = c ++ d) (hle : c.length ≤ a.length) :
    ∃ s : List β, a = c ++ s ∧ d = s ++ b := by
  refine ⟨a.drop c.length, ?_, ?_⟩
  · have htake := congrArg (List.take c.length) h
    rw [List.take_append_of_le_length hle, List.take_left] at htake
    exact (List.take_append_drop c.length a).symm.trans (congrArg (· ++ a.drop c.length) htake)
  · have hdrop := congrArg (List.drop c.length) h
    rw [List.drop_append_of_le_length hle, List.drop_left] at hdrop
    exact hdrop.symm

private lemma hasDisjointCopies_length_le {β : Type*} {w u : List β} {k : ℕ}
    (h : HasDisjointCopies w u k) : k * w.length ≤ u.length := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    obtain ⟨p₀, u', rfl, hu'⟩ := hasDisjointCopies_succ_iff.mp h
    have hk := ih hu'
    simp only [List.length_append, Nat.succ_mul]
    omega

/-- The greedy count `disjointSubwordCount w u` is achieved by `HasDisjointCopies`. -/
theorem hasDisjointCopies_disjointSubwordCount {β : Type*} [DecidableEq β] (w u : List β) :
    HasDisjointCopies w u (disjointSubwordCount w u) := by
  by_cases hw : w = []
  · subst hw
    simpa using hasDisjointCopies_zero [] u
  · suffices ∀ n (u : List β), u.length = n → HasDisjointCopies w u (disjointSubwordCount w u) from
      this u.length u rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u rfl
      by_cases hpre : w <+: u
      · obtain ⟨r, rfl⟩ := hpre
        rw [disjointSubwordCount_append_left hw, Nat.add_comm]
        have hr : r.length < (w ++ r).length := by
          have : 0 < w.length := List.length_pos_iff.mpr hw
          simp; omega
        exact hasDisjointCopies_succ_iff.mpr ⟨[], r, rfl, ih r.length hr r rfl⟩
      · cases u with
        | nil =>
          rw [disjointSubwordCount_nil_right]
          exact hasDisjointCopies_zero w []
        | cons a t =>
          rw [disjointSubwordCount_cons_of_not_prefix hw hpre]
          simpa using hasDisjointCopies_prepend [a] (ih t.length (by simp) t rfl)

private lemma hasDisjointCopies_of_succ {β : Type*} {w u : List β} {k : ℕ}
    (h : HasDisjointCopies w u (k + 1)) : HasDisjointCopies w u k := by
  obtain ⟨p₀, u', rfl, hu'⟩ := hasDisjointCopies_succ_iff.mp h
  exact hasDisjointCopies_prepend (p₀ ++ w) hu'

private lemma hasDisjointCopies_of_append_le {β : Type*} {w q r : List β} {k : ℕ}
    (hq : q.length ≤ w.length) (h : HasDisjointCopies w (q ++ r) (k + 1)) :
    HasDisjointCopies w r k := by
  obtain ⟨p₁, u₁, heq, hu₁⟩ := hasDisjointCopies_succ_iff.mp h
  have hle : q.length ≤ (p₁ ++ w).length := by simp; omega
  obtain ⟨s, _, rfl⟩ := eq_append_of_append_eq_append_of_le heq.symm hle
  exact hasDisjointCopies_prepend s hu₁

/-- Any collection of `k` disjoint copies of `w ≠ []` in `u` has size at most
`disjointSubwordCount w u`. -/
theorem le_disjointSubwordCount_of_hasDisjointCopies {β : Type*} [DecidableEq β] {w u : List β}
    (hw : w ≠ []) {k : ℕ} (hk : HasDisjointCopies w u k) : k ≤ disjointSubwordCount w u := by
  suffices ∀ n (u : List β) (k : ℕ), u.length = n → HasDisjointCopies w u k →
      k ≤ disjointSubwordCount w u from this u.length u k rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u k rfl hk
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨p₀, u', rfl, hu'⟩ := hasDisjointCopies_succ_iff.mp hk
      by_cases hpre : w <+: p₀ ++ w ++ u'
      · obtain ⟨r, hr⟩ := hpre
        have hrlen : r.length < (p₀ ++ w ++ u').length := by
          have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
          have hlen_eq := congrArg List.length hr
          simp only [List.length_append] at hlen_eq ⊢
          omega
        have hrcopies : HasDisjointCopies w r k := by
          by_cases hle : w.length ≤ p₀.length
          · rw [List.append_assoc] at hr
            obtain ⟨s, rfl, rfl⟩ := eq_append_of_append_eq_append_of_le hr.symm hle
            exact hasDisjointCopies_of_succ
              (hasDisjointCopies_succ_iff.mpr ⟨s, u', by simp [List.append_assoc], hu'⟩)
          · push Not at hle
            rw [List.append_assoc] at hr
            obtain ⟨q, hq_w, hreq⟩ := eq_append_of_append_eq_append_of_le hr (by omega)
            have hwk1 : HasDisjointCopies w (q ++ r) (k + 1) :=
              hreq ▸ hasDisjointCopies_succ_iff.mpr ⟨[], u', rfl, hu'⟩
            have hq_len : q.length ≤ w.length := by
              have := congrArg List.length hq_w
              simp only [List.length_append] at this
              omega
            exact hasDisjointCopies_of_append_le hq_len hwk1
        rw [← hr, disjointSubwordCount_append_left hw]
        have := ih r.length hrlen r k rfl hrcopies
        omega
      · cases p₀ with
        | nil =>
          exfalso
          apply hpre
          exact ⟨u', by simp⟩
        | cons a p₀' =>
          rw [List.cons_append, List.cons_append] at hpre ⊢
          rw [disjointSubwordCount_cons_of_not_prefix hw hpre]
          have hsub : HasDisjointCopies w (p₀' ++ w ++ u') (k + 1) :=
            hasDisjointCopies_succ_iff.mpr ⟨p₀', u', rfl, hu'⟩
          exact ih (p₀' ++ w ++ u').length (by simp) (p₀' ++ w ++ u') (k + 1) rfl hsub

/-- Characterization of `disjointSubwordCount w u` as the supremum of `k` admitting `k`
disjoint copies of `w` in `u` (when `w ≠ []`). -/
theorem disjointSubwordCount_eq_sSup {β : Type*} [DecidableEq β] {w : List β} (hw : w ≠ [])
    (u : List β) :
    disjointSubwordCount w u = sSup {k : ℕ | HasDisjointCopies w u k} := by
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hbdd : BddAbove {k : ℕ | HasDisjointCopies w u k} := by
    refine ⟨u.length, fun k hk ↦ ?_⟩
    have := hasDisjointCopies_length_le hk
    nlinarith
  exact le_antisymm
    (le_csSup hbdd (hasDisjointCopies_disjointSubwordCount w u))
    (csSup_le ⟨0, hasDisjointCopies_zero w u⟩ fun k hk ↦
      le_disjointSubwordCount_of_hasDisjointCopies hw hk)

private lemma hasDisjointCopies_append_of_hasDisjointCopies {β : Type*} {w p q : List β}
    {c₁ c₂ : ℕ} (hp : HasDisjointCopies w p c₁) (hq : HasDisjointCopies w q c₂) :
    HasDisjointCopies w (p ++ q) (c₁ + c₂) := by
  induction c₁ generalizing p with
  | zero =>
    rw [Nat.zero_add]
    exact hasDisjointCopies_prepend p hq
  | succ c₁ ih =>
    obtain ⟨p₀, p', rfl, hp'⟩ := hasDisjointCopies_succ_iff.mp hp
    rw [Nat.add_right_comm, List.append_assoc, List.append_assoc]
    exact hasDisjointCopies_succ_iff.mpr ⟨p₀, p' ++ q, by simp [List.append_assoc], ih hp'⟩

private lemma hasDisjointCopies_append_split {β : Type*} {w p q : List β} {c : ℕ}
    (hc : HasDisjointCopies w (p ++ q) c) :
    (∃ c₁ c₂, c ≤ c₁ + c₂ ∧ HasDisjointCopies w p c₁ ∧ HasDisjointCopies w q c₂) ∨
      (∃ c₁ c₂ a₁ a₂, c ≤ c₁ + c₂ + 1 ∧ HasDisjointCopies w p c₁ ∧ HasDisjointCopies w q c₂ ∧
        a₁ ≠ [] ∧ a₂ ≠ [] ∧ w = a₁ ++ a₂ ∧ a₁ <:+ p ∧ a₂ <+: q) := by
  induction c generalizing p with
  | zero =>
    exact Or.inl ⟨0, 0, le_rfl, hasDisjointCopies_zero w p, hasDisjointCopies_zero w q⟩
  | succ c ih =>
    obtain ⟨p₀, u', heq, hu'⟩ := hasDisjointCopies_succ_iff.mp hc
    by_cases h1 : p.length ≤ p₀.length
    · rw [List.append_assoc] at heq
      obtain ⟨s, rfl, rfl⟩ := eq_append_of_append_eq_append_of_le heq.symm h1
      refine Or.inl ⟨0, c + 1, by omega, hasDisjointCopies_zero w p, ?_⟩
      exact hasDisjointCopies_succ_iff.mpr ⟨s, u', by simp [List.append_assoc], hu'⟩
    · push Not at h1
      by_cases h2 : (p₀ ++ w).length ≤ p.length
      · obtain ⟨p', rfl, rfl⟩ := eq_append_of_append_eq_append_of_le heq h2
        rcases ih hu' with ⟨c₁, c₂, hle, hp', hq⟩ |
          ⟨c₁, c₂, a₁, a₂, hle, hp', hq, ha₁, ha₂, hw_eq, hsuf, hpre⟩
        · refine Or.inl ⟨c₁ + 1, c₂, by omega, ?_, hq⟩
          exact hasDisjointCopies_succ_iff.mpr ⟨p₀, p', rfl, hp'⟩
        · refine Or.inr ⟨c₁ + 1, c₂, a₁, a₂, by omega, ?_, hq, ha₁, ha₂, hw_eq, ?_, hpre⟩
          · exact hasDisjointCopies_succ_iff.mpr ⟨p₀, p', rfl, hp'⟩
          · exact hsuf.trans (List.suffix_append _ _)
      · push Not at h2
        rw [List.append_assoc] at heq
        obtain ⟨a₁, rfl, hq'⟩ := eq_append_of_append_eq_append_of_le heq h1.le
        have ha₁ : a₁ ≠ [] := by
          rw [← List.length_pos_iff]; simp at h1; omega
        have ha₁_le : a₁.length ≤ w.length := by simp at h2; omega
        obtain ⟨a₂, hw_eq, rfl⟩ := eq_append_of_append_eq_append_of_le hq' ha₁_le
        subst hw_eq
        have ha₂ : a₂ ≠ [] := by
          rw [← List.length_pos_iff]; simp at h2; omega
        refine Or.inr ⟨0, c, a₁, a₂, by omega, hasDisjointCopies_zero (a₁ ++ a₂) (p₀ ++ a₁), ?_,
          ha₁, ha₂, rfl, ⟨p₀, rfl⟩, ⟨u', rfl⟩⟩
        exact hasDisjointCopies_prepend a₂ hu'

/-- Concatenation bounds for `disjointSubwordCount`: for `w ≠ []`,
`c_w(p) + c_w(q) ≤ c_w(p ++ q) ≤ c_w(p) + c_w(q) + 1`. -/
theorem disjointSubwordCount_append_bounds {β : Type*} [DecidableEq β] {w : List β} (hw : w ≠ [])
    (p q : List β) :
    disjointSubwordCount w p + disjointSubwordCount w q ≤ disjointSubwordCount w (p ++ q) ∧
      disjointSubwordCount w (p ++ q) ≤
        disjointSubwordCount w p + disjointSubwordCount w q + 1 := by
  refine ⟨?_, ?_⟩
  · exact le_disjointSubwordCount_of_hasDisjointCopies hw
      (hasDisjointCopies_append_of_hasDisjointCopies
        (hasDisjointCopies_disjointSubwordCount w p)
        (hasDisjointCopies_disjointSubwordCount w q))
  · rcases hasDisjointCopies_append_split (hasDisjointCopies_disjointSubwordCount w (p ++ q)) with
      ⟨c₁, c₂, hle, hp, hq⟩ | ⟨c₁, c₂, _, _, hle, hp, hq, _, _, _, _, _⟩
    · have h1 := le_disjointSubwordCount_of_hasDisjointCopies hw hp
      have h2 := le_disjointSubwordCount_of_hasDisjointCopies hw hq
      omega
    · have h1 := le_disjointSubwordCount_of_hasDisjointCopies hw hp
      have h2 := le_disjointSubwordCount_of_hasDisjointCopies hw hq
      omega

private lemma exists_straddle_of_disjointSubwordCount_append_eq_add_one {β : Type*} [DecidableEq β]
    {w : List β} (hw : w ≠ []) {p q : List β}
    (heq : disjointSubwordCount w (p ++ q) =
      disjointSubwordCount w p + disjointSubwordCount w q + 1) :
    ∃ a₁ a₂ : List β, a₁ ≠ [] ∧ a₂ ≠ [] ∧ w = a₁ ++ a₂ ∧ a₁ <:+ p ∧ a₂ <+: q := by
  rcases hasDisjointCopies_append_split (hasDisjointCopies_disjointSubwordCount w (p ++ q)) with
    ⟨c₁, c₂, hle, hp, hq⟩ | ⟨_, _, a₁, a₂, _, _, _, ha₁, ha₂, hw_eq, hsuf, hpre⟩
  · have h1 := le_disjointSubwordCount_of_hasDisjointCopies hw hp
    have h2 := le_disjointSubwordCount_of_hasDisjointCopies hw hq
    omega
  · exact ⟨a₁, a₂, ha₁, ha₂, hw_eq, hsuf, hpre⟩

end DisjointSubwordCount

section LittleCounting

/-- The little counting function `c_w(g)` counting the maximum number of disjoint copies of
the reduced word of `w` inside the reduced word of `g`. -/
noncomputable def littleCount {α : Type*} (w g : FreeGroup α) : ℕ := by
  classical exact disjointSubwordCount w.toWord g.toWord

/-- Definitional unfolding of `littleCount` for any `[DecidableEq α]` instance. -/
theorem littleCount_def {α : Type*} [DecidableEq α] (w g : FreeGroup α) :
    littleCount w g = disjointSubwordCount w.toWord g.toWord := by
  unfold littleCount
  congr!

private lemma littleCount_eq_disjointSubwordCount {α : Type*} [DecidableEq α] (w g : FreeGroup α) :
    littleCount w g = disjointSubwordCount w.toWord g.toWord :=
  littleCount_def w g

/-- The little counting quasimorphism `ψ_w(g) = c_w(g) - c_{w⁻¹}(g)` on `FreeGroup α`. -/
noncomputable def littleCountingQuasimorphism {α : Type*} (w g : FreeGroup α) : ℝ :=
  (littleCount w g : ℝ) - (littleCount w⁻¹ g : ℝ)

/-- Definitional unfolding of `littleCountingQuasimorphism`. -/
theorem littleCountingQuasimorphism_def {α : Type*} (w g : FreeGroup α) :
    littleCountingQuasimorphism w g = (littleCount w g : ℝ) - (littleCount w⁻¹ g : ℝ) := rfl

private lemma invRev_flatten {α : Type*} (L : List (List (α × Bool))) :
    FreeGroup.invRev L.flatten = (L.reverse.map FreeGroup.invRev).flatten := by
  induction L with
  | nil => simp [FreeGroup.invRev]
  | cons a L ih =>
    simp [List.flatten_cons, FreeGroup.invRev_append, ih]

private lemma intersperse_append_singleton {β : Type*} {L : List β} (hL : L ≠ []) (x b : β) :
    (L ++ [b]).intersperse x = L.intersperse x ++ [x, b] := by
  rcases L with _ | ⟨a, L'⟩
  · exact absurd rfl hL
  · induction L' generalizing a with
    | nil => simp [List.intersperse]
    | cons c L'' ih =>
      have hrec := ih c (List.cons_ne_nil c L'')
      simp only [List.cons_append] at hrec ⊢
      rw [List.intersperse_cons_cons, hrec, List.intersperse_cons_cons]
      rfl

private lemma reverse_intersperse {β : Type*} (L : List β) (x : β) :
    (L.intersperse x).reverse = L.reverse.intersperse x := by
  induction L with
  | nil => simp [List.intersperse]
  | cons a L ih =>
    cases L with
    | nil => simp [List.intersperse]
    | cons b L' =>
      have h1 : ((a :: b :: L').intersperse x).reverse =
          ((b :: L').intersperse x).reverse ++ [x, a] := by
        simp [List.intersperse]
      have h2 : (a :: b :: L').reverse.intersperse x =
          ((b :: L').reverse ++ [a]).intersperse x := by
        simp
      rw [h1, ih, h2, intersperse_append_singleton (by simp)]

private lemma map_intersperse {β γ : Type*} (f : β → γ) (L : List β) (x : β) :
    (L.intersperse x).map f = (L.map f).intersperse (f x) := by
  induction L with
  | nil => simp [List.intersperse]
  | cons a L ih =>
    cases L with
    | nil => simp [List.intersperse]
    | cons b L' =>
      simp [List.intersperse, ih]

private lemma hasDisjointCopies_invRev_iff {α : Type*} (w u : List (α × Bool)) (k : ℕ) :
    HasDisjointCopies (FreeGroup.invRev w) (FreeGroup.invRev u) k ↔ HasDisjointCopies w u k := by
  suffices h : ∀ (w' u' : List (α × Bool)),
      HasDisjointCopies w' u' k → HasDisjointCopies (FreeGroup.invRev w') (FreeGroup.invRev u') k by
    refine ⟨fun h' ↦ ?_, h w u⟩
    simpa [FreeGroup.invRev_invRev] using h _ _ h'
  rintro w' u' ⟨ps, hlen, rfl⟩
  refine ⟨ps.reverse.map FreeGroup.invRev, by simpa using hlen, ?_⟩
  rw [invRev_flatten, reverse_intersperse, map_intersperse]

private lemma disjointSubwordCount_invRev {α : Type*} [DecidableEq α] (w u : List (α × Bool)) :
    disjointSubwordCount (FreeGroup.invRev w) (FreeGroup.invRev u) = disjointSubwordCount w u := by
  by_cases hw : w = []
  · subst hw; simp
  · have hwinv : FreeGroup.invRev w ≠ [] := mt (congrArg FreeGroup.invRev) (by simpa using hw)
    rw [disjointSubwordCount_eq_sSup hwinv, disjointSubwordCount_eq_sSup hw]
    simp only [hasDisjointCopies_invRev_iff]

/-- Inversion symmetry `c_{w⁻¹}(g⁻¹) = c_w(g)` of the little counting function. -/
theorem littleCount_inv_inv {α : Type*} (w g : FreeGroup α) :
    littleCount w⁻¹ g⁻¹ = littleCount w g := by
  classical
  simp only [littleCount, FreeGroup.toWord_inv]
  exact disjointSubwordCount_invRev w.toWord g.toWord

/-- Antisymmetry `ψ_w(g⁻¹) = -ψ_w(g)` of the little counting quasimorphism. -/
theorem littleCountingQuasimorphism_inv {α : Type*} (w g : FreeGroup α) :
    littleCountingQuasimorphism w g⁻¹ = -littleCountingQuasimorphism w g := by
  have h1 : littleCount w⁻¹ g⁻¹ = littleCount w g := littleCount_inv_inv w g
  have h2 : littleCount w g⁻¹ = littleCount w⁻¹ g := by
    simpa [inv_inv] using littleCount_inv_inv w⁻¹ g
  simp only [littleCountingQuasimorphism_def, h1, h2]
  ring

private lemma exists_reduced_mul_decomp {α : Type*} [DecidableEq α] (g h : FreeGroup α) :
    ∃ x t y : List (α × Bool),
      g.toWord = x ++ t ∧ h.toWord = FreeGroup.invRev t ++ y ∧ (g * h).toWord = x ++ y := by
  suffices ∀ n (L₁ L₂ : List (α × Bool)), L₁.length = n →
      FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      ∃ x t y : List (α × Bool),
        L₁ = x ++ t ∧ L₂ = FreeGroup.invRev t ++ y ∧ FreeGroup.reduce (L₁ ++ L₂) = x ++ y by
    rw [FreeGroup.toWord_mul]
    exact this g.toWord.length g.toWord h.toWord rfl
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L₁ L₂ rfl h₁ h₂
    rcases List.eq_nil_or_concat L₁ with rfl | ⟨L₁', a, hL1⟩
    · exact ⟨[], [], L₂, rfl, rfl, by simpa using h₂.reduce_eq⟩
    · rw [List.concat_eq_append] at hL1
      subst hL1
      have h₁' : FreeGroup.IsReduced L₁' := h₁.infix ⟨[], [a], by simp⟩
      cases L₂ with
      | nil =>
        refine ⟨L₁' ++ [a], [], [], by simp, rfl, ?_⟩
        simpa using h₁.reduce_eq
      | cons b L₂' =>
        by_cases hcancel : a.1 = b.1 ∧ (!a.2) = b.2
        · have hb : b = (a.1, !a.2) := Prod.ext hcancel.1.symm hcancel.2.symm
          subst hb
          have h₂' : FreeGroup.IsReduced L₂' := h₂.infix ⟨[(a.1, !a.2)], [], by simp⟩
          obtain ⟨x, t', y, hx, hy, hred⟩ :=
            ih L₁'.length (by simp) L₁' L₂' rfl h₁' h₂'
          refine ⟨x, t' ++ [a], y, by rw [hx, List.append_assoc], ?_, ?_⟩
          · rw [FreeGroup.invRev_append, hy, List.append_assoc]
            simp [FreeGroup.invRev]
          · have hmk : FreeGroup.mk ((L₁' ++ [a]) ++ (a.1, !a.2) :: L₂') =
                FreeGroup.mk (L₁' ++ L₂') := by
              have hstep : FreeGroup.mk [a, (a.1, !a.2)] = 1 := Quot.sound (by
                simpa using
                  (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := a.1) (b := a.2)))
              have hassoc : (L₁' ++ [a]) ++ (a.1, !a.2) :: L₂' =
                  L₁' ++ ([a, (a.1, !a.2)] ++ L₂') := by simp [List.append_assoc]
              rw [hassoc, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hstep, one_mul, FreeGroup.mul_mk]
            rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk, hred]
        · refine ⟨L₁' ++ [a], [], b :: L₂', by simp, rfl, ?_⟩
          have hred12 : FreeGroup.IsReduced ((L₁' ++ [a]) ++ b :: L₂') := by
            rw [FreeGroup.IsReduced, List.isChain_append]
            refine ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])] at hx
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq,
              List.head?_cons] at hx hy
            subst hx; subst hy
            intro hfst
            cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all
          simpa using hred12.reduce_eq

private lemma not_invRev_eq_self_of_isReduced {α : Type*} {U : List (α × Bool)}
    (hred : FreeGroup.IsReduced U) (hne : U ≠ []) : FreeGroup.invRev U ≠ U := by
  classical
  intro hinv
  have hsq : FreeGroup.mk U ^ 2 = 1 := by
    rw [sq]
    nth_rw 2 [← hinv]
    rw [← FreeGroup.inv_mk, mul_inv_cancel]
  have h1 : FreeGroup.mk U = 1 :=
    pow_left_injective (by norm_num : 2 ≠ 0) (hsq.trans (one_pow 2).symm)
  have hu : U = [] := by
    simpa [hred.reduce_eq] using congrArg FreeGroup.toWord h1
  exact hne hu

private lemma not_straddle_triple {α : Type*} {W L₁ L₂ L₃ : List (α × Bool)}
    (hW : FreeGroup.IsReduced W) (h12 : FreeGroup.IsReduced (L₁ ++ FreeGroup.invRev L₂))
    (h23 : FreeGroup.IsReduced (L₂ ++ FreeGroup.invRev L₃))
    (h31 : FreeGroup.IsReduced (L₃ ++ FreeGroup.invRev L₁))
    {i j k : ℕ} (hi0 : 0 < i) (hiL : i < W.length)
    (hj0 : 0 < j) (hjL : j < W.length)
    (hk0 : 0 < k) (hkL : k < W.length)
    (hL1_suf : W.take i <:+ L₁) (hL3_pre : W.drop i <+: FreeGroup.invRev L₃)
    (hL2_suf : W.take j <:+ L₂) (hL1_pre : W.drop j <+: FreeGroup.invRev L₁)
    (hL3_suf : W.take k <:+ L₃) (hL2_pre : W.drop k <+: FreeGroup.invRev L₂) :
    False := by
  have hdistinct : ∀ {A B : List (α × Bool)} {p q : ℕ},
      FreeGroup.IsReduced (A ++ FreeGroup.invRev B) →
      0 < p → p < W.length → 0 < q → q < W.length →
      W.take p <:+ A → W.take q <:+ B → p ≠ q := by
    intro A B p q hAB hp0 hpL hq0 hqL hA hB hpq
    subst hpq
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    rcases List.eq_nil_or_concat (W.take p) with hnil | ⟨u, c, huc⟩
    · have hlen0 : (W.take p).length = 0 := by rw [hnil]; rfl
      rw [List.length_take] at hlen0; omega
    · rw [List.concat_eq_append] at huc
      rw [huc] at ha hb
      rw [← ha, ← hb, FreeGroup.invRev_append, FreeGroup.invRev_append] at hAB
      have hinfix : [c, (c.1, !c.2)] <:+:
          (a ++ (u ++ [c])) ++
            (FreeGroup.invRev [c] ++ FreeGroup.invRev u ++ FreeGroup.invRev b) :=
        ⟨a ++ u, FreeGroup.invRev u ++ FreeGroup.invRev b,
          by simp [FreeGroup.invRev, List.append_assoc]⟩
      have hbad := hAB.infix hinfix
      simp [FreeGroup.IsReduced] at hbad
  have hij : i ≠ j := hdistinct h12 hi0 hiL hj0 hjL hL1_suf hL2_suf
  have hjk : j ≠ k := hdistinct h23 hj0 hjL hk0 hkL hL2_suf hL3_suf
  have hki : k ≠ i := hdistinct h31 hk0 hkL hi0 hiL hL3_suf hL1_suf
  have hleg : ∀ {M : List (α × Bool)} {A B : ℕ},
      A < B → B < W.length → W.take B <:+ M → W.drop A <+: FreeGroup.invRev M → False := by
    intro M A B hAB hBL hMsuf hMpre
    let U := (W.take B).drop A
    have hUne : U ≠ [] := by
      rw [← List.length_pos_iff]; simp [U]; omega
    have hUred : FreeGroup.IsReduced U := hW.infix ⟨W.take A, W.drop B, by
      have htakeAB : (W.take B).take A = W.take A := by
        rw [List.take_take, Nat.min_eq_left hAB.le]
      have h1 : W.take A ++ U = W.take B := by
        rw [← htakeAB]
        exact List.take_append_drop A (W.take B)
      rw [h1, List.take_append_drop]⟩
    have hUsuf : U <:+ M := (List.drop_suffix A (W.take B)).trans hMsuf
    have hUpre : U <+: FreeGroup.invRev M := by
      have hsum : A + (B - A) = B := by omega
      have heqU : U = (W.drop A).take (B - A) := by
        rw [List.take_drop, hsum]
      rw [heqU]
      exact (List.take_prefix (B - A) (W.drop A)).trans hMpre
    have hinvUsuf : FreeGroup.invRev U <:+ M := by
      obtain ⟨r, hr⟩ := hUpre
      refine ⟨FreeGroup.invRev r, ?_⟩
      have h := congrArg FreeGroup.invRev hr
      simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] using h
    obtain ⟨r₁, hr₁⟩ := hUsuf
    obtain ⟨r₂, hr₂⟩ := hinvUsuf
    have hlen_r : r₁.length = r₂.length := by
      have h := congrArg List.length (hr₁.trans hr₂.symm)
      simp at h; omega
    have hinvU : FreeGroup.invRev U = U := by
      have h := congrArg (List.drop r₁.length) (hr₁.trans hr₂.symm)
      rw [List.drop_left, hlen_r, List.drop_left] at h
      exact h.symm
    exact not_invRev_eq_self_of_isReduced hUred hUne hinvU
  by_cases hik : i < k
  · exact hleg hik hkL hL3_suf hL3_pre
  · by_cases hkj : k < j
    · exact hleg hkj hjL hL2_suf hL2_pre
    · have hji : j < i := by omega
      exact hleg hji hiL hL1_suf hL1_pre

private lemma littleCountingQuasimorphism_defect_le_two_aux {α : Type*} {w : FreeGroup α}
    (hw : w ≠ 1) (g h : FreeGroup α) :
    littleCountingQuasimorphism w (g * h) -
      littleCountingQuasimorphism w g - littleCountingQuasimorphism w h ≤ 2 := by
  classical
  have hWne : w.toWord ≠ [] := by simpa using hw
  have hWinv_ne : w⁻¹.toWord ≠ [] := by
    rw [FreeGroup.toWord_inv]
    exact mt (congrArg FreeGroup.invRev) (by simpa using hWne)
  obtain ⟨x, t, y, hg, hh, hgh⟩ := exists_reduced_mul_decomp g h
  let cp (u : List (α × Bool)) : ℤ := (disjointSubwordCount w.toWord u : ℤ)
  let cm (u : List (α × Bool)) : ℤ := (disjointSubwordCount w⁻¹.toWord u : ℤ)
  let dp (p q : List (α × Bool)) : ℤ := cp (p ++ q) - cp p - cp q
  let dm (p q : List (α × Bool)) : ℤ := cm (p ++ q) - cm p - cm q
  have hdp_bounds : ∀ p q, 0 ≤ dp p q ∧ dp p q ≤ 1 := fun p q ↦ by
    have ⟨hlo, hhi⟩ := disjointSubwordCount_append_bounds hWne p q
    dsimp only [dp, cp]; omega
  have hdm_bounds : ∀ p q, 0 ≤ dm p q ∧ dm p q ≤ 1 := fun p q ↦ by
    have ⟨hlo, hhi⟩ := disjointSubwordCount_append_bounds hWinv_ne p q
    dsimp only [dm, cm]; omega
  have hcm_invRev : ∀ u, cm (FreeGroup.invRev u) = cp u := fun u ↦ by
    dsimp only [cm, cp]
    rw [FreeGroup.toWord_inv, disjointSubwordCount_invRev]
  have hcm_t : cm t = cp (FreeGroup.invRev t) := by
    simpa [FreeGroup.invRev_invRev] using hcm_invRev (FreeGroup.invRev t)
  have h1 : disjointSubwordCount w⁻¹.toWord (FreeGroup.invRev t) =
      disjointSubwordCount w.toWord t := by
    simpa [cm, cp] using hcm_invRev t
  have h2 : disjointSubwordCount w⁻¹.toWord t =
      disjointSubwordCount w.toWord (FreeGroup.invRev t) := by
    simpa [cm, cp] using hcm_t
  have hdiff : littleCountingQuasimorphism w (g * h) -
      littleCountingQuasimorphism w g - littleCountingQuasimorphism w h =
      ((dp x y + dm x t + dm (FreeGroup.invRev t) y -
        (dm x y + dp x t + dp (FreeGroup.invRev t) y) : ℤ) : ℝ) := by
    simp only [littleCountingQuasimorphism_def, littleCount_eq_disjointSubwordCount,
      hgh, hg, hh]
    dsimp only [dp, dm, cp, cm]
    rw [h1, h2]
    push_cast
    linarith
  rw [hdiff]
  norm_cast
  have ⟨hdp1_0, hdp1_1⟩ := hdp_bounds x y
  have ⟨hdp2_0, hdp2_1⟩ := hdp_bounds x t
  have ⟨hdp3_0, hdp3_1⟩ := hdp_bounds (FreeGroup.invRev t) y
  have ⟨hdm1_0, hdm1_1⟩ := hdm_bounds x y
  have ⟨hdm2_0, hdm2_1⟩ := hdm_bounds x t
  have ⟨hdm3_0, hdm3_1⟩ := hdm_bounds (FreeGroup.invRev t) y
  by_contra! hgt
  have hdpxy : dp x y = 1 := by omega
  have hdmxt : dm x t = 1 := by omega
  have hdmty : dm (FreeGroup.invRev t) y = 1 := by omega
  obtain ⟨a₁, a₂, ha₁, ha₂, hW1, ha₁_suf, ha₂_pre⟩ :=
    exists_straddle_of_disjointSubwordCount_append_eq_add_one (p := x) (q := y) hWne
      (by dsimp [dp, cp] at hdpxy; omega)
  obtain ⟨b₁, b₂, hb₁, hb₂, hW2, hb₁_suf, hb₂_pre⟩ :=
    exists_straddle_of_disjointSubwordCount_append_eq_add_one (p := x) (q := t) hWinv_ne
      (by dsimp [dm, cm] at hdmxt; omega)
  obtain ⟨c₁, c₂, hc₁, hc₂, hW3, hc₁_suf, hc₂_pre⟩ :=
    exists_straddle_of_disjointSubwordCount_append_eq_add_one (p := FreeGroup.invRev t) (q := y)
      hWinv_ne (by dsimp [dm, cm] at hdmty; omega)
  rw [FreeGroup.toWord_inv] at hW2 hW3
  have hW2' : w.toWord = FreeGroup.invRev b₂ ++ FreeGroup.invRev b₁ := by
    have h := congrArg FreeGroup.invRev hW2
    simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] using h
  have hW3' : w.toWord = FreeGroup.invRev c₂ ++ FreeGroup.invRev c₁ := by
    have h := congrArg FreeGroup.invRev hW3
    simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] using h
  have h12 : FreeGroup.IsReduced (x ++ FreeGroup.invRev (FreeGroup.invRev t)) := by
    rw [FreeGroup.invRev_invRev, ← hg]
    exact FreeGroup.isReduced_toWord
  have h23 : FreeGroup.IsReduced (FreeGroup.invRev t ++ FreeGroup.invRev (FreeGroup.invRev y)) := by
    rw [FreeGroup.invRev_invRev, ← hh]
    exact FreeGroup.isReduced_toWord
  have h31 : FreeGroup.IsReduced (FreeGroup.invRev y ++ FreeGroup.invRev x) := by
    rw [← FreeGroup.invRev_append, ← hgh, ← FreeGroup.toWord_inv]
    exact FreeGroup.isReduced_toWord
  have hL3_pre : w.toWord.drop a₁.length <+: FreeGroup.invRev (FreeGroup.invRev y) := by
    rw [FreeGroup.invRev_invRev, hW1, List.drop_left]
    exact ha₂_pre
  have hL2_suf : w.toWord.take (FreeGroup.invRev b₂).length <:+ FreeGroup.invRev t := by
    rw [hW2', List.take_left]
    obtain ⟨r, hr⟩ := hb₂_pre
    refine ⟨FreeGroup.invRev r, ?_⟩
    have h := congrArg FreeGroup.invRev hr
    simpa [FreeGroup.invRev_append] using h
  have hL1_pre : w.toWord.drop (FreeGroup.invRev b₂).length <+: FreeGroup.invRev x := by
    rw [hW2', List.drop_left]
    obtain ⟨r, hr⟩ := hb₁_suf
    refine ⟨FreeGroup.invRev r, ?_⟩
    have h := congrArg FreeGroup.invRev hr
    simpa [FreeGroup.invRev_append] using h
  have hL3_suf : w.toWord.take (FreeGroup.invRev c₂).length <:+ FreeGroup.invRev y := by
    rw [hW3', List.take_left]
    obtain ⟨r, hr⟩ := hc₂_pre
    refine ⟨FreeGroup.invRev r, ?_⟩
    have h := congrArg FreeGroup.invRev hr
    simpa [FreeGroup.invRev_append] using h
  have hL2_pre : w.toWord.drop (FreeGroup.invRev c₂).length <+:
      FreeGroup.invRev (FreeGroup.invRev t) := by
    rw [FreeGroup.invRev_invRev, hW3', List.drop_left]
    obtain ⟨r, hr⟩ := hc₁_suf
    refine ⟨FreeGroup.invRev r, ?_⟩
    have h := congrArg FreeGroup.invRev hr
    simpa [FreeGroup.invRev_append] using h
  exact not_straddle_triple FreeGroup.isReduced_toWord h12 h23 h31
    (List.length_pos_iff.mpr ha₁) (by rw [hW1]; simp [List.length_pos_iff.mpr ha₂])
    (by simp [List.length_pos_iff.mpr hb₂]) (by rw [hW2']; simp [List.length_pos_iff.mpr hb₁])
    (by simp [List.length_pos_iff.mpr hc₂]) (by rw [hW3']; simp [List.length_pos_iff.mpr hc₁])
    (by rwa [hW1, List.take_left]) hL3_pre hL2_suf hL1_pre hL3_suf hL2_pre

/-- For every `w ≠ 1` in `FreeGroup α`, `littleCountingQuasimorphism w` is a `2`-quasimorphism. -/
theorem isQuasimorphismWith_two_littleCountingQuasimorphism {α : Type*} {w : FreeGroup α}
    (hw : w ≠ 1) :
    Group.IsQuasimorphismWith 2 (littleCountingQuasimorphism w) := by
  refine Group.isQuasimorphismWith_iff.mpr ⟨by norm_num, fun g h ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, littleCountingQuasimorphism_defect_le_two_aux hw g h⟩
  have hneg := littleCountingQuasimorphism_defect_le_two_aux (inv_ne_one.mpr hw) g h
  have hswap : ∀ x : FreeGroup α,
      littleCountingQuasimorphism w⁻¹ x = -littleCountingQuasimorphism w x := fun x ↦ by
    simp only [littleCountingQuasimorphism_def, inv_inv]
    ring
  rw [hswap (g * h), hswap g, hswap h] at hneg
  linarith

end LittleCounting

section NormAndPowers

/-- Upper bound `c_w(g) ≤ ⌊ℓ(g) / ℓ(w)⌋` on the little counting function. -/
theorem littleCount_le_div {α : Type*} [DecidableEq α] (w g : FreeGroup α) :
    littleCount w g ≤ g.toWord.length / w.toWord.length := by
  simp only [littleCount_eq_disjointSubwordCount]
  by_cases hw : w = 1
  · subst hw
    simp
  · have hwpos : 0 < w.toWord.length := List.length_pos_iff.mpr (by simpa using hw)
    rw [Nat.le_div_iff_mul_le hwpos]
    exact hasDisjointCopies_length_le (hasDisjointCopies_disjointSubwordCount w.toWord g.toWord)

/-- Upper bound `|ψ_w(g)| ≤ ⌊ℓ(g) / ℓ(w)⌋` on the little counting quasimorphism. -/
theorem abs_littleCountingQuasimorphism_le {α : Type*} [DecidableEq α] {w : FreeGroup α}
    (hw : w ≠ 1) (g : FreeGroup α) :
    |littleCountingQuasimorphism w g| ≤ (g.toWord.length / w.toWord.length : ℕ) := by
  have h1 : (littleCount w g : ℝ) ≤ (g.toWord.length / w.toWord.length : ℕ) := by
    exact_mod_cast littleCount_le_div w g
  have h2 : (littleCount w⁻¹ g : ℝ) ≤ (g.toWord.length / w.toWord.length : ℕ) := by
    have h := littleCount_le_div w⁻¹ g
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length] at h
    exact_mod_cast h
  have h01 : (0 : ℝ) ≤ littleCount w g := Nat.cast_nonneg _
  have h02 : (0 : ℝ) ≤ littleCount w⁻¹ g := Nat.cast_nonneg _
  have hw_len : 0 < w.toWord.length := List.length_pos_iff.mpr (by simpa using hw)
  have _ : (0 : ℝ) ≤ (g.toWord.length / w.toWord.length : ℕ) := by
    have := Nat.zero_le (g.toWord.length / w.toWord.length)
    positivity
  rw [littleCountingQuasimorphism_def, abs_le]
  constructor <;> linarith [hw_len]

/-- Upper bound `|\overline{ψ}_w(g)| ≤ ℓ(g) / ℓ(w)` on the homogenized little counting
quasimorphism. -/
theorem abs_homogenize_littleCountingQuasimorphism_le {α : Type*} [DecidableEq α]
    {w : FreeGroup α} (hw : w ≠ 1) (g : FreeGroup α) :
    |Group.homogenizeQuasimorphism (littleCountingQuasimorphism w) g| ≤
      (g.toWord.length : ℝ) / (w.toWord.length : ℝ) := by
  have hqm := (isQuasimorphismWith_two_littleCountingQuasimorphism hw).isQuasimorphism
  have htend := (hqm.tendsto_homogenizeQuasimorphism g).abs
  have hwpos : (0 : ℝ) < w.toWord.length := by
    exact_mod_cast List.length_pos_iff.mpr (by simpa using hw)
  refine le_of_tendsto htend ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hnpos : (0 : ℝ) < n := by positivity
  rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
  have hpow_len : (g ^ n).toWord.length ≤ n * g.toWord.length := by
    rw [FreeGroup.toWord_pow]
    exact FreeGroup.reduce.red.length_le.trans (by simp)
  have h1 : |littleCountingQuasimorphism w (g ^ n)| ≤
      ((g ^ n).toWord.length : ℝ) / (w.toWord.length : ℝ) :=
    (abs_littleCountingQuasimorphism_le hw (g ^ n)).trans Nat.cast_div_le
  have h2 : ((g ^ n).toWord.length : ℝ) / (w.toWord.length : ℝ) ≤
      (g.toWord.length : ℝ) / (w.toWord.length : ℝ) * (n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hwpos, mul_comm]
    exact_mod_cast hpow_len
  exact h1.trans h2

private lemma toWord_pow_of_isCyclicallyReduced {α : Type*} [DecidableEq α] {w : FreeGroup α}
    (hwc : FreeGroup.IsCyclicallyReduced w.toWord) (k : ℕ) :
    (w ^ k).toWord = (List.replicate k w.toWord).flatten := by
  rw [FreeGroup.toWord_pow]
  exact (hwc.flatten_replicate k).isReduced.reduce_eq

private lemma cyclic_shift_of_infix_flatten_replicate {β : Type*} {H U : List β} {k : ℕ}
    (hinf : U <:+: (List.replicate k H).flatten) (hlen : U.length = H.length) :
    ∃ a b : List β, H = a ++ b ∧ U = b ++ a := by
  induction k generalizing U with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.infix_nil] at hinf
    subst hinf
    simp only [List.length_nil] at hlen
    exact ⟨[], [], by simp [List.length_eq_zero_iff.mp hlen.symm], rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons] at hinf
    obtain ⟨L₁, L₂, heq⟩ := hinf
    rw [List.append_assoc] at heq
    by_cases h1 : H.length ≤ L₁.length
    · obtain ⟨L₁', rfl, heq'⟩ := eq_append_of_append_eq_append_of_le heq h1
      exact ih ⟨L₁', L₂, by simpa [List.append_assoc] using heq'.symm⟩ hlen
    · push Not at h1
      obtain ⟨b, rfl, heq1⟩ := eq_append_of_append_eq_append_of_le heq.symm h1.le
      obtain ⟨a, rfl, heq2⟩ := eq_append_of_append_eq_append_of_le heq1 (by simp at hlen ⊢; omega)
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.flatten_nil, List.nil_eq,
          List.append_eq_nil_iff] at heq2
        obtain ⟨rfl, rfl⟩ := heq2
        simp only [List.append_nil, List.length_append] at hlen
        have hL1 : L₁ = [] := List.length_eq_zero_iff.mp (by omega)
        subst hL1
        exact ⟨[], b, rfl, rfl⟩
      | succ k' =>
        rw [List.replicate_succ, List.flatten_cons] at heq2
        obtain ⟨s, hL1b, _⟩ :=
          eq_append_of_append_eq_append_of_le heq2 (by simp at hlen ⊢; omega)
        have hlen_a : L₁.length = a.length := by simp at hlen ⊢; omega
        rw [(List.append_inj hL1b hlen_a).1]
        exact ⟨a, b, rfl, rfl⟩

private lemma hasDisjointCopies_one_of_pos {β : Type*} {w u : List β} {k : ℕ} (hk : k ≠ 0)
    (h : HasDisjointCopies w u k) : HasDisjointCopies w u 1 := by
  obtain ⟨ps, hlen, heq⟩ := h
  rcases ps with _ | ⟨p₀, _ | ⟨p₁, rest⟩⟩
  · simp at hlen
  · simp at hlen; omega
  · refine ⟨[p₀, ((p₁ :: rest).intersperse w).flatten], rfl, ?_⟩
    rw [heq]
    simp [List.intersperse]

/-- For cyclically reduced `w ≠ 1` and `k : ℕ`, `c_w(w ^ k) = k`. -/
theorem littleCount_self_pow {α : Type*} [DecidableEq α] {w : FreeGroup α} (hw1 : w ≠ 1)
    (hwc : FreeGroup.IsCyclicallyReduced w.toWord) (k : ℕ) :
    littleCount w (w ^ k) = k := by
  have hWne : w.toWord ≠ [] := by simpa using hw1
  simp only [littleCount_eq_disjointSubwordCount]
  rw [toWord_pow_of_isCyclicallyReduced hwc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, disjointSubwordCount_append_left hWne, ih]
    omega

/-- For cyclically reduced `w ≠ 1` and `k : ℕ`, `c_{w⁻¹}(w ^ k) = 0`. -/
theorem littleCount_inv_self_pow {α : Type*} [DecidableEq α] {w : FreeGroup α} (hw1 : w ≠ 1)
    (hwc : FreeGroup.IsCyclicallyReduced w.toWord) (k : ℕ) :
    littleCount w⁻¹ (w ^ k) = 0 := by
  simp only [littleCount_eq_disjointSubwordCount]
  by_contra! hne
  have h1 := hasDisjointCopies_one_of_pos hne
    (hasDisjointCopies_disjointSubwordCount w⁻¹.toWord (w ^ k).toWord)
  obtain ⟨p₀, u', heq, _⟩ := hasDisjointCopies_succ_iff.mp h1
  rw [toWord_pow_of_isCyclicallyReduced hwc, FreeGroup.toWord_inv] at heq
  obtain ⟨a, b, hw_eq, hinv_eq⟩ := cyclic_shift_of_infix_flatten_replicate
    ⟨p₀, u', by simpa [List.append_assoc] using heq.symm⟩ (by simp)
  have hinv_b : FreeGroup.invRev b = b := by
    have h := congrArg FreeGroup.invRev hw_eq
    rw [FreeGroup.invRev_append, hinv_eq] at h
    exact (List.append_inj h (by simp)).1.symm
  have hinv_a : FreeGroup.invRev a = a := by
    have h := congrArg FreeGroup.invRev hw_eq
    rw [FreeGroup.invRev_append, hinv_eq] at h
    exact (List.append_inj h (by simp)).2.symm
  have ha_nil : a = [] := by
    by_contra ha
    exact not_invRev_eq_self_of_isReduced
      (hwc.isReduced.infix ⟨[], b, by simpa using hw_eq.symm⟩) ha hinv_a
  have hb_nil : b = [] := by
    by_contra hb
    exact not_invRev_eq_self_of_isReduced
      (hwc.isReduced.infix ⟨a, [], by simpa using hw_eq.symm⟩) hb hinv_b
  apply hw1
  rw [← FreeGroup.toWord_eq_nil_iff, hw_eq, ha_nil, hb_nil, List.append_nil]

/-- For cyclically reduced `w ≠ 1`, the homogenized little counting quasimorphism evaluates to
`\overline{ψ}_w(w) = 1`. -/
theorem homogenize_littleCountingQuasimorphism_self {α : Type*} [DecidableEq α]
    {w : FreeGroup α} (hw1 : w ≠ 1) (hwc : FreeGroup.IsCyclicallyReduced w.toWord) :
    Group.homogenizeQuasimorphism (littleCountingQuasimorphism w) w = 1 := by
  have hqm := (isQuasimorphismWith_two_littleCountingQuasimorphism hw1).isQuasimorphism
  have hseq : ∀ n : ℕ, 1 ≤ n →
      littleCountingQuasimorphism w (w ^ n) / (n : ℝ) = 1 := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [littleCountingQuasimorphism_def, littleCount_self_pow hw1 hwc n,
      littleCount_inv_self_pow hw1 hwc n, div_self hn0]
  exact tendsto_nhds_unique (hqm.tendsto_homogenizeQuasimorphism w)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hseq n hn).symm))

end NormAndPowers

section SeparationLemma

private lemma isConj_iff_exists_mul_inv {G : Type*} [Group G] (x y : G) :
    IsConj x y ↔ ∃ u : G, u * x * u⁻¹ = y := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(u : G), mul_inv_eq_iff_eq_mul.mpr hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, u⁻¹, mul_inv_cancel u, inv_mul_cancel u⟩, by simp [SemiconjBy, mul_assoc]⟩

private lemma isConj_inv {G : Type*} [Group G] {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  rw [isConj_iff_exists_mul_inv] at h ⊢
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, by group⟩

private lemma isConj_of_cyclic_shift {α : Type*} [DecidableEq α] {g h : FreeGroup α}
    {a b : List (α × Bool)} (hh : h.toWord = a ++ b) (hg : g.toWord = b ++ a) : IsConj h g := by
  rw [isConj_iff_exists_mul_inv]
  refine ⟨FreeGroup.mk b, ?_⟩
  rw [← FreeGroup.mk_toWord (x := h), ← FreeGroup.mk_toWord (x := g), hh, hg,
    ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  group

private lemma exists_homog_ne_of_isCyclicallyReduced_le {α : Type*} [DecidableEq α]
    {g h : FreeGroup α}
    (hgc : FreeGroup.IsCyclicallyReduced g.toWord)
    (hhc : FreeGroup.IsCyclicallyReduced h.toWord)
    (hlen : h.toWord.length ≤ g.toWord.length)
    (hconj1 : ¬ IsConj g h) (hconj2 : ¬ IsConj g h⁻¹) :
    ∃ ψ : FreeGroup α → ℝ, Group.IsHomogeneousQuasimorphism ψ ∧ ψ g ≠ ψ h := by
  have hg1 : g ≠ 1 := by
    rintro rfl
    simp only [FreeGroup.toWord_one, List.length_nil, nonpos_iff_eq_zero,
      List.length_eq_zero_iff, FreeGroup.toWord_eq_nil_iff] at hlen
    subst hlen
    exact hconj1 (IsConj.refl 1)
  let ψ := Group.homogenizeQuasimorphism (littleCountingQuasimorphism g)
  have hqm := (isQuasimorphismWith_two_littleCountingQuasimorphism hg1).isQuasimorphism
  refine ⟨ψ, hqm.isHomogeneousQuasimorphism_homogenizeQuasimorphism, ?_⟩
  have hψg : ψ g = 1 := homogenize_littleCountingQuasimorphism_self hg1 hgc
  rw [hψg]
  rcases lt_or_eq_of_le hlen with hlt | heq
  · have hgpos : (0 : ℝ) < g.toWord.length := by
      exact_mod_cast List.length_pos_iff.mpr (by simpa using hg1)
    have habs : |ψ h| < 1 :=
      (abs_homogenize_littleCountingQuasimorphism_le hg1 h).trans_lt
        ((div_lt_one hgpos).mpr (by exact_mod_cast hlt))
    intro h1
    rw [← h1, abs_one] at habs
    exact lt_irrefl 1 habs
  · have hzero : ∀ k : ℕ, littleCountingQuasimorphism g (h ^ k) = 0 := fun k ↦ by
      have hc1 : littleCount g (h ^ k) = 0 := by
        simp only [littleCount_eq_disjointSubwordCount]
        by_contra! hne
        have h1 := hasDisjointCopies_one_of_pos hne
          (hasDisjointCopies_disjointSubwordCount g.toWord (h ^ k).toWord)
        obtain ⟨q₀, u', hqu, _⟩ := hasDisjointCopies_succ_iff.mp h1
        rw [toWord_pow_of_isCyclicallyReduced hhc] at hqu
        obtain ⟨a, b, hh_eq, hg_eq⟩ := cyclic_shift_of_infix_flatten_replicate
          ⟨q₀, u', by simpa [List.append_assoc] using hqu.symm⟩ heq.symm
        exact hconj1 (isConj_of_cyclic_shift hh_eq hg_eq).symm
      have hc2 : littleCount g⁻¹ (h ^ k) = 0 := by
        simp only [littleCount_eq_disjointSubwordCount]
        by_contra! hne
        have h1 := hasDisjointCopies_one_of_pos hne
          (hasDisjointCopies_disjointSubwordCount g⁻¹.toWord (h ^ k).toWord)
        obtain ⟨q₀, u', hqu, _⟩ := hasDisjointCopies_succ_iff.mp h1
        rw [toWord_pow_of_isCyclicallyReduced hhc] at hqu
        obtain ⟨a, b, hh_eq, hginv_eq⟩ := cyclic_shift_of_infix_flatten_replicate
          ⟨q₀, u', by simpa [List.append_assoc] using hqu.symm⟩ (by simp [heq])
        rw [← FreeGroup.toWord_inv] at hginv_eq
        have hginv_conj : IsConj g⁻¹ h := (isConj_of_cyclic_shift hh_eq hginv_eq).symm
        exact hconj2 (by simpa using isConj_inv hginv_conj)
      simp [littleCountingQuasimorphism_def, hc1, hc2]
    have hψh : ψ h = 0 :=
      tendsto_nhds_unique (hqm.tendsto_homogenizeQuasimorphism h)
        (tendsto_const_nhds.congr fun k ↦ by simp [hzero k])
    rw [hψh]
    norm_num

/-- Separation lemma: if the cyclic subgroups generated by `g` and `h` in `FreeGroup α` are not
conjugate, then there exists a homogeneous quasimorphism separating `g` and `h`. -/
theorem exists_isHomogeneousQuasimorphism_ne_of_not_isConj_zpowers {α : Type*}
    {g h : FreeGroup α}
    (hconj : ∀ u : FreeGroup α,
      Subgroup.zpowers g ≠ (Subgroup.zpowers h).map (MulAut.conj u).toMonoidHom) :
    ∃ ψ : FreeGroup α → ℝ, Group.IsHomogeneousQuasimorphism ψ ∧ ψ g ≠ ψ h := by
  classical
  have hzpow_conj : ∀ {x y : FreeGroup α}, IsConj x y → ∃ u : FreeGroup α,
      Subgroup.zpowers x = (Subgroup.zpowers y).map (MulAut.conj u).toMonoidHom := by
    intro x y hxy
    obtain ⟨u, hu⟩ := (isConj_iff_exists_mul_inv x y).mp hxy
    refine ⟨u⁻¹, ?_⟩
    ext z
    simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨y ^ k, ⟨k, rfl⟩, ?_⟩
      rw [← hu, conj_zpow]
      group
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [← hu, conj_zpow]
      group
  have hnot1 : ¬ IsConj g h := fun hxy ↦ let ⟨u, hu⟩ := hzpow_conj hxy; hconj u hu
  have hnot2 : ¬ IsConj g h⁻¹ := fun hxy ↦ by
    obtain ⟨u, hu⟩ := hzpow_conj hxy
    rw [Subgroup.zpowers_inv] at hu
    exact hconj u hu
  let g₀ := FreeGroup.mk (FreeGroup.reduceCyclically g.toWord)
  let h₀ := FreeGroup.mk (FreeGroup.reduceCyclically h.toWord)
  let cg := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  let ch := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator h.toWord)
  have hgc_word : g₀.toWord = FreeGroup.reduceCyclically g.toWord :=
    (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord).isReduced.reduce_eq
  have hhc_word : h₀.toWord = FreeGroup.reduceCyclically h.toWord :=
    (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord).isReduced.reduce_eq
  have hgc : FreeGroup.IsCyclicallyReduced g₀.toWord := by
    rw [hgc_word]
    exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hhc : FreeGroup.IsCyclicallyReduced h₀.toWord := by
    rw [hhc_word]
    exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hcg : cg * g₀ * cg⁻¹ = g := by
    rw [← FreeGroup.mk_toWord (x := g),
      ← FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  have hch : ch * h₀ * ch⁻¹ = h := by
    rw [← FreeGroup.mk_toWord (x := h),
      ← FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically h.toWord,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  have hconj_g : IsConj g₀ g := (isConj_iff_exists_mul_inv g₀ g).mpr ⟨cg, hcg⟩
  have hconj_h : IsConj h₀ h := (isConj_iff_exists_mul_inv h₀ h).mpr ⟨ch, hch⟩
  have h0_1 : ¬ IsConj g₀ h₀ := fun hgh ↦ hnot1 (hconj_g.symm.trans (hgh.trans hconj_h))
  have h0_2 : ¬ IsConj g₀ h₀⁻¹ := fun hgh ↦
    hnot2 (hconj_g.symm.trans (hgh.trans (isConj_inv hconj_h)))
  rcases le_total h₀.toWord.length g₀.toWord.length with hle | hle
  · obtain ⟨ψ, hψ, hne⟩ := exists_homog_ne_of_isCyclicallyReduced_le hgc hhc hle h0_1 h0_2
    refine ⟨ψ, hψ, ?_⟩
    rwa [← hcg, ← hch, hψ.map_conj, hψ.map_conj]
  · have h0_1' : ¬ IsConj h₀ g₀ := fun hhg ↦ h0_1 hhg.symm
    have h0_2' : ¬ IsConj h₀ g₀⁻¹ := fun hhg ↦ h0_2 (by simpa using isConj_inv hhg.symm)
    obtain ⟨ψ, hψ, hne⟩ := exists_homog_ne_of_isCyclicallyReduced_le hhc hgc hle h0_1' h0_2'
    refine ⟨ψ, hψ, ?_⟩
    rw [← hcg, ← hch, hψ.map_conj, hψ.map_conj]
    exact hne.symm

end SeparationLemma

end Papers.arxiv_2407_18027
