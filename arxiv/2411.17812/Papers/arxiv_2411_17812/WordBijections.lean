module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan F. Pulido, José L. Ramírez, Andrés R.
   Vindas-Meléndez, "Generating Trees and Fibonacci Polyominoes", arXiv:2411.17812,
   https://arxiv.org/abs/2411.17812v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17812.WordsAndTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Avoidance and Area Compositions for $p$-Fibonacci Words

This module formalizes the two remaining word-level bijections of *Generating Trees and
Fibonacci Polyominoes* (Pulido, Ramírez, and Vindas-Meléndez, `arXiv:2411.17812v1`):
1. The explicit bijection between length-$n$ $p$-Fibonacci words ($n \ge 1$) and length-$(n - 1)$
   binary words avoiding $p$ consecutive $1$'s, yielding Bernini's enumeration formula.
2. The maximal-decreasing-block bijection between area-$n$ $p$-Fibonacci words and compositions
   of $n$ with parts in $A_p = \{ (p + i)(p - i + 1) / 2 : 1 \le i \le p \}$.

## Main declarations

- `binaryWordsAvoiding`, `fibWordsBinaryAvoidEquiv`, `fibWordsOfLenBinaryEquiv`,
  `card_binaryWordsAvoiding_eq_genFibNat`:
  length-$(n - 1)$ binary words avoiding $p$ consecutive `true` (`1`) symbols, the explicit
  bijection with length-$n$ $p$-Fibonacci words, and Bernini's enumeration formula.
- `fibPartVal`, `fibCompositionParts`, `fibWordsOfArea`, `fibWordsAreaCompositionEquiv`:
  maximal-decreasing-block bijection between area-$n$ $p$-Fibonacci words and compositions of $n$
  with parts in $A_p$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17812v1`):
- Subsubsection 2.2.2 (word-area decomposition): `fibPartVal`, `fibCompositionParts`,
  `sum_Icc_eq_fibPartVal`, `fibWordsOfArea`, `fibWordsAreaCompositionEquiv`,
  `fibWordsAreaComposition_example_forward`, `fibWordsAreaComposition_example_backward`.
- Subsection 2.4: `binaryWordsAvoiding`, `fibWordsBinaryAvoidEquiv`,
  `fibWordsOfLenBinaryEquiv`, `card_binaryWordsAvoiding_eq_genFibNat`,
  `fibWordsBinaryAvoid_example`.

## Formalization Notes

- Subsection 2.4, paragraph 2: the inverse construction swaps $0$ and $1$
  relative to paragraph 1, and states that $3$-Fibonacci words have at most $p - 1$ ascents rather
  than consecutive descents (`avoidsFactorSet_replicate_three_false` and
  `no_fibWord_three_consecutive_descents`).
-/

@[expose] public section

namespace Papers.arxiv_2411_17812

section BinaryAvoidance

/-- Finite set of all `Bool` words of length `m`. -/
def allBoolWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 =>
    (allBoolWords m).image (false :: ·) ∪ (allBoolWords m).image (true :: ·)

private lemma mem_allBoolWords {m : ℕ} {w : List Bool} :
    w ∈ allBoolWords m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
    simp only [allBoolWords, Finset.mem_singleton, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [allBoolWords, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [ih.mp hv]
    · intro hlen
      rcases w with _ | ⟨b, v⟩
      · simp at hlen
      · simp only [List.length_cons] at hlen
        have hv : v.length = m := by omega
        cases b
        · exact Or.inl ⟨v, ih.mpr hv, rfl⟩
        · exact Or.inr ⟨v, ih.mpr hv, rfl⟩

private lemma avoidsFactorSet_replicate_iff {α : Type*} (a : α) (p : ℕ) (w : List α) :
    List.AvoidsFactorSet {List.replicate p a} w ↔
      ∀ i ∈ List.range (w.length + 1 - p), (w.drop i).take p ≠ List.replicate p a := by
  rw [List.avoidsFactorSet_iff]
  constructor
  · intro h i _ heq
    apply h (List.replicate p a) (Set.mem_singleton _)
    have hinf : (w.drop i).take p <:+: w :=
      (List.take_prefix p (w.drop i)).isInfix.trans (List.drop_suffix i w).isInfix
    rwa [heq] at hinf
  · rintro h u rfl ⟨l, r, hlr⟩
    have hlen : (List.replicate p a).length = p := List.length_replicate
    have hl_mem : l.length ∈ List.range (w.length + 1 - p) := by
      rw [List.mem_range]
      have := congrArg List.length hlr
      simp only [List.length_append, hlen] at this
      omega
    apply h l.length hl_mem
    have hw_eq : w = l ++ (List.replicate p a ++ r) := by
      simpa only [List.append_assoc] using hlr.symm
    rw [hw_eq, List.drop_left, List.take_left' hlen]

/-- The finite set of binary words (`List Bool`) of length `m` avoiding `p` consecutive `true`
(`1`) symbols. -/
def binaryWordsAvoiding (p m : ℕ) : Finset (List Bool) :=
  (allBoolWords m).filter fun w ↦
    (List.range (m + 1 - p)).all fun i ↦ decide ((w.drop i).take p ≠ List.replicate p true)

/-- Membership characterization for `binaryWordsAvoiding p m`. -/
@[simp, grind =]
lemma mem_binaryWordsAvoiding {p m : ℕ} {w : List Bool} :
    w ∈ binaryWordsAvoiding p m ↔
      List.AvoidsFactorSet {List.replicate p true} w ∧ w.length = m := by
  simp only [binaryWordsAvoiding, Finset.mem_filter, mem_allBoolWords, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨(avoidsFactorSet_replicate_iff true p w).mpr h, rfl⟩
  · rintro ⟨hav, rfl⟩
    exact ⟨rfl, (avoidsFactorSet_replicate_iff true p w).mp hav⟩

/-- Encodes consecutive steps of a `p`-Fibonacci word as `Bool` (`true` on strict decreases,
`false` on increases or equal steps). -/
def fibToBool : List ℕ → List Bool
  | [] => []
  | [_] => []
  | a :: b :: rest => (if b < a then true else false) :: fibToBool (b :: rest)

private lemma fibToBool_length_cons (a : ℕ) (rest : List ℕ) :
    (fibToBool (a :: rest)).length = rest.length := by
  induction rest generalizing a with
  | nil => simp [fibToBool]
  | cons b r ih =>
    simp [fibToBool, ih b]

private lemma fibToBool_snoc {v : List ℕ} (hv : v ≠ []) (b : ℕ) :
    fibToBool (v ++ [b]) = fibToBool v ++ [decide (b < v.getLast hv)] := by
  induction v with
  | nil => exact (hv rfl).elim
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩
    · simp only [List.nil_append, List.cons_append, fibToBool, List.getLast_singleton]
      by_cases h : b < a
      · simp [h]
      · simp [h]
    · simp only [List.cons_append, fibToBool]
      have hne : c :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlast : (a :: c :: rest').getLast hv = (c :: rest').getLast hne := by simp
      rw [hlast]
      change (if c < a then true else false) :: fibToBool ((c :: rest') ++ [b]) =
        (if c < a then true else false) :: (fibToBool (c :: rest') ++
          [decide (b < (c :: rest').getLast hne)])
      rw [ih hne]

/-- Reconstructs a `p`-Fibonacci word from a nonempty prefix `u` and step bits (`true` decrements
the last entry, `false` appends `p`). -/
def boolToFibFrom (p : ℕ) : List ℕ → List Bool → List ℕ
  | u, [] => u
  | u, b :: bs =>
    match u.getLast? with
    | some last => boolToFibFrom p (u ++ [if b then last - 1 else p]) bs
    | none => boolToFibFrom p [p] bs

private lemma boolToFibFrom_length (p : ℕ) {u : List ℕ} (hu : u ≠ []) (w : List Bool) :
    (boolToFibFrom p u w).length = u.length + w.length := by
  induction w generalizing u with
  | nil => simp [boolToFibFrom]
  | cons b bs ih =>
    simp only [boolToFibFrom, List.getLast?_eq_some_getLast hu]
    rw [ih (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), List.length_append,
      List.length_singleton, List.length_cons]
    omega

private lemma boolToFibFrom_append (p : ℕ) {u : List ℕ} (hu : u ≠ []) (w₁ w₂ : List Bool) :
    boolToFibFrom p u (w₁ ++ w₂) = boolToFibFrom p (boolToFibFrom p u w₁) w₂ := by
  induction w₁ generalizing u with
  | nil => simp [boolToFibFrom]
  | cons b bs ih =>
    simp only [List.cons_append, boolToFibFrom, List.getLast?_eq_some_getLast hu]
    exact ih (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

private lemma avoids_true_replicate_iff_no_suffix {p : ℕ} {w : List Bool} (b : Bool) :
    List.AvoidsFactorSet {List.replicate p true} (w ++ [b]) ↔
      List.AvoidsFactorSet {List.replicate p true} w ∧
        (b = true → ¬ (List.replicate p true <:+ (w ++ [true]))) := by
  rw [List.avoidsFactorSet_iff, List.avoidsFactorSet_iff]
  constructor
  · intro h
    refine ⟨fun u hu huv ↦ h u hu (huv.trans (List.prefix_append _ _).isInfix), ?_⟩
    rintro rfl hsuf
    exact h (List.replicate p true) (Set.mem_singleton _) hsuf.isInfix
  · rintro ⟨hw, hlast⟩ u hu hinf
    rcases hu with rfl
    rcases hinf with ⟨l, r, hlr⟩
    rcases r with _ | ⟨c, r'⟩
    · simp only [List.append_nil] at hlr
      have hb_true : b = true := by
        rcases eq_or_ne p 0 with rfl | hp0
        · cases b
          · exfalso
            exact hw (List.replicate 0 true) (Set.mem_singleton _) ⟨[], w, by simp⟩
          · rfl
        · have hrep_ne : List.replicate p true ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have hlast_eq : (l ++ List.replicate p true).getLast? = (w ++ [b]).getLast? :=
            congrArg List.getLast? hlr
          rw [List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_append_of_ne_nil _
            (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hrep_ne,
            List.getLast_replicate, List.getLast?_singleton] at hlast_eq
          simpa using hlast_eq.symm
      subst hb_true
      exact hlast rfl ⟨l, hlr⟩
    · have hrc : ∃ w', w = l ++ List.replicate p true ++ w' := by
        have hdrop := congrArg List.dropLast hlr
        rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (List.cons_ne_nil c r')] at hdrop
        exact ⟨(c :: r').dropLast, hdrop.symm⟩
      rcases hrc with ⟨w', hw'⟩
      exact hw (List.replicate p true) (Set.mem_singleton _) ⟨l, w', hw'.symm⟩

private lemma replicate_true_suffix_iff {p : ℕ} {w : List Bool} (hp : 1 ≤ p) :
    List.replicate p true <:+ (w ++ [true]) ↔
      p = 1 ∨ (1 ≤ p - 1 ∧ List.replicate (p - 1) true <:+ w) := by
  constructor
  · rintro ⟨l, hl⟩
    rcases eq_or_lt_of_le hp with rfl | hp2
    · exact Or.inl rfl
    · right
      refine ⟨by omega, ?_⟩
      have hdrop := congrArg List.dropLast hl
      have hrep_ne : List.replicate p true ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [List.dropLast_append_of_ne_nil hrep_ne, List.dropLast_concat] at hdrop
      have hdl_rep : (List.replicate p true).dropLast = List.replicate (p - 1) true := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        rw [hk, List.replicate_succ', List.dropLast_concat]
        simp
      rw [hdl_rep] at hdrop
      exact ⟨l, hdrop⟩
  · rintro (rfl | ⟨_, ⟨l, hl⟩⟩)
    · exact ⟨w, rfl⟩
    · refine ⟨l, ?_⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [hk] at hl ⊢
      simp only [Nat.succ_sub_one] at hl
      rw [List.replicate_succ', ← List.append_assoc, hl]

private lemma fibWord_no_p_descents {p : ℕ} (hp : 1 ≤ p) {u : List ℕ} (hu : IsFibWord p u)
    (hu_ne : u ≠ []) :
    ¬ (List.replicate p true <:+ (fibToBool u)) ∧
      (∀ d ≤ p, List.replicate d true <:+ (fibToBool u) → d ≤ p - u.getLast hu_ne) := by
  induction u using List.reverseRecOn with
  | nil => exact (hu_ne rfl).elim
  | append_singleton v b ih =>
    rcases v with _ | ⟨a, rest⟩
    · have ha : b = p := hu.head_eq hu_ne
      subst ha
      simp only [List.nil_append, fibToBool, List.getLast_singleton, Nat.sub_self]
      refine ⟨?_, fun d _ hd ↦ ?_⟩
      · intro hsuf
        have hlen := hsuf.length_le
        simp at hlen
        omega
      · have hlen := hd.length_le
        simp at hlen
        omega
    · have hv_ne : a :: rest ≠ [] := List.cons_ne_nil _ _
      have hv := ((IsFibWord.append_singleton_iff hp hv_ne).mp hu).1
      have hstep := ((IsFibWord.append_singleton_iff hp hv_ne).mp hu).2
      obtain ⟨_, hd_v⟩ := ih hv hv_ne
      rw [fibToBool_snoc hv_ne b]
      have hlast_eq : ((a :: rest) ++ [b]).getLast hu_ne = b := List.getLast_concat
      rw [hlast_eq]
      rcases hstep with ⟨ha1, hb_eq⟩ | ⟨ha2, hap, hb_eq | hb_eq⟩
      · have hdec : decide (b < (a :: rest).getLast hv_ne) = false := by
          rw [ha1, hb_eq]; exact decide_eq_false (by omega)
        rw [hdec, hb_eq]
        refine ⟨?_, fun d _ hd ↦ ?_⟩
        · intro hsuf
          rcases hsuf with ⟨l, hl⟩
          have hrep_ne : List.replicate p true ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have hlast_f := congrArg List.getLast? hl
          rw [List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_append_of_ne_nil _
            (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hrep_ne,
            List.getLast_replicate, List.getLast?_singleton] at hlast_f
          simp at hlast_f
        · rcases eq_or_ne d 0 with rfl | hd0
          · omega
          · exfalso
            rcases hd with ⟨l, hl⟩
            have hrep_ne : List.replicate d true ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            have hlast_f := congrArg List.getLast? hl
            rw [List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_append_of_ne_nil _
              (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hrep_ne,
              List.getLast_replicate, List.getLast?_singleton] at hlast_f
            simp at hlast_f
      · rw [hb_eq]
        have hlt : (a :: rest).getLast hv_ne - 1 < (a :: rest).getLast hv_ne := by omega
        have hdec : decide ((a :: rest).getLast hv_ne - 1 < (a :: rest).getLast hv_ne) = true :=
          decide_eq_true hlt
        rw [hdec]
        refine ⟨?_, fun d hdp hd ↦ ?_⟩
        · intro hsuf
          rcases (replicate_true_suffix_iff hp).mp hsuf with rfl | ⟨_, hsuf_prev⟩
          · omega
          · have := hd_v (p - 1) (by omega) hsuf_prev
            omega
        · rcases eq_or_ne d 0 with rfl | hd0
          · omega
          · rcases (replicate_true_suffix_iff (Nat.pos_of_ne_zero hd0)).mp hd with
              rfl | ⟨_, hsuf_prev⟩
            · omega
            · have := hd_v (d - 1) (by omega) hsuf_prev
              omega
      · have hdec : decide (b < (a :: rest).getLast hv_ne) = false :=
          decide_eq_false (by omega)
        rw [hdec, hb_eq]
        refine ⟨?_, fun d _ hd ↦ ?_⟩
        · intro hsuf
          rcases hsuf with ⟨l, hl⟩
          have hrep_ne : List.replicate p true ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have hlast_f := congrArg List.getLast? hl
          rw [List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_append_of_ne_nil _
            (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hrep_ne,
            List.getLast_replicate, List.getLast?_singleton] at hlast_f
          simp at hlast_f
        · rcases eq_or_ne d 0 with rfl | hd0
          · omega
          · rcases hd with ⟨l, hl⟩
            have hrep_ne : List.replicate d true ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            have hlast_f := congrArg List.getLast? hl
            rw [List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_append_of_ne_nil _
              (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast hrep_ne,
              List.getLast_replicate, List.getLast?_singleton] at hlast_f
            simp at hlast_f

private lemma fibToBool_avoids {p : ℕ} (hp : 1 ≤ p) {u : List ℕ} (hu : IsFibWord p u) :
    List.AvoidsFactorSet {List.replicate p true} (fibToBool u) := by
  induction u using List.reverseRecOn with
  | nil =>
    intro z hz ⟨l, r, hlr⟩
    rcases hz with rfl
    have hlen := congrArg List.length hlr
    simp [fibToBool] at hlen
    omega
  | append_singleton v b ih =>
    rcases v with _ | ⟨a, rest⟩
    · simp only [List.nil_append]
      have ha : b = p := hu.head_eq (List.cons_ne_nil _ _)
      subst ha
      simp only [fibToBool]
      intro z hz ⟨l, r, hlr⟩
      rcases hz with rfl
      have hlen := congrArg List.length hlr
      simp at hlen
      omega
    · have hv_ne : a :: rest ≠ [] := List.cons_ne_nil _ _
      have hv := ((IsFibWord.append_singleton_iff hp hv_ne).mp hu).1
      rw [fibToBool_snoc hv_ne b, avoids_true_replicate_iff_no_suffix]
      refine ⟨ih hv, fun hdec hsuf ↦ ?_⟩
      have hno := (fibWord_no_p_descents hp hu (List.append_ne_nil_of_right_ne_nil _
        (List.cons_ne_nil _ _))).1
      rw [fibToBool_snoc hv_ne b, hdec] at hno
      exact hno hsuf

private lemma boolToFibFrom_isFibWord_aux {p : ℕ} (hp : 1 ≤ p) :
    ∀ (w : List Bool) (u : List ℕ) (_hu : IsFibWord p u) (hu_ne : u ≠ []),
      List.AvoidsFactorSet {List.replicate p true} w →
      (∀ d : ℕ, d < p → List.replicate d true <+: w → d ≤ u.getLast hu_ne - 1) →
      IsFibWord p (boolToFibFrom p u w) := by
  intro w
  induction w with
  | nil =>
    intro u hu _ _ _
    exact hu
  | cons b bs ih =>
    intro u hu hu_ne hav hpref
    simp only [boolToFibFrom, List.getLast?_eq_some_getLast hu_ne]
    have hbs_av : List.AvoidsFactorSet {List.replicate p true} bs :=
      hav.of_infix (List.suffix_cons b bs).isInfix
    have hlast_bounds := hu.mem_Icc hp (List.getLast_mem hu_ne)
    cases b
    · have hstep : IsFibStep p (u.getLast hu_ne) p := by
        rcases eq_or_lt_of_le hlast_bounds.1 with h1 | h2
        · exact Or.inl ⟨h1.symm, rfl⟩
        · exact Or.inr ⟨h2, hlast_bounds.2, Or.inr rfl⟩
      have hu'_word : IsFibWord p (u ++ [p]) :=
        (IsFibWord.append_singleton_iff hp hu_ne).mpr ⟨hu, hstep⟩
      have hu'_ne : u ++ [p] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      refine ih (u ++ [p]) hu'_word hu'_ne hbs_av fun d _ _ ↦ ?_
      rw [List.getLast_concat]
      omega
    · have h1_not_zero : ¬ u.getLast hu_ne = 1 := by
        intro h1
        have h1_pref : List.replicate 1 true <+: (true :: bs) := by
          rw [List.replicate_one]; exact ⟨bs, rfl⟩
        rcases eq_or_lt_of_le hp with rfl | hp2
        · exact hav (List.replicate 1 true) (Set.mem_singleton _) ⟨[], bs, rfl⟩
        · have := hpref 1 hp2 h1_pref
          omega
      have hlast_ge2 : 2 ≤ u.getLast hu_ne := by omega
      have hstep : IsFibStep p (u.getLast hu_ne) (u.getLast hu_ne - 1) :=
        Or.inr ⟨hlast_ge2, hlast_bounds.2, Or.inl rfl⟩
      have hu'_word : IsFibWord p (u ++ [u.getLast hu_ne - 1]) :=
        (IsFibWord.append_singleton_iff hp hu_ne).mpr ⟨hu, hstep⟩
      have hu'_ne : u ++ [u.getLast hu_ne - 1] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      refine ih (u ++ [u.getLast hu_ne - 1]) hu'_word hu'_ne hbs_av fun d _ hd_pref ↦ ?_
      rw [List.getLast_concat]
      have hd1_pref : List.replicate (d + 1) true <+: (true :: bs) := by
        rcases hd_pref with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [List.replicate_succ, List.cons_append, hr]
      have hd1_lt : d + 1 < p := by
        by_contra hge
        have hdp : d + 1 = p := by omega
        rw [hdp] at hd1_pref
        exact hav (List.replicate p true) (Set.mem_singleton _) hd1_pref.isInfix
      have := hpref (d + 1) hd1_lt hd1_pref
      omega

private lemma boolToFibFrom_fibToBool_eq {p : ℕ} (hp : 1 ≤ p) {u : List ℕ}
    (hu : IsFibWord p u) (hu_ne : u ≠ []) :
    boolToFibFrom p [p] (fibToBool u) = u := by
  induction u using List.reverseRecOn with
  | nil => exact (hu_ne rfl).elim
  | append_singleton v b ih =>
    rcases v with _ | ⟨a, rest⟩
    · simp only [List.nil_append] at hu ⊢
      have ha : b = p := hu.head_eq (List.cons_ne_nil _ _)
      subst ha
      simp [fibToBool, boolToFibFrom]
    · have hv_ne : a :: rest ≠ [] := List.cons_ne_nil _ _
      have hv := ((IsFibWord.append_singleton_iff hp hv_ne).mp hu).1
      have hstep := ((IsFibWord.append_singleton_iff hp hv_ne).mp hu).2
      rw [fibToBool_snoc hv_ne b,
        boolToFibFrom_append p (List.cons_ne_nil p []),
        ih hv hv_ne]
      simp only [boolToFibFrom, List.getLast?_eq_some_getLast hv_ne]
      rcases hstep with ⟨ha1, hb_eq⟩ | ⟨ha2, _, hb_eq | hb_eq⟩
      · have hdec : decide (b < (a :: rest).getLast hv_ne) = false := by
          rw [ha1, hb_eq]; exact decide_eq_false (by omega)
        rw [hdec]
        simp [hb_eq]
      · have hlt : (a :: rest).getLast hv_ne - 1 < (a :: rest).getLast hv_ne := by omega
        have hdec : decide (b < (a :: rest).getLast hv_ne) = true := by
          rw [hb_eq]; exact decide_eq_true hlt
        rw [hdec]
        simp [hb_eq]
      · have hdec : decide (b < (a :: rest).getLast hv_ne) = false := by
          rw [hb_eq]; exact decide_eq_false (by omega)
        rw [hdec]
        simp [hb_eq]

private lemma fibToBool_boolToFibFrom {p : ℕ} (hp : 1 ≤ p) :
    ∀ (w : List Bool) (u : List ℕ) (_hu : IsFibWord p u) (hu_ne : u ≠ []),
      List.AvoidsFactorSet {List.replicate p true} w →
      (∀ d : ℕ, d < p → List.replicate d true <+: w → d ≤ u.getLast hu_ne - 1) →
      fibToBool (boolToFibFrom p u w) = fibToBool u ++ w := by
  intro w
  induction w with
  | nil =>
    intro u _ _ _ _
    simp [boolToFibFrom]
  | cons b bs ih =>
    intro u hu hu_ne hav hpref
    simp only [boolToFibFrom, List.getLast?_eq_some_getLast hu_ne]
    have hbs_av : List.AvoidsFactorSet {List.replicate p true} bs :=
      hav.of_infix (List.suffix_cons b bs).isInfix
    have hlast_bounds := hu.mem_Icc hp (List.getLast_mem hu_ne)
    cases b
    · have hstep : IsFibStep p (u.getLast hu_ne) p := by
        rcases eq_or_lt_of_le hlast_bounds.1 with h1 | h2
        · exact Or.inl ⟨h1.symm, rfl⟩
        · exact Or.inr ⟨h2, hlast_bounds.2, Or.inr rfl⟩
      have hu'_word : IsFibWord p (u ++ [p]) :=
        (IsFibWord.append_singleton_iff hp hu_ne).mpr ⟨hu, hstep⟩
      have hu'_ne : u ++ [p] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have ih_res := ih (u ++ [p]) hu'_word hu'_ne hbs_av (by
        intro d _ _
        rw [List.getLast_concat]
        omega)
      change fibToBool (boolToFibFrom p (u ++ [p]) bs) = fibToBool u ++ false :: bs
      rw [ih_res, fibToBool_snoc hu_ne p]
      have hdec : decide (p < u.getLast hu_ne) = false := decide_eq_false (by omega)
      rw [hdec]
      simp
    · have h1_not_zero : ¬ u.getLast hu_ne = 1 := by
        intro h1
        have h1_pref : List.replicate 1 true <+: (true :: bs) := by
          rw [List.replicate_one]; exact ⟨bs, rfl⟩
        rcases eq_or_lt_of_le hp with rfl | hp2
        · exact hav (List.replicate 1 true) (Set.mem_singleton _) ⟨[], bs, rfl⟩
        · have := hpref 1 hp2 h1_pref
          omega
      have hlast_ge2 : 2 ≤ u.getLast hu_ne := by omega
      have hstep : IsFibStep p (u.getLast hu_ne) (u.getLast hu_ne - 1) :=
        Or.inr ⟨hlast_ge2, hlast_bounds.2, Or.inl rfl⟩
      have hu'_word : IsFibWord p (u ++ [u.getLast hu_ne - 1]) :=
        (IsFibWord.append_singleton_iff hp hu_ne).mpr ⟨hu, hstep⟩
      have hu'_ne : u ++ [u.getLast hu_ne - 1] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have ih_res := ih (u ++ [u.getLast hu_ne - 1]) hu'_word hu'_ne hbs_av (by
        intro d hd_lt hd_pref
        rw [List.getLast_concat]
        have hd1_pref : List.replicate (d + 1) true <+: (true :: bs) := by
          rcases hd_pref with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          rw [List.replicate_succ, List.cons_append, hr]
        have hd1_lt : d + 1 < p := by
          by_contra hge
          have hdp : d + 1 = p := by omega
          rw [hdp] at hd1_pref
          exact hav (List.replicate p true) (Set.mem_singleton _) hd1_pref.isInfix
        have := hpref (d + 1) hd1_lt hd1_pref
        omega)
      change fibToBool (boolToFibFrom p (u ++ [u.getLast hu_ne - 1]) bs) =
        fibToBool u ++ true :: bs
      rw [ih_res, fibToBool_snoc hu_ne (u.getLast hu_ne - 1)]
      have hdec : decide (u.getLast hu_ne - 1 < u.getLast hu_ne) = true :=
        decide_eq_true (by omega)
      rw [hdec]
      simp

/-- Bijection between `p`-Fibonacci words of length `n` (`n ≥ 1`, `p ≥ 1`) and binary words of
length `n - 1` avoiding `p` consecutive `true` (`1`) symbols. -/
def fibWordsBinaryAvoidEquiv {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    { u : List ℕ // IsFibWord p u ∧ u.length = n } ≃
      { w : List Bool // List.AvoidsFactorSet {List.replicate p true} w ∧ w.length = n - 1 } where
  toFun u := ⟨fibToBool u.1, by
    refine ⟨fibToBool_avoids hp u.2.1, ?_⟩
    rcases u with ⟨u, _, hlen⟩
    rcases u with _ | ⟨a, rest⟩
    · simp at hlen; omega
    · simp only [List.length_cons] at hlen
      rw [fibToBool_length_cons]
      omega⟩
  invFun w := ⟨boolToFibFrom p [p] w.1, by
    refine ⟨boolToFibFrom_isFibWord_aux hp w.1 [p] (isFibWord_singleton p)
      (List.cons_ne_nil _ _) w.2.1 ?_, ?_⟩
    · intro d _ _
      rw [List.getLast_singleton]
      omega
    · rw [boolToFibFrom_length p (List.cons_ne_nil _ _), List.length_singleton, w.2.2]
      omega⟩
  left_inv u := by
    ext1
    have hu_ne : u.1 ≠ [] := by intro h; have := u.2.2; rw [h] at this; simp at this; omega
    exact boolToFibFrom_fibToBool_eq hp u.2.1 hu_ne
  right_inv w := by
    ext1
    have hw := fibToBool_boolToFibFrom hp w.1 [p] (isFibWord_singleton p)
      (List.cons_ne_nil _ _) w.2.1 (by intro d _ _; rw [List.getLast_singleton]; omega)
    simpa [fibToBool] using hw

/-- Finset-subtype alias for `fibWordsBinaryAvoidEquiv`. -/
def fibWordsOfLenBinaryEquiv {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibWordsOfLen p n ≃ binaryWordsAvoiding p (n - 1) :=
  (Equiv.subtypeEquivRight (fun _ ↦ mem_fibWordsOfLen)).trans
    ((fibWordsBinaryAvoidEquiv hp hn).trans
      (Equiv.subtypeEquivRight (fun _ ↦ mem_binaryWordsAvoiding.symm)))

/-- Enumeration of binary words of length `m` avoiding `p` consecutive `1`'s (`true`):
`(binaryWordsAvoiding p m).card = genFibNat p (m + 2)`. -/
theorem card_binaryWordsAvoiding_eq_genFibNat {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (binaryWordsAvoiding p m).card = genFibNat p (m + 2) := by
  have heq := Fintype.card_congr (fibWordsOfLenBinaryEquiv hp (by omega : 1 ≤ m + 1))
  simp only [Fintype.card_coe, Nat.add_sub_cancel] at heq
  rw [← heq, card_fibWordsOfLen_eq_genFibNat hp (m + 1)]

/-- Benchmark example: `[3, 2, 3, 2, 3]` maps to `[true, false, true, false]` (`1010`). -/
theorem fibWordsBinaryAvoid_example :
    (fibWordsBinaryAvoidEquiv (p := 3) (n := 5) (by omega) (by omega)
      ⟨[3, 2, 3, 2, 3], by decide⟩).1 = [true, false, true, false] := by
  rfl

/-- Counterexample showing that `[false, false, false]` avoids `[true, true, true]`, while no
`3`-Fibonacci word of length `4` has three consecutive strict descents. -/
theorem avoidsFactorSet_replicate_three_false :
    List.AvoidsFactorSet {List.replicate 3 true} [false, false, false] := by
  rw [avoidsFactorSet_replicate_iff]
  decide

/-- No `3`-Fibonacci word of length `4` has all adjacent steps strictly decreasing. -/
theorem no_fibWord_three_consecutive_descents :
    ¬ ∃ u ∈ fibWordsOfLen 3 4, ∀ k (hk : k + 1 < u.length), u[k + 1] < u[k] := by
  rintro ⟨u, hu, hdec⟩
  rw [fibWordsOfLen_three_four_eq] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hdec 2 (by simp)) (by decide)
  · exact absurd (hdec 1 (by simp)) (by decide)
  · exact absurd (hdec 1 (by simp)) (by decide)
  · exact absurd (hdec 0 (by simp)) (by decide)
  · exact absurd (hdec 0 (by simp)) (by decide)
  · exact absurd (hdec 0 (by simp)) (by decide)
  · exact absurd (hdec 0 (by simp)) (by decide)

end BinaryAvoidance

section AreaCompositions

/-- The value `(p + i) * (p - i + 1) / 2` representing the sum of a maximal decreasing block
`[p, p - 1, ..., i]` in a `p`-Fibonacci word. -/
def fibPartVal (p i : ℕ) : ℕ :=
  (p + i) * (p - i + 1) / 2

/-- Definitional unfolding of `fibPartVal p i`. -/
lemma fibPartVal_def (p i : ℕ) : fibPartVal p i = (p + i) * (p - i + 1) / 2 :=
  rfl

/-- Twice `fibPartVal p i` equals `(p + i) * (p - i + 1)` whenever `i ≤ p`. -/
lemma two_mul_fibPartVal {p i : ℕ} (hip : i ≤ p) :
    2 * fibPartVal p i = (p + i) * (p - i + 1) := by
  rw [fibPartVal_def]
  have heven : 2 ∣ (p + i) * (p - i + 1) := by
    have hpar : (p + i) % 2 = 0 ∨ (p - i + 1) % 2 = 0 := by omega
    rcases hpar with h1 | h2
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _
  exact Nat.mul_div_cancel' heven

/-- The sum `∑ k ∈ Finset.Icc i p, k` equals `fibPartVal p i` for `1 ≤ i ≤ p`. -/
lemma sum_Icc_eq_fibPartVal {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    (∑ k ∈ Finset.Icc i p, k) = fibPartVal p i := by
  have hsum : 2 * (∑ k ∈ Finset.Icc i p, k) = (p + i) * (p - i + 1) := by
    have href : (∑ k ∈ Finset.Icc i p, k) = ∑ k ∈ Finset.Icc i p, (p + i - k) := by
      refine Finset.sum_nbij' (fun k ↦ p + i - k) (fun k ↦ p + i - k)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
        (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega)
        (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega)
    have hadd : (∑ k ∈ Finset.Icc i p, k) + ∑ k ∈ Finset.Icc i p, (p + i - k) =
        ∑ k ∈ Finset.Icc i p, (p + i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_icc := Finset.mem_Icc.mp hk
      omega
    calc 2 * ∑ k ∈ Finset.Icc i p, k
        = (∑ k ∈ Finset.Icc i p, k) + ∑ k ∈ Finset.Icc i p, k := two_mul _
      _ = (∑ k ∈ Finset.Icc i p, k) + ∑ k ∈ Finset.Icc i p, (p + i - k) := by rw [href]
      _ = ∑ k ∈ Finset.Icc i p, (p + i) := hadd
      _ = (p + i) * (p - i + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
          congr 1
          omega
  have h2 := two_mul_fibPartVal hip
  omega

/-- For `1 ≤ i < j ≤ p`, `fibPartVal p j < fibPartVal p i`. -/
lemma fibPartVal_strictAntiOn (p : ℕ) :
    StrictAntiOn (fibPartVal p) (Set.Icc 1 p) := by
  intro i hi j hj hij
  have hi_le : i ≤ p := hi.2
  have hj_le : j ≤ p := hj.2
  have h2i := two_mul_fibPartVal hi_le
  have h2j := two_mul_fibPartVal hj_le
  have hmul : (p + j) * (p - j + 1) < (p + i) * (p - i + 1) := by
    have hdiff : ((p + i : ℤ) * ((p - i + 1 : ℕ) : ℤ)) -
        ((p + j : ℤ) * ((p - j + 1 : ℕ) : ℤ)) =
        ((j : ℤ) - i) * ((j : ℤ) + i - 1) := by
      have hpi : ((p - i + 1 : ℕ) : ℤ) = (p : ℤ) - i + 1 := by omega
      have hpj : ((p - j + 1 : ℕ) : ℤ) = (p : ℤ) - j + 1 := by omega
      rw [hpi, hpj]
      ring
    have hz_pos : (0 : ℤ) < ((j : ℤ) - i) * ((j : ℤ) + i - 1) := by
      have h1 : (0 : ℤ) < (j : ℤ) - i := by omega
      have h2 : (0 : ℤ) < (j : ℤ) + i - 1 := by
        have hi1 := hi.1
        omega
      exact mul_pos h1 h2
    have hz_lt : ((p + j : ℤ) * ((p - j + 1 : ℕ) : ℤ)) <
        ((p + i : ℤ) * ((p - i + 1 : ℕ) : ℤ)) := by omega
    exact_mod_cast hz_lt
  omega

/-- Injectivity of `fibPartVal p` on `Finset.Icc 1 p`. -/
lemma injOn_fibPartVal (p : ℕ) : Set.InjOn (fibPartVal p) (Finset.Icc 1 p) := by
  simpa only [Finset.coe_Icc] using (fibPartVal_strictAntiOn p).injOn

/-- Positive lower bound `0 < fibPartVal p i` for `1 ≤ i ≤ p`. -/
lemma fibPartVal_pos {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) : 0 < fibPartVal p i := by
  have h2 := two_mul_fibPartVal hip
  nlinarith

/-- The finite set `A_p = { (p + i)(p - i + 1) / 2 : 1 ≤ i ≤ p }` of admissible composition
parts for `p`-Fibonacci words. -/
def fibCompositionParts (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).image (fibPartVal p)

@[simp, grind =]
lemma mem_fibCompositionParts {p s : ℕ} :
    s ∈ fibCompositionParts p ↔ ∃ i ∈ Finset.Icc 1 p, fibPartVal p i = s :=
  Finset.mem_image

/-- Every element of `fibCompositionParts p` is positive. -/
lemma pos_of_mem_fibCompositionParts {p s : ℕ} (hs : s ∈ fibCompositionParts p) : 0 < s := by
  rcases mem_fibCompositionParts.mp hs with ⟨i, hi, rfl⟩
  have hi_icc := Finset.mem_Icc.mp hi
  exact fibPartVal_pos hi_icc.1 hi_icc.2

/-- The finite set of `p`-Fibonacci words with total digit sum (area) equal to `n`. -/
def fibWordsOfArea (p n : ℕ) : Finset (List ℕ) :=
  (Finset.range (n + 1)).biUnion fun k ↦ (fibWordsOfLen p k).filter fun u ↦ u.sum = n

/-- Membership characterization for `fibWordsOfArea p n` when `p ≥ 1`. -/
@[simp, grind =]
lemma mem_fibWordsOfArea {p n : ℕ} (hp : 1 ≤ p) {u : List ℕ} :
    u ∈ fibWordsOfArea p n ↔ IsFibWord p u ∧ u.sum = n := by
  simp only [fibWordsOfArea, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    mem_fibWordsOfLen]
  constructor
  · rintro ⟨k, _, ⟨hu, _⟩, hsum⟩
    exact ⟨hu, hsum⟩
  · rintro ⟨hu, hsum⟩
    have hlen_le : u.length ≤ u.sum :=
      List.length_le_sum_of_one_le u fun c hc ↦ hu.pos_of_mem hp hc
    refine ⟨u.length, by omega, ⟨hu, rfl⟩, hsum⟩

/-- The maximal decreasing block `[p, p - 1, ..., i]` of a `p`-Fibonacci word ending at `i`. -/
def fibBlock (p i : ℕ) : List ℕ :=
  (List.range (p + 1 - i)).map fun k ↦ p - k

private lemma fibBlock_ne_nil {p i : ℕ} (hip : i ≤ p) : fibBlock p i ≠ [] := by
  simp only [fibBlock, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
  omega

private lemma fibBlock_head {p i : ℕ} (hip : i ≤ p) :
    (fibBlock p i).head (fibBlock_ne_nil hip) = p := by
  have hsub : p + 1 - i = (p - i) + 1 := by omega
  simp [fibBlock, hsub, List.range_succ_eq_map]

private lemma fibBlock_isChain {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    (fibBlock p i).IsChain (IsFibStep p) := by
  rw [List.isChain_iff_getElem]
  intro k hk
  simp only [fibBlock, List.length_map, List.length_range] at hk
  simp only [fibBlock, List.getElem_map, List.getElem_range]
  right
  refine ⟨by omega, by omega, Or.inl rfl⟩

private lemma fibBlock_isFibWord {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    IsFibWord p (fibBlock p i) := by
  have hne := fibBlock_ne_nil hip
  have hhd := fibBlock_head hip
  rcases hblock : fibBlock p i with _ | ⟨a, rest⟩
  · exact (hne hblock).elim
  · refine isFibWord_cons_iff.mpr ⟨?_, ?_⟩
    · simp only [hblock, List.head_cons] at hhd
      exact hhd
    · rw [← hblock]
      exact fibBlock_isChain hi1 hip

private lemma fibBlock_tail_lt {p i : ℕ} (hip : i ≤ p) :
    ∀ x ∈ (fibBlock p i).tail, x ≠ p := by
  have hsub : p + 1 - i = (p - i) + 1 := by omega
  simp only [fibBlock, hsub, List.range_succ_eq_map, List.map_cons, Nat.sub_zero, List.tail_cons,
    List.mem_map, List.mem_range]
  rintro x ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  omega

lemma fibBlock_sum {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    (fibBlock p i).sum = fibPartVal p i := by
  rw [← sum_Icc_eq_fibPartVal hi1 hip]
  have haux : ∀ m, m ≤ p →
      ((List.range m).map (fun k ↦ p - k)).sum = ∑ k ∈ Finset.range m, (p - k) := by
    intro m _
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih (by omega), Finset.sum_range_succ]
  rw [fibBlock, haux (p + 1 - i) (by omega)]
  refine Finset.sum_nbij' (fun k ↦ p - k) (fun x ↦ p - x)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega)
    (fun _ _ ↦ rfl)

/-- Recovers the unique terminal height `i ∈ [1, p]` whose block sum `fibPartVal p i` equals `s`. -/
def findBlockIdx (p s : ℕ) : ℕ :=
  ((Finset.Icc 1 p).filter fun i ↦ fibPartVal p i = s).fold max 0 id

private lemma findBlockIdx_spec {p s : ℕ} (hs : s ∈ fibCompositionParts p) :
    findBlockIdx p s ∈ Finset.Icc 1 p ∧ fibPartVal p (findBlockIdx p s) = s ∧
      ∀ i ∈ Finset.Icc 1 p, fibPartVal p i = s → findBlockIdx p s = i := by
  rcases mem_fibCompositionParts.mp hs with ⟨i, hi, his⟩
  have hfilt : (Finset.Icc 1 p).filter (fun j ↦ fibPartVal p j = s) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hjs⟩
      exact injOn_fibPartVal p hj hi (hjs.trans his.symm)
    · rintro rfl
      exact ⟨hi, his⟩
  have hval : findBlockIdx p s = i := by
    simp [findBlockIdx, hfilt]
  rw [hval]
  refine ⟨hi, his, fun j hj hjs ↦ injOn_fibPartVal p hi hj (his.trans hjs.symm)⟩

/-- Maps an admissible composition part `s ∈ A_p` to its corresponding decreasing block
`[p, p - 1, ..., i]` of sum `s`. -/
def partToFibBlock (p s : ℕ) : List ℕ :=
  fibBlock p (findBlockIdx p s)

private lemma partToFibBlock_sum {p s : ℕ} (hs : s ∈ fibCompositionParts p) :
    (partToFibBlock p s).sum = s := by
  obtain ⟨hi, his, _⟩ := findBlockIdx_spec hs
  have hi_icc := Finset.mem_Icc.mp hi
  rw [partToFibBlock, fibBlock_sum hi_icc.1 hi_icc.2, his]

private lemma partToFibBlock_mem_bounds {p s : ℕ} (hs : s ∈ fibCompositionParts p) :
    ∃ i ∈ Finset.Icc 1 p, fibPartVal p i = s ∧ partToFibBlock p s = fibBlock p i := by
  obtain ⟨hi, his, _⟩ := findBlockIdx_spec hs
  exact ⟨findBlockIdx p s, hi, his, rfl⟩

/-- Splits a word `u` into subwords right before each occurrence of `p` after the first entry. -/
def splitFibBlocks (p : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | a :: rest =>
    match splitFibBlocks p rest with
    | [] => [[a]]
    | b :: bs =>
      if rest.head? = some p then [a] :: b :: bs
      else (a :: b) :: bs

lemma splitFibBlocks_flatten (p : ℕ) (u : List ℕ) :
    (splitFibBlocks p u).flatten = u := by
  induction u with
  | nil => simp [splitFibBlocks]
  | cons a rest ih =>
    simp only [splitFibBlocks]
    rcases hsp : splitFibBlocks p rest with _ | ⟨b, bs⟩
    · rw [hsp] at ih
      simp only [List.flatten_nil] at ih
      subst ih
      simp
    · rw [hsp] at ih
      by_cases hhead : rest.head? = some p
      · simp [hhead, ih]
      · simp only [hhead, ↓reduceIte, List.flatten_cons, List.cons_append]
        simpa using ih

lemma splitFibBlocks_sum_eq (p : ℕ) (u : List ℕ) :
    ((splitFibBlocks p u).map List.sum).sum = u.sum := by
  rw [← List.sum_flatten, splitFibBlocks_flatten]

private lemma splitFibBlocks_cons_head_ne {p a : ℕ} {rest : List ℕ}
    (hne : rest ≠ []) (hhead : rest.head hne ≠ p) :
    ∃ b bs, splitFibBlocks p rest = b :: bs ∧
      splitFibBlocks p (a :: rest) = (a :: b) :: bs := by
  rcases hsp : splitFibBlocks p rest with _ | ⟨b, bs⟩
  · exfalso
    have hfl := splitFibBlocks_flatten p rest
    rw [hsp, List.flatten_nil] at hfl
    exact hne hfl.symm
  · refine ⟨b, bs, rfl, ?_⟩
    simp only [splitFibBlocks, hsp]
    have h? : rest.head? ≠ some p := by
      rw [List.head?_eq_some_head hne]
      simpa using hhead
    rw [ite_eq_right_iff.mpr (fun h ↦ (h? h).elim)]

private lemma splitFibBlocks_cons_head_eq {p a : ℕ} {rest : List ℕ}
    (hne : rest ≠ []) (hhead : rest.head hne = p) :
    splitFibBlocks p (a :: rest) = [a] :: splitFibBlocks p rest := by
  rcases hsp : splitFibBlocks p rest with _ | ⟨b, bs⟩
  · exfalso
    have hfl := splitFibBlocks_flatten p rest
    rw [hsp, List.flatten_nil] at hfl
    exact hne hfl.symm
  · simp only [splitFibBlocks, hsp]
    have h? : rest.head? = some p := by
      rw [List.head?_eq_some_head hne, hhead]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h?).elim)]

private def fibDescBlock (j i : ℕ) : List ℕ :=
  (List.range (j + 1 - i)).map fun k ↦ j - k

private lemma fibDescBlock_cons {j i : ℕ} (hij : i < j) :
    j :: fibDescBlock (j - 1) i = fibDescBlock j i := by
  have hsub : j + 1 - i = (j - 1 + 1 - i) + 1 := by omega
  simp only [fibDescBlock, hsub, List.range_succ_eq_map, List.map_cons, Nat.sub_zero]
  congr 1
  simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  omega

private lemma fibDescBlock_singleton (j : ℕ) : [j] = fibDescBlock j j := by
  simp [fibDescBlock]

private lemma splitFibBlocks_chain_spec {p : ℕ} :
    ∀ (u : List ℕ), u.IsChain (IsFibStep p) → (∀ x ∈ u, 1 ≤ x ∧ x ≤ p) →
      match splitFibBlocks p u with
      | [] => u = []
      | b :: bs =>
        (∃ (j : ℕ) (_ : j ≤ p) (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ j),
          u.head? = some j ∧ b = fibDescBlock j i) ∧
        (∀ blk ∈ bs, ∃ i ∈ Finset.Icc 1 p, blk = fibBlock p i) := by
  intro u
  induction u with
  | nil =>
    intro _ _
    simp [splitFibBlocks]
  | cons a rest ih =>
    intro hch hmem
    have ha_bounds := hmem a List.mem_cons_self
    have ih' := ih hch.tail (fun x hx ↦ hmem x (List.mem_cons_of_mem a hx))
    rcases rest with _ | ⟨c, rest'⟩
    · simp only [splitFibBlocks]
      exact ⟨⟨a, ha_bounds.2, a, ha_bounds.1, le_rfl, rfl, fibDescBlock_singleton a⟩,
        fun _ h ↦ by simp at h⟩
    · have hstep := (List.isChain_cons_cons.mp hch).1
      rcases hsp : splitFibBlocks p (c :: rest') with _ | ⟨b, bs⟩
      · rw [hsp] at ih'
        simp at ih'
      · rw [hsp] at ih'
        rcases ih' with ⟨⟨j, hj, i, hi1, hij, hhead_c, rfl⟩, hbs⟩
        simp only [List.head?_cons, Option.some.injEq] at hhead_c
        subst hhead_c
        rcases hstep with ⟨ha1, hc_eq⟩ | ⟨ha2, hap, hc_eq | hc_eq⟩
        · have hce : (c :: rest').head (List.cons_ne_nil _ _) = p := by simpa using hc_eq
          rw [splitFibBlocks_cons_head_eq (List.cons_ne_nil _ _) hce, hsp]
          refine ⟨⟨a, ha_bounds.2, a, ha_bounds.1, le_rfl, rfl, fibDescBlock_singleton a⟩, ?_⟩
          intro blk hblk
          rcases List.mem_cons.mp hblk with rfl | hblk_bs
          · have : c = p := hc_eq
            subst this
            exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hij.trans hj⟩, rfl⟩
          · exact hbs blk hblk_bs
        · subst hc_eq
          have hc_ne : a - 1 ≠ p := by omega
          obtain ⟨b', bs', hsp', hcons⟩ :=
            splitFibBlocks_cons_head_ne (a := a) (List.cons_ne_nil _ _) hc_ne
          rw [hsp] at hsp'
          cases hsp'
          rw [hcons]
          have hij_a : i < a := by omega
          refine ⟨⟨a, hap, i, hi1, hij_a.le, rfl, ?_⟩, hbs⟩
          have hcons_eq := fibDescBlock_cons hij_a
          exact hcons_eq.symm.symm
        · have hce : (c :: rest').head (List.cons_ne_nil _ _) = p := by simpa using hc_eq
          rw [splitFibBlocks_cons_head_eq (List.cons_ne_nil _ _) hce, hsp]
          refine ⟨⟨a, ha_bounds.2, a, ha_bounds.1, le_rfl, rfl, fibDescBlock_singleton a⟩, ?_⟩
          intro blk hblk
          rcases List.mem_cons.mp hblk with rfl | hblk_bs
          · have : c = p := hc_eq
            subst this
            exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hij.trans hj⟩, rfl⟩
          · exact hbs blk hblk_bs

lemma splitFibBlocks_of_isFibWord {p : ℕ} (hp : 1 ≤ p) {u : List ℕ}
    (hu : IsFibWord p u) :
    ∀ blk ∈ splitFibBlocks p u, ∃ i ∈ Finset.Icc 1 p, blk = fibBlock p i := by
  rcases hu with rfl | ⟨rest, rfl, hch⟩
  · intro blk hblk
    simp [splitFibBlocks] at hblk
  · have hmem : ∀ x ∈ p :: rest, 1 ≤ x ∧ x ≤ p :=
      fun x hx ↦ (isFibWord_cons_iff.mpr ⟨rfl, hch⟩).mem_Icc hp hx
    have hsp := splitFibBlocks_chain_spec (p :: rest) hch hmem
    rcases hres : splitFibBlocks p (p :: rest) with _ | ⟨b, bs⟩
    · rw [hres] at hsp
      simp at hsp
    · rw [hres] at hsp
      rcases hsp with ⟨⟨j, hj, i, hi1, hij, hhead, rfl⟩, hbs⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      intro blk hblk
      rcases List.mem_cons.mp hblk with rfl | hblk_bs
      · exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hij.trans hj⟩, rfl⟩
      · exact hbs blk hblk_bs

private lemma splitFibBlocks_append_block {p i : ℕ} (hip : i ≤ p) :
    ∀ (rest : List ℕ), (rest = [] ∨ ∃ r', rest = p :: r') →
      splitFibBlocks p (fibBlock p i ++ rest) = fibBlock p i :: splitFibBlocks p rest := by
  intro rest hrest
  have hh := fibBlock_head hip
  have hsub : fibBlock p i = p :: (fibBlock p i).tail := by
    rcases hbl : fibBlock p i with _ | ⟨a, tl⟩
    · exact ((fibBlock_ne_nil hip) hbl).elim
    · simp only [hbl, List.head_cons] at hh
      subst hh
      rfl
  have htail_lt := fibBlock_tail_lt hip
  suffices hgen : ∀ (l : List ℕ) (hl : l ≠ []), (∀ x ∈ l, x ≠ p) →
      (rest = [] ∨ ∃ r', rest = p :: r') →
      splitFibBlocks p (l ++ rest) = l :: splitFibBlocks p rest by
    rcases htl : (fibBlock p i).tail with _ | ⟨c, tl'⟩
    · rw [hsub, htl, List.singleton_append]
      rcases hrest with rfl | ⟨r', rfl⟩
      · simp [splitFibBlocks]
      · exact splitFibBlocks_cons_head_eq (List.cons_ne_nil _ _) rfl
    · have hne_tl : (fibBlock p i).tail ≠ [] := by rw [htl]; exact List.cons_ne_nil _ _
      have hspec := hgen (fibBlock p i).tail hne_tl htail_lt hrest
      rw [hsub, List.cons_append]
      have hhead_tl : ((fibBlock p i).tail ++ rest).head? ≠ some p := by
        rw [htl, List.cons_append, List.head?_cons]
        have hc_mem : c ∈ (fibBlock p i).tail := by rw [htl]; exact List.mem_cons_self
        have hc_ne := htail_lt c hc_mem
        simpa using hc_ne
      simp only [splitFibBlocks, hspec]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hhead_tl h).elim)]
  intro l hl hne_p hrest'
  induction l with
  | nil => exact (hl rfl).elim
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · rw [List.singleton_append]
      rcases hrest' with rfl | ⟨r', rfl⟩
      · simp [splitFibBlocks]
      · exact splitFibBlocks_cons_head_eq (List.cons_ne_nil _ _) rfl
    · have hne_xs : y :: ys ≠ [] := List.cons_ne_nil _ _
      have ih_xs := ih hne_xs (fun z hz ↦ hne_p z (List.mem_cons_of_mem x hz))
      rw [List.cons_append]
      simp only [splitFibBlocks, ih_xs]
      have hy_ne : ((y :: ys) ++ rest).head? ≠ some p := by
        rw [List.cons_append, List.head?_cons]
        have hy_mem : y ∈ x :: y :: ys := List.mem_cons_of_mem x List.mem_cons_self
        have := hne_p y hy_mem
        simpa using this
      rw [ite_eq_right_iff.mpr (fun h ↦ (hy_ne h).elim)]

lemma splitFibBlocks_flatMap_partToFibBlock {p : ℕ}
    (bs : List ℕ) (hbs : ∀ s ∈ bs, s ∈ fibCompositionParts p) :
    splitFibBlocks p (bs.flatMap (partToFibBlock p)) = bs.map (partToFibBlock p) := by
  induction bs with
  | nil => simp [splitFibBlocks]
  | cons s rest ih =>
    have hs_mem := hbs s List.mem_cons_self
    have hrest_mem : ∀ t ∈ rest, t ∈ fibCompositionParts p :=
      fun t ht ↦ hbs t (List.mem_cons_of_mem s ht)
    obtain ⟨i, hi, _, hblk⟩ := partToFibBlock_mem_bounds hs_mem
    have hi_icc := Finset.mem_Icc.mp hi
    rw [List.flatMap_cons, List.map_cons, hblk]
    have hrest_head : rest.flatMap (partToFibBlock p) = [] ∨
        ∃ r', rest.flatMap (partToFibBlock p) = p :: r' := by
      rcases rest with _ | ⟨t, ts⟩
      · exact Or.inl rfl
      · right
        have ht_mem := hrest_mem t List.mem_cons_self
        obtain ⟨j, hj, _, hblk_t⟩ := partToFibBlock_mem_bounds ht_mem
        have hj_icc := Finset.mem_Icc.mp hj
        rw [List.flatMap_cons, hblk_t]
        have hh := fibBlock_head hj_icc.2
        rcases hjb : fibBlock p j with _ | ⟨a, rest_j⟩
        · exact ((fibBlock_ne_nil hj_icc.2) hjb).elim
        · have ha : a = p := by simpa [hjb] using hh
          rw [ha]
          exact ⟨rest_j ++ ts.flatMap (partToFibBlock p), rfl⟩
    rw [splitFibBlocks_append_block hi_icc.2 _ hrest_head, ih hrest_mem]

lemma isFibWord_flatMap_partToFibBlock {p : ℕ} (hp : 1 ≤ p)
    (bs : List ℕ) (hbs : ∀ s ∈ bs, s ∈ fibCompositionParts p) :
    IsFibWord p (bs.flatMap (partToFibBlock p)) := by
  induction bs with
  | nil => simp
  | cons s rest ih =>
    have hs_mem := hbs s List.mem_cons_self
    have hrest_mem : ∀ t ∈ rest, t ∈ fibCompositionParts p :=
      fun t ht ↦ hbs t (List.mem_cons_of_mem s ht)
    obtain ⟨i, hi, _, hblk⟩ := partToFibBlock_mem_bounds hs_mem
    have hi_icc := Finset.mem_Icc.mp hi
    rw [List.flatMap_cons, hblk]
    have hword_i := fibBlock_isFibWord hi_icc.1 hi_icc.2
    have hword_rest := ih hrest_mem
    rcases hrest_nil : rest.flatMap (partToFibBlock p) with _ | ⟨a, tl⟩
    · simpa using hword_i
    · rw [hrest_nil] at hword_rest
      have ha : a = p := (isFibWord_cons_iff.mp hword_rest).1
      have hne_i := fibBlock_ne_nil hi_icc.2
      have hhd_i := fibBlock_head hi_icc.2
      rcases hbl : fibBlock p i with _ | ⟨y, ytl⟩
      · exact (hne_i hbl).elim
      · have hy : y = p := by simpa [hbl] using hhd_i
        have hword_bl : IsFibWord p (p :: ytl) := by
          rw [hy] at hbl
          exact hbl ▸ hword_i
        have hword_rest' : IsFibWord p (p :: tl) := ha ▸ hword_rest
        change IsFibWord p ((y :: ytl) ++ (a :: tl))
        rw [hy, ha, List.cons_append, isFibWord_cons_iff]
        refine ⟨rfl, ?_⟩
        rw [← List.cons_append]
        have hch_i : (p :: ytl).IsChain (IsFibStep p) := (isFibWord_cons_iff.mp hword_bl).2
        have hch_r : (p :: tl).IsChain (IsFibStep p) := (isFibWord_cons_iff.mp hword_rest').2
        refine hch_i.append hch_r fun u hu v hv ↦ ?_
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hu
        rw [List.head?_cons, Option.mem_some_iff] at hv
        subst hu hv
        have hlast_bounds := hword_bl.mem_Icc hp (List.getLast_mem (List.cons_ne_nil _ _))
        rcases eq_or_lt_of_le hlast_bounds.1 with h1 | h2
        · exact Or.inl ⟨h1.symm, rfl⟩
        · exact Or.inr ⟨h2, hlast_bounds.2, Or.inr rfl⟩

lemma flatMap_partToFibBlock_sum {p : ℕ}
    (bs : List ℕ) (hbs : ∀ s ∈ bs, s ∈ fibCompositionParts p) :
    (bs.flatMap (partToFibBlock p)).sum = bs.sum := by
  induction bs with
  | nil => simp
  | cons s rest ih =>
    have hs := hbs s List.mem_cons_self
    have hr : ∀ t ∈ rest, t ∈ fibCompositionParts p :=
      fun t ht ↦ hbs t (List.mem_cons_of_mem s ht)
    rw [List.flatMap_cons, List.sum_append, List.sum_cons, partToFibBlock_sum hs, ih hr]

/-- Forward map sending an area-`n` `p`-Fibonacci word to the composition of `n` formed by the
sums of its maximal decreasing blocks starting at `p`. -/
def fibWordsToComp {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (u : fibWordsOfArea p n) :
    { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p } :=
  ⟨⟨(splitFibBlocks p u.1).map List.sum,
    fun {s} hs ↦ pos_of_mem_fibCompositionParts (p := p) (s := s) (by
      have hu := (mem_fibWordsOfArea hp).mp u.2
      have hsp := splitFibBlocks_of_isFibWord hp hu.1
      rw [List.mem_map] at hs
      rcases hs with ⟨blk, hblk, rfl⟩
      rcases hsp blk hblk with ⟨i, hi, rfl⟩
      have hi_icc := Finset.mem_Icc.mp hi
      exact mem_fibCompositionParts.mpr ⟨i, hi, (fibBlock_sum hi_icc.1 hi_icc.2).symm⟩),
    (splitFibBlocks_sum_eq p u.1).trans ((mem_fibWordsOfArea hp).mp u.2).2⟩,
  fun s hs ↦ by
    have hu := (mem_fibWordsOfArea hp).mp u.2
    have hsp := splitFibBlocks_of_isFibWord hp hu.1
    rw [List.mem_map] at hs
    rcases hs with ⟨blk, hblk, rfl⟩
    rcases hsp blk hblk with ⟨i, hi, rfl⟩
    have hi_icc := Finset.mem_Icc.mp hi
    exact mem_fibCompositionParts.mpr ⟨i, hi, (fibBlock_sum hi_icc.1 hi_icc.2).symm⟩⟩

/-- Inverse map reconstructing an area-`n` `p`-Fibonacci word from a composition of `n` with parts
in `fibCompositionParts p` by concatenating the corresponding decreasing blocks. -/
def compToFibWords {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (c : { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p }) :
    fibWordsOfArea p n :=
  ⟨c.1.blocks.flatMap (partToFibBlock p),
    (mem_fibWordsOfArea hp).mpr
      ⟨isFibWord_flatMap_partToFibBlock hp c.1.blocks c.2,
       (flatMap_partToFibBlock_sum c.1.blocks c.2).trans c.1.blocks_sum⟩⟩

/-- Bijection between area-`n` `p`-Fibonacci words (`p ≥ 1`) and compositions of `n` with parts in
`fibCompositionParts p`. -/
def fibWordsAreaCompositionEquiv {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fibWordsOfArea p n ≃
      { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p } where
  toFun := fibWordsToComp hp n
  invFun := compToFibWords hp n
  left_inv u := by
    ext1
    have hu := (mem_fibWordsOfArea hp).mp u.2
    have hsp := splitFibBlocks_of_isFibWord hp hu.1
    have hmap_eq : (splitFibBlocks p u.1).map (fun blk ↦ partToFibBlock p blk.sum) =
        splitFibBlocks p u.1 := by
      calc (splitFibBlocks p u.1).map (fun blk ↦ partToFibBlock p blk.sum)
          = (splitFibBlocks p u.1).map id := by
              refine List.map_congr_left fun blk hblk ↦ ?_
              rcases hsp blk hblk with ⟨i, hi, rfl⟩
              have hi_icc := Finset.mem_Icc.mp hi
              have hmem : (fibBlock p i).sum ∈ fibCompositionParts p :=
                mem_fibCompositionParts.mpr ⟨i, hi, (fibBlock_sum hi_icc.1 hi_icc.2).symm⟩
              obtain ⟨j, hj, hj_sum, hblk_j⟩ := partToFibBlock_mem_bounds hmem
              have hij : i = j := injOn_fibPartVal p hi hj
                ((fibBlock_sum hi_icc.1 hi_icc.2).symm.trans hj_sum.symm)
              rw [hblk_j, hij]; rfl
        _ = splitFibBlocks p u.1 := List.map_id _
    change (List.map List.sum (splitFibBlocks p u.1)).flatMap (partToFibBlock p) = u.1
    rw [List.flatMap_map, List.flatMap_def, hmap_eq, splitFibBlocks_flatten]
  right_inv c := by
    refine Subtype.ext (Composition.ext ?_)
    change (splitFibBlocks p (c.1.blocks.flatMap (partToFibBlock p))).map List.sum = c.1.blocks
    rw [splitFibBlocks_flatMap_partToFibBlock c.1.blocks c.2, List.map_map]
    calc c.1.blocks.map (List.sum ∘ partToFibBlock p)
        = c.1.blocks.map id := by
            refine List.map_congr_left fun s hs ↦ ?_
            exact partToFibBlock_sum (c.2 s hs)
      _ = c.1.blocks := List.map_id _

@[simp]
lemma fibWordsAreaCompositionEquiv_apply_blocks {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (u : fibWordsOfArea p n) :
    ((fibWordsAreaCompositionEquiv hp n u).1 : Composition n).blocks =
      (splitFibBlocks p u.1).map List.sum :=
  rfl

@[simp]
lemma fibWordsAreaCompositionEquiv_symm_apply_val {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (c : { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p }) :
    (((fibWordsAreaCompositionEquiv hp n).symm c).1 : List ℕ) =
      c.1.blocks.flatMap (partToFibBlock p) :=
  rfl

/-- Benchmark forward example (`p = 3, n = 11`): `[3, 2, 3, 2, 1]` is an area-`11` `3`-Fibonacci
word and decomposes into blocks `[3, 2]` and `[3, 2, 1]`, giving composition parts `[5, 6]`. -/
theorem fibWordsAreaComposition_example_forward :
    ∃ u : fibWordsOfArea 3 11,
      u.1 = [3, 2, 3, 2, 1] ∧
        (fibWordsAreaCompositionEquiv (p := 3) (by omega) 11 u).1.blocks = [5, 6] := by
  have hblocks : (splitFibBlocks 3 [3, 2, 3, 2, 1]).map List.sum = [5, 6] := by
    decide
  refine ⟨⟨[3, 2, 3, 2, 1], ?_⟩, rfl, ?_⟩
  · rw [mem_fibWordsOfArea (by omega)]
    refine ⟨Or.inr ⟨[2, 3, 2, 1], rfl, ?_⟩, rfl⟩
    rw [List.isChain_cons_cons]
    refine ⟨Or.inr ⟨by omega, by omega, Or.inl rfl⟩, ?_⟩
    rw [List.isChain_cons_cons]
    refine ⟨Or.inr ⟨by omega, by omega, Or.inr rfl⟩, ?_⟩
    rw [List.isChain_cons_cons]
    refine ⟨Or.inr ⟨by omega, by omega, Or.inl rfl⟩, ?_⟩
    rw [List.isChain_cons_cons]
    exact ⟨Or.inr ⟨by omega, by omega, Or.inl rfl⟩, List.isChain_singleton 1⟩
  · rw [fibWordsAreaCompositionEquiv_apply_blocks]
    exact hblocks

/-- Benchmark inverse example (`p = 3, n = 11`): the composition `[6, 5]` with parts in `A_3`
reconstructs `[3, 2, 1, 3, 2]`. -/
theorem fibWordsAreaComposition_example_backward :
    ((fibWordsAreaCompositionEquiv (p := 3) (by omega) 11).symm
      ⟨⟨[6, 5],
        fun {i} hi ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega,
        rfl⟩,
        by decide⟩).1 = [3, 2, 1, 3, 2] := by
  rw [fibWordsAreaCompositionEquiv_symm_apply_val]
  decide

end AreaCompositions

end Papers.arxiv_2411_17812
