module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15599.Lazy

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Ring

/-!
# Thue–Morse Words and `Lazy` Cost

Formalization of Section 4.2 of Philip Whittington, *"Online String Attractors"*
(`arXiv:2407.15599`), covering the Thue–Morse morphism `ψ`, finite Thue–Morse words `G_m`, the
infinite Thue–Morse sequence `G_∞`, Lemma `lemma:tmfirstapp` (first occurrences under `ψ`), and
Theorem `theorem:tmcost` (exact cost `2 * m - 2` of `Lazy` on `G_m` for `m ≥ 3`).

## Main definitions

* `tmMorph`: the Thue–Morse morphism `ψ(a) = ab`, `ψ(b) = ba` (with `a = false`, `b = true`).
* `thueMorseWord`: the `m`-th Thue–Morse word `G_m` of length `2 ^ m`.
* `thueMorseSeq`: the infinite Thue–Morse sequence `G_∞ : ℕ → Bool`.
* `thueMorseSubword`: the length-`l` substring of `G_∞` starting at 0-based position `x`.

## Main results

* `tmMorph_first_occurrence` (**Lemma `lemma:tmfirstapp`**, `main.tex:443-461`): for any
  non-constant substring `w` whose first appearance in `G_∞` is at 0-based position `x`, `ψ(w)`
  appears for the first time at 0-based position `2 * x` (1-based `2 * x₁ - 1`).
* `card_lazyStringAttractor_thueMorseWord` (**Theorem `theorem:tmcost`**, `main.tex:486-508`): for
  every `m ≥ 3`, `Lazy` produces exactly `2 * m - 2` markings on `G_m`.
-/

namespace Papers.arxiv_2407_15599

public section

section ThueMorseDefs

/-- The Thue–Morse morphism `ψ(a) = ab`, `ψ(b) = ba` (`false` = `a`, `true` = `b`,
`main.tex:434`). -/
@[expose] def tmMorph (w : List Bool) : List Bool :=
  w.flatMap (fun c ↦ [c, !c])

/-- The `m`-th Thue–Morse word `G_m`, defined recursively by `G_0 = a` and
`G_{m+1} = G_m ++ G_m.map (!·)` (`main.tex:433`). -/
@[expose] def thueMorseWord : ℕ → List Bool
  | 0 => [false]
  | m + 1 => thueMorseWord m ++ (thueMorseWord m).map (!·)

/-- The infinite Thue–Morse sequence `G_∞ : ℕ → Bool` (`main.tex:436`), equal to the parity of
the popcount of `n`. -/
@[expose] def thueMorseSeq (n : ℕ) : Bool :=
  if n = 0 then false
  else if n % 2 = 0 then thueMorseSeq (n / 2)
  else !(thueMorseSeq (n / 2))

/-- The length-`l` substring of `G_∞` starting at 0-based index `x`. -/
@[expose] def thueMorseSubword (x l : ℕ) : List Bool :=
  List.ofFn (fun i : Fin l ↦ thueMorseSeq (x + i.1))

@[simp] theorem tmMorph_nil : tmMorph [] = [] := rfl

theorem tmMorph_cons (c : Bool) (w : List Bool) :
    tmMorph (c :: w) = c :: (!c) :: tmMorph w := rfl

theorem tmMorph_append (u v : List Bool) : tmMorph (u ++ v) = tmMorph u ++ tmMorph v :=
  List.flatMap_append

@[simp] theorem tmMorph_length (w : List Bool) : (tmMorph w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [tmMorph_cons, ih]; omega

theorem tmMorph_map_not (w : List Bool) : tmMorph (w.map (!·)) = (tmMorph w).map (!·) := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [tmMorph_cons, ih]

theorem tmMorph_injective : Function.Injective tmMorph := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp [tmMorph_cons] at h
  | cons a u ih =>
    cases v with
    | nil => simp [tmMorph_cons] at h
    | cons b v =>
      simp only [tmMorph_cons, List.cons.injEq] at h
      rw [h.1, ih h.2.2]

theorem tmMorph_getElem_even (w : List Bool) {k : ℕ} (hk : k < w.length) :
    (tmMorph w)[2 * k]'(by rw [tmMorph_length]; omega) = w[k] := by
  induction w generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons c w ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < w.length := by simpa using hk
      have hidx : 2 * (k + 1) = (2 * k) + 2 := by omega
      simpa [tmMorph_cons, hidx] using ih hk'

theorem tmMorph_getElem_odd (w : List Bool) {k : ℕ} (hk : k < w.length) :
    (tmMorph w)[2 * k + 1]'(by rw [tmMorph_length]; omega) = !(w[k]) := by
  induction w generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons c w ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < w.length := by simpa using hk
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      simpa [tmMorph_cons, hidx] using ih hk'

@[simp] theorem thueMorseWord_length (m : ℕ) : (thueMorseWord m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [thueMorseWord, List.length_append, List.length_map, ih, pow_succ]
    omega

theorem tmMorph_thueMorseWord (m : ℕ) : tmMorph (thueMorseWord m) = thueMorseWord (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change tmMorph (thueMorseWord m ++ (thueMorseWord m).map (!·)) =
      thueMorseWord (m + 1) ++ (thueMorseWord (m + 1)).map (!·)
    rw [tmMorph_append, tmMorph_map_not, ih]

theorem thueMorseWord_eq_iterate (m : ℕ) : thueMorseWord m = tmMorph^[m] [false] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih, tmMorph_thueMorseWord]

theorem thueMorseWord_prefix_succ (m : ℕ) : thueMorseWord m <+: thueMorseWord (m + 1) :=
  List.prefix_append (thueMorseWord m) ((thueMorseWord m).map (!·))

theorem thueMorseWord_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    thueMorseWord m <+: thueMorseWord n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (thueMorseWord_prefix_succ _)

theorem thueMorseWord_take_eq_of_le {m n : ℕ} (h : m ≤ n) :
    (thueMorseWord n).take (2 ^ m) = thueMorseWord m := by
  have hpre := thueMorseWord_prefix_of_le h
  rw [← thueMorseWord_length m]
  exact (List.prefix_iff_eq_take.mp hpre).symm

@[simp] theorem thueMorseSeq_zero : thueMorseSeq 0 = false := by
  rw [thueMorseSeq]; rfl

theorem thueMorseSeq_two_mul (n : ℕ) : thueMorseSeq (2 * n) = thueMorseSeq n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [thueMorseSeq]
    have hne : 2 * (n + 1) ≠ 0 := by omega
    have hmod : 2 * (n + 1) % 2 = 0 := by omega
    have hdiv : 2 * (n + 1) / 2 = n + 1 := by omega
    simp only [hne, ↓reduceIte, hmod, hdiv]

theorem thueMorseSeq_two_mul_add_one (n : ℕ) :
    thueMorseSeq (2 * n + 1) = !(thueMorseSeq n) := by
  rw [thueMorseSeq]
  have hne : 2 * n + 1 ≠ 0 := by omega
  have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [hne, ↓reduceIte, hmod, hdiv]

theorem thueMorseSeq_eq_getElem_thueMorseWord {m n : ℕ} (hn : n < 2 ^ m) :
    thueMorseSeq n = (thueMorseWord m)[n]'(by rw [thueMorseWord_length]; exact hn) := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [thueMorseSeq_zero, thueMorseWord]
  | succ m ih =>
    have htm : thueMorseWord (m + 1) = tmMorph (thueMorseWord m) :=
      (tmMorph_thueMorseWord m).symm
    have hq : n / 2 < 2 ^ m := by rw [pow_succ] at hn; omega
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : n = 2 * k := by omega
      have hkt : k < (thueMorseWord m).length := by rw [thueMorseWord_length]; omega
      have hev := tmMorph_getElem_even (thueMorseWord m) hkt
      have hih := ih (show k < 2 ^ m by omega)
      subst hk_eq
      rw [thueMorseSeq_two_mul, hih, ← hev]
      simp only [htm]
    · have hk_eq : n = 2 * k + 1 := by omega
      have hkt : k < (thueMorseWord m).length := by rw [thueMorseWord_length]; omega
      have hodd := tmMorph_getElem_odd (thueMorseWord m) hkt
      have hih := ih (show k < 2 ^ m by omega)
      subst hk_eq
      rw [thueMorseSeq_two_mul_add_one, hih, ← hodd]
      simp only [htm]

@[simp] theorem thueMorseSubword_length (x l : ℕ) : (thueMorseSubword x l).length = l :=
  List.length_ofFn

theorem thueMorseSubword_getElem {x l i : ℕ} (hi : i < l) :
    (thueMorseSubword x l)[i]'(by rw [thueMorseSubword_length]; exact hi) =
      thueMorseSeq (x + i) := by
  simp [thueMorseSubword]

theorem thueMorseSubword_eq_subword {m x l : ℕ} (h : x + l ≤ 2 ^ m) :
    thueMorseSubword x l = subword (thueMorseWord m) x l := by
  refine List.ext_getElem ?_ ?_
  · rw [thueMorseSubword_length, subword_length (by rw [thueMorseWord_length]; exact h)]
  · intro i hi₁ hi₂
    rw [thueMorseSubword_length] at hi₁
    rw [thueMorseSubword_getElem hi₁,
      subword_getElem hi₁ (by rw [thueMorseWord_length]; exact h)]
    exact thueMorseSeq_eq_getElem_thueMorseWord (by omega)

theorem tmMorph_thueMorseSubword (x l : ℕ) :
    tmMorph (thueMorseSubword x l) = thueMorseSubword (2 * x) (2 * l) := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi₁ hi₂
    rw [thueMorseSubword_length] at hi₂
    rw [thueMorseSubword_getElem hi₂]
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hik : i = 2 * k := by omega
      have hkl : k < (thueMorseSubword x l).length := by rw [thueMorseSubword_length]; omega
      subst hik
      rw [tmMorph_getElem_even _ hkl, thueMorseSubword_getElem (by omega),
        show 2 * x + 2 * k = 2 * (x + k) by omega, thueMorseSeq_two_mul]
    · have hik : i = 2 * k + 1 := by omega
      have hkl : k < (thueMorseSubword x l).length := by rw [thueMorseSubword_length]; omega
      subst hik
      rw [tmMorph_getElem_odd _ hkl, thueMorseSubword_getElem (by omega),
        show 2 * x + (2 * k + 1) = 2 * (x + k) + 1 by omega, thueMorseSeq_two_mul_add_one]

end ThueMorseDefs

section FirstAppearance

private theorem exists_adj_ne_of_ne_replicate {w : List Bool}
    (h : ∀ c : Bool, w ≠ List.replicate w.length c) :
    ∃ k, ∃ hk : k + 1 < w.length, w[k]'(by omega) ≠ w[k + 1] := by
  induction w with
  | nil => exact absurd rfl (h false)
  | cons a t ih =>
    cases t with
    | nil => exact absurd rfl (h a)
    | cons b t' =>
      by_cases hab : a ≠ b
      · exact ⟨0, by simp, hab⟩
      · push Not at hab
        have htail : ∀ c : Bool, b :: t' ≠ List.replicate (b :: t').length c := by
          intro c hc
          have hbc : b = c := by
            have := congrArg (fun l ↦ l[0]?) hc
            simpa using this
          have hfull : a :: b :: t' = List.replicate (a :: b :: t').length c := by
            subst hab hbc
            rw [List.length_cons, List.replicate_succ]
            exact congrArg (a :: ·) hc
          exact h c hfull
        obtain ⟨k, hk, hne⟩ := ih htail
        exact ⟨k + 1, by simpa using hk, hne⟩

/-- **Lemma `lemma:tmfirstapp` (`main.tex:443-461`)**: if a non-constant word `w` (not of the
form `a^i` or `b^i`) appears for the first time in `G_∞` at 0-based position `x` (1-based `x + 1`),
then `ψ(w)` appears for the first time in `G_∞` at 0-based position `2 * x` (1-based
`2 * (x + 1) - 1`). -/
theorem tmMorph_first_occurrence {w : List Bool} {x : ℕ}
    (hnonconst : ∀ c : Bool, w ≠ List.replicate w.length c)
    (hocc : thueMorseSubword x w.length = w)
    (hfirst : ∀ y < x, thueMorseSubword y w.length ≠ w) :
    thueMorseSubword (2 * x) (2 * w.length) = tmMorph w ∧
      ∀ y < 2 * x, thueMorseSubword y (2 * w.length) ≠ tmMorph w := by
  refine ⟨by rw [← tmMorph_thueMorseSubword, hocc], fun y hy hyeq ↦ ?_⟩
  obtain ⟨k, hk, hne⟩ := exists_adj_ne_of_ne_replicate hnonconst
  -- `w[k] ≠ w[k + 1]` forces equal adjacent letters in `ψ(w)` at indices `2k + 1` and `2k + 2`.
  have hadj : (tmMorph w)[2 * k + 1]'(by rw [tmMorph_length]; omega) =
      (tmMorph w)[2 * k + 2]'(by rw [tmMorph_length]; omega) := by
    rw [tmMorph_getElem_odd w (by omega)]
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    have hev := tmMorph_getElem_even w hk
    have hget : (tmMorph w)[2 * k + 2]'(by rw [tmMorph_length]; omega) = w[k + 1] := by
      convert hev using 2
    rw [hget]
    cases ha : w[k]'(by omega) <;> cases hb : w[k + 1] <;> simp_all
  have hseq_eq : thueMorseSeq (y + (2 * k + 1)) = thueMorseSeq (y + (2 * k + 2)) := by
    have h1 : (thueMorseSubword y (2 * w.length))[2 * k + 1]'(by
        rw [thueMorseSubword_length]; omega) = thueMorseSeq (y + (2 * k + 1)) :=
      thueMorseSubword_getElem (by omega)
    have h2 : (thueMorseSubword y (2 * w.length))[2 * k + 2]'(by
        rw [thueMorseSubword_length]; omega) = thueMorseSeq (y + (2 * k + 2)) :=
      thueMorseSubword_getElem (by omega)
    rw [← h1, ← h2]
    simp only [hyeq, hadj]
  -- If `y` were odd, `y + (2k + 1)` would be even and `y + (2k + 2)` its successor, impossible!
  rcases Nat.even_or_odd y with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hy_eq : y = 2 * q := by omega
    subst hy_eq
    rw [← tmMorph_thueMorseSubword] at hyeq
    have hw_eq : thueMorseSubword q w.length = w := tmMorph_injective hyeq
    exact hfirst q (by omega) hw_eq
  · have hpair1 : y + (2 * k + 1) = 2 * (q + k + 1) := by omega
    have hpair2 : y + (2 * k + 2) = 2 * (q + k + 1) + 1 := by omega
    rw [hpair1, hpair2, thueMorseSeq_two_mul, thueMorseSeq_two_mul_add_one] at hseq_eq
    cases hc : thueMorseSeq (q + k + 1) <;> simp [hc] at hseq_eq

end FirstAppearance

section ThueMorseLazyCost

/-- Auxiliary bound: if `subword T a (b - a)` already occurs in `T.take a`, then `Lazy` places at
most one mark in the interval `[a, b)`. -/
private theorem card_lazyStringState_sdiff_le_one {α : Type*} [DecidableEq α] (T : List α)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T.length)
    (hprev : subword T a (b - a) <:+: T.take a) :
    ((lazyStringState T b).1 \ (lazyStringState T a).1).card ≤ 1 := by
  have haux : ∀ p₁ p₂,
      p₁ ∈ (lazyStringState T b).1 \ (lazyStringState T a).1 →
      p₂ ∈ (lazyStringState T b).1 \ (lazyStringState T a).1 →
      p₁ < p₂ → False := by
    intro p₁ p₂ hp₁ hp₂ hlt
    have hp₁_b : p₁ ∈ (lazyStringState T b).1 := (Finset.mem_sdiff.mp hp₁).1
    have hp₁_not_a : p₁ ∉ (lazyStringState T a).1 := (Finset.mem_sdiff.mp hp₁).2
    have hp₂_b : p₂ ∈ (lazyStringState T b).1 := (Finset.mem_sdiff.mp hp₂).1
    have hp₁_ge_a : a ≤ p₁ := by
      by_contra hlt_a
      have hfilt := lazyStringState_filter_lt T hab
      rw [← hfilt] at hp₁_not_a
      exact hp₁_not_a (Finset.mem_filter.mpr ⟨hp₁_b, by omega⟩)
    have hp₂_lt_b : p₂ < b := ((lazyStringState_inv T b).1 p₂ hp₂_b).1
    have hp₁_in_p₂ : p₁ ∈ (lazyStringState T p₂).1 := by
      have hfilt := lazyStringState_filter_lt T (m₁ := p₂) (m₂ := b) hp₂_lt_b.le
      rw [← hfilt]
      exact Finset.mem_filter.mpr ⟨hp₁_b, hlt⟩
    have hnov := lazyStringState_mem_novel hp₂_lt_b hp₂_b
    obtain ⟨_, hstart_le, hall_lt, hnot_inf⟩ := hnov
    cases h2 : (lazyStringState T p₂).2 with
    | none =>
      rw [h2] at hall_lt
      have := hall_lt p₁ hp₁_in_p₂
      simp only at this
      omega
    | some j =>
      rw [h2] at hstart_le hall_lt hnot_inf
      simp only at hstart_le hall_lt hnot_inf
      have hj_gt : p₁ < j + 1 := hall_lt p₁ hp₁_in_p₂
      have hsub_in : subword T (j + 1) (p₂ + 1 - (j + 1)) <:+: subword T a (b - a) := by
        have h1 := subword_eq_subword_of_eq (T := T) (i := a) (l := b - a)
          (a := j + 1 - a) (b := p₂ + 1 - (j + 1)) (by omega) (by omega)
        rw [show a + (j + 1 - a) = j + 1 by omega] at h1
        rw [← h1]
        have hocc_sub : IsOccurrence (subword T a (b - a))
            (subword (subword T a (b - a)) (j + 1 - a) (p₂ + 1 - (j + 1))) (j + 1 - a) := by
          rw [isOccurrence_iff]
          refine ⟨?_, ?_⟩
          · rw [subword_length (T := T) (i := a) (l := b - a) (by omega),
              subword_length (by rw [subword_length (by omega)]; omega)]
            omega
          · rw [subword_length (by rw [subword_length (by omega)]; omega)]
        exact hocc_sub.isInfix
      have hinf : subword T (j + 1) (p₂ + 1 - (j + 1)) <:+: T.take p₂ :=
        hsub_in.trans (hprev.trans (List.take_prefix_take_left (by omega)).isInfix)
      exact hnot_inf hinf
  rw [Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact haux p₁ p₂ hp₁ hp₂ hlt
  · exact haux p₂ p₁ hp₂ hp₁ hlt

/-- Auxiliary bound: if `subword T u (v - u)` is nonempty and does not occur in `T.take (v - 1)`,
then `Lazy` must place a mark in `[u, v)`. -/
private theorem exists_mark_in_novel_interval {α : Type*} [DecidableEq α] (T : List α)
    {u v : ℕ} (huv : u < v) (hv : v ≤ T.length)
    (hnov : ¬ (subword T u (v - u) <:+: T.take (v - 1))) :
    ∃ p ∈ (lazyStringState T v).1, u ≤ p ∧ p < v := by
  have hattr : IsStringAttractor (T.take v) (lazyStringState T v).1 := by
    have h1 := isStringAttractor_lazyStringAttractor (T.take v)
    rw [lazyStringAttractor_eq_state, List.length_take, Nat.min_eq_left hv,
      lazyStringState_take T le_rfl] at h1
    exact h1
  let w := subword T u (v - u)
  have hw_len : w.length = v - u := subword_length (by omega)
  have hw_pos : 1 ≤ w.length := by omega
  have hw_inf : w <:+: T.take v := by
    have hocc : IsOccurrence (T.take v) w u := by
      rw [isOccurrence_iff]
      refine ⟨by rw [List.length_take, Nat.min_eq_left hv, hw_len]; omega, ?_⟩
      rw [hw_len, subword_take (by omega)]
    exact hocc.isInfix
  obtain ⟨j, hj, p, hp, hjp, hpj⟩ := (isStringAttractor_iff.mp hattr).2 w hw_pos hw_inf
  obtain ⟨hj_le, hj_sub⟩ := isOccurrence_iff.mp hj
  rw [List.length_take, Nat.min_eq_left hv] at hj_le
  -- `j + w.length` cannot be `≤ v - 1`, otherwise `w <:+: T.take (v - 1)`.
  have hj_eq : j = u := by
    by_contra hne
    have hj_lt : j + w.length ≤ v - 1 := by omega
    have hocc' : IsOccurrence (T.take (v - 1)) w j := by
      rw [isOccurrence_iff]
      refine ⟨by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hj_lt, ?_⟩
      rw [subword_take hj_lt]
      rw [subword_take hj_le] at hj_sub
      exact hj_sub
    exact hnov hocc'.isInfix
  exact ⟨p, hp, by omega, by omega⟩

private theorem thueMorse_base_w1 :
    (∀ c : Bool, thueMorseSubword 15 6 ≠ List.replicate 6 c) ∧
      ∀ y < 15, thueMorseSubword y 6 ≠ thueMorseSubword 15 6 := by
  have h15 : thueMorseSubword 15 6 = subword (thueMorseWord 5) 15 6 :=
    thueMorseSubword_eq_subword (m := 5) (by decide)
  refine ⟨fun c ↦ by rw [h15]; cases c <;> decide, fun y hy ↦ ?_⟩
  rw [h15, thueMorseSubword_eq_subword (m := 5) (by omega)]
  have : ∀ z : Fin 15, subword (thueMorseWord 5) z.1 6 ≠ subword (thueMorseWord 5) 15 6 := by
    decide
  exact this ⟨y, hy⟩

private theorem thueMorse_base_w2 :
    (∀ c : Bool, thueMorseSubword 21 6 ≠ List.replicate 6 c) ∧
      ∀ y < 21, thueMorseSubword y 6 ≠ thueMorseSubword 21 6 := by
  have h21 : thueMorseSubword 21 6 = subword (thueMorseWord 5) 21 6 :=
    thueMorseSubword_eq_subword (m := 5) (by decide)
  refine ⟨fun c ↦ by rw [h21]; cases c <;> decide, fun y hy ↦ ?_⟩
  rw [h21, thueMorseSubword_eq_subword (m := 5) (by omega)]
  have : ∀ z : Fin 21, subword (thueMorseWord 5) z.1 6 ≠ subword (thueMorseWord 5) 21 6 := by
    decide
  exact this ⟨y, hy⟩

private theorem thueMorse_iter_first_occurrence {x l : ℕ}
    (hnonconst : ∀ c : Bool, thueMorseSubword x l ≠ List.replicate l c)
    (hfirst : ∀ y < x, thueMorseSubword y l ≠ thueMorseSubword x l) (i : ℕ) :
    (∀ c : Bool, thueMorseSubword (x * 2 ^ i) (l * 2 ^ i) ≠ List.replicate (l * 2 ^ i) c) ∧
      ∀ y < x * 2 ^ i, thueMorseSubword y (l * 2 ^ i) ≠
        thueMorseSubword (x * 2 ^ i) (l * 2 ^ i) := by
  induction i with
  | zero => simpa using And.intro hnonconst hfirst
  | succ i ih =>
    obtain ⟨hnc, hfi⟩ := ih
    have hnc' : ∀ c : Bool, thueMorseSubword (x * 2 ^ i) (l * 2 ^ i) ≠
        List.replicate (thueMorseSubword (x * 2 ^ i) (l * 2 ^ i)).length c := by
      simpa using hnc
    have hfi' : ∀ y < x * 2 ^ i,
        thueMorseSubword y (thueMorseSubword (x * 2 ^ i) (l * 2 ^ i)).length ≠
          thueMorseSubword (x * 2 ^ i) (l * 2 ^ i) := by
      simpa using hfi
    have hstep := tmMorph_first_occurrence hnc' (by simp) hfi'
    rw [thueMorseSubword_length, tmMorph_thueMorseSubword] at hstep
    have hx : 2 * (x * 2 ^ i) = x * 2 ^ (i + 1) := by ring
    have hl : 2 * (l * 2 ^ i) = l * 2 ^ (i + 1) := by ring
    rw [hx, hl] at hstep
    refine ⟨?_, hstep.2⟩
    intro c hc
    obtain ⟨k, hk, hne⟩ := exists_adj_ne_of_ne_replicate hnc'
    have hlen_sub : (thueMorseSubword (x * 2 ^ i) (l * 2 ^ i)).length = l * 2 ^ i :=
      thueMorseSubword_length _ _
    have htm := tmMorph_thueMorseSubword (x * 2 ^ i) (l * 2 ^ i)
    rw [hx, hl] at htm
    have h0 : (thueMorseSubword (x * 2 ^ (i + 1)) (l * 2 ^ (i + 1)))[2 * k]'(by
        rw [thueMorseSubword_length]; omega) =
        (thueMorseSubword (x * 2 ^ i) (l * 2 ^ i))[k]'(by omega) := by
      simpa [← htm] using tmMorph_getElem_even (thueMorseSubword (x * 2 ^ i) (l * 2 ^ i)) (by omega)
    have h1 : (thueMorseSubword (x * 2 ^ (i + 1)) (l * 2 ^ (i + 1)))[2 * k + 1]'(by
        rw [thueMorseSubword_length]; omega) =
        !((thueMorseSubword (x * 2 ^ i) (l * 2 ^ i))[k]'(by omega)) := by
      simpa [← htm] using tmMorph_getElem_odd (thueMorseSubword (x * 2 ^ i) (l * 2 ^ i)) (by omega)
    have hc0 : (thueMorseSubword (x * 2 ^ (i + 1)) (l * 2 ^ (i + 1)))[2 * k]'(by
        rw [thueMorseSubword_length]; omega) = c := by
      simp [hc]
    have hc1 : (thueMorseSubword (x * 2 ^ (i + 1)) (l * 2 ^ (i + 1)))[2 * k + 1]'(by
        rw [thueMorseSubword_length]; omega) = c := by
      simp [hc]
    rw [h0] at hc0
    rw [h1, hc0] at hc1
    cases c <;> simp at hc1

/-- Exact inductive invariant on `G_{i + 4}` (`i ≥ 0`): `Lazy` places exactly `2 * (i + 4) - 2`
marks on `G_{i + 4}`, and every mark lies strictly before `15 * 2 ^ i`. -/
theorem lazyStringAttractor_thueMorseWord_inv (i : ℕ) :
    (lazyStringAttractor (thueMorseWord (i + 4))).card = 2 * (i + 4) - 2 ∧
      ∀ p ∈ lazyStringAttractor (thueMorseWord (i + 4)), p < 15 * 2 ^ i := by
  induction i with
  | zero =>
    have hset : lazyStringAttractor (thueMorseWord 4) = {0, 1, 3, 6, 10, 14} := by decide
    rw [hset]
    refine ⟨by decide, fun p hp ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  | succ i ih =>
    obtain ⟨ih_card, ih_lt⟩ := ih
    let T := thueMorseWord (i + 5)
    have hlenT : T.length = 32 * 2 ^ i := by
      simp only [T, thueMorseWord_length]
      ring
    have h2p3 : 2 ^ (i + 3) = 8 * 2 ^ i := by ring
    have h2p4 : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
    have h2p5 : 2 ^ (i + 5) = 32 * 2 ^ i := by ring
    -- Relation between `lazyStringState T (16 * 2^i)` and `lazyStringAttractor (G_{i+4})`.
    have hA_eq : (lazyStringState T (16 * 2 ^ i)).1 =
        lazyStringAttractor (thueMorseWord (i + 4)) := by
      have h1 := lazyStringState_take T (m := 16 * 2 ^ i) (r := 16 * 2 ^ i) le_rfl
      rw [← h2p4, thueMorseWord_take_eq_of_le (by omega : i + 4 ≤ i + 5)] at h1
      rw [lazyStringAttractor_eq_state, thueMorseWord_length, ← h2p4, ← h1]
    -- Quarter decomposition of `G_{i+5} = G_{i+3} Ḡ_{i+3} Ḡ_{i+3} G_{i+3}`.
    have hdecomp : T = (thueMorseWord (i + 3) ++ (thueMorseWord (i + 3)).map (!·)) ++
        ((thueMorseWord (i + 3)).map (!·) ++ thueMorseWord (i + 3)) := by
      change thueMorseWord (i + 4) ++ (thueMorseWord (i + 4)).map (!·) = _
      have h4 : thueMorseWord (i + 4) =
          thueMorseWord (i + 3) ++ (thueMorseWord (i + 3)).map (!·) := rfl
      rw [h4, List.map_append, List.map_map]
      have hinv : ((!·) ∘ (!·) : Bool → Bool) = id := by funext b; cases b <;> rfl
      rw [hinv, List.map_id]
    have hlen3 : (thueMorseWord (i + 3)).length = 8 * 2 ^ i := by
      rw [thueMorseWord_length, h2p3]
    have hlen3_not : ((thueMorseWord (i + 3)).map (!·)).length = 8 * 2 ^ i := by
      rw [List.length_map, hlen3]
    -- Quarter 3 `[16*2^i, 24*2^i)` equals `Ḡ_{i+3}`, which already appeared in `T.take (16*2^i)`.
    have hq3_prev : subword T (16 * 2 ^ i) (24 * 2 ^ i - 16 * 2 ^ i) <:+: T.take (16 * 2 ^ i) := by
      have hsub : subword T (16 * 2 ^ i) (8 * 2 ^ i) = (thueMorseWord (i + 3)).map (!·) := by
        rw [hdecomp,
          show 16 * 2 ^ i = (thueMorseWord (i + 3) ++ (thueMorseWord (i + 3)).map (!·)).length
            by rw [List.length_append, hlen3, hlen3_not]; omega,
          show 8 * 2 ^ i = ((thueMorseWord (i + 3)).map (!·)).length from hlen3_not.symm,
          subword_append_middle]
      have htake : T.take (16 * 2 ^ i) =
          thueMorseWord (i + 3) ++ (thueMorseWord (i + 3)).map (!·) := by
        rw [← h2p4, thueMorseWord_take_eq_of_le (by omega : i + 4 ≤ i + 5)]
        rfl
      rw [show 24 * 2 ^ i - 16 * 2 ^ i = 8 * 2 ^ i by omega, hsub, htake]
      exact List.suffix_append _ _ |>.isInfix
    -- Quarter 4 `[24*2^i, 32*2^i)` equals `G_{i+3}`, which already appeared in `T.take (24*2^i)`.
    have hq4_prev : subword T (24 * 2 ^ i) (32 * 2 ^ i - 24 * 2 ^ i) <:+: T.take (24 * 2 ^ i) := by
      have hsub : subword T (24 * 2 ^ i) (8 * 2 ^ i) = thueMorseWord (i + 3) := by
        rw [hdecomp, ← List.append_assoc,
          show 24 * 2 ^ i =
            ((thueMorseWord (i + 3) ++ (thueMorseWord (i + 3)).map (!·)) ++
              (thueMorseWord (i + 3)).map (!·)).length
            by simp only [List.length_append, hlen3, hlen3_not]; omega,
          show 8 * 2 ^ i = (thueMorseWord (i + 3)).length from hlen3.symm,
          subword_append_right_self]
      have hpre : thueMorseWord (i + 3) <+: T.take (24 * 2 ^ i) := by
        have h1 : thueMorseWord (i + 3) <+: T := thueMorseWord_prefix_of_le (by omega)
        exact List.prefix_of_prefix_length_le h1 (List.take_prefix _ _)
          (by rw [List.length_take, hlen3, hlenT]; omega)
      rw [show 32 * 2 ^ i - 24 * 2 ^ i = 8 * 2 ^ i by omega, hsub]
      exact hpre.isInfix
    -- At most 1 mark in Quarter 3 and at most 1 mark in Quarter 4.
    have hq3_card := card_lazyStringState_sdiff_le_one T (a := 16 * 2 ^ i) (b := 24 * 2 ^ i)
      (by omega) (by omega) hq3_prev
    have hq4_card := card_lazyStringState_sdiff_le_one T (a := 24 * 2 ^ i) (b := 32 * 2 ^ i)
      (by omega) (by omega) hq4_prev
    -- Novelty of `w₁(i)` on `[15*2^i, 21*2^i)` and `w₂(i)` on `[21*2^i, 27*2^i)`.
    have h2pos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hw1_first := (thueMorse_iter_first_occurrence thueMorse_base_w1.1 thueMorse_base_w1.2 i).2
    have hw2_first := (thueMorse_iter_first_occurrence thueMorse_base_w2.1 thueMorse_base_w2.2 i).2
    have hnov1 : ¬ (subword T (15 * 2 ^ i) (21 * 2 ^ i - 15 * 2 ^ i) <:+:
        T.take (21 * 2 ^ i - 1)) := by
      intro hinf
      obtain ⟨y, hy, hyle⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
      have hlen_w1 : (subword T (15 * 2 ^ i) (21 * 2 ^ i - 15 * 2 ^ i)).length = 6 * 2 ^ i := by
        rw [subword_length (by omega)]; omega
      rw [hlen_w1] at hyle
      have hsub1 : subword T (15 * 2 ^ i) (21 * 2 ^ i - 15 * 2 ^ i) =
          thueMorseSubword (15 * 2 ^ i) (6 * 2 ^ i) := by
        rw [show 21 * 2 ^ i - 15 * 2 ^ i = 6 * 2 ^ i by omega]
        exact (thueMorseSubword_eq_subword (m := i + 5) (by rw [h2p5]; omega)).symm
      have hsuby : subword T y (6 * 2 ^ i) = thueMorseSubword y (6 * 2 ^ i) :=
        (thueMorseSubword_eq_subword (m := i + 5) (by rw [h2p5]; omega)).symm
      have hy2 := (isOccurrence_iff.mp hy).2
      rw [hlen_w1, hsuby, hsub1] at hy2
      exact hw1_first y (by omega) hy2
    have hnov2 : ¬ (subword T (21 * 2 ^ i) (27 * 2 ^ i - 21 * 2 ^ i) <:+:
        T.take (27 * 2 ^ i - 1)) := by
      intro hinf
      obtain ⟨y, hy, hyle⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
      have hlen_w2 : (subword T (21 * 2 ^ i) (27 * 2 ^ i - 21 * 2 ^ i)).length = 6 * 2 ^ i := by
        rw [subword_length (by omega)]; omega
      rw [hlen_w2] at hyle
      have hsub2 : subword T (21 * 2 ^ i) (27 * 2 ^ i - 21 * 2 ^ i) =
          thueMorseSubword (21 * 2 ^ i) (6 * 2 ^ i) := by
        rw [show 27 * 2 ^ i - 21 * 2 ^ i = 6 * 2 ^ i by omega]
        exact (thueMorseSubword_eq_subword (m := i + 5) (by rw [h2p5]; omega)).symm
      have hsuby : subword T y (6 * 2 ^ i) = thueMorseSubword y (6 * 2 ^ i) :=
        (thueMorseSubword_eq_subword (m := i + 5) (by rw [h2p5]; omega)).symm
      have hy2 := (isOccurrence_iff.mp hy).2
      rw [hlen_w2, hsuby, hsub2] at hy2
      exact hw2_first y (by omega) hy2
    obtain ⟨p₁, hp₁_mem, hp₁_lo, hp₁_hi⟩ :=
      exists_mark_in_novel_interval T (u := 15 * 2 ^ i) (v := 21 * 2 ^ i)
        (by omega) (by omega) hnov1
    obtain ⟨p₂, hp₂_mem, hp₂_lo, hp₂_hi⟩ :=
      exists_mark_in_novel_interval T (u := 21 * 2 ^ i) (v := 27 * 2 ^ i)
        (by omega) (by omega) hnov2
    -- Lift `p₁` to `lazyStringState T (24 * 2^i)` and `p₂` to `lazyStringState T (32 * 2^i)`.
    have hmono_16_24 :
        (lazyStringState T (16 * 2 ^ i)).1 ⊆ (lazyStringState T (24 * 2 ^ i)).1 := by
      intro x hx
      rw [← lazyStringState_filter_lt T (m₁ := 16 * 2 ^ i) (m₂ := 24 * 2 ^ i) (by omega)] at hx
      exact (Finset.mem_filter.mp hx).1
    have hmono_24_32 :
        (lazyStringState T (24 * 2 ^ i)).1 ⊆ (lazyStringState T (32 * 2 ^ i)).1 := by
      intro x hx
      rw [← lazyStringState_filter_lt T (m₁ := 24 * 2 ^ i) (m₂ := 32 * 2 ^ i) (by omega)] at hx
      exact (Finset.mem_filter.mp hx).1
    have hp₁_24 : p₁ ∈ (lazyStringState T (24 * 2 ^ i)).1 := by
      rw [← lazyStringState_filter_lt T (m₁ := 21 * 2 ^ i) (m₂ := 24 * 2 ^ i) (by omega)] at hp₁_mem
      exact (Finset.mem_filter.mp hp₁_mem).1
    have hp₂_32 : p₂ ∈ (lazyStringState T (32 * 2 ^ i)).1 := by
      rw [← lazyStringState_filter_lt T (m₁ := 27 * 2 ^ i) (m₂ := 32 * 2 ^ i) (by omega)] at hp₂_mem
      exact (Finset.mem_filter.mp hp₂_mem).1
    -- `p₁` cannot lie in `lazyStringState T (16 * 2^i)` because all marks there are `< 15 * 2^i`.
    have hp₁_sdiff :
        p₁ ∈ (lazyStringState T (24 * 2 ^ i)).1 \ (lazyStringState T (16 * 2 ^ i)).1 := by
      refine Finset.mem_sdiff.mpr ⟨hp₁_24, fun h16 ↦ ?_⟩
      rw [hA_eq] at h16
      have := ih_lt p₁ h16
      omega
    -- Since Quarter 3 has at most 1 mark, the new mark in Quarter 3 is uniquely `p₁`.
    have hq3_eq :
        (lazyStringState T (24 * 2 ^ i)).1 \ (lazyStringState T (16 * 2 ^ i)).1 = {p₁} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ (Finset.card_le_one.mp hq3_card) x hx p₁ hp₁_sdiff, fun hx ↦ hx ▸ hp₁_sdiff⟩
    -- `p₂` cannot lie in `lazyStringState T (24 * 2^i)` since all marks there are `< 21*2^i ≤ p₂`.
    have hp₂_sdiff :
        p₂ ∈ (lazyStringState T (32 * 2 ^ i)).1 \ (lazyStringState T (24 * 2 ^ i)).1 := by
      refine Finset.mem_sdiff.mpr ⟨hp₂_32, fun h24 ↦ ?_⟩
      by_cases h16 : p₂ ∈ (lazyStringState T (16 * 2 ^ i)).1
      · rw [hA_eq] at h16
        have := ih_lt p₂ h16
        omega
      · have hmem3 :
            p₂ ∈ (lazyStringState T (24 * 2 ^ i)).1 \ (lazyStringState T (16 * 2 ^ i)).1 :=
          Finset.mem_sdiff.mpr ⟨h24, h16⟩
        rw [hq3_eq, Finset.mem_singleton] at hmem3
        omega
    -- Since Quarter 4 has at most 1 mark, the new mark in Quarter 4 is uniquely `p₂`.
    have hq4_eq :
        (lazyStringState T (32 * 2 ^ i)).1 \ (lazyStringState T (24 * 2 ^ i)).1 = {p₂} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ (Finset.card_le_one.mp hq4_card) x hx p₂ hp₂_sdiff, fun hx ↦ hx ▸ hp₂_sdiff⟩
    -- Assemble exact cardinality and upper bound for `lazyStringAttractor T`.
    have hT_attr :
        lazyStringAttractor (thueMorseWord (i + 5)) = (lazyStringState T (32 * 2 ^ i)).1 := by
      rw [lazyStringAttractor_eq_state, show (thueMorseWord (i + 5)).length = 32 * 2 ^ i from hlenT]
    rw [show i + 1 + 4 = i + 5 by omega, hT_attr]
    have hcard_24 : (lazyStringState T (24 * 2 ^ i)).1.card =
        (lazyStringState T (16 * 2 ^ i)).1.card + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hmono_16_24
      rw [hq3_eq, Finset.card_singleton] at h1
      omega
    have hcard_32 : (lazyStringState T (32 * 2 ^ i)).1.card =
        (lazyStringState T (24 * 2 ^ i)).1.card + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hmono_24_32
      rw [hq4_eq, Finset.card_singleton] at h1
      omega
    refine ⟨?_, ?_⟩
    · rw [hcard_32, hcard_24, hA_eq, ih_card]
      omega
    · intro p hp
      by_cases h24 : p ∈ (lazyStringState T (24 * 2 ^ i)).1
      · by_cases h16 : p ∈ (lazyStringState T (16 * 2 ^ i)).1
        · rw [hA_eq] at h16
          have := ih_lt p h16
          have : 15 * 2 ^ (i + 1) = 30 * 2 ^ i := by ring
          omega
        · have hmem3 :
              p ∈ (lazyStringState T (24 * 2 ^ i)).1 \ (lazyStringState T (16 * 2 ^ i)).1 :=
            Finset.mem_sdiff.mpr ⟨h24, h16⟩
          rw [hq3_eq, Finset.mem_singleton] at hmem3
          have : 15 * 2 ^ (i + 1) = 30 * 2 ^ i := by ring
          omega
      · have hmem4 :
            p ∈ (lazyStringState T (32 * 2 ^ i)).1 \ (lazyStringState T (24 * 2 ^ i)).1 :=
          Finset.mem_sdiff.mpr ⟨hp, h24⟩
        rw [hq4_eq, Finset.mem_singleton] at hmem4
        have : 15 * 2 ^ (i + 1) = 30 * 2 ^ i := by ring
        omega

/-- **Theorem `theorem:tmcost` (`main.tex:486-508`)**: for every `m ≥ 3`, `Lazy` has cost exactly
`2 * m - 2` on the `m`-th Thue–Morse word `G_m`. -/
theorem card_lazyStringAttractor_thueMorseWord {m : ℕ} (hm : 3 ≤ m) :
    (lazyStringAttractor (thueMorseWord m)).card = 2 * m - 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · decide
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 4 := ⟨m - 4, by omega⟩
    exact (lazyStringAttractor_thueMorseWord_inv i).1

end ThueMorseLazyCost

end

end Papers.arxiv_2407_15599
