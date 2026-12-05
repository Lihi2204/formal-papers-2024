module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2407_15599.OnlineAndLZ

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Fibonacci Words, Kernel Words, and the `Ω(log n)` Lower Bound

Formalizes Section 4.1 and the Lempel–Ziv lower bound theorem in Section 4.3 of Philip
Whittington, *"Online String Attractors"* (`arXiv:2407.15599`), proving all cited combinatorial
lemmas unconditionally under standard Lean axioms:

* **Definition `definition:kernel`** (`main.tex:346-350`): Fibonacci words `F_m` over the binary
  alphabet `Bool` (`false` = `a`, `true` = `b`), morphism `φ(a) = ab, φ(b) = a`, and kernel
  (singular) words `K_m = δ_{m+1} F_m δ_m⁻¹`.
* **Lemma `lemma:propkernels`** (`main.tex:357-364`): (1) every `K_m` is a palindrome, (2) `K_{m-2}`
  is the largest kernel word contained in `F_m` (`m ≥ 2`), and (3) `K_{m-2}` occurs uniquely in
  `F_m` (`m ≥ 2`).
* **Lemma `lemma:fibpalindrome`** (`main.tex:366-371`): deleting the last two characters of `F_m`
  yields a palindrome.
* **Lemma `lemma:fibmarking`** (`main.tex:376-395`): for `m ≥ 3`, `Lazy` marks the second-to-last
  position of `F_m`.
* **Theorem `theorem:fibcost`** (`main.tex:397-405`): for `m ≥ 3`, `Lazy` has cost `m` on `F_m`,
  marks `{0, 1} ∪ {f_j - 2 | 3 ≤ j ≤ m}` (0-based), and `γ*(F_m) = 2`, giving competitive ratio
  `m / 2 = Ω(log |F_m|)`.
* **Theorem (Section 4.3, `main.tex:537-539`)**: `Ω(log n)` lower bound on the approximation ratio
  of self-referencing novel Lempel–Ziv factorization for the string attractor problem.

## Main definitions

* `Papers.arxiv_2407_15599.fibWord`: the `m`-th Fibonacci word `F_m` (`m : ℕ`).
* `Papers.arxiv_2407_15599.fibMorph`: the Fibonacci morphism `φ(false) = [false, true]`,
  `φ(true) = [false]`.
* `Papers.arxiv_2407_15599.deltaLetter`, `Papers.arxiv_2407_15599.kernelWord`: `δ_m` and the
  `m`-th kernel word `K_m`.

## Main results

* `Papers.arxiv_2407_15599.palindrome_kernelWord`,
  `Papers.arxiv_2407_15599.kernelWord_unique_occurrence_in_fibWord`,
  `Papers.arxiv_2407_15599.not_kernelWord_infix_fibWord_of_gt`: Lemma `lemma:propkernels`.
* `Papers.arxiv_2407_15599.palindrome_fibWord_prefix`: Lemma `lemma:fibpalindrome`.
* `Papers.arxiv_2407_15599.fibWord_second_to_last_mem_lazy`: Lemma `lemma:fibmarking`.
* `Papers.arxiv_2407_15599.minStringAttractorSize_fibWord`: optimal string attractor size `2`.
* `Papers.arxiv_2407_15599.lazyStringAttractor_fibWord`,
  `Papers.arxiv_2407_15599.card_lazyStringAttractor_fibWord`: Theorem `theorem:fibcost`.
* `Papers.arxiv_2407_15599.lz_approximation_lower_bound_log`: Theorem (`main.tex:537-539`).
-/

public section

namespace Papers.arxiv_2407_15599

section FibonacciDefs

/-- The `m`-th Fibonacci word `F_m` over the binary alphabet `Bool` (`false` = `a`, `true` = `b`),
with `F_0 = a`, `F_1 = ab`, and `F_{m+2} = F_{m+1} F_m` (`main.tex:304`). -/
@[expose] def fibWord : ℕ → List Bool
  | 0 => [false]
  | 1 => [false, true]
  | m + 2 => fibWord (m + 1) ++ fibWord m

/-- The Fibonacci morphism `φ(a) = ab`, `φ(b) = a` (`main.tex:306`). -/
@[expose] def fibMorph (w : List Bool) : List Bool :=
  w.flatMap (fun c ↦ if c then [false] else [false, true])

/-- The alternating last letter `δ_m` of `F_m`: `a` (`false`) for even `m`, `b` (`true`) for odd
`m` (Definition `definition:kernel`, `main.tex:347`). -/
@[expose] def deltaLetter (m : ℕ) : Bool :=
  decide (Odd m)

/-- The `m`-th kernel (singular) word `K_m = δ_{m+1} F_m δ_m⁻¹` (Definition `definition:kernel`,
`main.tex:348`). -/
@[expose] def kernelWord (m : ℕ) : List Bool :=
  deltaLetter (m + 1) :: (fibWord m).dropLast

@[simp] theorem fibWord_length (m : ℕ) : (fibWord m).length = Nat.fib (m + 2) := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    rw [fibWord, List.length_append, fibWord_length (m + 1), fibWord_length m]
    have h : Nat.fib (m + 4) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
      rw [show m + 4 = (m + 2) + 2 from rfl, Nat.fib_add_two, Nat.add_comm]
    exact h.symm

theorem fibWord_ne_nil (m : ℕ) : fibWord m ≠ [] := by
  have h : 0 < Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
  exact List.ne_nil_of_length_pos (by rw [fibWord_length]; exact h)

@[simp] theorem kernelWord_length (m : ℕ) : (kernelWord m).length = Nat.fib (m + 2) := by
  rw [kernelWord, List.length_cons, List.length_dropLast, fibWord_length]
  have h : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
  omega

@[simp] theorem deltaLetter_add_two (m : ℕ) : deltaLetter (m + 2) = deltaLetter m := by
  simp only [deltaLetter, decide_eq_decide]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

theorem deltaLetter_succ_ne (m : ℕ) : deltaLetter (m + 1) ≠ deltaLetter m := by
  simp only [deltaLetter, ne_eq, decide_eq_decide]
  intro h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : Odd (m + 1) := ⟨k, by omega⟩
    obtain ⟨j, hj⟩ := h.mp h1
    omega
  · have h1 : ¬ Odd (m + 1) := by rintro ⟨j, hj⟩; omega
    exact h1 (h.mpr ⟨k, hk⟩)

theorem fibWord_prefix_succ (m : ℕ) : fibWord m <+: fibWord (m + 1) := by
  cases m with
  | zero => exact ⟨[true], rfl⟩
  | succ m => exact List.prefix_append (fibWord (m + 1)) (fibWord m)

theorem fibWord_prefix_of_le {m n : ℕ} (h : m ≤ n) : fibWord m <+: fibWord n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (fibWord_prefix_succ _)

theorem fibWord_take_eq_of_le {m n : ℕ} (h : m ≤ n) :
    (fibWord n).take (Nat.fib (m + 2)) = fibWord m := by
  have hpre := fibWord_prefix_of_le h
  rw [← fibWord_length m]
  exact (List.prefix_iff_eq_take.mp hpre).symm

theorem fibWord_dropLast_append_delta (m : ℕ) :
    (fibWord m).dropLast ++ [deltaLetter m] = fibWord m := by
  match m with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    rw [fibWord, List.dropLast_append_of_ne_nil (fibWord_ne_nil m), List.append_assoc,
      deltaLetter_add_two, fibWord_dropLast_append_delta m]

theorem fibWord_ends_two (m : ℕ) :
    (fibWord (m + 1)).take (Nat.fib (m + 3) - 2) ++
      [deltaLetter (m + 2), deltaLetter (m + 1)] = fibWord (m + 1) := by
  match m with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    have ih := fibWord_ends_two m
    have hfib : Nat.fib (m + 5) - 2 = Nat.fib (m + 4) + (Nat.fib (m + 3) - 2) := by
      have : Nat.fib (m + 5) = Nat.fib (m + 4) + Nat.fib (m + 3) := by
        rw [show m + 5 = (m + 3) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
      have h3 : 2 ≤ Nat.fib (m + 3) := by
        have := Nat.fib_mono (show 3 ≤ m + 3 by omega)
        have : Nat.fib 3 = 2 := by decide
        omega
      omega
    have hlen_m2 : (fibWord (m + 2)).length = Nat.fib (m + 4) := by
      rw [fibWord_length]
    change (fibWord (m + 3)).take (Nat.fib (m + 5) - 2) ++
      [deltaLetter (m + 4), deltaLetter (m + 3)] = fibWord (m + 3)
    rw [fibWord, hfib, List.take_append, hlen_m2,
      List.take_of_length_le (by rw [hlen_m2]; omega),
      Nat.add_sub_cancel_left, List.append_assoc,
      deltaLetter_add_two (m + 2), deltaLetter_add_two (m + 1), ih]

theorem fibMorph_append (u v : List Bool) : fibMorph (u ++ v) = fibMorph u ++ fibMorph v :=
  List.flatMap_append

@[simp] theorem fibMorph_nil : fibMorph [] = [] := rfl

theorem fibMorph_fibWord (m : ℕ) : fibMorph (fibWord m) = fibWord (m + 1) := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    change fibMorph (fibWord (m + 1) ++ fibWord m) = fibWord (m + 2) ++ fibWord (m + 1)
    rw [fibMorph_append, fibMorph_fibWord (m + 1), fibMorph_fibWord m]

theorem fibWord_eq_iterate_fibMorph (m : ℕ) : fibWord m = fibMorph^[m] [false] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih, fibMorph_fibWord]

/-- Recurrence `K_{m+3} = K_{m+1} K_m K_{m+1}` for kernel words. -/
theorem kernelWord_recurrence (m : ℕ) :
    kernelWord (m + 3) = kernelWord (m + 1) ++ kernelWord m ++ kernelWord (m + 1) := by
  have h1 : kernelWord (m + 1) ++ kernelWord m ++ kernelWord (m + 1) =
      deltaLetter (m + 2) :: ((fibWord (m + 1)).dropLast ++ [deltaLetter (m + 1)] ++
        (fibWord m).dropLast ++ [deltaLetter (m + 2)] ++ (fibWord (m + 1)).dropLast) := by
    simp only [kernelWord, List.cons_append, List.append_assoc, deltaLetter_add_two]
    rfl
  rw [h1, fibWord_dropLast_append_delta (m + 1)]
  have hdelta : deltaLetter (m + 2) = deltaLetter m := deltaLetter_add_two m
  rw [hdelta, List.append_assoc (fibWord (m + 1)), fibWord_dropLast_append_delta m]
  have hF : fibWord (m + 3) = (fibWord (m + 1) ++ fibWord m) ++ fibWord (m + 1) := by
    rw [fibWord, fibWord]
  rw [kernelWord, deltaLetter_add_two, ← hdelta, hF,
    List.dropLast_append_of_ne_nil (fibWord_ne_nil (m + 1)), List.append_assoc]

/-- **Lemma `lemma:propkernels` Part 1 (`main.tex:360`)**: every kernel word `K_m` is a
palindrome. -/
theorem palindrome_kernelWord (m : ℕ) : (kernelWord m).Palindrome := by
  match m with
  | 0 => exact List.Palindrome.singleton true
  | 1 =>
    rw [List.Palindrome.iff_reverse_eq]
    decide
  | 2 =>
    rw [List.Palindrome.iff_reverse_eq]
    decide
  | m + 3 =>
    have h1 := List.Palindrome.iff_reverse_eq.mp (palindrome_kernelWord (m + 1))
    have h0 := List.Palindrome.iff_reverse_eq.mp (palindrome_kernelWord m)
    rw [List.Palindrome.iff_reverse_eq, kernelWord_recurrence]
    simp only [List.reverse_append, h1, h0, List.append_assoc]

/-- **Lemma `lemma:fibpalindrome` (`main.tex:366-371`)**: for every Fibonacci word `F_m`, deleting
its last two characters yields a palindrome. -/
theorem palindrome_fibWord_prefix (m : ℕ) :
    ((fibWord m).take ((fibWord m).length - 2)).Palindrome := by
  cases m with
  | zero =>
    rw [List.Palindrome.iff_reverse_eq]
    decide
  | succ m =>
    have hpal := List.Palindrome.iff_reverse_eq.mp (palindrome_kernelWord (m + 1))
    have hends := fibWord_ends_two m
    have hdrop : (fibWord (m + 1)).dropLast =
        (fibWord (m + 1)).take (Nat.fib (m + 3) - 2) ++ [deltaLetter (m + 2)] := by
      have h1 : (fibWord (m + 1)).dropLast =
          (((fibWord (m + 1)).take (Nat.fib (m + 3) - 2) ++ [deltaLetter (m + 2)]) ++
            [deltaLetter (m + 1)]).dropLast := by
        rw [List.append_assoc, List.cons_append, List.nil_append, hends]
      rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
      simp
    have hk_eq : kernelWord (m + 1) =
        deltaLetter (m + 2) ::
          ((fibWord (m + 1)).take (Nat.fib (m + 3) - 2) ++ [deltaLetter (m + 2)]) := by
      rw [kernelWord, hdrop]
    rw [hk_eq, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append] at hpal
    have htail := (List.cons.inj hpal).2
    have hrev := List.append_inj_left' htail rfl
    rw [fibWord_length, List.Palindrome.iff_reverse_eq]
    exact hrev

end FibonacciDefs

section KernelUniqueness

/-- `kernelWord m` occurs in `fibWord (m + 2)` starting at 0-based index `Nat.fib (m + 3) - 1`. -/
theorem kernelWord_occurs_in_fibWord (m : ℕ) :
    IsOccurrence (fibWord (m + 2)) (kernelWord m) (Nat.fib (m + 3) - 1) := by
  have hfib_pos : 1 ≤ Nat.fib (m + 3) := Nat.fib_pos.mpr (by omega)
  have hfib_sum : Nat.fib (m + 4) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
    rw [show m + 4 = (m + 2) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
  rw [isOccurrence_iff]
  refine ⟨by rw [kernelWord_length, fibWord_length, show m + 2 + 2 = m + 4 by omega]; omega, ?_⟩
  have hF : fibWord (m + 2) =
      (fibWord (m + 1)).dropLast ++ (kernelWord m ++ [deltaLetter m]) := by
    calc
      fibWord (m + 2) = fibWord (m + 1) ++ fibWord m := rfl
      _ = ((fibWord (m + 1)).dropLast ++ [deltaLetter (m + 1)]) ++
          ((fibWord m).dropLast ++ [deltaLetter m]) := by
            rw [fibWord_dropLast_append_delta (m + 1), fibWord_dropLast_append_delta m]
      _ = (fibWord (m + 1)).dropLast ++ (kernelWord m ++ [deltaLetter m]) := by
            simp only [kernelWord, List.append_assoc, List.cons_append, List.nil_append]
  have hlen_dl : (fibWord (m + 1)).dropLast.length = Nat.fib (m + 3) - 1 := by
    rw [List.length_dropLast, fibWord_length]
  rw [hF, ← hlen_dl, subword_append_middle]

/-- Injectivity of `fibMorph`. -/
theorem fibMorph_injective : Function.Injective fibMorph := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      cases b <;> simp [fibMorph] at h
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [fibMorph] at h
    | cons b v =>
      cases a <;> cases b
      · simp only [fibMorph, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at h
        have htail : fibMorph u = fibMorph v := (List.cons.inj (List.cons.inj h).2).2
        rw [ih htail]
      · simp only [fibMorph, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at h
        have h2 := (List.cons.inj h).2
        cases v with
        | nil => simp at h2
        | cons c v' => cases c <;> simp at h2
      · simp only [fibMorph, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at h
        have h2 := (List.cons.inj h).2
        cases u with
        | nil => simp at h2
        | cons c u' => cases c <;> simp at h2
      · simp only [fibMorph, List.flatMap_cons, ↓reduceIte,
          List.cons_append, List.nil_append] at h
        rw [ih (List.cons.inj h).2]

/-- Action of `fibMorph` on `kernelWord m` depending on the parity of `m`. -/
theorem fibMorph_kernelWord_of_odd {m : ℕ} (hm : Odd m) :
    fibMorph (kernelWord m) = false :: kernelWord (m + 1) := by
  have hd_m : deltaLetter m = true := by simp [deltaLetter, hm]
  have hd_m1 : deltaLetter (m + 1) = false := by
    have hnot : ¬ Odd (m + 1) := by obtain ⟨k, rfl⟩ := hm; rintro ⟨j, hj⟩; omega
    simp [deltaLetter, hnot]
  have hd_m2 : deltaLetter (m + 2) = true := by rw [deltaLetter_add_two]; exact hd_m
  have h1 := fibMorph_fibWord m
  rw [← fibWord_dropLast_append_delta m, fibMorph_append, hd_m] at h1
  have hlast : fibMorph [true] = [false] := rfl
  rw [hlast] at h1
  have hdrop : (fibWord (m + 1)).dropLast = fibMorph (fibWord m).dropLast := by
    rw [← h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp
  rw [kernelWord, kernelWord, hd_m1, hd_m2, hdrop]
  change fibMorph ([false] ++ (fibWord m).dropLast) = _
  rw [fibMorph_append]
  rfl

theorem fibMorph_kernelWord_of_even {m : ℕ} (hm : Even m) :
    fibMorph (kernelWord m) ++ [false] = kernelWord (m + 1) := by
  have hd_m : deltaLetter m = false := by
    have hnot : ¬ Odd m := by obtain ⟨k, rfl⟩ := hm; rintro ⟨j, hj⟩; omega
    simp [deltaLetter, hnot]
  have hd_m1 : deltaLetter (m + 1) = true := by
    obtain ⟨k, rfl⟩ := hm; simp only [deltaLetter, decide_eq_true_eq]; exact ⟨k, by omega⟩
  have hd_m2 : deltaLetter (m + 2) = false := by rw [deltaLetter_add_two]; exact hd_m
  have h1 := fibMorph_fibWord m
  rw [← fibWord_dropLast_append_delta m, fibMorph_append, hd_m] at h1
  have hlast : fibMorph [false] = [false, true] := rfl
  rw [hlast] at h1
  have hdrop : (fibWord (m + 1)).dropLast = fibMorph (fibWord m).dropLast ++ [false] := by
    rw [← h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp
  rw [kernelWord, kernelWord, hd_m1, hd_m2, hdrop]
  change fibMorph ([true] ++ (fibWord m).dropLast) ++ [false] = _
  rw [fibMorph_append]
  rfl

/-- `p` is a `fibMorph`-block boundary in `fibMorph w`. -/
private def IsMorphBoundary (w : List Bool) (p : ℕ) : Prop :=
  ∃ i ≤ w.length, p = (fibMorph (w.take i)).length

private theorem isMorphBoundary_zero (w : List Bool) : IsMorphBoundary w 0 :=
  ⟨0, Nat.zero_le _, rfl⟩

private theorem fibMorph_cons_false (w : List Bool) :
    fibMorph (false :: w) = false :: true :: fibMorph w := rfl

private theorem fibMorph_cons_true (w : List Bool) :
    fibMorph (true :: w) = false :: fibMorph w := rfl

private theorem isMorphBoundary_of_getElem_true :
    ∀ (w : List Bool) (p : ℕ) (hp : p < (fibMorph w).length),
      (fibMorph w)[p] = true →
      1 ≤ p ∧ IsMorphBoundary w (p - 1) ∧ IsMorphBoundary w (p + 1) ∧
        (fibMorph w)[p - 1]'(by omega) = false
  | [], p, hp, _ => absurd hp (Nat.not_lt_zero _)
  | false :: w, 0, _, h => by simp [fibMorph_cons_false] at h
  | false :: w, 1, _, _ => by
    refine ⟨le_rfl, ⟨0, Nat.zero_le _, rfl⟩, ⟨1, by simp, rfl⟩, rfl⟩
  | false :: w, p + 2, hp, h => by
    have hp' : p < (fibMorph w).length := by simp [fibMorph_cons_false] at hp; omega
    have h' : (fibMorph w)[p] = true := by simpa [fibMorph_cons_false] using h
    obtain ⟨h1, ⟨i, hi, hi_eq⟩, ⟨j, hj, hj_eq⟩, hprev⟩ :=
      isMorphBoundary_of_getElem_true w p hp' h'
    refine ⟨by omega, ⟨i + 1, by simp; omega, ?_⟩, ⟨j + 1, by simp; omega, ?_⟩, ?_⟩
    · simp only [List.take_succ_cons, fibMorph_cons_false, List.length_cons]
      omega
    · simp only [List.take_succ_cons, fibMorph_cons_false, List.length_cons]
      omega
    · have : p + 2 - 1 = (p - 1) + 2 := by omega
      simpa [fibMorph_cons_false, this] using hprev
  | true :: w, 0, _, h => by simp [fibMorph_cons_true] at h
  | true :: w, p + 1, hp, h => by
    have hp' : p < (fibMorph w).length := by simp [fibMorph_cons_true] at hp; omega
    have h' : (fibMorph w)[p] = true := by simpa [fibMorph_cons_true] using h
    obtain ⟨h1, ⟨i, hi, hi_eq⟩, ⟨j, hj, hj_eq⟩, hprev⟩ :=
      isMorphBoundary_of_getElem_true w p hp' h'
    refine ⟨by omega, ⟨i + 1, by simp; omega, ?_⟩, ⟨j + 1, by simp; omega, ?_⟩, ?_⟩
    · simp only [List.take_succ_cons, fibMorph_cons_true, List.length_cons]
      omega
    · simp only [List.take_succ_cons, fibMorph_cons_true, List.length_cons]
      omega
    · have : p + 1 - 1 = (p - 1) + 1 := by omega
      simpa [fibMorph_cons_true, this] using hprev

private theorem isMorphBoundary_of_getElem_false_false :
    ∀ (w : List Bool) (p : ℕ) (hp : p + 1 < (fibMorph w).length),
      (fibMorph w)[p]'(by omega) = false →
      (fibMorph w)[p + 1] = false →
      IsMorphBoundary w p ∧ IsMorphBoundary w (p + 1)
  | [], p, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | false :: w, 0, _, _, h1 => by simp [fibMorph_cons_false] at h1
  | false :: w, 1, _, h0, _ => by simp [fibMorph_cons_false] at h0
  | false :: w, p + 2, hp, h0, h1 => by
    have hp' : p + 1 < (fibMorph w).length := by simp [fibMorph_cons_false] at hp; omega
    have h0' : (fibMorph w)[p]'(by omega) = false := by simpa [fibMorph_cons_false] using h0
    have h1' : (fibMorph w)[p + 1] = false := by simpa [fibMorph_cons_false] using h1
    obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, hj_eq⟩⟩ :=
      isMorphBoundary_of_getElem_false_false w p hp' h0' h1'
    refine ⟨⟨i + 1, by simp; omega, ?_⟩, ⟨j + 1, by simp; omega, ?_⟩⟩
    · simp [fibMorph_cons_false]
    · simp only [List.take_succ_cons, fibMorph_cons_false, List.length_cons]; omega
  | true :: w, 0, _, _, _ => ⟨⟨0, Nat.zero_le _, rfl⟩, ⟨1, by simp, rfl⟩⟩
  | true :: w, p + 1, hp, h0, h1 => by
    have hp' : p + 1 < (fibMorph w).length := by simp [fibMorph_cons_true] at hp; omega
    have h0' : (fibMorph w)[p]'(by omega) = false := by simpa [fibMorph_cons_true] using h0
    have h1' : (fibMorph w)[p + 1] = false := by simpa [fibMorph_cons_true] using h1
    obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, hj_eq⟩⟩ :=
      isMorphBoundary_of_getElem_false_false w p hp' h0' h1'
    refine ⟨⟨i + 1, by simp; omega, ?_⟩, ⟨j + 1, by simp; omega, ?_⟩⟩
    · simp [fibMorph_cons_true]
    · simp only [List.take_succ_cons, fibMorph_cons_true, List.length_cons]; omega

private theorem subword_fibMorph_of_boundaries {w : List Bool} {i j : ℕ}
    (hij : i ≤ j) (_hj : j ≤ w.length) :
    subword (fibMorph w) (fibMorph (w.take i)).length
      ((fibMorph (w.take j)).length - (fibMorph (w.take i)).length) =
      fibMorph (subword w i (j - i)) := by
  have hw : w = w.take i ++ subword w i (j - i) ++ w.drop j := by
    rw [← take_eq_take_append_subword w hij, List.take_append_drop]
  have hlen : (fibMorph (w.take j)).length - (fibMorph (w.take i)).length =
      (fibMorph (subword w i (j - i))).length := by
    rw [take_eq_take_append_subword w hij, fibMorph_append, List.length_append]
    omega
  have hfw : fibMorph w =
      fibMorph (w.take i) ++ (fibMorph (subword w i (j - i)) ++ fibMorph (w.drop j)) := by
    conv_lhs => rw [hw]
    rw [fibMorph_append, fibMorph_append, List.append_assoc]
  rw [hlen, hfw, subword_append_middle]

private theorem fibMorph_take_length_strictMono {w : List Bool} {i j : ℕ}
    (hij : i < j) (hj : j ≤ w.length) :
    (fibMorph (w.take i)).length < (fibMorph (w.take j)).length := by
  have h1 : w.take j = w.take i ++ subword w i (j - i) :=
    take_eq_take_append_subword w hij.le
  rw [h1, fibMorph_append, List.length_append]
  have hsub_ne : subword w i (j - i) ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    rw [subword_length (by omega)]
    omega
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hsub_ne
  rw [hc]
  cases c <;> simp [fibMorph_cons_false, fibMorph_cons_true]

private theorem kernelWord_head_even {m : ℕ} (hm : Even m) :
    (kernelWord m)[0]'(by rw [kernelWord_length]; exact Nat.fib_pos.mpr (by omega)) = true := by
  simp only [kernelWord, List.getElem_cons_zero, deltaLetter, decide_eq_true_eq]
  obtain ⟨k, rfl⟩ := hm
  exact ⟨k, by omega⟩

private theorem kernelWord_last_even {m : ℕ} (hm : Even m) :
    (kernelWord m)[(kernelWord m).length - 1]'(by
      rw [kernelWord_length]; have := Nat.fib_pos.mpr (show 0 < m + 2 by omega); omega) = true := by
  have hpal := List.Palindrome.iff_reverse_eq.mp (palindrome_kernelWord m)
  have hlen : 1 ≤ (kernelWord m).length := by
    rw [kernelWord_length]; exact Nat.fib_pos.mpr (by omega)
  have h0 := kernelWord_head_even hm
  calc
    (kernelWord m)[(kernelWord m).length - 1]
        = (kernelWord m).reverse[0]'(by rw [List.length_reverse]; omega) := by
          rw [List.getElem_reverse]; congr 1
    _ = (kernelWord m)[0] := by simp [hpal]
    _ = true := h0

private theorem kernelWord_prefix_two_odd {m : ℕ} (hm : Odd m) :
    2 ≤ (kernelWord m).length ∧
      (kernelWord m)[0]'(by rw [kernelWord_length]; exact Nat.fib_pos.mpr (by omega)) = false ∧
      (kernelWord m)[1]'(by
        rw [kernelWord_length]
        obtain ⟨k, rfl⟩ := hm
        have := Nat.fib_mono (show 3 ≤ 2 * k + 1 + 2 by omega)
        have : Nat.fib 3 = 2 := by decide
        omega) = false := by
  obtain ⟨k, rfl⟩ := hm
  have h2 : 2 ≤ (kernelWord (2 * k + 1)).length := by
    rw [kernelWord_length]
    have := Nat.fib_mono (show 3 ≤ 2 * k + 1 + 2 by omega)
    have : Nat.fib 3 = 2 := by decide
    omega
  refine ⟨h2, ?_, ?_⟩
  · simp only [kernelWord, List.getElem_cons_zero, deltaLetter, decide_eq_false_iff_not]
    rintro ⟨j, hj⟩; omega
  · have hpre : fibWord 1 <+: fibWord (2 * k + 1) := fibWord_prefix_of_le (by omega)
    have h0F : (fibWord (2 * k + 1))[0]'(by
        rw [fibWord_length]; exact Nat.fib_pos.mpr (by omega)) = false := by
      obtain ⟨t, ht⟩ := hpre
      have := congrArg (fun l ↦ l[0]?) ht
      simpa [fibWord] using this.symm
    have hdrop_len : 1 ≤ (fibWord (2 * k + 1)).dropLast.length := by
      rw [List.length_dropLast, fibWord_length]; rw [kernelWord_length] at h2; omega
    simp only [kernelWord, List.getElem_cons_succ, List.getElem_dropLast]
    exact h0F

private theorem kernelWord_suffix_two_odd {m : ℕ} (hm : Odd m) :
    2 ≤ (kernelWord m).length ∧
      (kernelWord m)[(kernelWord m).length - 2]'(by
        have := (kernelWord_prefix_two_odd hm).1; omega) = false ∧
      (kernelWord m)[(kernelWord m).length - 1]'(by
        have := (kernelWord_prefix_two_odd hm).1; omega) = false := by
  have ⟨h2, h0, h1⟩ := kernelWord_prefix_two_odd hm
  have hpal := List.Palindrome.iff_reverse_eq.mp (palindrome_kernelWord m)
  refine ⟨h2, ?_, ?_⟩
  · calc
      (kernelWord m)[(kernelWord m).length - 2]
          = (kernelWord m).reverse[1]'(by rw [List.length_reverse]; omega) := by
            rw [List.getElem_reverse]; congr 1
      _ = (kernelWord m)[1] := by simp [hpal]
      _ = false := h1
  · calc
      (kernelWord m)[(kernelWord m).length - 1]
          = (kernelWord m).reverse[0]'(by rw [List.length_reverse]; omega) := by
            rw [List.getElem_reverse]; congr 1
      _ = (kernelWord m)[0] := by simp [hpal]
      _ = false := h0

/-- **Lemma `lemma:propkernels` Part 3 (`main.tex:362`)**: for every `m : ℕ`, `K_m` appears
uniquely in `F_{m+2}`, at 0-based position `Nat.fib (m + 3) - 1`. -/
theorem kernelWord_unique_occurrence_in_fibWord (m : ℕ) {p : ℕ}
    (hp : IsOccurrence (fibWord (m + 2)) (kernelWord m) p) :
    p = Nat.fib (m + 3) - 1 := by
  suffices huniq : ∀ m p₁ p₂,
      IsOccurrence (fibWord (m + 2)) (kernelWord m) p₁ →
      IsOccurrence (fibWord (m + 2)) (kernelWord m) p₂ → p₁ = p₂ by
    exact huniq m p (Nat.fib (m + 3) - 1) hp (kernelWord_occurs_in_fibWord m)
  clear hp p m
  intro m
  induction m with
  | zero =>
    intro p₁ p₂ h1 h2
    have h1' : p₁ + 1 ≤ 3 ∧ subword [false, true, false] p₁ 1 = [true] :=
      isOccurrence_iff.mp h1
    have h2' : p₂ + 1 ≤ 3 ∧ subword [false, true, false] p₂ 1 = [true] :=
      isOccurrence_iff.mp h2
    have hp1 : p₁ = 1 := by
      rcases (show p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2 by omega) with rfl | rfl | rfl
      · rw [subword_one (by decide)] at h1'; simp at h1'
      · rfl
      · rw [subword_one (by decide)] at h1'; simp at h1'
    have hp2 : p₂ = 1 := by
      rcases (show p₂ = 0 ∨ p₂ = 1 ∨ p₂ = 2 by omega) with rfl | rfl | rfl
      · rw [subword_one (by decide)] at h2'; simp at h2'
      · rfl
      · rw [subword_one (by decide)] at h2'; simp at h2'
    rw [hp1, hp2]
  | succ m ih =>
    have hF : fibWord (m + 3) = fibMorph (fibWord (m + 2)) := (fibMorph_fibWord (m + 2)).symm
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · have hm1_odd : Odd (m + 1) := by obtain ⟨k, rfl⟩ := hm_even; exact ⟨k, by omega⟩
      have hdecode : ∀ p, IsOccurrence (fibWord (m + 3)) (kernelWord (m + 1)) p →
          ∃ i, IsOccurrence (fibWord (m + 2)) (kernelWord m) i ∧
            p = (fibMorph ((fibWord (m + 2)).take i)).length := by
        intro p hp'
        rw [hF] at hp'
        obtain ⟨hple, hsub⟩ := isOccurrence_iff.mp hp'
        obtain ⟨hk2, hk0, hk1⟩ := kernelWord_prefix_two_odd hm1_odd
        obtain ⟨_, hkl2, hkl1⟩ := kernelWord_suffix_two_odd hm1_odd
        have hget : ∀ j (hj : j < (kernelWord (m + 1)).length),
            (fibMorph (fibWord (m + 2)))[p + j]'(by omega) = (kernelWord (m + 1))[j] := by
          intro j hj
          rw [← subword_getElem hj hple]
          simp only [hsub]
        have hb_start := isMorphBoundary_of_getElem_false_false (fibWord (m + 2)) p (by omega)
          (by simpa [hk0] using hget 0 (by omega)) (by simpa [hk1] using hget 1 (by omega))
        have hb_end := isMorphBoundary_of_getElem_false_false (fibWord (m + 2))
          (p + (kernelWord (m + 1)).length - 2) (by omega)
          (by
            have h := (hget ((kernelWord (m + 1)).length - 2) (by omega)).trans hkl2
            convert h using 2; omega)
          (by
            have h := (hget ((kernelWord (m + 1)).length - 1) (by omega)).trans hkl1
            convert h using 2; omega)
        obtain ⟨i, hi_le, hp_eq⟩ := hb_start.1
        obtain ⟨j, hj_le, hq_eq⟩ := hb_end.2
        have hq_simp : p + (kernelWord (m + 1)).length - 2 + 1 =
            p + (kernelWord (m + 1)).length - 1 := by omega
        rw [hq_simp] at hq_eq
        have hij : i ≤ j := by
          by_contra hlt
          have := fibMorph_take_length_strictMono (show j < i by omega) hi_le
          omega
        have hblock := subword_fibMorph_of_boundaries hij hj_le
        rw [← hp_eq, ← hq_eq,
          show p + (kernelWord (m + 1)).length - 1 - p = (kernelWord (m + 1)).length - 1
            by omega] at hblock
        have hsub_drop : subword (fibMorph (fibWord (m + 2))) p
            ((kernelWord (m + 1)).length - 1) = (kernelWord (m + 1)).dropLast := by
          have h1 := subword_eq_subword_of_eq (T := fibMorph (fibWord (m + 2))) (i := p)
            (l := (kernelWord (m + 1)).length) (a := 0) (b := (kernelWord (m + 1)).length - 1)
            (by omega) hple
          simp only [add_zero] at h1
          rw [← h1, hsub, List.dropLast_eq_take, subword_zero_eq_take]
        have hkm : (kernelWord (m + 1)).dropLast = fibMorph (kernelWord m) := by
          rw [← fibMorph_kernelWord_of_even hm_even,
            List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          simp
        rw [hsub_drop, hkm] at hblock
        have hdec : subword (fibWord (m + 2)) i (j - i) = kernelWord m :=
          (fibMorph_injective hblock).symm
        have hlen_ji : j - i = (kernelWord m).length := by
          rw [← hdec, subword_length (by omega)]
        refine ⟨i, isOccurrence_iff.mpr ⟨by omega, by rw [← hlen_ji, hdec]⟩, hp_eq⟩
      intro p₁ p₂ h1 h2
      obtain ⟨i₁, hi₁, hp₁⟩ := hdecode p₁ h1
      obtain ⟨i₂, hi₂, hp₂⟩ := hdecode p₂ h2
      have hiEq : i₁ = i₂ := ih i₁ i₂ hi₁ hi₂
      rw [hp₁, hp₂, hiEq]
    · have hm1_even : Even (m + 1) := by obtain ⟨k, rfl⟩ := hm_odd; exact ⟨k + 1, by omega⟩
      have hdecode : ∀ p, IsOccurrence (fibWord (m + 3)) (kernelWord (m + 1)) p →
          ∃ i, IsOccurrence (fibWord (m + 2)) (kernelWord m) i ∧
            p = (fibMorph ((fibWord (m + 2)).take i)).length + 1 := by
        intro p hp'
        rw [hF] at hp'
        obtain ⟨hple, hsub⟩ := isOccurrence_iff.mp hp'
        have hk_pos : 1 ≤ (kernelWord (m + 1)).length := by
          rw [kernelWord_length]; exact Nat.fib_pos.mpr (by omega)
        have hget : ∀ j (hj : j < (kernelWord (m + 1)).length),
            (fibMorph (fibWord (m + 2)))[p + j]'(by omega) = (kernelWord (m + 1))[j] := by
          intro j hj
          rw [← subword_getElem hj hple]
          simp only [hsub]
        have hb_start := isMorphBoundary_of_getElem_true (fibWord (m + 2)) p (by omega)
          (by simpa using (hget 0 (by omega)).trans (kernelWord_head_even hm1_even))
        have hb_end := isMorphBoundary_of_getElem_true (fibWord (m + 2))
          (p + (kernelWord (m + 1)).length - 1) (by omega)
          (by
            have h := (hget ((kernelWord (m + 1)).length - 1) (by omega)).trans
              (kernelWord_last_even hm1_even)
            convert h using 2; omega)
        obtain ⟨hp1, ⟨i, hi_le, hp_eq⟩, _, hprev_false⟩ := hb_start
        obtain ⟨_, _, ⟨j, hj_le, hq_eq⟩, _⟩ := hb_end
        have hq_simp : p + (kernelWord (m + 1)).length - 1 + 1 =
            p + (kernelWord (m + 1)).length := by omega
        rw [hq_simp] at hq_eq
        have hij : i ≤ j := by
          by_contra hlt
          have := fibMorph_take_length_strictMono (show j < i by omega) hi_le
          omega
        have hblock := subword_fibMorph_of_boundaries hij hj_le
        rw [← hp_eq, ← hq_eq,
          show p + (kernelWord (m + 1)).length - (p - 1) = (kernelWord (m + 1)).length + 1
            by omega] at hblock
        have hsub_cons : subword (fibMorph (fibWord (m + 2))) (p - 1)
            ((kernelWord (m + 1)).length + 1) = false :: kernelWord (m + 1) := by
          refine List.ext_getElem ?_ ?_
          · rw [subword_length (by omega), List.length_cons]
          · intro r hr₁ hr₂
            rw [subword_length (by omega)] at hr₁
            rw [subword_getElem hr₁ (by omega)]
            cases r with
            | zero => simpa using hprev_false
            | succ r =>
              have hr' : r < (kernelWord (m + 1)).length := by omega
              have hidx : p - 1 + (r + 1) = p + r := by omega
              simpa [hidx] using hget r hr'
        rw [hsub_cons, ← fibMorph_kernelWord_of_odd hm_odd] at hblock
        have hdec : subword (fibWord (m + 2)) i (j - i) = kernelWord m :=
          (fibMorph_injective hblock).symm
        have hlen_ji : j - i = (kernelWord m).length := by
          rw [← hdec, subword_length (by omega)]
        refine ⟨i, isOccurrence_iff.mpr ⟨by omega, by rw [← hlen_ji, hdec]⟩, by omega⟩
      intro p₁ p₂ h1 h2
      obtain ⟨i₁, hi₁, hp₁⟩ := hdecode p₁ h1
      obtain ⟨i₂, hi₂, hp₂⟩ := hdecode p₂ h2
      have hiEq : i₁ = i₂ := ih i₁ i₂ hi₁ hi₂
      rw [hp₁, hp₂, hiEq]

/-- **Lemma `lemma:propkernels` Part 2 (`main.tex:361`)**: for `m ≥ 2`, `K_{m-2}` is the largest
kernel word contained in `F_m` (no `K_k` with `k > m - 2` occurs in `F_m`). -/
theorem not_kernelWord_infix_fibWord_of_gt {m k : ℕ} (hm : 2 ≤ m) (hk : m - 2 < k) :
    ¬ (kernelWord k <:+: fibWord m) := by
  intro hinf
  rcases lt_trichotomy k (m - 1) with hlt | rfl | hgt
  · omega
  · -- `k = m - 1`: `K_{m-1}` would occur in `F_{m+1}` ending at `≤ |F_m|`.
    have hpre : fibWord m <+: fibWord (m + 1) := fibWord_prefix_succ m
    obtain ⟨p, hp⟩ := isInfix_iff_exists_isOccurrence.mp hinf
    have hocc_succ : IsOccurrence (fibWord (m - 1 + 2)) (kernelWord (m - 1)) p := by
      rw [show m - 1 + 2 = m + 1 by omega]
      obtain ⟨t, ht⟩ := hpre
      rw [← ht]
      exact hp.append_left
    have hp_eq := kernelWord_unique_occurrence_in_fibWord (m - 1) hocc_succ
    have hp_le : p + (kernelWord (m - 1)).length ≤ (fibWord m).length := (isOccurrence_iff.mp hp).1
    rw [hp_eq, kernelWord_length, fibWord_length, show m - 1 + 3 = m + 2 by omega,
      show m - 1 + 2 = m + 1 by omega] at hp_le
    have hfib_m1 : 2 ≤ Nat.fib (m + 1) := by
      have := Nat.fib_mono (show 3 ≤ m + 1 by omega)
      have : Nat.fib 3 = 2 := by decide
      omega
    omega
  · rcases eq_or_lt_of_le (show m ≤ k by omega) with rfl | hkm
    · -- `k = m`: same length, different last letters (`δ_{m+1} ≠ δ_m`).
      have hlen : (kernelWord m).length = (fibWord m).length := by simp
      obtain ⟨s, t, hst⟩ := hinf
      have hst_len := congrArg List.length hst
      simp only [List.length_append, hlen] at hst_len
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs0 ht0
      simp only [List.nil_append, List.append_nil] at hst
      have hK_ne : kernelWord m ≠ [] :=
        List.ne_nil_of_length_pos (by rw [kernelWord_length]; exact Nat.fib_pos.mpr (by omega))
      have hlast_K : (kernelWord m).getLast hK_ne = deltaLetter (m + 1) := by
        have hpal := List.Palindrome.iff_reverse_eq.mp (palindrome_kernelWord m)
        rw [List.getLast_eq_getElem]
        calc
          (kernelWord m)[(kernelWord m).length - 1]
              = (kernelWord m).reverse[0]'(by
                rw [List.length_reverse, kernelWord_length]; exact Nat.fib_pos.mpr (by omega)) := by
                rw [List.getElem_reverse]; congr 1
          _ = (kernelWord m)[0]'(by rw [kernelWord_length]; exact Nat.fib_pos.mpr (by omega)) := by
                simp [hpal]
          _ = deltaLetter (m + 1) := rfl
      have hlast_F : (fibWord m).getLast (fibWord_ne_nil m) = deltaLetter m := by
        have h1 := congrArg List.getLast? (fibWord_dropLast_append_delta m)
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, List.getLast?_eq_some_getLast (fibWord_ne_nil m)] at h1
        exact (Option.some.inj h1).symm
      have hEq : deltaLetter (m + 1) = deltaLetter m := by
        rw [← hlast_K, ← hlast_F]
        congr 1
      exact deltaLetter_succ_ne m hEq
    · -- `k > m`: `|K_k| > |F_m|`.
      have hle := hinf.length_le
      rw [kernelWord_length, fibWord_length] at hle
      have hlt : Nat.fib (m + 2) < Nat.fib (k + 2) := by
        have h1 : Nat.fib (m + 2) < Nat.fib (m + 3) := by
          have hadd : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) :=
            Nat.fib_add_two
          have : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
          omega
        exact lt_of_lt_of_le h1 (Nat.fib_mono (by omega))
      omega

end KernelUniqueness

section FibonacciLazyAndOptimal

/-- Almost-commutativity of consecutive Fibonacci words: `F_{m+1} F_m` and `F_m F_{m+1}` agree
on all but their last two characters. -/
theorem fibWord_almost_comm (m : ℕ) :
    (fibWord (m + 1) ++ fibWord m).take (Nat.fib (m + 4) - 2) =
      (fibWord m ++ fibWord (m + 1)).take (Nat.fib (m + 4) - 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hfib : Nat.fib (m + 5) - 2 = Nat.fib (m + 3) + (Nat.fib (m + 4) - 2) := by
      have h5 : Nat.fib (m + 5) = Nat.fib (m + 4) + Nat.fib (m + 3) := by
        rw [show m + 5 = (m + 3) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
      have h4 : 2 ≤ Nat.fib (m + 4) := by
        have := Nat.fib_mono (show 3 ≤ m + 4 by omega)
        have : Nat.fib 3 = 2 := by decide
        omega
      omega
    have hL : fibWord (m + 2) ++ fibWord (m + 1) =
        fibWord (m + 1) ++ (fibWord m ++ fibWord (m + 1)) := by
      rw [fibWord, List.append_assoc]
    have hR : fibWord (m + 1) ++ fibWord (m + 2) =
        fibWord (m + 1) ++ (fibWord (m + 1) ++ fibWord m) := by
      rw [fibWord]
    have hlen_m1 : (fibWord (m + 1)).length = Nat.fib (m + 3) := by rw [fibWord_length]
    rw [hL, hR, hfib]
    conv_lhs =>
      rw [List.take_append, hlen_m1, List.take_of_length_le (by rw [hlen_m1]; omega),
        Nat.add_sub_cancel_left]
    conv_rhs =>
      rw [List.take_append, hlen_m1, List.take_of_length_le (by rw [hlen_m1]; omega),
        Nat.add_sub_cancel_left]
    rw [ih]

/-- Every Fibonacci word `F_m` (`m ≥ 2`) has a size-2 string attractor
`{Nat.fib m - 1, Nat.fib (m + 1) - 1}` (Mantaci et al. 2021, proved unconditionally). -/
theorem isStringAttractor_fibWord_pair (m : ℕ) (hm : 2 ≤ m) :
    IsStringAttractor (fibWord m) {Nat.fib m - 1, Nat.fib (m + 1) - 1} := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [isStringAttractor_iff]
    refine ⟨fun p hp ↦ ?_, fun w hw1 hinf ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    · obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
      have hi_le := (isOccurrence_iff.mp hi).1
      have hlen3 : (fibWord 2).length = 3 := rfl
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ⟨0, hi, 0, by simp, le_rfl, by omega⟩
      · exact ⟨1, hi, 1, by simp [Nat.fib], le_rfl, by omega⟩
      · have hw_len1 : w.length = 1 := by omega
        have hw_eq : w = [false] := by
          have := (isOccurrence_iff.mp hi).2; rw [hw_len1] at this; exact this.symm
        exact ⟨0, isOccurrence_iff.mpr ⟨by omega, by rw [hw_eq]; decide⟩, 0, by simp,
          le_rfl, by omega⟩
  | succ m hm ih =>
    have hfib_m : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
    have hfib_m1 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
    have hfib_m2 : 2 ≤ Nat.fib (m + 2) := by
      have := Nat.fib_mono (show 3 ≤ m + 2 by omega)
      have : Nat.fib 3 = 2 := by decide
      omega
    have hfib_m3 : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
      rw [show m + 3 = (m + 1) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
    have hfib_m2_eq : Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m := by
      rw [Nat.fib_add_two, Nat.add_comm]
    -- Show that the first `f_{m-1} - 1` letters of `F_{m+1}` repeat shifted right by `f_{m-1}`.
    have hshift : (fibWord (m + 1)).take (Nat.fib (m + 1) - 1) =
        subword (fibWord (m + 1)) (Nat.fib (m + 1)) (Nat.fib (m + 1) - 1) := by
      have hcomm := fibWord_almost_comm (m - 1)
      rw [show m - 1 + 1 = m by omega, show m - 1 + 4 = m + 3 by omega] at hcomm
      have hF : fibWord (m + 1) = fibWord (m - 1) ++ (fibWord (m - 2) ++ fibWord (m - 1)) := by
        have h1 : fibWord (m + 1) = fibWord m ++ fibWord (m - 1) := by
          conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, fibWord]
          rw [show m - 1 + 1 = m by omega]
        have h2 : fibWord m = fibWord (m - 1) ++ fibWord (m - 2) := by
          conv_lhs => rw [show m = (m - 2) + 2 by omega, fibWord]
          rw [show m - 2 + 1 = m - 1 by omega]
        rw [h1, h2, List.append_assoc]
      have hcomm' := fibWord_almost_comm (m - 2)
      rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 4 = m + 2 by omega] at hcomm'
      have htake_le : Nat.fib (m + 1) - 1 ≤ Nat.fib (m + 2) - 2 := by
        have : 1 ≤ Nat.fib m := hfib_m
        omega
      have hagree : (fibWord (m - 1) ++ fibWord (m - 2)).take (Nat.fib (m + 1) - 1) =
          (fibWord (m - 2) ++ fibWord (m - 1)).take (Nat.fib (m + 1) - 1) := by
        have h := congrArg (List.take (Nat.fib (m + 1) - 1)) hcomm'
        simpa [List.take_take, Nat.min_eq_left htake_le] using h
      have hF_sub : subword (fibWord (m + 1)) (Nat.fib (m + 1)) (Nat.fib (m + 1) - 1) =
          (fibWord (m - 2) ++ fibWord (m - 1)).take (Nat.fib (m + 1) - 1) := by
        have hlen_m1 : (fibWord (m - 1)).length = Nat.fib (m + 1) := by
          rw [fibWord_length, show m - 1 + 2 = m + 1 by omega]
        rw [hF, show Nat.fib (m + 1) = (fibWord (m - 1)).length + 0 by rw [hlen_m1, add_zero],
          subword_append_right, subword_zero_eq_take]
      have hF_take : (fibWord (m + 1)).take (Nat.fib (m + 1) - 1) =
          (fibWord (m - 1) ++ fibWord (m - 2)).take (Nat.fib (m + 1) - 1) := by
        have hpre : fibWord (m - 1) ++ fibWord (m - 2) <+: fibWord (m + 1) := by
          rw [hF, ← List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨t, ht⟩ := hpre
        rw [← ht, List.take_append_of_le_length]
        rw [List.length_append, fibWord_length, fibWord_length,
          show m - 1 + 2 = m + 1 by omega]
        omega
      rw [hF_sub, hF_take, hagree]
    rw [isStringAttractor_iff]
    refine ⟨fun p hp ↦ ?_, fun w hw1 hinf ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [fibWord_length, show m + 1 + 2 = m + 3 by omega]
      rcases hp with rfl | rfl
      · omega
      · rw [show m + 1 + 1 = m + 2 by omega]; omega
    · obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
      -- Case 1: this occurrence already crosses `Nat.fib (m + 2) - 1`.
      by_cases hcross : i ≤ Nat.fib (m + 2) - 1 ∧ Nat.fib (m + 2) - 1 < i + w.length
      · exact ⟨i, hi, Nat.fib (m + 2) - 1, by simp, hcross.1, hcross.2⟩
      · -- Otherwise `w` occurs in `F_m` (left half or right `F_{m-1} <+: F_m`).
        have hw_in_Fm : w <:+: fibWord m := by
          by_cases hleft : i + w.length ≤ Nat.fib (m + 2)
          · have h1 := hi.take hleft
            rw [fibWord_take_eq_of_le (Nat.le_succ m)] at h1
            exact h1.isInfix
          · have hright : Nat.fib (m + 2) ≤ i := by omega
            have hF_eq : fibWord (m + 1) = fibWord m ++ fibWord (m - 1) := by
              conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, fibWord]
              rw [show m - 1 + 1 = m by omega]
            have hocc_r : IsOccurrence (fibWord (m - 1)) w (i - Nat.fib (m + 2)) := by
              rw [isOccurrence_iff]
              have hhi1 := (isOccurrence_iff.mp hi).1
              have hhi2 := (isOccurrence_iff.mp hi).2
              rw [fibWord_length, show m + 1 + 2 = m + 3 by omega] at hhi1
              refine ⟨by rw [fibWord_length, show m - 1 + 2 = m + 1 by omega]; omega, ?_⟩
              have hidx : i = (fibWord m).length + (i - Nat.fib (m + 2)) := by
                rw [fibWord_length]; omega
              rw [hF_eq, hidx, subword_append_right] at hhi2
              exact hhi2
            exact hocc_r.isInfix.trans (fibWord_prefix_of_le (by omega : m - 1 ≤ m)).isInfix
        -- Apply IH on `F_m`: `w` has an occurrence in `F_m` hitting `f_{m-2} - 1` or `f_{m-1} - 1`.
        obtain ⟨j, hj, p, hp, hjp, hpj⟩ := (isStringAttractor_iff.mp ih).2 w hw1 hw_in_Fm
        have hj_big : IsOccurrence (fibWord (m + 1)) w j := by
          obtain ⟨t, ht⟩ := fibWord_prefix_succ m
          rw [← ht]
          exact hj.append_left
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · -- Hits `Nat.fib m - 1`: either it also hits `Nat.fib (m + 1) - 1`, or it shifts right.
          have hmono_fib : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
          by_cases hhit : Nat.fib (m + 1) - 1 < j + w.length
          · exact ⟨j, hj_big, Nat.fib (m + 1) - 1, by simp, by omega, hhit⟩
          · -- Shift `[j, j + w.length)` right by `Nat.fib (m + 1)`.
            have hsub_in : j + w.length ≤ Nat.fib (m + 1) - 1 := by omega
            have hocc_shift : IsOccurrence (fibWord (m + 1)) w (Nat.fib (m + 1) + j) := by
              rw [isOccurrence_iff]
              refine ⟨by rw [fibWord_length, show m + 1 + 2 = m + 3 by omega]; omega, ?_⟩
              have h1 := subword_eq_subword_of_eq (T := fibWord (m + 1))
                (i := Nat.fib (m + 1)) (l := Nat.fib (m + 1) - 1) (a := j) (b := w.length)
                hsub_in (by rw [fibWord_length, show m + 1 + 2 = m + 3 by omega]; omega)
              rw [← h1, ← hshift, subword_take hsub_in]
              exact (isOccurrence_iff.mp hj_big).2
            exact ⟨Nat.fib (m + 1) + j, hocc_shift, Nat.fib (m + 2) - 1, by simp,
              by omega, by omega⟩
        · exact ⟨j, hj_big, Nat.fib (m + 1) - 1, by simp, hjp, hpj⟩

/-- Every Fibonacci word `F_m` (`m ≥ 1`) has optimal string attractor size `γ*(F_m) = 2`
(`main.tex:329, 400`, proved unconditionally under standard Lean axioms). -/
theorem minStringAttractorSize_fibWord {m : ℕ} (hm : 1 ≤ m) :
    minStringAttractorSize (fibWord m) = 2 := by
  have hle : minStringAttractorSize (fibWord m) ≤ 2 := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · calc
        minStringAttractorSize (fibWord 1) ≤ (Finset.range (fibWord 1).length).card :=
          minStringAttractorSize_le (isStringAttractor_range _)
        _ = 2 := by simp [fibWord]
    · calc
        minStringAttractorSize (fibWord m) ≤
            ({Nat.fib m - 1, Nat.fib (m + 1) - 1} : Finset ℕ).card :=
          minStringAttractorSize_le (isStringAttractor_fibWord_pair m hm2)
        _ ≤ 2 := Finset.card_le_two
  have hge : 2 ≤ minStringAttractorSize (fibWord m) := by
    obtain ⟨Γ, hΓ, hcard⟩ := exists_minStringAttractor (fibWord m)
    rw [← hcard]
    have hpre : fibWord 1 <+: fibWord m := fibWord_prefix_of_le hm
    have hfa : [false] <:+: fibWord m := (show [false] <:+: fibWord 1 by
      exact ⟨[], [true], rfl⟩).trans hpre.isInfix
    have hfb : [true] <:+: fibWord m := (show [true] <:+: fibWord 1 by
      exact ⟨[false], [], rfl⟩).trans hpre.isInfix
    obtain ⟨ia, hia, pa, hpa, hle_a, hlt_a⟩ := (isStringAttractor_iff.mp hΓ).2 [false] le_rfl hfa
    obtain ⟨ib, hib, pb, hpb, hle_b, hlt_b⟩ := (isStringAttractor_iff.mp hΓ).2 [true] le_rfl hfb
    have hpa_eq : pa = ia := by simp at hlt_a; omega
    have hpb_eq : pb = ib := by simp at hlt_b; omega
    have hne : pa ≠ pb := by
      intro heq
      have hiab : ia = ib := by omega
      have ha_sub : subword (fibWord m) ia 1 = [false] := (isOccurrence_iff.mp hia).2
      have hb_sub : subword (fibWord m) ib 1 = [true] := (isOccurrence_iff.mp hib).2
      rw [← hiab] at hb_sub
      have hft : ([false] : List Bool) = [true] := ha_sub.symm.trans hb_sub
      simp at hft
    have hsub : ({pa, pb} : Finset ℕ) ⊆ Γ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      2 = ({pa, pb} : Finset ℕ).card := (Finset.card_pair hne).symm
      _ ≤ Γ.card := Finset.card_le_card hsub
  omega

/-- **Theorem `theorem:fibcost` & Lemma `lemma:fibmarking` (`main.tex:376-405`)**: for `m ≥ 3`,
the exact 0-based set of positions marked by `Lazy` on `F_m` is
`{0, 1} ∪ {Nat.fib (j + 2) - 2 | 3 ≤ j ≤ m}`, with last mark `Nat.fib (m + 2) - 2` (the
second-to-last position of `F_m`). -/
theorem lazyStringState_fibWord (m : ℕ) (hm : 3 ≤ m) :
    lazyStringState (fibWord m) (fibWord m).length =
      ({0, 1} ∪ (Finset.Icc 3 m).image (fun j ↦ Nat.fib (j + 2) - 2),
        some (Nat.fib (m + 2) - 2)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    decide
  | succ m hm ih =>
    -- Up to step `f_m`, `F_{m+1}` agrees with `F_m`, so `lazyStringState` matches IH.
    have hfib_m : 5 ≤ Nat.fib (m + 2) := by
      have := Nat.fib_mono (show 5 ≤ m + 2 by omega)
      have : Nat.fib 5 = 5 := by decide
      omega
    have hfib_m1 : 3 ≤ Nat.fib (m + 1) := by
      have := Nat.fib_mono (show 4 ≤ m + 1 by omega)
      have : Nat.fib 4 = 3 := by decide
      omega
    have hfib_m2 : 2 ≤ Nat.fib m := by
      have := Nat.fib_mono (show 3 ≤ m by omega)
      have : Nat.fib 3 = 2 := by decide
      omega
    have hfib_sum : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
      rw [show m + 3 = (m + 1) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
    have hfib_m_sum : Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m := by
      rw [Nat.fib_add_two, Nat.add_comm]
    have hlen_m1 : (fibWord (m + 1)).length = Nat.fib (m + 3) := by rw [fibWord_length]
    have hbase : lazyStringState (fibWord (m + 1)) (Nat.fib (m + 2)) =
        ({0, 1} ∪ (Finset.Icc 3 m).image (fun j ↦ Nat.fib (j + 2) - 2),
          some (Nat.fib (m + 2) - 2)) := by
      have htake := lazyStringState_take (fibWord (m + 1)) (r := Nat.fib (m + 2)) le_rfl
      rw [fibWord_take_eq_of_le (Nat.le_succ m)] at htake
      have ih' := ih
      rw [fibWord_length m] at ih'
      rw [← htake]
      exact ih'
    -- Key palindrome argument (`main.tex:387-394`): the word `w = F_{m+1}[f_m - 1 .. f_{m+1} - 3]`
    -- of length `f_{m-1} - 1` already occurs inside `F_m[0 .. f_m - 3]`.
    let w := subword (fibWord (m + 1)) (Nat.fib (m + 2) - 1) (Nat.fib (m + 1) - 1)
    have hw_in_Fm : w <:+: (fibWord (m + 1)).take (Nat.fib (m + 2) - 2) := by
      let P1 := (fibWord (m + 1)).take (Nat.fib (m + 3) - 2)
      let P0 := (fibWord m).take (Nat.fib (m + 2) - 2)
      have hP1_pal : P1.reverse = P1 := by
        have h := palindrome_fibWord_prefix (m + 1)
        rw [hlen_m1, List.Palindrome.iff_reverse_eq] at h
        exact h
      have hP0_pal : P0.reverse = P0 := by
        have h := palindrome_fibWord_prefix m
        rw [fibWord_length, List.Palindrome.iff_reverse_eq] at h
        exact h
      -- `w` is a suffix of `P1`.
      have hw_suf_P1 : w <:+ P1 := by
        have hlen_P1 : P1.length = Nat.fib (m + 3) - 2 := by
          simp only [P1, List.length_take, hlen_m1]; omega
        have hlen_take : (P1.take (Nat.fib (m + 2) - 1)).length = Nat.fib (m + 2) - 1 := by
          rw [List.length_take, hlen_P1]; omega
        have hlen_w : w.length = Nat.fib (m + 1) - 1 :=
          subword_length (by rw [hlen_m1]; omega)
        have hP1_split : P1 = P1.take (Nat.fib (m + 2) - 1) ++ w := by
          refine List.ext_getElem ?_ ?_
          · rw [List.length_append, hlen_P1, hlen_take, hlen_w]
            omega
          · intro j hj₁ hj₂
            by_cases hj : j < Nat.fib (m + 2) - 1
            · rw [List.getElem_append_left (by rw [hlen_take]; omega)]
              simp only [P1, List.getElem_take]
            · rw [List.getElem_append_right (by rw [hlen_take]; omega)]
              have hj' : j - (P1.take (Nat.fib (m + 2) - 1)).length < Nat.fib (m + 1) - 1 := by
                rw [hlen_take]; omega
              rw [subword_getElem hj' (by rw [hlen_m1]; omega)]
              simp only [P1, List.getElem_take]
              congr 1
              rw [hlen_take]
              omega
        exact ⟨P1.take (Nat.fib (m + 2) - 1), hP1_split.symm⟩
      -- Hence `w.reverse <+: P1`.
      have hwrev_pre_P1 : w.reverse <+: P1 := by
        rw [← hP1_pal]
        exact List.reverse_prefix.mpr (by simpa using hw_suf_P1)
      -- Since `P0 <+: P1` and `|w.reverse| = f_{m-1} - 1 ≤ f_m - 2 = |P0|`, `w.reverse <+: P0`.
      have hP0_eq : P0 = (fibWord (m + 1)).take (Nat.fib (m + 2) - 2) := by
        simp only [P0, ← fibWord_take_eq_of_le (Nat.le_succ m), List.take_take,
          Nat.min_eq_left (Nat.sub_le _ _)]
      have hP0_pre_P1 : P0 <+: P1 := by
        rw [hP0_eq]
        exact List.take_prefix_take_left (by omega)
      have hwrev_pre_P0 : w.reverse <+: P0 := by
        refine List.prefix_of_prefix_length_le hwrev_pre_P1 hP0_pre_P1 ?_
        rw [List.length_reverse, subword_length (by rw [hlen_m1]; omega), hP0_eq,
          List.length_take, hlen_m1]
        omega
      -- Since `P0` is a palindrome, `w <:+ P0`, hence `w <:+: P0`.
      have hw_suf_P0 : w <:+ P0 := by
        rw [← hP0_pal, ← List.reverse_prefix]
        simpa using hwrev_pre_P0
      rw [← hP0_eq]
      exact hw_suf_P0.isInfix
    -- Step A: No new marks in `[Nat.fib (m + 2), Nat.fib (m + 3) - 2]`.
    have hno_mark : ∀ r, Nat.fib (m + 2) ≤ r → r ≤ Nat.fib (m + 3) - 2 →
        lazyStringState (fibWord (m + 1)) r =
          ({0, 1} ∪ (Finset.Icc 3 m).image (fun j ↦ Nat.fib (j + 2) - 2),
            some (Nat.fib (m + 2) - 2)) := by
      intro r hr1 hr2
      induction r, hr1 using Nat.le_induction with
      | base => exact hbase
      | succ r hr1 ih_r =>
        have ih' := ih_r (by omega)
        have hr_lt : r < (fibWord (m + 1)).length := by rw [hlen_m1]; omega
        rw [lazyStringState_succ, ih']
        simp only [hr_lt, ↓reduceIte]
        have hstart : Nat.fib (m + 2) - 2 + 1 = Nat.fib (m + 2) - 1 := by omega
        rw [hstart]
        have hsub_pre : subword (fibWord (m + 1)) (Nat.fib (m + 2) - 1)
            (r + 1 - (Nat.fib (m + 2) - 1)) <+: w :=
          subword_prefix_of_le (fibWord (m + 1)) (Nat.fib (m + 2) - 1) (by omega)
        have hinf : subword (fibWord (m + 1)) (Nat.fib (m + 2) - 1)
            (r + 1 - (Nat.fib (m + 2) - 1)) <:+: (fibWord (m + 1)).take r :=
          hsub_pre.isInfix.trans (hw_in_Fm.trans
            (List.take_prefix_take_left (by omega)).isInfix)
        simp only [hinf, ↓reduceIte]
    -- Step B: At `r = Nat.fib (m + 3) - 2`, the candidate is `K_{m-1}` which is novel, so mark!
    have hmark : lazyStringState (fibWord (m + 1)) (Nat.fib (m + 3) - 1) =
        ({0, 1} ∪ (Finset.Icc 3 (m + 1)).image (fun j ↦ Nat.fib (j + 2) - 2),
          some (Nat.fib (m + 3) - 2)) := by
      have hprev := hno_mark (Nat.fib (m + 3) - 2) (by omega) le_rfl
      have hsucc : Nat.fib (m + 3) - 1 = (Nat.fib (m + 3) - 2) + 1 := by omega
      rw [hsucc, lazyStringState_succ, hprev]
      have hlt : Nat.fib (m + 3) - 2 < (fibWord (m + 1)).length := by rw [hlen_m1]; omega
      simp only [hlt, ↓reduceIte]
      have hstart : Nat.fib (m + 2) - 2 + 1 = Nat.fib (m + 2) - 1 := by omega
      have hlen_w : Nat.fib (m + 3) - 2 + 1 - (Nat.fib (m + 2) - 1) = Nat.fib (m + 1) := by omega
      rw [hstart, hlen_w]
      have hcand_eq : subword (fibWord (m + 1)) (Nat.fib (m + 2) - 1) (Nat.fib (m + 1)) =
          kernelWord (m - 1) := by
        have hocc := kernelWord_occurs_in_fibWord (m - 1)
        rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 3 = m + 2 by omega] at hocc
        have h2 := (isOccurrence_iff.mp hocc).2
        rw [kernelWord_length, show m - 1 + 2 = m + 1 by omega] at h2
        exact h2
      have hnot_inf : ¬ (kernelWord (m - 1) <:+: (fibWord (m + 1)).take (Nat.fib (m + 3) - 2)) := by
        intro hinf
        obtain ⟨p, hp, hple⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
        rw [show m + 1 = (m - 1) + 2 by omega] at hp
        have hp_eq := kernelWord_unique_occurrence_in_fibWord (m - 1) hp
        rw [hp_eq, kernelWord_length, show m - 1 + 3 = m + 2 by omega,
          show m - 1 + 2 = m + 1 by omega] at hple
        omega
      rw [hcand_eq]
      simp only [hnot_inf, ↓reduceIte]
      congr 1
      have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.image_insert, Finset.union_insert]
    -- Step C: At the last position `Nat.fib (m + 3) - 1`, the 1-letter suffix already appeared.
    have hlast : lazyStringState (fibWord (m + 1)) (Nat.fib (m + 3)) =
        lazyStringState (fibWord (m + 1)) (Nat.fib (m + 3) - 1) := by
      have hsucc : Nat.fib (m + 3) = (Nat.fib (m + 3) - 1) + 1 := by omega
      rw [hsucc, lazyStringState_succ, hmark]
      have hlt : Nat.fib (m + 3) - 1 < (fibWord (m + 1)).length := by rw [hlen_m1]; omega
      simp only [hlt, ↓reduceIte]
      have hstart : Nat.fib (m + 3) - 2 + 1 = Nat.fib (m + 3) - 1 := by omega
      have hlen1 : Nat.fib (m + 3) - 1 + 1 - (Nat.fib (m + 3) - 1) = 1 := by omega
      rw [hstart, hlen1]
      have hinf1 : subword (fibWord (m + 1)) (Nat.fib (m + 3) - 1) 1 <:+:
          (fibWord (m + 1)).take (Nat.fib (m + 3) - 1) := by
        have hlen_sub : (subword (fibWord (m + 1)) (Nat.fib (m + 3) - 1) 1).length = 1 :=
          subword_length (by rw [hlen_m1]; omega)
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen_sub
        rw [hc]
        have hpre2 : fibWord 1 <+: (fibWord (m + 1)).take (Nat.fib (m + 3) - 1) := by
          have h1 := fibWord_prefix_of_le (show 1 ≤ m + 1 by omega)
          have hlen1' : (fibWord 1).length = 2 := rfl
          exact List.prefix_of_prefix_length_le h1 (List.take_prefix _ _)
            (by rw [List.length_take, hlen1', hlen_m1]; omega)
        cases c
        · exact (show [false] <:+: fibWord 1 from ⟨[], [true], rfl⟩).trans hpre2.isInfix
        · exact (show [true] <:+: fibWord 1 from ⟨[false], [], rfl⟩).trans hpre2.isInfix
      simp only [hinf1, ↓reduceIte]
      exact hmark.symm
    rw [hlen_m1, hlast, hmark]

/-- **Theorem `theorem:fibcost` (`main.tex:397-401`), exact marked positions**: for `m ≥ 3`,
`Lazy` marks `{0, 1} ∪ {Nat.fib (j + 2) - 2 | 3 ≤ j ≤ m}` (0-based) on `F_m`. -/
theorem lazyStringAttractor_fibWord {m : ℕ} (hm : 3 ≤ m) :
    lazyStringAttractor (fibWord m) =
      {0, 1} ∪ (Finset.Icc 3 m).image (fun j ↦ Nat.fib (j + 2) - 2) :=
  congrArg Prod.fst (lazyStringState_fibWord m hm)

/-- **Lemma `lemma:fibmarking` (`main.tex:376-378`)**: on the `m`-th Fibonacci word `F_m`
(`m ≥ 3`), `Lazy` puts a marking on the second-to-last position `|F_m| - 2`. -/
theorem fibWord_second_to_last_mem_lazy {m : ℕ} (hm : 3 ≤ m) :
    (fibWord m).length - 2 ∈ lazyStringAttractor (fibWord m) := by
  rw [lazyStringAttractor_fibWord hm, fibWord_length]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, rfl⟩)

/-- **Theorem `theorem:fibcost` (`main.tex:397-401`), exact cost**: for `m ≥ 3`, `Lazy` has cost
exactly `m` on `F_m`. -/
theorem card_lazyStringAttractor_fibWord {m : ℕ} (hm : 3 ≤ m) :
    (lazyStringAttractor (fibWord m)).card = m := by
  rw [lazyStringAttractor_fibWord hm]
  have hdisj : Disjoint ({0, 1} : Finset ℕ)
      ((Finset.Icc 3 m).image (fun j ↦ Nat.fib (j + 2) - 2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨j, hj, rfl⟩ := hx2
    have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfib5 : 5 ≤ Nat.fib (j + 2) := by
      have := Nat.fib_mono (show 5 ≤ j + 2 by omega)
      have : Nat.fib 5 = 5 := by decide
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    omega
  have hinj : Set.InjOn (fun j ↦ Nat.fib (j + 2) - 2) (Finset.Icc 3 m : Set ℕ) := by
    intro a ha b hb hEq
    dsimp only at hEq
    have ha3 : 3 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb3 : 3 ≤ b := (Finset.mem_Icc.mp hb).1
    have hmono : ∀ u v, 3 ≤ u → u < v → Nat.fib (u + 2) < Nat.fib (v + 2) := by
      intro u v hu huv
      have h1 : Nat.fib (u + 2) < Nat.fib (u + 3) := by
        have hadd : Nat.fib (u + 3) = Nat.fib (u + 1) + Nat.fib (u + 2) := Nat.fib_add_two
        have : 0 < Nat.fib (u + 1) := Nat.fib_pos.mpr (by omega)
        omega
      exact lt_of_lt_of_le h1 (Nat.fib_mono (by omega))
    have hfa : 5 ≤ Nat.fib (a + 2) := by
      have := Nat.fib_mono (show 5 ≤ a + 2 by omega)
      have : Nat.fib 5 = 5 := by decide
      omega
    have hfb : 5 ≤ Nat.fib (b + 2) := by
      have := Nat.fib_mono (show 5 ≤ b + 2 by omega)
      have : Nat.fib 5 = 5 := by decide
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono a b ha3 hlt; omega
    · have := hmono b a hb3 hgt; omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hpair : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [hpair]
  omega

/-- Exponential length upper bound `Nat.fib (m + 2) ≤ 2 ^ m` for `m ≥ 3`. -/
private theorem fib_add_two_le_two_pow {m : ℕ} (hm : 3 ≤ m) : Nat.fib (m + 2) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rcases eq_or_lt_of_le hm with rfl | hm4
    · decide
    · rw [show m + 1 + 2 = (m + 1) + 2 by omega, Nat.fib_add_two,
        show m + 1 + 1 = m + 2 by omega]
      have hprev : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_mono (by omega)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

/-- **Theorem (Section 4.3, `main.tex:537-539`)**: the approximation guarantee of the
self-referencing novel Lempel–Ziv factorization (and of `Lazy`) for the string attractor problem is
`Ω(log n)` — specifically, for `c = 1 / (2 · log 2) > 0` and arbitrarily long Fibonacci words
`F_m`, the LZ factorization size `z(F_m)` satisfies `z(F_m) ≥ c · log(|F_m|) · γ*(F_m)`. -/
theorem lz_approximation_lower_bound_log :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ (T : List Bool) (ps : List (List Bool)),
      N ≤ T.length ∧ IsSelfRefNovelLZ T ps ∧
        c * Real.log (T.length : ℝ) * (minStringAttractorSize T : ℝ) ≤ (ps.length : ℝ) := by
  refine ⟨1 / (2 * Real.log 2),
    div_pos zero_lt_one (mul_pos (by norm_num) (Real.log_pos (by norm_num))), fun N ↦ ?_⟩
  let m := max 3 N
  have hm3 : 3 ≤ m := le_max_left 3 N
  refine ⟨fibWord m, lazyStringPhrases (fibWord m), ?_,
    isSelfRefNovelLZ_lazyStringPhrases (fibWord m), ?_⟩
  · rw [fibWord_length]
    have hge : m ≤ Nat.fib (m + 2) := by
      have : ∀ n, n ≤ Nat.fib (n + 2) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          cases n with
          | zero => decide
          | succ n =>
            rw [show n + 1 + 1 + 2 = (n + 2) + 2 by omega, Nat.fib_add_two,
              show n + 2 + 1 = n + 3 by omega]
            have h1 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
            have h2 : n + 1 ≤ Nat.fib (n + 3) := by
              simpa [show n + 1 + 2 = n + 3 by omega] using ihn
            omega
      exact this m
    exact (le_max_right 3 N).trans hge
  · have hopt : minStringAttractorSize (fibWord m) = 2 :=
      minStringAttractorSize_fibWord (by omega)
    have hlazy : (lazyStringAttractor (fibWord m)).card = m :=
      card_lazyStringAttractor_fibWord hm3
    have hlz_ge : m ≤ (lazyStringPhrases (fibWord m)).length := by
      have h := (card_lazyStringAttractor_le_of_isSelfRefNovelLZ
        (isSelfRefNovelLZ_lazyStringPhrases (fibWord m))).1
      omega
    have hlen_le : ((fibWord m).length : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [fibWord_length]
      exact_mod_cast fib_add_two_le_two_pow hm3
    have hlen_pos : (0 : ℝ) < ((fibWord m).length : ℝ) := by
      rw [fibWord_length]
      exact_mod_cast Nat.fib_pos.mpr (show 0 < m + 2 by omega)
    have hlog_le : Real.log ((fibWord m).length : ℝ) ≤ (m : ℝ) * Real.log 2 := by
      have h := Real.log_le_log hlen_pos hlen_le
      rwa [Real.log_pow] at h
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_le_ps : (m : ℝ) ≤ ((lazyStringPhrases (fibWord m)).length : ℝ) := by
      exact_mod_cast hlz_ge
    rw [hopt]
    have hcalc :
        (1 / (2 * Real.log 2)) * Real.log ((fibWord m).length : ℝ) * (2 : ℕ) ≤ (m : ℝ) := by
      push_cast
      have hsimp : (1 / (2 * Real.log 2)) * Real.log ((fibWord m).length : ℝ) * 2 =
          Real.log ((fibWord m).length : ℝ) / Real.log 2 := by
        field_simp
      rw [hsimp, div_le_iff₀ hlog2_pos]
      exact hlog_le
    exact hcalc.trans hm_le_ps

end FibonacciLazyAndOptimal

end Papers.arxiv_2407_15599
