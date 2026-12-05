module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10331.PrimeSqMulPrime
public import Papers.arxiv_2408_10331.ThreeDistinctPrimes
public import Papers.arxiv_2408_10331.DifferentSizes
public import Papers.arxiv_2408_10331.HeteroRelabeling

/-!
# Explicit Two-Dice Examples, Remark 6.3, and Sicherman Uniqueness

This module formalizes the Sicherman `m = 6` uniqueness result from Section 1, the explicit
numerical examples (Example 4.7, Example 5.8, Example 6.4), and Remark 6.3 from
`arXiv:2408.10331v2` (`Revisiting_Dice_Cyclotomic.tex`), following Yikai Chao, Josh Gabel,
Carlye Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials*,
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2408_10331.isTwoDicePair_six_iff`,
  `Papers.arxiv_2408_10331.set_twoDicePairs_six`,
  `Papers.arxiv_2408_10331.ncard_twoDicePairs_six`: Section 1 uniqueness of the standard and
  Sicherman two-dice pairs for `m = 6`.
* `Papers.arxiv_2408_10331.ex12Pair1`–`Papers.arxiv_2408_10331.ex12Pair7`,
  `Papers.arxiv_2408_10331.ex12Pairs`, `Papers.arxiv_2408_10331.ex12Pairs_valid`,
  `Papers.arxiv_2408_10331.set_twoDicePairs_12`: Example 4.7 (Section 4, Table 4) — the 7
  nonstandard `12`-sided pairs together with `s(standardDie 12, standardDie 12)` exhausting all
  `8` pairs of size `12`.
* `Papers.arxiv_2408_10331.ex30Pair1`–`Papers.arxiv_2408_10331.ex30Pair12`,
  `Papers.arxiv_2408_10331.ex30ListedPairs`, `Papers.arxiv_2408_10331.ex30MissingPair`,
  `Papers.arxiv_2408_10331.ex30ListedPairs_valid`,
  `Papers.arxiv_2408_10331.ex30Pair12_eq_ex30Pair10`,
  `Papers.arxiv_2408_10331.ex30MissingPair_valid`,
  `Papers.arxiv_2408_10331.ex30MissingPair_notMem_listed`,
  `Papers.arxiv_2408_10331.set_twoDicePairs_30`: Example 5.8 (Section 5, Table 8) — the 12
  listed `30`-sided pairs, verification that the 12th bullet repeats the 10th in reverse order,
  the omitted pair `(2, 0, 1, 1) ↔ (0, 2, 1, 1)`, and exact exhaustion of all `13` unordered pairs
  of size `30`.
* `Papers.arxiv_2408_10331.faces_carlyeDie_3_2`,
  `Papers.arxiv_2408_10331.size_carlyeDie_3_2`,
  `Papers.arxiv_2408_10331.pairSums_carlyeDie_3_2`,
  `Papers.arxiv_2408_10331.differentSize_3_12_example`: Example 6.4 (Section 6) — different-size
  pair with sizes `3` and `12` (`a = 3, b = 2`) matching two standard `6`-sided dice.
* `Papers.arxiv_2408_10331.remarkFourDie`, `Papers.arxiv_2408_10331.remarkNineDie`,
  `Papers.arxiv_2408_10331.remarkPrintedFourDie`,
  `Papers.arxiv_2408_10331.remarkPrintedEighteenDie`,
  `Papers.arxiv_2408_10331.genPoly_remarkFourDie`,
  `Papers.arxiv_2408_10331.genPoly_remarkNineDie`,
  `Papers.arxiv_2408_10331.genPoly_remarkPrintedFourDie`,
  `Papers.arxiv_2408_10331.genPoly_remarkPrintedEighteenDie`,
  `Papers.arxiv_2408_10331.remark_four_nine_example`: Remark 6.3 (Section 6) — non-reachability
  of sizes `4` and `9` by `carlyeDie` for `m = 6`, the true `(4, 9)` same-frequency pair matching
  two standard `6`-sided dice, and the printed `(4, 18)` pair whose generating-polynomial product
  equals `2 * (standardDie 6).genPoly ^ 2`.

## Formalization notes

* In Example 5.8 (`m = 30`, Section 5, Table 8, `arXiv:2408.10331v2`), the 3rd bullet of Row 4
  duplicates the 1st bullet of Row 4 in reversed order (`ex30Pair12_eq_ex30Pair10`), and the
  nonstandard pair for `(2, 0, 1, 1) ↔ (0, 2, 1, 1)` (`ex30MissingPair`) is omitted from the
  bulleted list. Replacing the duplicate bullet with `ex30MissingPair` and adjoining
  `s(standardDie 30, standardDie 30)` yields all `13` pairs (`set_twoDicePairs_30`).
* In Remark 6.3 (Section 6, `Revisiting_Dice_Cyclotomic.tex:1154-1156`, `arXiv:2408.10331v2`),
  the text refers to a `(4, 9)` pair matching two standard `6`-sided dice, but prints the
  `4`-sided die `{1, 1, 4, 4}` paired with an `18`-sided die
  `{1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8}`, whose generating-polynomial product is
  `2 * (standardDie 6).genPoly ^ 2` (every sum occurs with twice the standard multiplicity). The
  true `(4, 9)` pair matching two standard `6`-sided dice is `{1, 2, 4, 5}` (`X Φ_2^2 Φ_6`) and
  `{1, 2, 3, 3, 4, 5, 5, 6, 7}` (`X Φ_3^2 Φ_6`). Both pairs are verified in
  `remark_four_nine_example`.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### Private Helpers for Explicit Dice Lists and Polynomial Computations -/

private def dieOfList (xs : List ℕ) (h : ∀ l ∈ xs, 1 ≤ l) : Die :=
  ⟨(xs : Multiset ℕ), fun l hl ↦ h l (Multiset.mem_coe.mp hl)⟩

private lemma size_dieOfList (xs : List ℕ) (h : ∀ l ∈ xs, 1 ≤ l) :
    (dieOfList xs h).size = xs.length := by
  rw [Die.size_def]
  exact Multiset.coe_card xs

private lemma genPoly_dieOfList (xs : List ℕ) (h : ∀ l ∈ xs, 1 ≤ l) :
    (dieOfList xs h).genPoly = (xs.map fun l ↦ (Polynomial.X : Polynomial ℤ) ^ l).sum := by
  rw [Die.genPoly_def]
  simp [dieOfList]

private def repFaces : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (n, k) :: rest => List.replicate k n ++ repFaces rest

private lemma repFaces_pos (runs : List (ℕ × ℕ)) (h : ∀ p ∈ runs, 1 ≤ p.1) :
    ∀ l ∈ repFaces runs, 1 ≤ l := by
  induction runs with
  | nil => simp [repFaces]
  | cons p rest ih =>
    intro l hl
    simp only [repFaces, List.mem_append, List.mem_replicate] at hl
    rcases hl with ⟨_, rfl⟩ | hl
    · exact h p (by simp)
    · exact ih (fun q hq ↦ h q (by simp [hq])) l hl

private lemma sum_map_pow_repFaces (runs : List (ℕ × ℕ)) :
    ((repFaces runs).map fun l ↦ (Polynomial.X : Polynomial ℤ) ^ l).sum =
      (runs.map fun p ↦ (p.2 : Polynomial ℤ) * Polynomial.X ^ p.1).sum := by
  induction runs with
  | nil => simp [repFaces]
  | cons p rest ih =>
    simp [repFaces, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, ih]

private noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

private lemma polyOfList_cons (c : ℤ) (cs : List ℤ) :
    polyOfList (c :: cs) = Polynomial.C c + Polynomial.X * polyOfList cs := rfl

private def listPolyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listPolyAdd xs ys

private lemma polyOfList_add (xs ys : List ℤ) :
    polyOfList (listPolyAdd xs ys) = polyOfList xs + polyOfList ys := by
  induction xs generalizing ys with
  | nil => simp [listPolyAdd, polyOfList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listPolyAdd, polyOfList]
    | cons y ys =>
      simp only [listPolyAdd, polyOfList_cons, map_add, ih]
      ring

private def listPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => listPolyAdd (ys.map (x * ·)) (0 :: listPolyMul xs ys)

private lemma polyOfList_map_mul (a : ℤ) (ys : List ℤ) :
    polyOfList (ys.map (a * ·)) = Polynomial.C a * polyOfList ys := by
  induction ys with
  | nil => simp [polyOfList]
  | cons y ys ih =>
    simp only [List.map_cons, polyOfList_cons, map_mul, ih]
    ring

private lemma polyOfList_mul (xs ys : List ℤ) :
    polyOfList (listPolyMul xs ys) = polyOfList xs * polyOfList ys := by
  induction xs with
  | nil => simp [listPolyMul, polyOfList]
  | cons x xs ih =>
    simp only [listPolyMul, polyOfList_add, polyOfList_map_mul, polyOfList_cons, map_zero,
      zero_add, ih]
    ring

private def listPolyPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => listPolyMul (listPolyPow xs n) xs

private lemma polyOfList_pow (xs : List ℤ) (n : ℕ) :
    polyOfList (listPolyPow xs n) = polyOfList xs ^ n := by
  induction n with
  | zero => simp [listPolyPow, polyOfList]
  | succ n ih => simp [listPolyPow, polyOfList_mul, ih, pow_succ]

private def listMonom (e : ℕ) (c : ℤ) : List ℤ := List.replicate e 0 ++ [c]

private lemma polyOfList_monom (e : ℕ) (c : ℤ) :
    polyOfList (listMonom e c) = Polynomial.C c * Polynomial.X ^ e := by
  induction e with
  | zero => simp [listMonom, polyOfList]
  | succ e ih =>
    simp only [listMonom, List.replicate_succ, List.cons_append, polyOfList_cons, map_zero,
      zero_add] at ih ⊢
    rw [ih]; ring

private def listPolyOfFaces : List ℕ → List ℤ
  | [] => []
  | e :: rest => listPolyAdd (listMonom e 1) (listPolyOfFaces rest)

private lemma polyOfList_faces (xs : List ℕ) :
    polyOfList (listPolyOfFaces xs) =
      (xs.map fun l ↦ (Polynomial.X : Polynomial ℤ) ^ l).sum := by
  induction xs with
  | nil => simp [listPolyOfFaces, polyOfList]
  | cons e rest ih =>
    simp [listPolyOfFaces, polyOfList_add, polyOfList_monom, ih]

private def listPolyOfRuns : List (ℕ × ℕ) → List ℤ
  | [] => []
  | (e, k) :: rest => listPolyAdd (listMonom e (k : ℤ)) (listPolyOfRuns rest)

private lemma polyOfList_runs (runs : List (ℕ × ℕ)) :
    polyOfList (listPolyOfRuns runs) =
      (runs.map fun p ↦ (p.2 : Polynomial ℤ) * Polynomial.X ^ p.1).sum := by
  induction runs with
  | nil => simp [listPolyOfRuns, polyOfList]
  | cons p rest ih =>
    simp only [listPolyOfRuns, polyOfList_add, polyOfList_monom, List.map_cons, List.sum_cons,
      ih, ← Polynomial.C_eq_natCast]

private lemma cyclotomic_2_eq : Polynomial.cyclotomic 2 ℤ = polyOfList [1, 1] := by
  rw [Polynomial.cyclotomic_two]; simp [polyOfList]; ring

private lemma cyclotomic_3_eq : Polynomial.cyclotomic 3 ℤ = polyOfList [1, 1, 1] := by
  rw [Polynomial.cyclotomic_three]; simp [polyOfList]; ring

private lemma cyclotomic_4_eq : Polynomial.cyclotomic 4 ℤ = polyOfList [1, 0, 1] := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, polyOfList]; ring

private lemma cyclotomic_5_eq : Polynomial.cyclotomic 5 ℤ = polyOfList [1, 1, 1, 1, 1] := by
  rw [cyclotomic_prime_eq_geom_sum (by decide : Nat.Prime 5)]
  simp [Finset.sum_range_succ, polyOfList]; ring

private lemma cyclotomic_6_eq : Polynomial.cyclotomic 6 ℤ = polyOfList [1, -1, 1] := by
  have h := cyclotomic_mul_cyclotomic_prime_mul Nat.prime_two (by decide : ¬ 2 ∣ 3)
  rw [show 2 * 3 = 6 by rfl, cyclotomic_3_eq] at h
  have hexp : (polyOfList [1, 1, 1]).expand ℤ 2 =
      polyOfList [1, 1, 1] * polyOfList [1, -1, 1] := by
    simp only [polyOfList, map_add, map_zero, map_one, map_neg, map_mul, Polynomial.expand_X]
    ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_3_eq ▸ Polynomial.cyclotomic_ne_zero 3 ℤ) h

private lemma cyclotomic_10_eq : Polynomial.cyclotomic 10 ℤ = polyOfList [1, -1, 1, -1, 1] := by
  have h := cyclotomic_mul_cyclotomic_prime_mul Nat.prime_two (by decide : ¬ 2 ∣ 5)
  rw [show 2 * 5 = 10 by rfl, cyclotomic_5_eq] at h
  have hexp : (polyOfList [1, 1, 1, 1, 1]).expand ℤ 2 =
      polyOfList [1, 1, 1, 1, 1] * polyOfList [1, -1, 1, -1, 1] := by
    simp only [polyOfList, map_add, map_zero, map_one, map_neg, map_mul, Polynomial.expand_X]
    ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_5_eq ▸ Polynomial.cyclotomic_ne_zero 5 ℤ) h

private lemma cyclotomic_12_eq : Polynomial.cyclotomic 12 ℤ = polyOfList [1, 0, -1, 0, 1] := by
  have h := cyclotomic_mul_cyclotomic_prime_mul Nat.prime_three (by decide : ¬ 3 ∣ 4)
  rw [show 3 * 4 = 12 by rfl, cyclotomic_4_eq] at h
  have hexp : (polyOfList [1, 0, 1]).expand ℤ 3 =
      polyOfList [1, 0, 1] * polyOfList [1, 0, -1, 0, 1] := by
    simp only [polyOfList, map_add, map_zero, map_one, map_neg, map_mul, Polynomial.expand_X]
    ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_4_eq ▸ Polynomial.cyclotomic_ne_zero 4 ℤ) h

private lemma cyclotomic_15_eq :
    Polynomial.cyclotomic 15 ℤ = polyOfList [1, -1, 0, 1, -1, 1, 0, -1, 1] := by
  have h := cyclotomic_mul_cyclotomic_prime_mul (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 3)
  rw [show 5 * 3 = 15 by rfl, cyclotomic_3_eq] at h
  have hexp : (polyOfList [1, 1, 1]).expand ℤ 5 =
      polyOfList [1, 1, 1] * polyOfList [1, -1, 0, 1, -1, 1, 0, -1, 1] := by
    simp only [polyOfList, map_add, map_zero, map_one, map_neg, map_mul, Polynomial.expand_X]
    ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_3_eq ▸ Polynomial.cyclotomic_ne_zero 3 ℤ) h

private lemma cyclotomic_30_eq :
    Polynomial.cyclotomic 30 ℤ = polyOfList [1, 1, 0, -1, -1, -1, 0, 1, 1] := by
  have h := cyclotomic_mul_three_primes Nat.prime_two Nat.prime_three (by decide : Nat.Prime 5)
    (by decide) (by decide) (by decide)
  rw [show 2 * 3 = 6 by rfl, show 2 * 5 = 10 by rfl, show 6 * 5 = 30 by rfl,
    show 3 * 5 = 15 by rfl, cyclotomic_2_eq, cyclotomic_6_eq, cyclotomic_10_eq] at h
  have hne : (polyOfList [1, 1] * polyOfList [1, -1, 1] *
      polyOfList [1, -1, 1, -1, 1]) ≠ 0 := by
    rw [← cyclotomic_2_eq, ← cyclotomic_6_eq, ← cyclotomic_10_eq]
    exact mul_ne_zero (mul_ne_zero (Polynomial.cyclotomic_ne_zero 2 ℤ)
      (Polynomial.cyclotomic_ne_zero 6 ℤ)) (Polynomial.cyclotomic_ne_zero 10 ℤ)
  have hexp : (polyOfList [1, 1]).expand ℤ 15 =
      (polyOfList [1, 1] * polyOfList [1, -1, 1] * polyOfList [1, -1, 1, -1, 1]) *
        polyOfList [1, 1, 0, -1, -1, -1, 0, 1, 1] := by
    simp only [polyOfList, map_add, map_zero, map_one, map_neg, map_mul, Polynomial.expand_X]
    ring
  rw [hexp] at h
  exact mul_left_cancel₀ hne h

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma exists_of_mem_forall₂ {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hab hrest ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, hRab⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hRab⟩

private lemma forall₂_map {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hf : ∀ a b, R a b → S (f a) (g b)) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hf _ _ hab) ih

private lemma forall₂_take {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (n : ℕ) :
    List.Forall₂ R (l₁.take n) (l₂.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hab _ ih =>
    cases n with
    | zero => simp
    | succ k => exact List.Forall₂.cons hab (ih k)

private lemma map_eq_map_of_forall₂ {α β γ : Type*} {f : α → γ} {g : β → γ}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ (fun a b ↦ f a = g b) l₁ l₂) :
    l₁.map f = l₂.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hab, ih]

/-! ### 1. Section 1: Sicherman `m = 6` Uniqueness (`L127-131`) -/

private lemma genPoly_standardDie_six :
    (standardDie 6).genPoly =
      Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ *
        Polynomial.cyclotomic 6 ℤ := by
  rw [genPoly_standardDie_eq_X_mul_prod_cyclotomic (by decide : 0 < 6)]
  rw [show (6 : ℕ).divisors.erase 1 = {2, 3, 6} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma genPoly_sichermanDie1 :
    sichermanDie1.genPoly =
      Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ := by
  rw [Die.genPoly_def, faces_sichermanDie1, cyclotomic_2_eq, cyclotomic_3_eq]
  simp [Multiset.insert_eq_cons, polyOfList]; ring

private lemma genPoly_sichermanDie2 :
    sichermanDie2.genPoly =
      Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ *
        Polynomial.cyclotomic 6 ℤ ^ 2 := by
  rw [Die.genPoly_def, faces_sichermanDie2, cyclotomic_2_eq, cyclotomic_3_eq, cyclotomic_6_eq]
  simp [Multiset.insert_eq_cons, polyOfList]; ring

/-- Section 1 uniqueness (`m = 6`): the only unordered two-dice pairs matching two standard
`6`-sided dice are `s(standardDie 6, standardDie 6)` and `s(sichermanDie1, sichermanDie2)`. -/
theorem isTwoDicePair_six_iff {P : Sym2 Die} :
    IsTwoDicePair 6 P ↔
      P = s(standardDie 6, standardDie 6) ∨ P = s(sichermanDie1, sichermanDie2) := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · rcases P with ⟨D₁, D₂⟩
    rw [isTwoDicePair_mk_iff] at hP
    rcases hP with ⟨h1, _, hfreq⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq, ← sq, ← freqPoly_two,
      freqPoly_eq_X_pow_mul_prod_cyclotomic (by decide : 0 < 6)] at hfreq
    have hdiv : (6 : ℕ).divisors.erase 1 = {2, 3, 6} := by decide
    rw [hdiv] at hfreq
    have hS : ∀ d ∈ ({2, 3, 6} : Finset ℕ), 1 < d := by decide
    obtain ⟨c₁, c₂, hc₁, hc₂, hsum⟩ := genPoly_mul_eq_cyclotomic_factorization hS hfreq
    have hprod : ∀ f : ℕ → Polynomial ℤ,
        ∏ d ∈ ({2, 3, 6} : Finset ℕ), f d = f 2 * f 3 * f 6 := fun f ↦ by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
    rw [hprod] at hc₁ hc₂
    have hev := congrArg (Polynomial.eval 1) hc₁
    rw [eval_one_genPoly, h1] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_X, one_mul, Polynomial.eval_pow,
      eval_one_cyclotomic_prime_int Nat.prime_two,
      eval_one_cyclotomic_prime_int Nat.prime_three,
      show (6 : ℕ) = 2 * 3 from rfl,
      eval_one_cyclotomic_mul_primes Nat.prime_two Nat.prime_three (by decide),
      one_pow, mul_one] at hev
    have hnat : 6 = 2 ^ c₁ 2 * 3 ^ c₁ 3 := Int.ofNat.inj (by simpa using hev)
    have h2_le : c₁ 2 ≤ 2 := by have := hsum 2 (by decide); omega
    have h3_le : c₁ 3 ≤ 2 := by have := hsum 3 (by decide); omega
    have h6_le : c₁ 6 ≤ 2 := by have := hsum 6 (by decide); omega
    have hc12 : c₁ 2 = 1 ∧ c₁ 3 = 1 := by
      interval_cases h2 : c₁ 2 <;> interval_cases h3 : c₁ 3 <;> norm_num at hnat
      exact ⟨rfl, rfl⟩
    have hc22 : c₂ 2 = 1 := by have := hsum 2 (by decide); omega
    have hc23 : c₂ 3 = 1 := by have := hsum 3 (by decide); omega
    have hc26 : c₂ 6 = 2 - c₁ 6 := by have := hsum 6 (by decide); omega
    rw [hc12.1, hc12.2, pow_one, pow_one, ← mul_assoc] at hc₁
    rw [hc22, hc23, hc26, pow_one, pow_one, ← mul_assoc] at hc₂
    interval_cases h6 : c₁ 6
    · have hD₁ : D₁ = sichermanDie1 :=
        genPoly_injective (by simpa [genPoly_sichermanDie1, mul_assoc] using hc₁)
      have hD₂ : D₂ = sichermanDie2 :=
        genPoly_injective (by simpa [genPoly_sichermanDie2, mul_assoc] using hc₂)
      exact Or.inr (by rw [hD₁, hD₂])
    · have hD₁ : D₁ = standardDie 6 :=
        genPoly_injective (by simpa [genPoly_standardDie_six, mul_assoc] using hc₁)
      have hD₂ : D₂ = standardDie 6 :=
        genPoly_injective (by simpa [genPoly_standardDie_six, mul_assoc] using hc₂)
      exact Or.inl (by rw [hD₁, hD₂])
    · have hD₁ : D₁ = sichermanDie2 :=
        genPoly_injective (by simpa [genPoly_sichermanDie2, mul_assoc] using hc₁)
      have hD₂ : D₂ = sichermanDie1 :=
        genPoly_injective (by simpa [genPoly_sichermanDie1, mul_assoc] using hc₂)
      exact Or.inr (by rw [hD₁, hD₂, Sym2.eq_swap])
  · rcases hP with rfl | rfl
    · exact isTwoDicePair_standardDie 6
    · exact isTwoDicePair_sicherman

/-- The set of unordered two-dice relabelings of size `6` is `{s(standardDie 6, standardDie 6),
s(sichermanDie1, sichermanDie2)}`. -/
theorem set_twoDicePairs_six :
    {P : Sym2 Die | IsTwoDicePair 6 P} =
      {s(standardDie 6, standardDie 6), s(sichermanDie1, sichermanDie2)} := by
  ext P; exact isTwoDicePair_six_iff

/-- There are precisely `2` unordered two-dice relabeling pairs of size `6`. -/
theorem ncard_twoDicePairs_six : ({P : Sym2 Die | IsTwoDicePair 6 P}).ncard = 2 := by
  have hne : s(standardDie 6, standardDie 6) ≠ s(sichermanDie1, sichermanDie2) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact sichermanDie1_ne_standardDie h1.symm
    · exact sichermanDie1_ne_standardDie h2.symm
  rw [set_twoDicePairs_six, Set.ncard_pair hne]

/-! ### 2. Section 4 Example 4.7 (Table 4): Explicit `m = 12` Pairs -/

private def listP2qPoly (a b c d : ℕ) : List ℤ :=
  listPolyMul
    (listPolyMul
      (listPolyMul
        (listPolyMul
          (listPolyMul [0, 1] [1, 1, 1])
          (listPolyPow [1, 1] a))
        (listPolyPow [1, 0, 1] b))
      (listPolyPow [1, -1, 1] c))
    (listPolyPow [1, 0, -1, 0, 1] d)

private lemma polyOfList_listP2qPoly (a b c d : ℕ) :
    polyOfList (listP2qPoly a b c d) = p2qPoly 2 3 a b c d := by
  simp only [listP2qPoly, polyOfList_mul, polyOfList_pow, ← cyclotomic_2_eq, ← cyclotomic_3_eq,
    ← cyclotomic_4_eq, ← cyclotomic_6_eq, ← cyclotomic_12_eq]
  have hX : polyOfList [0, 1] = Polynomial.X := by simp [polyOfList]
  rw [hX, p2qPoly_def, p2qCore_def, show (2 : ℕ) ^ 2 * 3 = 12 by rfl,
    show (2 : ℕ) ^ 2 = 4 by rfl, show (2 : ℕ) * 3 = 6 by rfl]
  ring

private lemma genPoly_dieOfList_eq_p2q (xs : List ℕ) (h : ∀ l ∈ xs, 1 ≤ l) {a b c d : ℕ}
    (heq : listPolyOfFaces xs = listP2qPoly a b c d) :
    (dieOfList xs h).genPoly = p2qPoly 2 3 a b c d := by
  rw [genPoly_dieOfList, ← polyOfList_faces, ← polyOfList_listP2qPoly, heq]

/-- Row 1 of the `m = 12` example (`(1, 1, 0, 0) ↔ (1, 1, 2, 2)`). -/
def ex12Pair1 : Die × Die :=
  (dieOfList [1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6] (by decide),
   dieOfList [1, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 18] (by decide))

@[simp] theorem faces_ex12Pair1 :
    ex12Pair1.1.faces = {1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6} ∧
      ex12Pair1.2.faces = {1, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 18} := ⟨by rfl, by rfl⟩

/-- Row 2 of the `m = 12` example (`(1, 1, 0, 1) ↔ (1, 1, 2, 1)`). -/
def ex12Pair2 : Die × Die :=
  (dieOfList [1, 2, 2, 3, 3, 4, 7, 8, 8, 9, 9, 10] (by decide),
   dieOfList [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] (by decide))

@[simp] theorem faces_ex12Pair2 :
    ex12Pair2.1.faces = {1, 2, 2, 3, 3, 4, 7, 8, 8, 9, 9, 10} ∧
      ex12Pair2.2.faces = {1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14} := ⟨by rfl, by rfl⟩

/-- Row 3 of the `m = 12` example (`(1, 1, 1, 0) ↔ (1, 1, 1, 2)`). -/
def ex12Pair3 : Die × Die :=
  (dieOfList [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8] (by decide),
   dieOfList [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] (by decide))

@[simp] theorem faces_ex12Pair3 :
    ex12Pair3.1.faces = {1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8} ∧
      ex12Pair3.2.faces = {1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16} := ⟨by rfl, by rfl⟩

/-- Row 4 of the `m = 12` example (`(2, 0, 1, 0) ↔ (0, 2, 1, 2)`). -/
def ex12Pair4 : Die × Die :=
  (dieOfList [1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7] (by decide),
   dieOfList [1, 3, 5, 7, 7, 9, 9, 11, 11, 13, 15, 17] (by decide))

@[simp] theorem faces_ex12Pair4 :
    ex12Pair4.1.faces = {1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7} ∧
      ex12Pair4.2.faces = {1, 3, 5, 7, 7, 9, 9, 11, 11, 13, 15, 17} := ⟨by rfl, by rfl⟩

/-- Row 5 of the `m = 12` example (`(2, 0, 1, 1) ↔ (0, 2, 1, 1)`). -/
def ex12Pair5 : Die × Die :=
  (dieOfList [1, 2, 2, 3, 5, 6, 6, 7, 9, 10, 10, 11] (by decide),
   dieOfList [1, 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13] (by decide))

@[simp] theorem faces_ex12Pair5 :
    ex12Pair5.1.faces = {1, 2, 2, 3, 5, 6, 6, 7, 9, 10, 10, 11} ∧
      ex12Pair5.2.faces = {1, 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13} := ⟨by rfl, by rfl⟩

/-- Row 6 of the `m = 12` example (`(2, 0, 2, 0) ↔ (0, 2, 0, 2)`). -/
def ex12Pair6 : Die × Die :=
  (dieOfList [1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9] (by decide),
   dieOfList [1, 2, 3, 7, 7, 8, 8, 9, 9, 13, 14, 15] (by decide))

@[simp] theorem faces_ex12Pair6 :
    ex12Pair6.1.faces = {1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9} ∧
      ex12Pair6.2.faces = {1, 2, 3, 7, 7, 8, 8, 9, 9, 13, 14, 15} := ⟨by rfl, by rfl⟩

/-- Row 7 of the `m = 12` example (`(2, 0, 2, 1) ↔ (0, 2, 0, 1)`). -/
def ex12Pair7 : Die × Die :=
  (dieOfList [1, 2, 4, 5, 5, 6, 8, 9, 9, 10, 12, 13] (by decide),
   dieOfList [1, 2, 3, 3, 4, 5, 7, 8, 9, 9, 10, 11] (by decide))

@[simp] theorem faces_ex12Pair7 :
    ex12Pair7.1.faces = {1, 2, 4, 5, 5, 6, 8, 9, 9, 10, 12, 13} ∧
      ex12Pair7.2.faces = {1, 2, 3, 3, 4, 5, 7, 8, 9, 9, 10, 11} := ⟨by rfl, by rfl⟩

/-- The `7` explicit nonstandard `12`-sided pairs from Section 4 in exact Table 4 order. -/
def ex12Pairs : List (Die × Die) :=
  [ex12Pair1, ex12Pair2, ex12Pair3, ex12Pair4, ex12Pair5, ex12Pair6, ex12Pair7]

theorem ex12Pairs_def :
    ex12Pairs = [ex12Pair1, ex12Pair2, ex12Pair3, ex12Pair4, ex12Pair5, ex12Pair6, ex12Pair7] := by
  rfl

/-- The `7` exponent vectors corresponding to `ex12Pairs` in exact Table 4 order. -/
def ex12Vecs : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (2, 0, 1, 0), (2, 0, 1, 1), (2, 0, 2, 0),
    (2, 0, 2, 1)]

theorem ex12Vecs_def :
    ex12Vecs = [(1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (2, 0, 1, 0), (2, 0, 1, 1),
      (2, 0, 2, 0), (2, 0, 2, 1)] := by rfl

private lemma ex12Pairs_forall₂_genPoly :
    List.Forall₂ (fun p v ↦
      p.1.genPoly = p2qPoly 2 3 v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
        p.2.genPoly = p2qPoly 2 3 (2 - v.1) (2 - v.2.1) (2 - v.2.2.1) (2 - v.2.2.2))
      ex12Pairs ex12Vecs := by
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfList_eq_p2q _ ?_ ?_ <;> decide⟩
    List.Forall₂.nil

/-- All `7` listed `12`-sided pairs satisfy `IsTwoDicePair 12` and match their `p2qPoly 2 3`
generating polynomials in exact order. -/
theorem ex12Pairs_valid :
    (∀ p ∈ ex12Pairs, IsTwoDicePair 12 s(p.1, p.2)) ∧
      List.Forall₂ (fun p v ↦
        p.1.genPoly = p2qPoly 2 3 v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
          p.2.genPoly = p2qPoly 2 3 (2 - v.1) (2 - v.2.1) (2 - v.2.2.1) (2 - v.2.2.2))
        ex12Pairs ex12Vecs := by
  refine ⟨fun p hp ↦ ?_, ex12Pairs_forall₂_genPoly⟩
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, isTwoDicePair_p2q_mk_iff Nat.prime_two Nat.prime_three (by decide)]
  obtain ⟨v, hv, hgens⟩ := exists_of_mem_forall₂ ex12Pairs_forall₂_genPoly.flip hp
  have hv_mem : ∀ w ∈ ex12Vecs, w ∈ p2qValidVectors := by
    simp only [ex12Vecs_def, p2qValidVectors_def]; decide
  exact ⟨v, hv_mem v hv, hgens.1, hgens.2⟩

/-- The set `{P : Sym2 Die | IsTwoDicePair 12 P}` consists precisely of the `7` explicit pairs in
`ex12Pairs` together with `s(standardDie 12, standardDie 12)`, all `8` pairs being pairwise
distinct. -/
theorem set_twoDicePairs_12 :
    {P : Sym2 Die | IsTwoDicePair 12 P} =
      insert s(standardDie 12, standardDie 12)
        {P : Sym2 Die | ∃ p ∈ ex12Pairs, P = s(p.1, p.2)} ∧
      (s(standardDie 12, standardDie 12) :: ex12Pairs.map fun p ↦ s(p.1, p.2)).Nodup ∧
      (s(standardDie 12, standardDie 12) :: ex12Pairs.map fun p ↦ s(p.1, p.2)).length = 8 := by
  let polyFn : ℕ × ℕ × ℕ × ℕ → Polynomial ℤ := fun v ↦ p2qPoly 2 3 v.1 v.2.1 v.2.2.1 v.2.2.2
  let pairFn : ℕ × ℕ × ℕ × ℕ → Sym2 (ℕ × ℕ × ℕ × ℕ) := fun v ↦ s(v, p2qDual v)
  let L12 : List (Sym2 Die) :=
    s(standardDie 12, standardDie 12) :: ex12Pairs.map fun p ↦ s(p.1, p.2)
  let V12 : List (Sym2 (ℕ × ℕ × ℕ × ℕ)) :=
    s((1, 1, 1, 1), (1, 1, 1, 1)) :: ex12Vecs.map pairFn
  have hpoly_inj : Function.Injective polyFn := fun v₁ v₂ hv ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := p2qPoly_injective Nat.prime_two Nat.prime_three (by decide) hv
    rcases v₁ with ⟨a1, b1, c1, d1⟩
    rcases v₂ with ⟨a2, b2, c2, d2⟩
    simp only at h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  have hmap_poly_inj : Function.Injective (Sym2.map polyFn) := sym2_map_injective hpoly_inj
  have hmap_gen_inj : Function.Injective (Sym2.map Die.genPoly) :=
    sym2_map_injective genPoly_injective
  have hstd_gen : (standardDie 12).genPoly = polyFn (1, 1, 1, 1) := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact (p2qPoly_standard Nat.prime_two Nat.prime_three (by decide)).symm
  have hF2 : List.Forall₂ (fun Q Qv ↦ Q.map Die.genPoly = Qv.map polyFn) L12 V12 := by
    refine List.Forall₂.cons ?_ ?_
    · simp only [Sym2.map_mk, hstd_gen]
    · refine forall₂_map ex12Pairs_forall₂_genPoly fun p v hgens ↦ ?_
      simp only [Sym2.map_mk, pairFn, p2qDual_def, polyFn, hgens.1, hgens.2]
  have hL12_map : L12.map (Sym2.map Die.genPoly) = V12.map (Sym2.map polyFn) :=
    map_eq_map_of_forall₂ hF2
  have hV12_nodup : V12.Nodup := by
    simp only [V12, ex12Vecs_def, pairFn, p2qDual_def]; decide
  have hL12_nodup : L12.Nodup :=
    List.Nodup.of_map (Sym2.map Die.genPoly) (hL12_map ▸ hV12_nodup.map hmap_poly_inj)
  refine ⟨?_, hL12_nodup, by simp only [ex12Pairs_def]; decide⟩
  ext P
  constructor
  · intro hP
    simp only [Set.mem_ofPred_eq] at hP
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      isTwoDicePair_p2q_iff Nat.prime_two Nat.prime_three (by decide)] at hP
    obtain ⟨Qv, hQv_mem, hPmap⟩ := hP
    have hQv_in : ∀ Q ∈ p2qValidPairs, Q ∈ V12 := by
      simp only [p2qValidPairs_def, V12, ex12Vecs_def, pairFn, p2qDual_def]; decide
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := exists_of_mem_forall₂ hF2 (hQv_in Qv hQv_mem)
    have hPQ : P = Q := hmap_gen_inj (hPmap.trans hQ_eq.symm)
    subst hPQ
    rcases List.mem_cons.mp hQ_mem with rfl | hmem
    · exact Set.mem_insert _ _
    · rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
      exact Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩
  · intro hP
    rcases Set.mem_insert_iff.mp hP with rfl | ⟨p, hp, rfl⟩
    · exact isTwoDicePair_standardDie 12
    · exact ex12Pairs_valid.1 p hp

/-! ### 3. Section 5 Example 5.8 (Table 8): Explicit `m = 30` Pairs -/

private def listPqrPoly (a b c d : ℕ) : List ℤ :=
  listPolyMul
    (listPolyMul
      (listPolyMul
        (listPolyMul
          (listPolyMul
            (listPolyMul
              (listPolyMul [0, 1] [1, 1])
              [1, 1, 1])
            [1, 1, 1, 1, 1])
          (listPolyPow [1, -1, 1] a))
        (listPolyPow [1, -1, 1, -1, 1] b))
      (listPolyPow [1, -1, 0, 1, -1, 1, 0, -1, 1] c))
    (listPolyPow [1, 1, 0, -1, -1, -1, 0, 1, 1] d)

private lemma polyOfList_listPqrPoly (a b c d : ℕ) :
    polyOfList (listPqrPoly a b c d) = pqrPoly 2 3 5 a b c d := by
  simp only [listPqrPoly, polyOfList_mul, polyOfList_pow, ← cyclotomic_2_eq, ← cyclotomic_3_eq,
    ← cyclotomic_5_eq, ← cyclotomic_6_eq, ← cyclotomic_10_eq, ← cyclotomic_15_eq,
    ← cyclotomic_30_eq]
  have hX : polyOfList [0, 1] = Polynomial.X := by simp [polyOfList]
  rw [hX, pqrPoly_def, pqrCore_def, show (2 : ℕ) * 3 = 6 by rfl, show (2 : ℕ) * 5 = 10 by rfl,
    show (3 : ℕ) * 5 = 15 by rfl, show (2 : ℕ) * 3 * 5 = 30 by rfl]
  ring

private lemma genPoly_dieOfRuns_eq_pqr (runs : List (ℕ × ℕ)) (h : ∀ p ∈ runs, 1 ≤ p.1)
    {a b c d : ℕ} (heq : listPolyOfRuns runs = listPqrPoly a b c d) :
    (dieOfList (repFaces runs) (repFaces_pos runs h)).genPoly = pqrPoly 2 3 5 a b c d := by
  rw [genPoly_dieOfList, sum_map_pow_repFaces, ← polyOfList_runs, ← polyOfList_listPqrPoly, heq]

/-- Bullet 1 of Row 1 in the `m = 30` example (`(1, 0, 0, 0) ↔ (1, 2, 2, 2)`). -/
def ex30Pair1 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,2),(3,3),(4,4),(5,5),(6,5),(7,4),(8,3),(9,2),(10,1)])
    (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(6,1),(7,1),(11,1),(12,1),(13,1),(16,1),(17,1),(18,1),(19,1),
     (21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(32,1),(33,1),
     (34,1),(35,1),(38,1),(39,1),(40,1),(44,1),(45,1),(50,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 2 of Row 1 in the `m = 30` example (`(0, 1, 0, 0) ↔ (2, 1, 2, 2)`). -/
def ex30Pair2 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,2),(3,3),(4,3),(5,3),(6,3),(7,3),(8,3),(9,3),(10,3),(11,2),
     (12,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(4,1),(7,1),(10,1),(11,1),(13,1),(14,1),(16,1),(17,1),(19,1),
     (20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(32,1),
     (33,1),(35,1),(36,1),(38,1),(39,1),(42,1),(45,1),(48,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 3 of Row 1 in the `m = 30` example (`(0, 0, 1, 0) ↔ (2, 2, 1, 2)`). -/
def ex30Pair3 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,2),(3,2),(4,2),(5,2),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2),
     (12,2),(13,2),(14,2),(15,2),(16,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(3,1),(5,1),(7,1),(9,1),(11,1),(13,1),(15,1),(16,1),(17,1),
     (18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),
     (30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 1 of Row 2 in the `m = 30` example (`(1, 1, 0, 0) ↔ (1, 1, 2, 2)`). -/
def ex30Pair4 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(3,2),(4,2),(5,3),(6,3),(7,3),(8,3),(9,3),(10,3),(11,2),
     (12,2),(13,1),(14,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(7,1),(8,1),(11,1),(12,1),(13,1),(14,1),(17,1),(18,1),
     (19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),
     (33,1),(34,1),(35,1),(36,1),(39,1),(40,1),(45,1),(46,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 2 of Row 2 in the `m = 30` example (`(1, 0, 1, 0) ↔ (1, 2, 1, 2)`). -/
def ex30Pair5 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(3,1),(4,2),(5,2),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2),
     (12,2),(13,2),(14,2),(15,2),(16,1),(17,1),(18,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(3,1),(7,1),(8,1),(9,1),(13,1),(14,1),(15,1),(16,1),
     (17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),
     (29,1),(30,1),(34,1),(35,1),(36,1),(40,1),(41,1),(42,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 3 of Row 2 in the `m = 30` example (`(0, 1, 1, 0) ↔ (2, 1, 1, 2)`). -/
def ex30Pair6 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(3,1),(4,1),(5,1),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2),
     (12,2),(13,2),(14,2),(15,2),(16,1),(17,1),(18,1),(19,1),(20,1)])
     (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(3,1),(4,1),(5,1),(11,1),(12,1),(13,1),(14,1),(15,1),
     (16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),
     (28,1),(29,1),(30,1),(36,1),(37,1),(38,1),(39,1),(40,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 1 of Row 3 in the `m = 30` example (`(1, 1, 0, 1) ↔ (1, 1, 2, 1)`). -/
def ex30Pair7 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,2),(3,3),(4,3),(5,3),(6,2),(7,1),(16,1),(17,2),(18,3),
     (19,3),(20,3),(21,2),(22,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(4,1),(6,1),(7,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),
     (15,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),
     (27,1),(28,1),(29,1),(30,1),(32,1),(33,1),(35,1),(38,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 2 of Row 3 in the `m = 30` example (`(1, 0, 1, 1) ↔ (1, 2, 1, 1)`). -/
def ex30Pair8 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,2),(3,2),(4,2),(5,2),(6,1),(11,1),(12,2),(13,2),(14,2),
     (15,2),(16,1),(21,1),(22,2),(23,2),(24,2),(25,2),(26,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(3,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),
     (13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),
     (25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(32,1),(34,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 3 of Row 3 in the `m = 30` example (`(0, 1, 1, 1) ↔ (2, 1, 1, 1)`). -/
def ex30Pair9 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,2),(3,2),(4,1),(7,1),(8,2),(9,2),(10,1),(13,1),(14,2),
     (15,2),(16,1),(19,1),(20,2),(21,2),(22,1),(25,1),(26,2),(27,2),(28,1)])
     (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),
     (12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),
     (24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(32,1)]) (repFaces_pos _ (by decide)))

/-- Bullet 1 of Row 4 in the `m = 30` example (`(2, 1, 0, 1) ↔ (0, 1, 2, 1)`). -/
def ex30Pair10 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(3,2),(4,2),(5,3),(6,2),(7,2),(8,1),(9,1),(16,1),(17,1),
     (18,2),(19,2),(20,3),(21,2),(22,2),(23,1),(24,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(6,1),(7,2),(8,1),(11,1),(12,2),(13,2),(14,1),(17,1),
     (18,2),(19,2),(20,1),(23,1),(24,2),(25,2),(26,1),(29,1),(30,2),(31,1),(35,1),(36,1)])
     (repFaces_pos _ (by decide)))

/-- Bullet 2 of Row 4 in the `m = 30` example (`(1, 0, 2, 1) ↔ (1, 2, 0, 1)`). -/
def ex30Pair11 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(4,1),(5,1),(7,1),(8,1),(10,1),(11,2),(12,1),(13,1),
     (14,2),(15,1),(17,1),(18,1),(20,1),(21,2),(22,1),(23,1),(24,2),(25,1),(27,1),(28,1),
     (30,1),(31,1),(33,1),(34,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(3,2),(4,1),(5,2),(6,1),(7,2),(8,1),(9,2),(10,1),(11,1),
     (16,1),(17,1),(18,2),(19,1),(20,2),(21,1),(22,2),(23,1),(24,2),(25,1),(26,1)])
     (repFaces_pos _ (by decide)))

/-- Bullet 3 of Row 4 in the `m = 30` example (`(0, 1, 2, 1) ↔ (2, 1, 0, 1)`), which repeats
`ex30Pair10` in reversed order. -/
def ex30Pair12 : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(6,1),(7,2),(8,1),(11,1),(12,2),(13,2),(14,1),(17,1),
     (18,2),(19,2),(20,1),(23,1),(24,2),(25,2),(26,1),(29,1),(30,2),(31,1),(35,1),(36,1)])
     (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(3,2),(4,2),(5,3),(6,2),(7,2),(8,1),(9,1),(16,1),(17,1),
     (18,2),(19,2),(20,3),(21,2),(22,2),(23,1),(24,1)]) (repFaces_pos _ (by decide)))

/-- The `12` explicit `30`-sided pairs listed in Section 5 of `arXiv:2408.10331v2`. -/
def ex30ListedPairs : List (Die × Die) :=
  [ex30Pair1, ex30Pair2, ex30Pair3, ex30Pair4, ex30Pair5, ex30Pair6,
   ex30Pair7, ex30Pair8, ex30Pair9, ex30Pair10, ex30Pair11, ex30Pair12]

theorem ex30ListedPairs_def :
    ex30ListedPairs =
      [ex30Pair1, ex30Pair2, ex30Pair3, ex30Pair4, ex30Pair5, ex30Pair6,
       ex30Pair7, ex30Pair8, ex30Pair9, ex30Pair10, ex30Pair11, ex30Pair12] := by rfl

/-- The `12` exponent vectors corresponding to `ex30ListedPairs` in listing order. -/
def ex30ListedVecs : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
   (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0),
   (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1),
   (2, 1, 0, 1), (1, 0, 2, 1), (0, 1, 2, 1)]

theorem ex30ListedVecs_def :
    ex30ListedVecs =
      [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
       (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0),
       (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1),
       (2, 1, 0, 1), (1, 0, 2, 1), (0, 1, 2, 1)] := by rfl

/-- The nonstandard `30`-sided pair `(2, 0, 1, 1) ↔ (0, 2, 1, 1)` omitted from the Section 5
example list. -/
def ex30MissingPair : Die × Die :=
  (dieOfList (repFaces [(1,1),(2,1),(3,1),(4,2),(5,2),(6,1),(7,1),(8,1),(11,1),(12,1),(13,1),
     (14,2),(15,2),(16,1),(17,1),(18,1),(21,1),(22,1),(23,1),(24,2),(25,2),(26,1),(27,1),
     (28,1)]) (repFaces_pos _ (by decide)),
   dieOfList (repFaces [(1,1),(2,1),(3,1),(6,1),(7,2),(8,2),(9,1),(12,1),(13,2),(14,2),(15,1),
     (18,1),(19,2),(20,2),(21,1),(24,1),(25,2),(26,2),(27,1),(30,1),(31,1),(32,1)])
     (repFaces_pos _ (by decide)))

@[simp] theorem faces_ex30MissingPair :
    ex30MissingPair.1.faces =
      {1, 2, 3, 4, 4, 5, 5, 6, 7, 8, 11, 12, 13, 14, 14, 15, 15, 16, 17, 18,
        21, 22, 23, 24, 24, 25, 25, 26, 27, 28} ∧
    ex30MissingPair.2.faces =
      {1, 2, 3, 6, 7, 7, 8, 8, 9, 12, 13, 13, 14, 14, 15, 18, 19, 19, 20, 20,
        21, 24, 25, 25, 26, 26, 27, 30, 31, 32} := ⟨by rfl, by rfl⟩

private lemma ex30ListedPairs_forall₂_genPoly :
    List.Forall₂ (fun p v ↦
      p.1.genPoly = pqrPoly 2 3 5 v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
        p.2.genPoly = pqrPoly 2 3 5 (2 - v.1) (2 - v.2.1) (2 - v.2.2.1) (2 - v.2.2.2))
      ex30ListedPairs ex30ListedVecs := by
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩ ?_
  refine List.Forall₂.cons
    ⟨by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide,
     by refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide⟩
    List.Forall₂.nil

private lemma isTwoDicePair_30_of_pqr_gens {D₁ D₂ : Die} {a b c d : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (hv : IsValidPqrVec a b c d)
    (h1 : D₁.genPoly = pqrPoly 2 3 5 a b c d)
    (h2 : D₂.genPoly = pqrPoly 2 3 5 (2 - a) (2 - b) (2 - c) (2 - d)) :
    IsTwoDicePair 30 s(D₁, D₂) := by
  rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num,
    isTwoDicePair_pqr_iff Nat.prime_two Nat.prime_three (by decide : Nat.Prime 5)
      (by decide) (by decide) (by decide)]
  exact ⟨a, b, c, d, ha, hb, hc, hd, hv, D₁, D₂, rfl, h1, h2⟩

/-- Every one of the `12` listed pairs in Section 5 matches its `pqrPoly 2 3 5` generating
polynomial and satisfies `IsTwoDicePair 30`. -/
theorem ex30ListedPairs_valid :
    (∀ p ∈ ex30ListedPairs, IsTwoDicePair 30 s(p.1, p.2)) ∧
      List.Forall₂ (fun p v ↦
        p.1.genPoly = pqrPoly 2 3 5 v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
          p.2.genPoly = pqrPoly 2 3 5 (2 - v.1) (2 - v.2.1) (2 - v.2.2.1) (2 - v.2.2.2))
        ex30ListedPairs ex30ListedVecs := by
  refine ⟨fun p hp ↦ ?_, ex30ListedPairs_forall₂_genPoly⟩
  obtain ⟨v, hv, hgens⟩ := exists_of_mem_forall₂ ex30ListedPairs_forall₂_genPoly.flip hp
  have hb : ∀ w ∈ ex30ListedVecs, w.1 ≤ 2 ∧ w.2.1 ≤ 2 ∧ w.2.2.1 ≤ 2 ∧ w.2.2.2 ≤ 2 := by
    simp only [ex30ListedVecs_def]; decide
  have hvalid : ∀ w ∈ ex30ListedVecs,
      (w.2.2.2 = 0 ∧ w.1 ≤ 1 ∧ w.2.1 ≤ 1 ∧ w.2.2.1 ≤ 1 ∧
        (w.1 + w.2.1 + w.2.2.1 = 1 ∨ w.1 + w.2.1 + w.2.2.1 = 2)) ∨
      (w.2.2.2 = 1 ∧ ((w.1 ≤ 1 ∧ w.2.1 ≤ 1 ∧ w.2.2.1 ≤ 1 ∧ w.1 + w.2.1 + w.2.2.1 = 2) ∨
        (w.1 ≤ 2 ∧ w.2.1 ≤ 2 ∧ w.2.2.1 ≤ 2 ∧ w.1 + w.2.1 + w.2.2.1 = 3) ∨
        (1 ≤ w.1 ∧ w.1 ≤ 2 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ 2 ∧ 1 ≤ w.2.2.1 ∧ w.2.2.1 ≤ 2 ∧
          w.1 + w.2.1 + w.2.2.1 = 4))) := by
    simp only [ex30ListedVecs_def]; decide
  have hv' : IsValidPqrVec v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    rw [isValidPqrVec_def]
    rcases hvalid v hv with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  have hbw := hb v hv
  exact isTwoDicePair_30_of_pqr_gens hbw.1 hbw.2.1 hbw.2.2.1 hbw.2.2.2 hv' hgens.1 hgens.2

/-- The 3rd bullet of Row 4 (`ex30Pair12`) repeats the 1st bullet of Row 4 (`ex30Pair10`) in
reversed order. -/
theorem ex30Pair12_eq_ex30Pair10 :
    s(ex30Pair12.1, ex30Pair12.2) = s(ex30Pair10.1, ex30Pair10.2) := by exact Sym2.eq_swap

/-- The omitted pair `ex30MissingPair` satisfies `IsTwoDicePair 30` and matches `(2, 0, 1, 1)` and
`(0, 2, 1, 1)`. -/
theorem ex30MissingPair_valid :
    IsTwoDicePair 30 s(ex30MissingPair.1, ex30MissingPair.2) ∧
      ex30MissingPair.1.genPoly = pqrPoly 2 3 5 2 0 1 1 ∧
      ex30MissingPair.2.genPoly = pqrPoly 2 3 5 0 2 1 1 := by
  have h1 : ex30MissingPair.1.genPoly = pqrPoly 2 3 5 2 0 1 1 := by
    refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide
  have h2 : ex30MissingPair.2.genPoly = pqrPoly 2 3 5 0 2 1 1 := by
    refine genPoly_dieOfRuns_eq_pqr _ ?_ ?_ <;> decide
  have hv : IsValidPqrVec 2 0 1 1 := by rw [isValidPqrVec_def]; lia
  exact ⟨isTwoDicePair_30_of_pqr_gens (by decide) (by decide) (by decide) (by decide) hv h1 h2,
    h1, h2⟩

/-- The omitted pair `ex30MissingPair` is distinct from `s(standardDie 30, standardDie 30)` and
from all `12` listed pairs in `ex30ListedPairs`. -/
theorem ex30MissingPair_notMem_listed :
    s(ex30MissingPair.1, ex30MissingPair.2) ≠ s(standardDie 30, standardDie 30) ∧
      ∀ p ∈ ex30ListedPairs, s(ex30MissingPair.1, ex30MissingPair.2) ≠ s(p.1, p.2) := by
  have hm := ex30MissingPair_valid
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have h5 : Nat.Prime 5 := by decide
  have hstd30 : (standardDie 30).genPoly = pqrPoly 2 3 5 1 1 1 1 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num]
    exact genPoly_standardDie_pqr_eq h2 h3 h5 (by decide) (by decide) (by decide)
  refine ⟨fun h ↦ ?_, fun p hp h ↦ ?_⟩
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hg := (congrArg Die.genPoly h1).trans hstd30
      rw [hm.2.1] at hg
      have hinj := pqrPoly_inj h2 h3 h5 (by decide) (by decide) (by decide) hg
      omega
    · have hg := (congrArg Die.genPoly h1).trans hstd30
      rw [hm.2.1] at hg
      have hinj := pqrPoly_inj h2 h3 h5 (by decide) (by decide) (by decide) hg
      omega
  · obtain ⟨v, hv, hgens⟩ := exists_of_mem_forall₂ ex30ListedPairs_forall₂_genPoly.flip hp
    have hneq : ∀ w ∈ ex30ListedVecs,
        w ≠ (2, 0, 1, 1) ∧ (2 - w.1, 2 - w.2.1, 2 - w.2.2.1, 2 - w.2.2.2) ≠ (2, 0, 1, 1) := by
      simp only [ex30ListedVecs_def]; decide
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hg := (congrArg Die.genPoly h1).trans hgens.1
      rw [hm.2.1] at hg
      obtain ⟨ha, hb, hc, hd⟩ := pqrPoly_inj h2 h3 h5 (by decide) (by decide) (by decide) hg
      rcases v with ⟨a, b, c, d⟩
      dsimp only at ha hb hc hd
      subst ha; subst hb; subst hc; subst hd
      exact (hneq _ hv).1 rfl
    · have hg := (congrArg Die.genPoly h1).trans hgens.2
      rw [hm.2.1] at hg
      obtain ⟨ha, hb, hc, hd⟩ := pqrPoly_inj h2 h3 h5 (by decide) (by decide) (by decide) hg
      rcases v with ⟨a, b, c, d⟩
      dsimp only at ha hb hc hd
      exact (hneq _ hv).2 (by simp only [← ha, ← hb, ← hc, ← hd])

/-- Exact classification of all `13` unordered two-dice pairs of size `30`: the `11` distinct
listed pairs (`ex30ListedPairs.take 11`), the omitted pair `ex30MissingPair`, and
`s(standardDie 30, standardDie 30)`. -/
theorem set_twoDicePairs_30 :
    {P : Sym2 Die | IsTwoDicePair 30 P} =
      insert s(standardDie 30, standardDie 30)
        (insert s(ex30MissingPair.1, ex30MissingPair.2)
          {P : Sym2 Die | ∃ p ∈ ex30ListedPairs.take 11, P = s(p.1, p.2)}) ∧
      (s(standardDie 30, standardDie 30) ::
        s(ex30MissingPair.1, ex30MissingPair.2) ::
        (ex30ListedPairs.take 11).map fun p ↦ s(p.1, p.2)).Nodup ∧
      (s(standardDie 30, standardDie 30) ::
        s(ex30MissingPair.1, ex30MissingPair.2) ::
        (ex30ListedPairs.take 11).map fun p ↦ s(p.1, p.2)).length = 13 := by
  let polyFn : ℕ × ℕ × ℕ × ℕ → Polynomial ℤ := fun v ↦ pqrPoly 2 3 5 v.1 v.2.1 v.2.2.1 v.2.2.2
  let dualV : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ :=
    fun v ↦ (2 - v.1, 2 - v.2.1, 2 - v.2.2.1, 2 - v.2.2.2)
  let pairFn : ℕ × ℕ × ℕ × ℕ → Sym2 (ℕ × ℕ × ℕ × ℕ) := fun v ↦ s(v, dualV v)
  let L30 : List (Sym2 Die) :=
    s(standardDie 30, standardDie 30) ::
      s(ex30MissingPair.1, ex30MissingPair.2) ::
      (ex30ListedPairs.take 11).map fun p ↦ s(p.1, p.2)
  let V30 : List (Sym2 (ℕ × ℕ × ℕ × ℕ)) :=
    pairFn (1, 1, 1, 1) :: pairFn (2, 0, 1, 1) :: (ex30ListedVecs.take 11).map pairFn
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have h5 : Nat.Prime 5 := by decide
  have hpoly_inj : Function.Injective polyFn := fun v₁ v₂ hv ↦ by
    obtain ⟨ha, hb, hc, hd⟩ := pqrPoly_inj h2 h3 h5 (by decide) (by decide) (by decide) hv
    rcases v₁ with ⟨a1, b1, c1, d1⟩
    rcases v₂ with ⟨a2, b2, c2, d2⟩
    simp only at ha hb hc hd
    simp [ha, hb, hc, hd]
  have hmap_poly_inj : Function.Injective (Sym2.map polyFn) := sym2_map_injective hpoly_inj
  have hmap_gen_inj : Function.Injective (Sym2.map Die.genPoly) :=
    sym2_map_injective genPoly_injective
  have hstd_gen : (standardDie 30).genPoly = polyFn (1, 1, 1, 1) := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num]
    exact genPoly_standardDie_pqr_eq h2 h3 h5 (by decide) (by decide) (by decide)
  have htake : List.Forall₂ (fun p v ↦
      p.1.genPoly = polyFn v ∧ p.2.genPoly = polyFn (dualV v))
      (ex30ListedPairs.take 11) (ex30ListedVecs.take 11) :=
    forall₂_take ex30ListedPairs_forall₂_genPoly 11
  have hm := ex30MissingPair_valid
  have hF2 : List.Forall₂ (fun Q Qv ↦ Q.map Die.genPoly = Qv.map polyFn) L30 V30 := by
    refine List.Forall₂.cons (by simp only [Sym2.map_mk, pairFn, dualV, hstd_gen]) ?_
    refine List.Forall₂.cons
      (by simp only [Sym2.map_mk, pairFn, dualV, polyFn, hm.2.1, hm.2.2]) ?_
    refine forall₂_map htake fun p v hgens ↦ ?_
    simp only [Sym2.map_mk, pairFn, hgens.1, hgens.2]
  have hL30_map : L30.map (Sym2.map Die.genPoly) = V30.map (Sym2.map polyFn) :=
    map_eq_map_of_forall₂ hF2
  have hV30_nodup : V30.Nodup := by
    simp only [V30, ex30ListedVecs_def, pairFn, dualV]; decide
  have hL30_nodup : L30.Nodup :=
    List.Nodup.of_map (Sym2.map Die.genPoly) (hL30_map ▸ hV30_nodup.map hmap_poly_inj)
  refine ⟨?_, hL30_nodup, by simp only [ex30ListedPairs_def]; decide⟩
  ext P
  constructor
  · intro hP
    simp only [Set.mem_ofPred_eq] at hP
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num,
      isTwoDicePair_pqr_iff h2 h3 h5 (by decide) (by decide) (by decide)] at hP
    rcases hP with ⟨a, b, c, d, _, _, _, _, hv, D₁, D₂, rfl, h1p, h2p⟩
    rw [isValidPqrVec_iff_mem_table8] at hv
    have hPmap : (s(D₁, D₂)).map Die.genPoly = (pairFn (a, b, c, d)).map polyFn := by
      simp only [Sym2.map_mk, pairFn, dualV, polyFn, h1p, h2p]
    have h_in_V30 : ∀ w ∈
        ({ (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 2, 2, 2), (2, 1, 2, 2), (2, 2, 1, 2),
           (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 2, 2), (1, 2, 1, 2), (2, 1, 1, 2),
           (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 2, 1), (1, 2, 1, 1), (2, 1, 1, 1),
           (2, 1, 0, 1), (2, 0, 1, 1), (1, 2, 0, 1), (0, 2, 1, 1), (1, 0, 2, 1), (0, 1, 2, 1),
           (1, 1, 1, 1) } : Finset (ℕ × ℕ × ℕ × ℕ)),
        pairFn w ∈ V30 := by
      simp only [V30, ex30ListedVecs_def, pairFn, dualV]; decide
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := exists_of_mem_forall₂ hF2 (h_in_V30 (a, b, c, d) hv)
    have hPQ : s(D₁, D₂) = Q := hmap_gen_inj (hPmap.trans hQ_eq.symm)
    subst hPQ
    rcases List.mem_cons.mp hQ_mem with hEq | hmem1
    · rw [hEq]; exact Set.mem_insert _ _
    · rcases List.mem_cons.mp hmem1 with hEq | hmem2
      · rw [hEq]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rcases List.mem_map.mp hmem2 with ⟨p, hp, hEq⟩
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨p, hp, hEq.symm⟩)
  · intro hP
    rcases Set.mem_insert_iff.mp hP with rfl | hmem1
    · exact isTwoDicePair_standardDie 30
    · rcases Set.mem_insert_iff.mp hmem1 with rfl | ⟨p, hp, rfl⟩
      · exact ex30MissingPair_valid.1
      · exact ex30ListedPairs_valid.1 p (List.mem_of_mem_take hp)

/-! ### 4. Section 6 Example 6.4: Different Sizes `(3, 12)` -/

/-- Explicit faces of `carlyeDie 3 2`: `{1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9}`. -/
@[simp] theorem faces_carlyeDie_3_2 :
    (carlyeDie 3 2).faces = {1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9} := by
  let D : Die := dieOfList [1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9] (by decide)
  suffices h : carlyeDie 3 2 = D from congrArg Die.faces h
  apply genPoly_injective
  rw [genPoly_carlyeDie, genPoly_dieOfList, genPoly_standardDie_eq_X_mul_geom_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- `carlyeDie 3 2` has size `12`. -/
theorem size_carlyeDie_3_2 : (carlyeDie 3 2).size = 12 := by
  rw [size_carlyeDie]; norm_num

/-- Pairing `standardDie 3` with `carlyeDie 3 2` yields the exact same pairwise sum multiset as two
standard `6`-sided dice. -/
theorem pairSums_carlyeDie_3_2 :
    pairSums (standardDie 3) (carlyeDie 3 2) = pairSums (standardDie 6) (standardDie 6) := by
  rw [← samePairSumFreq_def]
  exact samePairSumFreq_carlyeDie 3 2

/-- Example 6.4 (`m = 6 = 3 * 2`): `(standardDie 3, carlyeDie 3 2)` has sizes `3` and `12` and
matches the pairwise sum frequencies of two standard `6`-sided dice. -/
theorem differentSize_3_12_example :
    (standardDie 3).size = 3 ∧ (carlyeDie 3 2).size = 12 ∧
      SamePairSumFreq (standardDie 3) (carlyeDie 3 2) (standardDie 6) (standardDie 6) :=
  ⟨size_standardDie 3, size_carlyeDie_3_2, samePairSumFreq_carlyeDie 3 2⟩

/-! ### 5. Section 6 Remark 6.3: `(4, 9)` and `(4, 18)` Examples -/

/-- The true `4`-sided die `{1, 2, 4, 5}` from the `(4, 9)` example referenced in Remark 6.3,
with generating polynomial `X * Φ_2^2 * Φ_6`. -/
def remarkFourDie : Die :=
  dieOfList [1, 2, 4, 5] (by decide)

@[simp] theorem faces_remarkFourDie : remarkFourDie.faces = {1, 2, 4, 5} := by rfl

@[simp] theorem size_remarkFourDie : remarkFourDie.size = 4 :=
  size_dieOfList _ _

/-- Generating polynomial of `remarkFourDie`: `X * Φ_2^2 * Φ_6`. -/
theorem genPoly_remarkFourDie :
    remarkFourDie.genPoly =
      Polynomial.X * Polynomial.cyclotomic 2 ℤ ^ 2 * Polynomial.cyclotomic 6 ℤ := by
  rw [Die.genPoly_def, faces_remarkFourDie, cyclotomic_2_eq, cyclotomic_6_eq]
  simp [Multiset.insert_eq_cons, polyOfList]
  ring

/-- The true `9`-sided die `{1, 2, 3, 3, 4, 5, 5, 6, 7}` from the `(4, 9)` example referenced in
Remark 6.3, with generating polynomial `X * Φ_3^2 * Φ_6`. -/
def remarkNineDie : Die :=
  dieOfList [1, 2, 3, 3, 4, 5, 5, 6, 7] (by decide)

@[simp] theorem faces_remarkNineDie :
    remarkNineDie.faces = {1, 2, 3, 3, 4, 5, 5, 6, 7} := by rfl

@[simp] theorem size_remarkNineDie : remarkNineDie.size = 9 :=
  size_dieOfList _ _

/-- Generating polynomial of `remarkNineDie`: `X * Φ_3^2 * Φ_6`. -/
theorem genPoly_remarkNineDie :
    remarkNineDie.genPoly =
      Polynomial.X * Polynomial.cyclotomic 3 ℤ ^ 2 * Polynomial.cyclotomic 6 ℤ := by
  rw [Die.genPoly_def, faces_remarkNineDie, cyclotomic_3_eq, cyclotomic_6_eq]
  simp [Multiset.insert_eq_cons, polyOfList]
  ring

/-- The `4`-sided die `{1, 1, 4, 4}` printed in Remark 6.3, with generating polynomial
`2 * X * Φ_2 * Φ_6`. -/
def remarkPrintedFourDie : Die :=
  dieOfList [1, 1, 4, 4] (by decide)

@[simp] theorem faces_remarkPrintedFourDie : remarkPrintedFourDie.faces = {1, 1, 4, 4} := by rfl

@[simp] theorem size_remarkPrintedFourDie : remarkPrintedFourDie.size = 4 :=
  size_dieOfList _ _

/-- Generating polynomial of `remarkPrintedFourDie`: `2 * X * Φ_2 * Φ_6`. -/
theorem genPoly_remarkPrintedFourDie :
    remarkPrintedFourDie.genPoly =
      2 * Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 6 ℤ := by
  rw [Die.genPoly_def, faces_remarkPrintedFourDie, cyclotomic_2_eq, cyclotomic_6_eq]
  simp [Multiset.insert_eq_cons, polyOfList]
  ring

/-- The `18`-sided die `{1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8}` printed in
Remark 6.3 (described as nine-sided in the text), with generating polynomial
`X * Φ_2 * Φ_3^2 * Φ_6`. -/
def remarkPrintedEighteenDie : Die :=
  dieOfList [1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8] (by decide)

@[simp] theorem faces_remarkPrintedEighteenDie :
    remarkPrintedEighteenDie.faces =
      {1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8} := by rfl

@[simp] theorem size_remarkPrintedEighteenDie : remarkPrintedEighteenDie.size = 18 :=
  size_dieOfList _ _

/-- Generating polynomial of `remarkPrintedEighteenDie`: `X * Φ_2 * Φ_3^2 * Φ_6`. -/
theorem genPoly_remarkPrintedEighteenDie :
    remarkPrintedEighteenDie.genPoly =
      Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ ^ 2 *
        Polynomial.cyclotomic 6 ℤ := by
  rw [Die.genPoly_def, faces_remarkPrintedEighteenDie, cyclotomic_2_eq, cyclotomic_3_eq,
    cyclotomic_6_eq]
  simp [Multiset.insert_eq_cons, polyOfList]
  ring

/-- Remark 6.3 (`m = 6`):
1. Neither `4` nor `9` divides `6`, and no factorization `a * b = 6` yields `a * b^2 ∈ {4, 9}`, so
   the `carlyeDie` construction cannot produce sizes `4` or `9` for `m = 6`.
2. The true `(4, 9)` pair `(remarkFourDie, remarkNineDie)` has sizes `4` and `9` and matches the
   pairwise sum frequencies of two standard `6`-sided dice.
3. The pair `(remarkPrintedFourDie, remarkPrintedEighteenDie)` printed in Remark 6.3 has sizes
   `4` and `18` (not `9`), generating-polynomial product `2 * (standardDie 6).genPoly ^ 2`, and
   pairwise sum multiplicities equal to twice those of two standard `6`-sided dice. -/
theorem remark_four_nine_example :
    (¬ (4 ∣ 6) ∧ ¬ (9 ∣ 6) ∧ ∀ a b : ℕ, a * b = 6 → a * b ^ 2 ≠ 4 ∧ a * b ^ 2 ≠ 9) ∧
    (remarkFourDie.size = 4 ∧ remarkNineDie.size = 9 ∧
      SamePairSumFreq remarkFourDie remarkNineDie (standardDie 6) (standardDie 6)) ∧
    (remarkPrintedFourDie.size = 4 ∧ remarkPrintedEighteenDie.size = 18 ∧
      remarkPrintedEighteenDie.size ≠ 9 ∧
      remarkPrintedFourDie.genPoly * remarkPrintedEighteenDie.genPoly =
        2 * (standardDie 6).genPoly ^ 2 ∧
      ∀ j : ℕ, (pairSums remarkPrintedFourDie remarkPrintedEighteenDie).count j =
        2 * (pairSums (standardDie 6) (standardDie 6)).count j) := by
  have h_no_carlye : ∀ a b : ℕ, a * b = 6 → a * b ^ 2 ≠ 4 ∧ a * b ^ 2 ≠ 9 := by
    intro a b hab
    rw [sq, ← mul_assoc, hab]
    exact ⟨by omega, by omega⟩
  have hfreq49 : SamePairSumFreq remarkFourDie remarkNineDie (standardDie 6) (standardDie 6) := by
    rw [samePairSumFreq_iff_mul_genPoly_eq, genPoly_remarkFourDie, genPoly_remarkNineDie,
      genPoly_standardDie_six]
    ring
  have hprod418 :
      remarkPrintedFourDie.genPoly * remarkPrintedEighteenDie.genPoly =
        2 * (standardDie 6).genPoly ^ 2 := by
    rw [genPoly_remarkPrintedFourDie, genPoly_remarkPrintedEighteenDie, genPoly_standardDie_six]
    ring
  have hcount418 : ∀ j : ℕ,
      (pairSums remarkPrintedFourDie remarkPrintedEighteenDie).count j =
        2 * (pairSums (standardDie 6) (standardDie 6)).count j := by
    intro j
    have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff j) hprod418
    have h2 : (2 : Polynomial ℤ) * (standardDie 6).genPoly ^ 2 =
        (standardDie 6).genPoly * (standardDie 6).genPoly +
          (standardDie 6).genPoly * (standardDie 6).genPoly := by ring
    rw [h2, Polynomial.coeff_add] at hcoeff
    simp_rw [coeff_mul_genPoly] at hcoeff
    omega
  refine ⟨⟨by decide, by decide, h_no_carlye⟩,
    ⟨size_remarkFourDie, size_remarkNineDie, hfreq49⟩,
    ⟨size_remarkPrintedFourDie, size_remarkPrintedEighteenDie,
      by rw [size_remarkPrintedEighteenDie]; decide, hprod418, hcount418⟩⟩

end Papers.arxiv_2408_10331
