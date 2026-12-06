module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.Algorithms.BinaryFast
public import Papers.arxiv_2412_16560.Algorithms.RVector
public import Papers.arxiv_2412_16560.ComplexityBounds

/-!
# Computable Evaluator, Paper Examples, and Non-Vacuity Witnesses

Provides a verified computable dynamic-programming evaluator for `rTable`, `lTable`, `rVector`,
`lVector`, `minimalityIndex`, and `piecewiseComplexity` over arbitrary finite decidable alphabets,
verifies every concrete example and counterexample from Philippe Schnoebelen and Isa Vialard,
"On the piecewise complexity of words" (`arXiv:2412.16560`), and provides unconditional
non-degenerate joint-hypothesis witnesses for the main definitions and theorems.

## Main definitions

* `rRowStep`, `evalRightDistRow`, `evalLeftDistRow`: computable `(R4)`/`(L4)` side-distance row
  evaluators.
* `evalRTableRow`, `evalRVector`, `evalLVector`, `evalRho`, `evalH`: computable evaluators for the
  `r`-table, `r`-vector, `ℓ`-vector, minimality index `ρ(u)`, and piecewise complexity `h(u)`.

## Main results

* `evalRightDistRow_eq`, `evalLeftDistRow_eq`, `evalRTableRow_eq`, `evalRVector_eq`,
  `evalLVector_eq`, `evalRho_eq`, `evalH_eq`: exact correctness of the computable evaluators.
* Concrete verifications of all examples from the Introduction (`ABBA`, Eq. `eq-ABBA-constraints`,
  `ABRACADABRA`), Remark 3.17 (shuffle counterexample), Examples 4.1 (`ex-w1`) and 4.4
  (`ABBACCBCCABAABC`), Remark 5.2 (`rem-h-rho-gap`), and Section 5 binary examples.
* Unconditional non-degenerate witnesses for `SimonEquiv`, `IsReduced`, `IsPiecewiseTestable`,
  `IsShuffle`, and the main theorems.
-/

public section

namespace Papers.arxiv_2412_16560

universe u

section ComputableEvaluator

/-- Single `(R4)` DP transition step on a right-distance row `row : A → ℕ` upon appending `c`. -/
@[expose] def rRowStep {A : Type u} [DecidableEq A] (row : A → ℕ) (c : A) : A → ℕ :=
  fun a ↦ if a = c then row c + 1 else min (row c + 1) (row a)

/-- Computable right-distance row `a ↦ r(u, a)` evaluated left-to-right by `(R4)`. -/
@[expose] def evalRightDistRow {A : Type u} [DecidableEq A] (u : List A) : A → ℕ :=
  u.foldl rRowStep (fun _ ↦ 0)

/-- Computable left-distance row `a ↦ ℓ(a, u)` evaluated via `u.reverse`. -/
@[expose] def evalLeftDistRow {A : Type u} [DecidableEq A] (u : List A) : A → ℕ :=
  evalRightDistRow u.reverse

/-- `evalRightDistRow u a` equals `rightDistLetter u a`. -/
theorem evalRightDistRow_eq {A : Type u} [DecidableEq A] (u : List A) (a : A) :
    evalRightDistRow u a = rightDistLetter u a := by
  induction u using List.reverseRecOn generalizing a with
  | nil =>
    simp [evalRightDistRow]
  | append_singleton u c ih =>
    simp only [evalRightDistRow, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [rRowStep, rightDistLetter_concat]
    simp only [evalRightDistRow] at ih
    rw [ih c, ih a]
    split_ifs with h
    · rw [h]
    · rfl

/-- `evalLeftDistRow u a` equals `leftDistLetter a u`. -/
theorem evalLeftDistRow_eq {A : Type u} [DecidableEq A] (u : List A) (a : A) :
    evalLeftDistRow u a = leftDistLetter a u := by
  rw [evalLeftDistRow, evalRightDistRow_eq, leftDistLetter_eq_rightDistLetter_reverse]

/-- Auxiliary scanner producing all prefix rows `[r(p, ·), r(p ++ [v₀], ·), …, r(p ++ v, ·)]`. -/
@[expose] def evalRightDistRowsAux {A : Type u} [DecidableEq A]
    (row : A → ℕ) : List A → List (A → ℕ)
  | [] => [row]
  | c :: rest => row :: evalRightDistRowsAux (rRowStep row c) rest

/-- All `|u| + 1` prefix `r`-table rows `[r(u.take 0, ·), …, r(u.take |u|, ·)]`. -/
@[expose] def evalRightDistRows {A : Type u} [DecidableEq A] (u : List A) : List (A → ℕ) :=
  evalRightDistRowsAux (fun _ ↦ 0) u

/-- All `|u| + 1` suffix `ℓ`-table rows `[ℓ(·, u.drop 0), …, ℓ(·, u.drop |u|)]`. -/
@[expose] def evalLeftDistRows {A : Type u} [DecidableEq A] (u : List A) : List (A → ℕ) :=
  (evalRightDistRows u.reverse).reverse

/-- Computable row `[r(0, a), …, r(|u|, a)]` of the `r`-table of `u`. -/
@[expose] def evalRTableRow {A : Type u} [DecidableEq A] (u : List A) (a : A) : List ℕ :=
  (evalRightDistRows u).map (fun row ↦ row a)

/-- Auxiliary scanner computing the `r`-vector suffix starting from prefix row `row`. -/
@[expose] def evalRVectorAux {A : Type u} [DecidableEq A] (row : A → ℕ) : List A → List ℕ
  | [] => []
  | c :: rest => row c :: evalRVectorAux (rRowStep row c) rest

/-- Computable `r`-vector of `u`. -/
@[expose] def evalRVector {A : Type u} [DecidableEq A] (u : List A) : List ℕ :=
  evalRVectorAux (fun _ ↦ 0) u

/-- Computable `ℓ`-vector of `u`. -/
@[expose] def evalLVector {A : Type u} [DecidableEq A] (u : List A) : List ℕ :=
  (evalRVector u.reverse).reverse

/-- Computable minimality index `ρ(u)`. -/
@[expose] def evalRho {A : Type u} [DecidableEq A] (u : List A) : ℕ :=
  ((evalRVector u).zipWith (fun r l ↦ r + l + 1) (evalLVector u)).foldl max 0

/-- Computable piecewise complexity `h(u)` over an explicit alphabet listing `alpha`. -/
@[expose] def evalH {A : Type u} [DecidableEq A] (alpha u : List A) : ℕ :=
  let pairs := (evalRightDistRows u).zipWith
    (fun rRow lRow ↦ alpha.foldl (fun acc a ↦ max acc (rRow a + lRow a + 1)) 0)
    (evalLeftDistRows u)
  pairs.foldl max 0

private theorem length_evalRightDistRowsAux {A : Type u} [DecidableEq A]
    (row : A → ℕ) (v : List A) :
    (evalRightDistRowsAux row v).length = v.length + 1 := by
  induction v generalizing row with
  | nil => rfl
  | cons c rest ih => simp [evalRightDistRowsAux, ih]

private theorem getElem_evalRightDistRowsAux {A : Type u} [DecidableEq A]
    (p v : List A) (i : ℕ) (hi : i < (evalRightDistRowsAux (evalRightDistRow p) v).length) :
    (evalRightDistRowsAux (evalRightDistRow p) v)[i] = evalRightDistRow (p ++ v.take i) := by
  induction v generalizing p i with
  | nil =>
    have hi0 : i = 0 := by simp [evalRightDistRowsAux] at hi; omega
    subst hi0
    simp [evalRightDistRowsAux]
  | cons c rest ih =>
    cases i with
    | zero =>
      simp [evalRightDistRowsAux]
    | succ j =>
      simp only [evalRightDistRowsAux, List.getElem_cons_succ]
      have hstep : rRowStep (evalRightDistRow p) c = evalRightDistRow (p ++ [c]) := by
        simp [evalRightDistRow]
      have hj : j < (evalRightDistRowsAux (evalRightDistRow (p ++ [c])) rest).length := by
        simp only [length_evalRightDistRowsAux, List.length_cons] at hi ⊢; omega
      have h := ih (p ++ [c]) j hj
      simpa only [hstep, List.take_succ_cons, List.append_assoc, List.singleton_append] using h

/-- Length of `evalRightDistRows u`. -/
theorem length_evalRightDistRows {A : Type u} [DecidableEq A] (u : List A) :
    (evalRightDistRows u).length = u.length + 1 :=
  length_evalRightDistRowsAux _ u

/-- Entrywise correctness of `evalRightDistRows`. -/
theorem getElem_evalRightDistRows {A : Type u} [DecidableEq A] (u : List A) {i : ℕ}
    (hi : i < (evalRightDistRows u).length) (a : A) :
    (evalRightDistRows u)[i] a = rightDistLetter (u.take i) a := by
  have h := getElem_evalRightDistRowsAux [] u i hi
  change (evalRightDistRows u)[i] = evalRightDistRow ([] ++ u.take i) at h
  rw [h, List.nil_append, evalRightDistRow_eq]

/-- Length of `evalLeftDistRows u`. -/
theorem length_evalLeftDistRows {A : Type u} [DecidableEq A] (u : List A) :
    (evalLeftDistRows u).length = u.length + 1 := by
  simp [evalLeftDistRows, length_evalRightDistRows]

/-- Entrywise correctness of `evalLeftDistRows`. -/
theorem getElem_evalLeftDistRows {A : Type u} [DecidableEq A] (u : List A) {i : ℕ}
    (hi : i < (evalLeftDistRows u).length) (a : A) :
    (evalLeftDistRows u)[i] a = leftDistLetter a (u.drop i) := by
  have hi_len : i ≤ u.length := by rw [length_evalLeftDistRows] at hi; omega
  have hi' : u.length - i < (evalRightDistRows u.reverse).length := by
    rw [length_evalRightDistRows, List.length_reverse]; omega
  have hrev : (evalLeftDistRows u)[i] = (evalRightDistRows u.reverse)[u.length - i]'hi' := by
    simp only [evalLeftDistRows, List.getElem_reverse]
    congr 1
    rw [length_evalRightDistRows, List.length_reverse]
    omega
  rw [hrev, getElem_evalRightDistRows, leftDistLetter_eq_rightDistLetter_reverse,
    List.take_reverse]
  congr 1
  simp [Nat.sub_sub_self hi_len]

/-- `evalRTableRow u a` equals the exact `r`-table row `[r(0, a), …, r(|u|, a)]`. -/
theorem evalRTableRow_eq {A : Type u} [DecidableEq A] (u : List A) (a : A) :
    evalRTableRow u a = (List.range (u.length + 1)).map (fun i ↦ rTable u i a) := by
  refine List.ext_getElem (by simp [evalRTableRow, length_evalRightDistRows]) fun i hi _ ↦ ?_
  simp only [evalRTableRow, List.getElem_map, List.getElem_range, rTable_eq]
  exact getElem_evalRightDistRows u (by simpa [evalRTableRow] using hi) a

private theorem length_evalRVectorAux {A : Type u} [DecidableEq A]
    (row : A → ℕ) (v : List A) :
    (evalRVectorAux row v).length = v.length := by
  induction v generalizing row with
  | nil => rfl
  | cons c rest ih => simp [evalRVectorAux, ih]

private theorem getElem_evalRVectorAux {A : Type u} [DecidableEq A]
    (p v : List A) (i : ℕ) (hi : i < (evalRVectorAux (evalRightDistRow p) v).length) :
    (evalRVectorAux (evalRightDistRow p) v)[i] =
      rightDistLetter (p ++ v.take i) (v[i]'(by simpa [length_evalRVectorAux] using hi)) := by
  induction v generalizing p i with
  | nil => simp [evalRVectorAux] at hi
  | cons c rest ih =>
    cases i with
    | zero =>
      simp [evalRVectorAux, evalRightDistRow_eq]
    | succ j =>
      simp only [evalRVectorAux, List.getElem_cons_succ]
      have hstep : rRowStep (evalRightDistRow p) c = evalRightDistRow (p ++ [c]) := by
        simp [evalRightDistRow]
      have hj : j < (evalRVectorAux (evalRightDistRow (p ++ [c])) rest).length := by
        simp only [length_evalRVectorAux, List.length_cons] at hi ⊢; omega
      have h := ih (p ++ [c]) j hj
      simpa only [hstep, List.take_succ_cons, List.append_assoc, List.singleton_append] using h

/-- `evalRVector u` equals `rVector u`. -/
theorem evalRVector_eq {A : Type u} [DecidableEq A] (u : List A) :
    evalRVector u = rVector u := by
  refine List.ext_getElem (by simp [evalRVector, length_evalRVectorAux]) fun i hi _ ↦ ?_
  have h := getElem_evalRVectorAux [] u i hi
  change (evalRVector u)[i] = rightDistLetter ([] ++ u.take i) _ at h
  rw [h, List.nil_append, getElem_rVector]

/-- `evalLVector u` equals `lVector u`. -/
theorem evalLVector_eq {A : Type u} [DecidableEq A] (u : List A) :
    evalLVector u = lVector u := by
  rw [evalLVector, evalRVector_eq, lVector_eq_reverse_rVector_reverse]

private theorem foldl_max_le_iff (init : ℕ) (xs : List ℕ) (B : ℕ) :
    xs.foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, x ≤ B := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem le_foldl_max_of_mem {init x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldl max init :=
  ((foldl_max_le_iff init xs (xs.foldl max init)).mp le_rfl).2 x hx

/-- `evalRho u` equals `minimalityIndex u`. -/
theorem evalRho_eq {A : Type u} [DecidableEq A] (u : List A) :
    evalRho u = minimalityIndex u := by
  cases u with
  | nil =>
    simp [evalRho, evalRVector, evalLVector, evalRVectorAux, minimalityIndex_nil]
  | cons a rest =>
    set u := a :: rest
    have hu : u ≠ [] := List.cons_ne_nil a rest
    rw [minimalityIndex_eq_sup_rVector_lVector hu, evalRho, evalRVector_eq, evalLVector_eq]
    apply le_antisymm
    · rw [foldl_max_le_iff]
      refine ⟨Nat.zero_le _, fun x hx ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi_u : i < u.length := by
        simp only [List.length_zipWith, length_rVector, length_lVector, min_self] at hi
        exact hi
      simp only [List.getElem_zipWith]
      exact Finset.le_sup'
        (f := fun j : Fin u.length ↦
          (rVector u)[j.1]'(by simp) + (lVector u)[j.1]'(by simp) + 1)
        (Finset.mem_univ ⟨i, hi_u⟩)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      refine le_foldl_max_of_mem ?_
      have hi_z : i.1 < ((rVector u).zipWith (fun r l ↦ r + l + 1) (lVector u)).length := by
        simp
      have hget : ((rVector u).zipWith (fun r l ↦ r + l + 1) (lVector u))[i.1]'hi_z =
          (rVector u)[i.1]'(by simp) + (lVector u)[i.1]'(by simp) + 1 := by
        simp [List.getElem_zipWith]
      rw [← hget]
      exact List.getElem_mem hi_z

private theorem foldl_max_map_le_iff {α : Type u} (f : α → ℕ) (init : ℕ) (xs : List α) (B : ℕ) :
    xs.foldl (fun acc x ↦ max acc (f x)) init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem le_foldl_max_map_of_mem {α : Type u} (f : α → ℕ) {init : ℕ} {x : α}
    {xs : List α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y ↦ max acc (f y)) init :=
  ((foldl_max_map_le_iff f init xs _).mp le_rfl).2 x hx

/-- `evalH alpha u` equals `piecewiseComplexity u` whenever `alpha` enumerates `A`. -/
theorem evalH_eq {A : Type u} [DecidableEq A] [Nonempty A]
    (alpha : List A) (halpha : ∀ a : A, a ∈ alpha) (u : List A) :
    evalH alpha u = piecewiseComplexity u := by
  let : Fintype A := ⟨alpha.toFinset, fun a ↦ List.mem_toFinset.mpr (halpha a)⟩
  rw [piecewiseComplexity_eq_sup_take_drop, evalH]
  set pairs := (evalRightDistRows u).zipWith
    (fun rRow lRow ↦ alpha.foldl (fun acc a ↦ max acc (rRow a + lRow a + 1)) 0)
    (evalLeftDistRows u)
  have hlen : pairs.length = u.length + 1 := by
    simp [pairs, length_evalRightDistRows, length_evalLeftDistRows]
  apply le_antisymm
  · rw [foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_u : i < u.length + 1 := by omega
    simp only [pairs, List.getElem_zipWith]
    rw [foldl_max_map_le_iff]
    refine ⟨Nat.zero_le _, fun a _ ↦ ?_⟩
    rw [getElem_evalRightDistRows, getElem_evalLeftDistRows]
    have h1 := Finset.le_sup' (f := fun b : A ↦
      rightDistLetter (u.take i) b + leftDistLetter b (u.drop i) + 1) (Finset.mem_univ a)
    have h2 := Finset.le_sup' (f := fun j : Fin (u.length + 1) ↦
      Finset.univ.sup' Finset.univ_nonempty fun b : A ↦
        rightDistLetter (u.take j.1) b + leftDistLetter b (u.drop j.1) + 1)
      (Finset.mem_univ ⟨i, hi_u⟩)
    exact h1.trans h2
  · refine Finset.sup'_le _ _ fun i _ ↦ Finset.sup'_le _ _ fun a _ ↦ ?_
    have hi_p : i.1 < pairs.length := by omega
    have hmem_p : pairs[i.1]'hi_p ∈ pairs := List.getElem_mem hi_p
    have hle_p : pairs[i.1]'hi_p ≤ pairs.foldl max 0 := le_foldl_max_of_mem hmem_p
    let rRow := (evalRightDistRows u)[i.1]'(by rw [length_evalRightDistRows]; exact i.2)
    let lRow := (evalLeftDistRows u)[i.1]'(by rw [length_evalLeftDistRows]; exact i.2)
    have hget : pairs[i.1]'hi_p =
        alpha.foldl (fun acc b ↦ max acc (rRow b + lRow b + 1)) 0 := by
      simp [pairs, rRow, lRow, List.getElem_zipWith]
    have ha_le : rRow a + lRow a + 1 ≤ pairs[i.1]'hi_p := by
      rw [hget]
      exact le_foldl_max_map_of_mem (fun b ↦ rRow b + lRow b + 1) (halpha a)
    dsimp only [rRow, lRow] at ha_le
    rw [getElem_evalRightDistRows, getElem_evalLeftDistRows] at ha_le
    exact ha_le.trans hle_p

end ComputableEvaluator

section PaperExamples

/-- Introduction example (`main.tex:183–207`): `h(ABBA) = 3` and `ρ(ABBA) = 2` over `{A, B}`
(`A = false`, `B = true`). -/
theorem example_ABBA :
    piecewiseComplexity [false, true, true, false] = 3 ∧
      minimalityIndex [false, true, true, false] = 2 := by
  constructor
  · rw [← evalH_eq [false, true] (fun b ↦ by cases b <;> simp)]
    rfl
  · rw [← evalRho_eq]
    rfl

private theorem replicate_sublist_iff_le_count {α : Type*} [DecidableEq α]
    (a : α) (n : ℕ) (u : List α) :
    (List.replicate n a).Sublist u ↔ n ≤ u.count a := by
  induction u generalizing n with
  | nil =>
    cases n <;> simp
  | cons x rest ih =>
    cases n with
    | zero => simp
    | succ m =>
      by_cases hx : x = a
      · subst hx
        simp only [List.replicate_succ, List.cons_sublist_cons, ih, List.count_cons_self]
        omega
      · simp only [List.replicate_succ, List.count_cons, beq_iff_eq, hx, ↓reduceIte, add_zero]
        constructor
        · intro h
          cases h with
          | cons _ h' => exact (ih (m + 1)).mp h'
          | cons_cons _ _ => exact absurd rfl hx
        · intro h
          exact List.Sublist.cons x ((ih (m + 1)).mpr h)

/-- Introduction Eq. `eq-ABBA-constraints` (`main.tex:187–199`): over `{A, B}`, the six subword
constraints `AA ≼ u`, `AAA ⋠ u`, `BB ≼ u`, `BBB ⋠ u`, `AAB ⋠ u`, `BAA ⋠ u` uniquely characterize
`u = ABBA`. -/
theorem example_ABBA_constraints (u : List Bool) :
    ([false, false].Sublist u ∧
      ¬ [false, false, false].Sublist u ∧
      [true, true].Sublist u ∧
      ¬ [true, true, true].Sublist u ∧
      ¬ [false, false, true].Sublist u ∧
      ¬ [true, false, false].Sublist u) ↔ u = [false, true, true, false] := by
  constructor
  · rintro ⟨hAA, hAAA, hBB, hBBB, hAAB, hBAA⟩
    have hcA_ge : 2 ≤ u.count false :=
      (replicate_sublist_iff_le_count false 2 u).mp hAA
    have hcA_lt : u.count false < 3 := by
      by_contra h
      exact hAAA ((replicate_sublist_iff_le_count false 3 u).mpr (by omega))
    have hcB_ge : 2 ≤ u.count true :=
      (replicate_sublist_iff_le_count true 2 u).mp hBB
    have hcB_lt : u.count true < 3 := by
      by_contra h
      exact hBBB ((replicate_sublist_iff_le_count true 3 u).mpr (by omega))
    have hcA : u.count false = 2 := by omega
    have hcB : u.count true = 2 := by omega
    have hlen : u.length = 4 := by
      have hsum : u.count false + u.count true = u.length := by
        clear hAA hAAA hBB hBBB hAAB hBAA hcA_ge hcA_lt hcB_ge hcB_lt hcA hcB
        induction u with
        | nil => simp
        | cons x xs ih => cases x <;> simp <;> omega
      omega
    rcases u with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    cases x0 <;> cases x1 <;> cases x2 <;> cases x3
    all_goals first
      | rfl
      | (exfalso; revert hcA hcB; decide)
      | (exfalso; exact hAAB (by decide))
      | (exfalso; exact hBAA (by decide))
  · rintro rfl
    decide

/-- Introduction example (`main.tex:218`): `h(ABRACADABRA) = 4` over `{A, B, C, D, R}`. -/
theorem example_ABRACADABRA :
    piecewiseComplexity ([0, 1, 4, 0, 2, 0, 3, 0, 1, 4, 0] : List (Fin 5)) = 4 := by
  rw [← evalH_eq (List.finRange 5) (fun a ↦ List.mem_finRange a)]
  rfl

/-- Remark 3.17 (`main.tex:1166–1175`): shuffle counterexample showing `h(w) ≤ h(u) + h(v) - 1`
fails for `w ∈ u ⧢ v` even over a binary alphabet: `u = AAABBB` (`h = 4`), `v = AAAABAAAA`
(`h = 6`), and `w = AAAAAAABABABAAB ∈ u ⧢ v` has `h(w) = 12 > 4 + 6 - 1`. -/
theorem remark_shuffle_counterexample :
    let u : List Bool := [false, false, false, true, true, true]
    let v : List Bool := [false, false, false, false, true, false, false, false, false]
    let w : List Bool :=
      [false, false, false, false, false, false, false, true, false, true, false, true,
       false, false, true]
    IsShuffle u v w ∧
      piecewiseComplexity u = 4 ∧
      piecewiseComplexity v = 6 ∧
      piecewiseComplexity w = 12 ∧
      ¬ piecewiseComplexity w ≤ piecewiseComplexity u + piecewiseComplexity v - 1 := by
  dsimp only
  have hshuf : IsShuffle
      [false, false, false, true, true, true]
      [false, false, false, false, true, false, false, false, false]
      [false, false, false, false, false, false, false, true, false, true, false, true,
       false, false, true] :=
    .cons_right _ (.cons_right _ (.cons_right _ (.cons_right _
      (.cons_left _ (.cons_left _ (.cons_left _
        (.cons_right _ (.cons_right _
          (.cons_left _ (.cons_right _
            (.cons_left _ (.cons_right _ (.cons_right _
              (.cons_left _ .nil))))))))))))))
  have hu : piecewiseComplexity [false, false, false, true, true, true] = 4 := by
    rw [← evalH_eq [false, true] (fun b ↦ by cases b <;> simp)]; rfl
  have hv : piecewiseComplexity
      [false, false, false, false, true, false, false, false, false] = 6 := by
    rw [← evalH_eq [false, true] (fun b ↦ by cases b <;> simp)]; rfl
  have hw : piecewiseComplexity
      [false, false, false, false, false, false, false, true, false, true, false, true,
       false, false, true] = 12 := by
    rw [← evalH_eq [false, true] (fun b ↦ by cases b <;> simp)]; rfl
  exact ⟨hshuf, hu, hv, hw, by omega⟩

/-- The word `u = ABBACCBCCABAABC` over `Fin 3` (`A = 0, B = 1, C = 2`) used in Examples 4.1
(`ex-w1`) and 4.4 (`main.tex:1189–1288`). -/
@[expose] def exampleW1 : List (Fin 3) :=
  [0, 1, 1, 0, 2, 2, 1, 2, 2, 0, 1, 0, 0, 1, 2]

/-- Example 4.1 (`ex-w1`, `main.tex:1189–1240`): all three rows of the `r`-table of
`ABBACCBCCABAABC`. -/
theorem example_w1_rTable :
    (List.range 16).map (fun i ↦ rTable exampleW1 i 0) =
        [0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 3, 4, 4, 3] ∧
      (List.range 16).map (fun i ↦ rTable exampleW1 i 1) =
        [0, 0, 1, 2, 2, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 3] ∧
      (List.range 16).map (fun i ↦ rTable exampleW1 i 2) =
        [0, 0, 0, 0, 0, 1, 2, 2, 3, 4, 2, 2, 2, 2, 2, 3] := by
  refine ⟨?_, ?_, ?_⟩
  · change (List.range (exampleW1.length + 1)).map (fun i ↦ rTable exampleW1 i 0) = _
    rw [← evalRTableRow_eq]; rfl
  · change (List.range (exampleW1.length + 1)).map (fun i ↦ rTable exampleW1 i 1) = _
    rw [← evalRTableRow_eq]; rfl
  · change (List.range (exampleW1.length + 1)).map (fun i ↦ rTable exampleW1 i 2) = _
    rw [← evalRTableRow_eq]; rfl

/-- Example 4.4 (`main.tex:1271–1288`): the `r`-vector, `ℓ`-vector, and minimality index
`ρ(ABBACCBCCABAABC) = 5`. -/
theorem example_w1_vectors_and_rho :
    rVector exampleW1 = [0, 0, 1, 1, 0, 1, 1, 2, 3, 1, 2, 2, 3, 3, 2] ∧
      lVector exampleW1 = [3, 4, 3, 2, 4, 3, 2, 2, 1, 2, 1, 1, 0, 0, 0] ∧
      minimalityIndex exampleW1 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← evalRVector_eq]; rfl
  · rw [← evalLVector_eq]; rfl
  · rw [← evalRho_eq]; rfl

/-- Remark 5.2 (`rem-h-rho-gap`, `main.tex:1421–1430`): over `{A, B, C}`, `CAACBABA` has
`h = 5, ρ = 3`, and `CBCBCBCBBCABBABABAAA` has `h = 10, ρ = 6`, showing `h(u) = ρ(u) + 1`
cannot generalize to alphabets of size `≥ 3`. -/
theorem remark_h_rho_gap :
    let u₁ : List (Fin 3) := [2, 0, 0, 2, 1, 0, 1, 0]
    let u₂ : List (Fin 3) := [2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0]
    piecewiseComplexity u₁ = 5 ∧ minimalityIndex u₁ = 3 ∧
      piecewiseComplexity u₂ = 10 ∧ minimalityIndex u₂ = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← evalH_eq (List.finRange 3) (fun a ↦ List.mem_finRange a)]; rfl
  · rw [← evalRho_eq]; rfl
  · rw [← evalH_eq (List.finRange 3) (fun a ↦ List.mem_finRange a)]; rfl
  · rw [← evalRho_eq]; rfl

/-- Section 5 example (`main.tex:1465–1467`): `u = A³⁴ B²³ A¹⁸ B` has `ρ(u) = 36` and `h(u) = 37`.
-/
theorem example_binary_A34_B23_A18_B :
    let runs : ExpBinaryWord := [(false, 34), (true, 23), (false, 18), (true, 1)]
    minimalityIndex (decodeExpBinary runs) = 36 ∧
      piecewiseComplexity (decodeExpBinary runs) = 37 := by
  have hdec : decodeExpBinary [(false, 34), (true, 23), (false, 18), (true, 1)] =
      altBlocks false [34, 23, 18, 1] := by
    simp only [decodeExpBinary_cons, decodeExpBinary_nil, altBlocks_cons, altBlocks_nil,
      Bool.not_false, Bool.not_true]
  have hrho : minimalityIndex (altBlocks false [34, 23, 18, 1]) = 36 := by
    rw [minimalityIndex_altBlocks false [34, 23, 18, 1] (by decide)
      (fun j hj ↦ by
        match j with
        | 0 | 1 | 2 | 3 => simp
        | j + 4 => simp at hj)
      (fun j hj h1 h2 ↦ by
        match j with
        | 0 => omega
        | 1 | 2 => simp
        | j + 3 => simp only [List.length_cons, List.length_nil] at h2; omega)]
    decide
  dsimp only
  rw [hdec]
  exact ⟨hrho, by rw [piecewiseComplexity_bool, hrho]⟩

/-- Section 5.3 worked example (`main.tex:1498–1507`):
`u = A¹ B⁵ A¹ B¹ A¹ B¹ A¹ B⁷ A¹ B⁴` has `ρ(u) = 12` and `h(u) = 13`. -/
theorem example_binary_reduction_worked :
    let runs : ExpBinaryWord :=
      [(false, 1), (true, 5), (false, 1), (true, 1), (false, 1),
       (true, 1), (false, 1), (true, 7), (false, 1), (true, 4)]
    minimalityIndex (decodeExpBinary runs) = 12 ∧
      piecewiseComplexity (decodeExpBinary runs) = 13 := by
  have hrho : minimalityIndex
      (decodeExpBinary
        [(false, 1), (true, 5), (false, 1), (true, 1), (false, 1),
         (true, 1), (false, 1), (true, 7), (false, 1), (true, 4)]) = 12 := by
    rw [← evalRho_eq]; rfl
  exact ⟨hrho, by rw [piecewiseComplexity_bool, hrho]⟩

/-- Section 5.2 tightness examples (`main.tex:1528–1532`):
`A³ B⁴ A⁴ B³` attains length `14 = ⌊6²/4⌋ + 6 - 1` with `h = 6`, and
`A⁴ B⁵ A⁵ B⁴` attains length `18 = ⌊7²/4⌋ + 7 - 1` with `h = 7`. -/
theorem example_binary_maxlen_tight :
    let u₆ := decodeExpBinary [(false, 3), (true, 4), (false, 4), (true, 3)]
    let u₇ := decodeExpBinary [(false, 4), (true, 5), (false, 5), (true, 4)]
    u₆.length = 14 ∧ piecewiseComplexity u₆ = 6 ∧
      u₇.length = 18 ∧ piecewiseComplexity u₇ = 7 := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [← evalH_eq [false, true] (fun b ↦ by cases b <;> simp)]; rfl
  · rw [← evalH_eq [false, true] (fun b ↦ by cases b <;> simp)]; rfl

end PaperExamples

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness for `SimonEquiv` (distinct non-empty words `u ≠ v` over
`Fin 3` satisfying `SimonEquiv 2 u v` and `¬ SimonEquiv 3 u v`). -/
theorem witness_simonEquiv_nondegenerate :
    ∃ u v : List (Fin 3), u ≠ v ∧ SimonEquiv 2 u v ∧ ¬ SimonEquiv 3 u v := by
  refine ⟨[0, 1, 0, 1], [0, 1, 0, 1, 0], by decide, ?_, ?_⟩
  · have hr : rightDistLetter ([0, 1, 0, 1] : List (Fin 3)) 0 = 2 := by
      rw [← evalRightDistRow_eq]; rfl
    have h2 : 2 ≤ rightDistLetter ([0, 1, 0, 1] : List (Fin 3)) 0 := by omega
    exact le_rightDistLetter_iff.mp h2
  · intro heq
    have hsub : ([0, 0, 0] : List (Fin 3)).Sublist [0, 1, 0, 1, 0] := by decide
    have hnot : ¬ ([0, 0, 0] : List (Fin 3)).Sublist [0, 1, 0, 1] := by decide
    exact hnot ((heq.sublist_iff (by decide)).mpr hsub)

/-- Unconditional non-degenerate witness for `IsReduced` and `IsPiecewiseTestable`. -/
theorem witness_isReduced_and_isPiecewiseTestable :
    ∃ u : List Bool, 3 ≤ u.length ∧ IsReduced 2 u ∧ ¬ IsReduced 1 u ∧
      IsPiecewiseTestable 3 ({u} : Language Bool) := by
  refine ⟨[false, true, true, false], by decide, ?_, ?_, ?_⟩
  · exact minimalityIndex_le_iff.mp (by rw [example_ABBA.2])
  · intro h1
    have := minimalityIndex_le_iff.mpr h1
    rw [example_ABBA.2] at this
    omega
  · rw [isPiecewiseTestable_iff]
    intro u' v' huv
    have hle : piecewiseComplexity [false, true, true, false] ≤ 3 := by rw [example_ABBA.1]
    constructor
    · intro hmem
      have hmem' : u' = [false, true, true, false] := hmem
      subst hmem'
      exact (eq_of_simonEquiv_piecewiseComplexity (huv.mono hle)).symm
    · intro hmem
      have hmem' : v' = [false, true, true, false] := hmem
      subst hmem'
      exact (eq_of_simonEquiv_piecewiseComplexity (huv.symm.mono hle)).symm

/-- Unconditional non-degenerate witness for `bitsToNat_rhoBitFast` and `time_rhoBitFast_le`
on a multi-run binary word with arbitrary-precision exponents (`n₁ = 34, n₂ = 23, n₃ = 18, n₄ = 1`).
-/
theorem witness_binaryBitFast :
    let runs : ExpBinaryWord := [(false, 34), (true, 23), (false, 18), (true, 1)]
    bitsToNat (rhoBitFast (encodeExpBits runs)).ret = 36 ∧
      bitsToNat (hBitFast (encodeExpBits runs)).ret = 37 ∧
      (rhoBitFast (encodeExpBits runs)).time ≤ 176 * expBinaryBitSize runs + 18 := by
  dsimp only
  refine ⟨?_, ?_, time_rhoBitFast_le _⟩
  · rw [bitsToNat_rhoBitFast]; exact example_binary_A34_B23_A18_B.1
  · rw [bitsToNat_hBitFast]; exact example_binary_A34_B23_A18_B.2

end NonVacuityWitnesses

end Papers.arxiv_2412_16560
