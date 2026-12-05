module

/- Source paper attribution (adapted work):
   Authors: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton.
   Title: "Metered Parking Functions", arXiv:2406.12941 (arXiv:2406.12941v1),
   https://arxiv.org/abs/2406.12941.
   Copyright (c) 2024 Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode;
   see Section 5 for the disclaimer of warranties, provided without warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12941.ExtremeLuck

/-!
# Lace Decomposition and Characterization of `1`-Metered Parking Functions

This module formalizes laces, the greedy left-to-right maximal lace decomposition `lace(α)`, the
three-way `1`-metered outcome law, and the lace characterizations of `MPF_{m,n}(1)` and
`MPF_{m,2}(1)` from Section 3 of `arXiv:2406.12941v1`, proved under standard Lean axioms.

## Main declarations

* `IsLace`, `laceDecomp`, `flatten_laceDecomp`, `isLace_of_mem_laceDecomp`, `laceDecomp_maximal`,
  `tupleLaces`, `IsLaceStart`, `isLaceStart_zero`, `isLaceStart_succ_iff`,
  `isLaceStart_succ_of_isLaceStart`, `isLaceStart_succ_of_not_isLaceStart`,
  `mpfCount_three_three_one`, `laceDecomp_example_333346`, `laceDecomp_example_4122345512`.
* `isLuckyCar_one_iff_isLaceStart`, `meteredOutcome_one_eq_none_iff`,
  `carDisplacement_one_eq_one_iff`, `carDisplacement_one_eq_one_iff_not_isLaceStart`,
  `carDisplacement_one_eq_one_iff_not_isLaceStart_of_lt`,
  `carDisplacement_one_eq_one_iff_not_isLaceStart_of_isMetered`,
  `not_isLaceStart_and_meteredOutcome_eq_none_two_two`,
  `isMeteredParkingFunction_one_iff_laceStart`,
  `isMeteredParkingFunction_one_two_iff_singleton_laces`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 3:
  `\label{def:lace}`, and worked examples.

## Formalization Notes

1. `\label{lem:characerization via laces}` (`0 < m ≤ n`, `α ∈ [n]^m`): states for arbitrary
   `α ∈ [n]^m` (without assuming `α ∈ MPF_{m,n}(1)` or that car `i` parks) that car `i` is
   displaced by `1` if and only if `a_i` is not the first entry of a lace in `lace(α)`. When `a_i`
   equals `n` and is not the first entry of a lace, spot `n` is already occupied so car `i` fails
   to park rather than parking at `n + 1` (at `m = 2, n = 2`, `α = ![1, 1]` has `¬ IsLaceStart α 1`
   and `meteredOutcome 1 α 1 = none`, recorded in
   `not_isLaceStart_and_meteredOutcome_eq_none_two_two`). Car `i` is lucky iff `IsLaceStart α i`
   (`isLuckyCar_one_iff_isLaceStart`), and has displacement `1` iff `¬ IsLaceStart α i` and
   `(α i).1 + 1 < n` (`carDisplacement_one_eq_one_iff`, or assuming car `i` parks / `α ∈ MPF`).
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Laces and greedy maximal lace decomposition -/

/-- A nonempty list `L : List ℕ` is a *lace* if it is either a singleton `[p]` or has the form
`[p, p, p + 1, p + 2, …, p + ℓ - 2]` of length `ℓ ≥ 2`, i.e., `L[k + 1] = L[0] + k` for all
`k + 1 < L.length`. -/
def IsLace (L : List ℕ) : Prop :=
  L ≠ [] ∧ ∀ k (hk : k + 1 < L.length), L[k + 1] = L[0] + k

theorem isLace_def (L : List ℕ) :
    IsLace L = (L ≠ [] ∧ ∀ k (hk : k + 1 < L.length), L[k + 1] = L[0] + k) := rfl

theorem isLace_iff {L : List ℕ} :
    IsLace L ↔ L ≠ [] ∧ ∀ k (hk : k + 1 < L.length), L[k + 1] = L[0] + k := Iff.rfl

/-- Decidability instance for `IsLace`. -/
instance instDecidableIsLace (L : List ℕ) : Decidable (IsLace L) := by
  rw [isLace_def]
  have hcongr :
      (∀ k (hk : k + 1 < L.length), L[k + 1] = L[0] + k) ↔
        ∀ idx : Fin (L.length - 1),
          L[idx.1 + 1]'(by have := idx.2; omega) = L[0]'(by have := idx.2; omega) + idx.1 :=
    ⟨fun h idx ↦ h idx.1 (by have := idx.2; omega), fun h k hk ↦ h ⟨k, by omega⟩⟩
  exact @instDecidableAnd _ _ (inferInstanceAs (Decidable (L ≠ [])))
    (decidable_of_iff _ hcongr.symm)

@[simp] theorem not_isLace_nil : ¬ IsLace [] := by simp [IsLace]

@[simp] theorem isLace_singleton (p : ℕ) : IsLace [p] :=
  ⟨List.cons_ne_nil p [], fun _ hk ↦ absurd hk (by simp)⟩

@[simp, grind =]
theorem isLace_pair_iff (p q : ℕ) : IsLace [p, q] ↔ q = p := by
  rw [isLace_iff]
  refine ⟨fun ⟨_, h⟩ ↦ by simpa using h 0 (by simp), fun hq ↦ ⟨by simp, fun k hk ↦ ?_⟩⟩
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0; simp [hq]

/-- Extending a lace `L` on the right by a single entry `a` yields a lace if and only if
`a = L[0] + (L.length - 1)`. -/
theorem isLace_append_singleton_iff {L : List ℕ} (hL : IsLace L) (a : ℕ) :
    IsLace (L ++ [a]) ↔ a = L[0]'(List.length_pos_of_ne_nil hL.1) + (L.length - 1) := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.1
  rw [isLace_iff]
  constructor
  · rintro ⟨_, h⟩
    have hlast := h (L.length - 1) (by simp; omega)
    have hidx : L.length - 1 + 1 = L.length := by omega
    simp only [hidx, List.getElem_append_right (le_refl L.length), Nat.sub_self,
      List.getElem_singleton, List.getElem_append_left hpos] at hlast
    exact hlast
  · intro ha
    refine ⟨by simp, fun k hk ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.getElem_append_left hpos]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
    · rw [List.getElem_append_left hlt]; exact hL.2 k hlt
    · rw [List.getElem_append_right (le_of_eq heq.symm)]
      have hk_eq : k = L.length - 1 := by omega
      simp [hk_eq, ha]

/-- Extracts the longest consecutive prefix `(target, target + 1, …)` from the front of `xs`. -/
def extractLaceTail (target : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | y :: ys =>
    if y = target then
      let res := extractLaceTail (target + 1) ys
      (y :: res.1, res.2)
    else ([], y :: ys)

private lemma extractLaceTail_append (target : ℕ) (xs : List ℕ) :
    (extractLaceTail target xs).1 ++ (extractLaceTail target xs).2 = xs := by
  induction xs generalizing target with
  | nil => rfl
  | cons y ys ih =>
    simp only [extractLaceTail]; split_ifs
    · exact congrArg (y :: ·) (ih (target + 1))
    · rfl

private lemma extractLaceTail_snd_length_le (target : ℕ) (xs : List ℕ) :
    (extractLaceTail target xs).2.length ≤ xs.length := by
  have h := congrArg List.length (extractLaceTail_append target xs)
  rw [List.length_append] at h; omega

private lemma extractLaceTail_fst_getElem (target : ℕ) (xs : List ℕ) :
    ∀ j (hj : j < (extractLaceTail target xs).1.length),
      (extractLaceTail target xs).1[j] = target + j := by
  induction xs generalizing target with
  | nil => intro j hj; simp [extractLaceTail] at hj
  | cons y ys ih =>
    intro j hj; simp only [extractLaceTail] at hj ⊢
    split_ifs at hj ⊢ with hy
    · cases j with
      | zero => simp [hy]
      | succ j =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        simp only [List.getElem_cons_succ, ih (target + 1) j hj]; omega
    · simp at hj

private lemma extractLaceTail_snd_head_ne (target : ℕ) (xs : List ℕ) {b : ℕ} {ys : List ℕ}
    (h : (extractLaceTail target xs).2 = b :: ys) :
    b ≠ target + (extractLaceTail target xs).1.length := by
  induction xs generalizing target with
  | nil => simp [extractLaceTail] at h
  | cons y ys' ih =>
    simp only [extractLaceTail] at h ⊢
    split_ifs at h ⊢ with hy
    · simp only [List.length_cons]; have hne := ih (target + 1) h; omega
    · simp only [List.cons.injEq] at h; rcases h with ⟨rfl, _⟩; simpa using hy

/-- Structurally recursive fuel helper for `laceDecomp`. -/
def laceDecompAux : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    let res := extractLaceTail x xs
    (x :: res.1) :: laceDecompAux fuel res.2

/-- Greedy left-to-right decomposition of a word `w : List ℕ` into maximally long laces. -/
def laceDecomp (w : List ℕ) : List (List ℕ) :=
  laceDecompAux w.length w

theorem laceDecomp_def (w : List ℕ) : laceDecomp w = laceDecompAux w.length w := rfl

private lemma laceDecompAux_eq_of_le : ∀ {f₁ f₂ : ℕ} {w : List ℕ},
    w.length ≤ f₁ → w.length ≤ f₂ → laceDecompAux f₁ w = laceDecompAux f₂ w
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, w, h₁, _ => by rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h₁)]; rfl
  | _ + 1, 0, w, _, h₂ => by rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h₂)]; rfl
  | _ + 1, _ + 1, [], _, _ => rfl
  | f₁ + 1, f₂ + 1, x :: xs, h₁, h₂ => by
    simp only [List.length_cons, Nat.succ_le_succ_iff] at h₁ h₂
    have hres := extractLaceTail_snd_length_le x xs
    simp only [laceDecompAux]
    rw [laceDecompAux_eq_of_le (le_trans hres h₁) (le_trans hres h₂)]

private lemma laceDecomp_cons (x : ℕ) (xs : List ℕ) :
    laceDecomp (x :: xs) =
      (x :: (extractLaceTail x xs).1) :: laceDecomp (extractLaceTail x xs).2 := by
  simp only [laceDecomp, List.length_cons, laceDecompAux]
  rw [laceDecompAux_eq_of_le (extractLaceTail_snd_length_le x xs) le_rfl]

@[simp, grind =] theorem laceDecomp_nil : laceDecomp [] = [] := rfl

@[simp, grind =]
theorem laceDecomp_singleton (p : ℕ) : laceDecomp [p] = [[p]] := rfl

/-- Flattening `laceDecomp w` recovers the original list `w`. -/
@[simp, grind =]
theorem flatten_laceDecomp (w : List ℕ) : (laceDecomp w).flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    subst hn; cases w with
    | nil => rfl
    | cons x xs =>
      have hlt : (extractLaceTail x xs).2.length < (x :: xs).length :=
        Nat.lt_succ_of_le (extractLaceTail_snd_length_le x xs)
      rw [laceDecomp_cons, List.flatten_cons, List.cons_append, ih _ hlt _ rfl,
        extractLaceTail_append]

@[simp, grind =]
theorem laceDecomp_eq_nil_iff {w : List ℕ} : laceDecomp w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons x xs => rw [laceDecomp_cons]; simp

/-- Every block in `laceDecomp w` is a lace. -/
theorem isLace_of_mem_laceDecomp {w L : List ℕ} (hL : L ∈ laceDecomp w) : IsLace L := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    subst hn; cases w with
    | nil => simp at hL
    | cons x xs =>
      rw [laceDecomp_cons, List.mem_cons] at hL
      rcases hL with rfl | hmem
      · refine ⟨List.cons_ne_nil _ _, fun k hk ↦ ?_⟩
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact extractLaceTail_fst_getElem x xs k hk
      · exact ih _ (Nat.lt_succ_of_le (extractLaceTail_snd_length_le x xs)) hmem rfl

private lemma head_eq_of_eq {u v : List ℕ} (h : u = v) (hu : u ≠ []) :
    u.head hu = v.head (h ▸ hu) := by subst h; rfl

/-- **Maximality of `laceDecomp`**: no lace in `laceDecomp w` can be extended by the first entry
of the immediately following lace while remaining a lace. -/
theorem laceDecomp_maximal {w : List ℕ} {i : ℕ} (hi : i + 1 < (laceDecomp w).length) :
    ¬ IsLace ((laceDecomp w)[i] ++
      [(laceDecomp w)[i + 1].head (isLace_of_mem_laceDecomp (List.getElem_mem _)).1]) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w i with
  | _ d ih =>
    subst hn; cases w with
    | nil => simp at hi
    | cons x xs =>
      cases i with
      | zero =>
        have hlen : 1 < (laceDecomp (x :: xs)).length := hi
        rw [laceDecomp_cons, List.length_cons] at hlen
        have hne_dec : laceDecomp (extractLaceTail x xs).2 ≠ [] :=
          List.ne_nil_of_length_pos (by omega)
        obtain ⟨b, ys, hb⟩ := List.exists_cons_of_ne_nil (mt laceDecomp_eq_nil_iff.mpr hne_dec)
        have h0 : (laceDecomp (x :: xs))[0] = x :: (extractLaceTail x xs).1 := by
          simp [laceDecomp_cons]
        have h1 : (laceDecomp (x :: xs))[1] = b :: (extractLaceTail b ys).1 := by
          simp only [laceDecomp_cons, List.getElem_cons_succ, hb, List.getElem_cons_zero]
        rw [h0, head_eq_of_eq h1 _, List.head_cons]
        have hL₀ : IsLace (x :: (extractLaceTail x xs).1) :=
          h0 ▸ isLace_of_mem_laceDecomp (List.getElem_mem _)
        rw [isLace_append_singleton_iff hL₀]
        simp only [List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel]
        exact extractLaceTail_snd_head_ne x xs hb
      | succ j =>
        have hlt := Nat.lt_succ_of_le (extractLaceTail_snd_length_le x xs)
        have hj : j + 1 < (laceDecomp (extractLaceTail x xs).2).length := by
          simpa [laceDecomp_cons] using hi
        simpa [laceDecomp_cons] using ih _ hlt hj rfl

/-- The greedy maximal lace decomposition `lace(α)` of a preference tuple `α : Fin m → Fin n`,
computed on the underlying `0`-indexed spot list `[(α 0).1, …, (α (m - 1)).1]`. -/
def tupleLaces {m n : ℕ} (α : Fin m → Fin n) : List (List ℕ) :=
  laceDecomp (List.ofFn fun i ↦ (α i).1)

theorem tupleLaces_def {m n : ℕ} (α : Fin m → Fin n) :
    tupleLaces α = laceDecomp (List.ofFn fun i ↦ (α i).1) := rfl

@[simp, grind =]
theorem flatten_tupleLaces {m n : ℕ} (α : Fin m → Fin n) :
    (tupleLaces α).flatten = List.ofFn fun i ↦ (α i).1 := by
  rw [tupleLaces_def, flatten_laceDecomp]

theorem isLace_of_mem_tupleLaces {m n : ℕ} {α : Fin m → Fin n} {L : List ℕ}
    (hL : L ∈ tupleLaces α) : IsLace L :=
  isLace_of_mem_laceDecomp hL

/-- Position `i : Fin m` is a *lace start* of `α : Fin m → Fin n` if `i.1` is the starting offset
`((tupleLaces α).take r).flatten.length` of some lace `r < (tupleLaces α).length`. -/
def IsLaceStart {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) : Prop :=
  ∃ r < (tupleLaces α).length, ((tupleLaces α).take r).flatten.length = i.1

theorem isLaceStart_def {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    IsLaceStart α i =
      ∃ r < (tupleLaces α).length, ((tupleLaces α).take r).flatten.length = i.1 := rfl

theorem isLaceStart_iff {m n : ℕ} (α : Fin m → Fin n) {i : Fin m} :
    IsLaceStart α i ↔
      ∃ r < (tupleLaces α).length, ((tupleLaces α).take r).flatten.length = i.1 := Iff.rfl

/-- Decidability instance for `IsLaceStart`. -/
instance instDecidableIsLaceStart {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    Decidable (IsLaceStart α i) := by
  rw [isLaceStart_def]
  have hcongr :
      (∃ r < (tupleLaces α).length, ((tupleLaces α).take r).flatten.length = i.1) ↔
        ∃ r : Fin (tupleLaces α).length, ((tupleLaces α).take r.1).flatten.length = i.1 :=
    ⟨fun ⟨r, hr, heq⟩ ↦ ⟨⟨r, hr⟩, heq⟩, fun ⟨r, heq⟩ ↦ ⟨r.1, r.2, heq⟩⟩
  exact decidable_of_iff _ hcongr.symm

/-! #### Inductive recurrence for `IsLaceStart` -/

private def ListLaceStart (w : List ℕ) (k : ℕ) : Prop :=
  ∃ r < (laceDecomp w).length, ((laceDecomp w).take r).flatten.length = k

private lemma listGetElem_eq_of_eq {l₁ l₂ : List ℕ} (h : l₁ = l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁[i] = l₂[i]'(h ▸ hi) := by subst h; rfl

private lemma listLaceStart_cons_iff (x : ℕ) (xs : List ℕ) (j : ℕ) :
    ListLaceStart (x :: xs) j ↔
      j = 0 ∨ ((extractLaceTail x xs).1.length + 1 ≤ j ∧
        ListLaceStart (extractLaceTail x xs).2 (j - ((extractLaceTail x xs).1.length + 1))) := by
  simp only [ListLaceStart, laceDecomp_cons, List.length_cons]
  constructor
  · rintro ⟨r, hr, heq⟩
    cases r with
    | zero => exact Or.inl heq.symm
    | succ r' =>
      simp only [List.take_succ_cons, List.flatten_cons, List.cons_append, List.length_cons,
        List.length_append] at heq
      exact Or.inr ⟨by omega, r', Nat.lt_of_succ_lt_succ hr, by omega⟩
  · rintro (rfl | ⟨_, r', hr', heq⟩)
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · refine ⟨r' + 1, Nat.succ_lt_succ hr', ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.cons_append, List.length_cons,
        List.length_append]
      omega

private lemma listLaceStart_succ_or_iff (w : List ℕ) {k : ℕ} (hk : k + 1 < w.length) :
    ListLaceStart w (k + 1) ↔
      (ListLaceStart w k ∧ w[k + 1] ≠ w[k]) ∨ (¬ ListLaceStart w k ∧ w[k + 1] ≠ w[k] + 1) := by
  suffices hgen : ∀ d (w : List ℕ), w.length = d → ∀ {k : ℕ} (hk : k + 1 < w.length),
      ListLaceStart w (k + 1) ↔
        (ListLaceStart w k ∧ w[k + 1] ≠ w[k]) ∨ (¬ ListLaceStart w k ∧ w[k + 1] ≠ w[k] + 1) from
    hgen w.length w rfl hk
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd k hk; subst hd; cases w with
    | nil => simp at hk
    | cons x xs =>
      have hsplit : x :: xs = (x :: (extractLaceTail x xs).1) ++ (extractLaceTail x xs).2 := by
        simp [extractLaceTail_append]
      have hlen_split : (x :: xs).length =
          ((extractLaceTail x xs).1.length + 1) + (extractLaceTail x xs).2.length := by
        rw [hsplit, List.length_append]; rfl
      have h_get_left : ∀ j (hj : j < (extractLaceTail x xs).1.length + 1),
          (x :: xs)[j]'(by omega) = (x :: (extractLaceTail x xs).1)[j] := fun j hj ↦
        (listGetElem_eq_of_eq hsplit (by omega)).trans (List.getElem_append_left hj)
      have h_get_right : ∀ q (hq : q < (extractLaceTail x xs).2.length),
          (x :: xs)[(extractLaceTail x xs).1.length + 1 + q]'(by omega) =
            (extractLaceTail x xs).2[q] := fun q hq ↦ by
        rw [listGetElem_eq_of_eq hsplit (by omega),
          List.getElem_append_right (Nat.le_add_right ((extractLaceTail x xs).1.length + 1) q)]
        simp
      rcases lt_trichotomy (k + 1) ((extractLaceTail x xs).1.length + 1) with hlt | heq | hgt
      · have hnot1 : ¬ ListLaceStart (x :: xs) (k + 1) := by rw [listLaceStart_cons_iff]; omega
        cases k with
        | zero =>
          have hs0 : ListLaceStart (x :: xs) 0 := (listLaceStart_cons_iff x xs 0).mpr (Or.inl rfl)
          have hw1 : (x :: xs)[1] = x :=
            (h_get_left 1 hlt).trans (by simpa using extractLaceTail_fst_getElem x xs 0 (by omega))
          simp [hnot1, hs0, hw1]
        | succ k' =>
          have hnot0 : ¬ ListLaceStart (x :: xs) (k' + 1) := by rw [listLaceStart_cons_iff]; omega
          have hwk := (h_get_left (k' + 1) (by omega)).trans
            (extractLaceTail_fst_getElem x xs k' (by omega))
          have hwk1 := (h_get_left (k' + 2) hlt).trans
            (extractLaceTail_fst_getElem x xs (k' + 1) (by omega))
          simp only [hnot1, hnot0, not_false_eq_true, true_and, false_and, false_or, hwk, hwk1,
            false_iff, ne_eq, not_not]; omega
      · have hrest_pos : 0 < (extractLaceTail x xs).2.length := by omega
        obtain ⟨b, ys, hb⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hrest_pos)
        have hs1 : ListLaceStart (x :: xs) (k + 1) := by
          rw [listLaceStart_cons_iff]; refine Or.inr ⟨le_of_eq heq.symm, ?_⟩
          rw [heq, Nat.sub_self, hb, listLaceStart_cons_iff]; exact Or.inl rfl
        have hwk1 : (x :: xs)[k + 1] = b := by
          have h0 := h_get_right 0 hrest_pos; simp only [Nat.add_zero] at h0
          have hk1_eq : (x :: xs)[k + 1] =
              (x :: xs)[(extractLaceTail x xs).1.length + 1]'(by omega) := by congr 1
          rw [hk1_eq, h0]; simp [hb]
        have hb_ne := extractLaceTail_snd_head_ne x xs hb
        cases k with
        | zero =>
          have hs0 : ListLaceStart (x :: xs) 0 := (listLaceStart_cons_iff x xs 0).mpr (Or.inl rfl)
          simp only [hs1, hs0, not_true_eq_false, false_and, or_false, true_and, hwk1,
            List.getElem_cons_zero, true_iff]; omega
        | succ k' =>
          have hnot0 : ¬ ListLaceStart (x :: xs) (k' + 1) := by rw [listLaceStart_cons_iff]; omega
          have hwk := (h_get_left (k' + 1) (by omega)).trans
            (extractLaceTail_fst_getElem x xs k' (by omega))
          simp only [hs1, hnot0, false_and, not_false_eq_true, true_and, false_or, hwk1, hwk,
            true_iff]; omega
      · have hle_k : (extractLaceTail x xs).1.length + 1 ≤ k := by omega
        let q := k - ((extractLaceTail x xs).1.length + 1)
        have hq1_lt : q + 1 < (extractLaceTail x xs).2.length := by dsimp [q]; omega
        have hih := ih _ (by omega) (extractLaceTail x xs).2 rfl hq1_lt
        have hs_k : ListLaceStart (x :: xs) k ↔ ListLaceStart (extractLaceTail x xs).2 q := by
          rw [listLaceStart_cons_iff]; simp [show k ≠ 0 by omega, hle_k, q]
        have hs_k1 : ListLaceStart (x :: xs) (k + 1) ↔
            ListLaceStart (extractLaceTail x xs).2 (q + 1) := by
          rw [listLaceStart_cons_iff]
          simp [show (extractLaceTail x xs).1.length + 1 ≤ k + 1 by omega,
            show k + 1 - ((extractLaceTail x xs).1.length + 1) = q + 1 by dsimp [q]; omega]
        have hvk : (x :: xs)[k] = (extractLaceTail x xs).2[q] := by
          have hk_get : (x :: xs)[k] =
              (x :: xs)[(extractLaceTail x xs).1.length + 1 + q]'(by omega) := by
            congr 1; dsimp [q]; omega
          exact hk_get.trans (h_get_right q (Nat.lt_of_succ_lt hq1_lt))
        have hvk1 : (x :: xs)[k + 1] = (extractLaceTail x xs).2[q + 1] := by
          have hk1_get : (x :: xs)[k + 1] =
              (x :: xs)[(extractLaceTail x xs).1.length + 1 + (q + 1)]'(by omega) := by
            congr 1; dsimp [q]; omega
          exact hk1_get.trans (h_get_right (q + 1) hq1_lt)
        rw [hs_k1, hs_k, hvk, hvk1, hih]

/-- Car `0` always starts the first lace of `tupleLaces α`. -/
@[simp]
theorem isLaceStart_zero {m n : ℕ} (α : Fin m → Fin n) (hm : 0 < m) :
    IsLaceStart α ⟨0, hm⟩ := by
  rw [isLaceStart_iff]
  have hw_ne : (List.ofFn fun i ↦ (α i).1) ≠ [] := List.ne_nil_of_length_pos (by simp [hm])
  exact ⟨0, List.length_pos_of_ne_nil (mt laceDecomp_eq_nil_iff.mp hw_ne), by simp⟩

/-- **Inductive recurrence for `IsLaceStart`**: for `k + 1 < m`, position `k + 1` starts a new
lace in `tupleLaces α` iff `α (k + 1) ≠ α k` (when `k` starts a lace) or
`(α (k + 1)).1 ≠ (α k).1 + 1` (when `k` does not start a lace). -/
theorem isLaceStart_succ_iff {m n : ℕ} (α : Fin m → Fin n) {k : ℕ} (hk : k + 1 < m) :
    IsLaceStart α ⟨k + 1, hk⟩ ↔
      if IsLaceStart α ⟨k, Nat.lt_of_succ_lt hk⟩ then α ⟨k + 1, hk⟩ ≠ α ⟨k, Nat.lt_of_succ_lt hk⟩
      else (α ⟨k + 1, hk⟩).1 ≠ (α ⟨k, Nat.lt_of_succ_lt hk⟩).1 + 1 := by
  have hstep := listLaceStart_succ_or_iff (List.ofFn fun i : Fin m ↦ (α i).1)
    (k := k) (by simp [hk])
  simp only [List.getElem_ofFn] at hstep
  change ListLaceStart (List.ofFn fun i : Fin m ↦ (α i).1) (k + 1) ↔ _; rw [hstep]
  change (IsLaceStart α ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
      (α ⟨k + 1, hk⟩).1 ≠ (α ⟨k, Nat.lt_of_succ_lt hk⟩).1) ∨
    (¬ IsLaceStart α ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
      (α ⟨k + 1, hk⟩).1 ≠ (α ⟨k, Nat.lt_of_succ_lt hk⟩).1 + 1) ↔ _
  by_cases hs : IsLaceStart α ⟨k, Nat.lt_of_succ_lt hk⟩
  · simp only [hs, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
    exact not_congr Fin.ext_iff.symm
  · simp [hs]

/-- When position `k` starts a lace in `tupleLaces α`, position `k + 1` starts a lace iff
`α (k + 1) ≠ α k`. -/
theorem isLaceStart_succ_of_isLaceStart {m n : ℕ} {α : Fin m → Fin n} {k : ℕ} (hk : k + 1 < m)
    (h0 : IsLaceStart α ⟨k, Nat.lt_of_succ_lt hk⟩) :
    IsLaceStart α ⟨k + 1, hk⟩ ↔ α ⟨k + 1, hk⟩ ≠ α ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [isLaceStart_succ_iff α hk]; simp [h0]

/-- When position `k` does not start a lace in `tupleLaces α`, position `k + 1` starts a lace iff
`(α (k + 1)).1 ≠ (α k).1 + 1`. -/
theorem isLaceStart_succ_of_not_isLaceStart {m n : ℕ} {α : Fin m → Fin n} {k : ℕ} (hk : k + 1 < m)
    (h0 : ¬ IsLaceStart α ⟨k, Nat.lt_of_succ_lt hk⟩) :
    IsLaceStart α ⟨k + 1, hk⟩ ↔ (α ⟨k + 1, hk⟩).1 ≠ (α ⟨k, Nat.lt_of_succ_lt hk⟩).1 + 1 := by
  rw [isLaceStart_succ_iff α hk]; simp [h0]

/-- Benchmark check: `mpf_{3,3}(1) = 21`. -/
theorem mpfCount_three_three_one : mpfCount 3 3 1 = 21 := by decide

/-- Benchmark check: the lace decomposition of `[3, 3, 3, 3, 4, 6]` is
`[[3, 3], [3, 3, 4], [6]]`. -/
theorem laceDecomp_example_333346 :
    laceDecomp [3, 3, 3, 3, 4, 6] = [[3, 3], [3, 3, 4], [6]] := rfl

/-- Benchmark check: the lace decomposition of `[4, 1, 2, 2, 3, 4, 5, 5, 1, 2]` is
`[[4], [1], [2, 2, 3, 4, 5], [5], [1], [2]]`. -/
theorem laceDecomp_example_4122345512 :
    laceDecomp [4, 1, 2, 2, 3, 4, 5, 5, 1, 2] = [[4], [1], [2, 2, 3, 4, 5], [5], [1], [2]] := rfl

/-! ### Three-way `1`-metered outcome law, displacement characterization, and lace criteria -/

private lemma firstAvailableSpot_singleton_self_of_lt {n : ℕ} (p : Fin n) (hlt : p.1 + 1 < n) :
    firstAvailableSpot ({p} : Finset (Fin n)) p = some ⟨p.1 + 1, hlt⟩ := by
  rw [firstAvailableSpot_eq_some_iff]
  refine ⟨Nat.le_succ p.1, by simp only [Finset.mem_singleton, Fin.ext_iff]; omega,
    fun s hps hslt ↦ ?_⟩
  simp only [Finset.mem_singleton]
  exact Fin.ext (by have : p.1 ≤ s.1 := hps; have : s.1 < p.1 + 1 := hslt; omega)

private lemma firstAvailableSpot_singleton_self_of_eq {n : ℕ} (p : Fin n) (heq : p.1 + 1 = n) :
    firstAvailableSpot ({p} : Finset (Fin n)) p = none :=
  firstAvailableSpot_eq_none_iff.mpr fun s hps ↦ Finset.mem_singleton.mpr
    (Fin.ext (by have : p.1 ≤ s.1 := hps; have := s.2; omega))

private lemma meteredOutcome_one_trichotomy {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    (IsLaceStart α i → meteredOutcome 1 α i = some (α i)) ∧
      (¬ IsLaceStart α i →
        (∀ hlt : (α i).1 + 1 < n, meteredOutcome 1 α i = some ⟨(α i).1 + 1, hlt⟩) ∧
          ((α i).1 + 1 = n → meteredOutcome 1 α i = none)) := by
  rcases i with ⟨d, hd⟩; induction d using Nat.strong_induction_on with
  | _ d ih =>
    cases d with
    | zero => exact ⟨fun _ ↦ meteredOutcome_zero 1 α hd, fun h ↦ absurd (isLaceStart_zero α hd) h⟩
    | succ k =>
      let prev : Fin m := ⟨k, Nat.lt_of_succ_lt hd⟩
      have hocc_eq : meteredOccupiedBefore 1 α ⟨k + 1, hd⟩ =
          (meteredOutcome 1 α prev).elim ∅ singleton := by
        simpa [prev] using meteredOccupiedBefore_one_meter α (i := ⟨k + 1, hd⟩) (Nat.succ_pos k)
      obtain ⟨ih_lucky, ih_unlucky⟩ := ih k (Nat.lt_succ_self k) prev.2
      by_cases hprev_start : IsLaceStart α prev
      · have hocc : meteredOccupiedBefore 1 α ⟨k + 1, hd⟩ = {α prev} := by
          simp [hocc_eq, prev, ih_lucky hprev_start]
        have hstep := isLaceStart_succ_of_isLaceStart hd hprev_start
        refine ⟨fun hs ↦ ?_, fun hns ↦ ?_⟩
        · rw [← isLuckyCar_iff, isLuckyCar_iff_notMem, hocc, Finset.mem_singleton]
          exact hstep.mp hs
        · rw [meteredOutcome_eq_firstAvailableSpot, hocc, ← not_ne_iff.mp (mt hstep.mpr hns)]
          exact ⟨firstAvailableSpot_singleton_self_of_lt _,
            firstAvailableSpot_singleton_self_of_eq _⟩
      · have hstep := isLaceStart_succ_of_not_isLaceStart hd hprev_start
        by_cases hprev_lt : (α prev).1 + 1 < n
        · let q : Fin n := ⟨(α prev).1 + 1, hprev_lt⟩
          have hocc : meteredOccupiedBefore 1 α ⟨k + 1, hd⟩ = {q} := by
            simp [hocc_eq, prev, q, (ih_unlucky hprev_start).1 hprev_lt]
          refine ⟨fun hs ↦ ?_, fun hns ↦ ?_⟩
          · rw [← isLuckyCar_iff, isLuckyCar_iff_notMem, hocc, Finset.mem_singleton]
            exact fun h ↦ hstep.mp hs (congrArg Fin.val h)
          · have heq : α ⟨k + 1, hd⟩ = q := Fin.ext (not_ne_iff.mp (mt hstep.mpr hns))
            rw [meteredOutcome_eq_firstAvailableSpot, hocc, ← heq]
            exact ⟨firstAvailableSpot_singleton_self_of_lt _,
              firstAvailableSpot_singleton_self_of_eq _⟩
        · have hprev_last : (α prev).1 + 1 = n := by have := (α prev).2; omega
          have hocc : meteredOccupiedBefore 1 α ⟨k + 1, hd⟩ = ∅ := by
            simp [hocc_eq, prev, (ih_unlucky hprev_start).2 hprev_last]
          have halways_start : IsLaceStart α ⟨k + 1, hd⟩ := hstep.mpr (by
            have := (α ⟨k + 1, hd⟩).2; change (α ⟨k + 1, hd⟩).1 ≠ (α prev).1 + 1; omega)
          refine ⟨fun _ ↦ ?_, fun hns ↦ absurd halways_start hns⟩
          rw [meteredOutcome_eq_firstAvailableSpot, hocc, firstAvailableSpot_empty]

/-- If `i` starts a lace of `α`, then car `i` parks directly in its preferred spot `α i` under a
`1`-step meter. -/
theorem meteredOutcome_one_of_isLaceStart {m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (h : IsLaceStart α i) :
    meteredOutcome 1 α i = some (α i) :=
  (meteredOutcome_one_trichotomy α i).1 h

/-- If `i` does not start a lace of `α` and `(α i).1 + 1 < n`, then car `i` parks at spot
`⟨(α i).1 + 1, hlt⟩` under a `1`-step meter. -/
theorem meteredOutcome_one_of_not_isLaceStart_of_lt {m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (h : ¬ IsLaceStart α i) (hlt : (α i).1 + 1 < n) :
    meteredOutcome 1 α i = some ⟨(α i).1 + 1, hlt⟩ :=
  ((meteredOutcome_one_trichotomy α i).2 h).1 hlt

/-- If `i` does not start a lace of `α` and `(α i).1 + 1 = n`, then car `i` fails to park under a
`1`-step meter. -/
theorem meteredOutcome_one_of_not_isLaceStart_of_eq {m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (h : ¬ IsLaceStart α i) (heq : (α i).1 + 1 = n) :
    meteredOutcome 1 α i = none :=
  ((meteredOutcome_one_trichotomy α i).2 h).2 heq

/-- **Unconditional `1`-metered lucky-car characterization**: for any `m, n : ℕ`,
`α : Fin m → Fin n`, and `i : Fin m`, car `i` is lucky under a `1`-step meter if and only if `i`
starts a lace in `tupleLaces α`. -/
theorem isLuckyCar_one_iff_isLaceStart {m n : ℕ} {α : Fin m → Fin n} {i : Fin m} :
    IsLuckyCar 1 α i ↔ IsLaceStart α i := by
  rw [isLuckyCar_iff]
  refine ⟨fun hout ↦ ?_, meteredOutcome_one_of_isLaceStart⟩
  by_contra hns
  by_cases hlt : (α i).1 + 1 < n
  · rw [meteredOutcome_one_of_not_isLaceStart_of_lt hns hlt] at hout
    have hval := congrArg Fin.val (Option.some.inj hout)
    simp only at hval; omega
  · have heq : (α i).1 + 1 = n := by have := (α i).2; omega
    rw [meteredOutcome_one_of_not_isLaceStart_of_eq hns heq] at hout
    cases hout

/-- **Unconditional `1`-metered failure characterization**: car `i` fails to park under a `1`-step
meter if and only if `i` does not start a lace in `tupleLaces α` and `(α i).1 + 1 = n`. -/
theorem meteredOutcome_one_eq_none_iff {m n : ℕ} {α : Fin m → Fin n} {i : Fin m} :
    meteredOutcome 1 α i = none ↔ ¬ IsLaceStart α i ∧ (α i).1 + 1 = n := by
  constructor
  · intro hnone
    have hns : ¬ IsLaceStart α i := fun hs ↦ by
      rw [meteredOutcome_one_of_isLaceStart hs] at hnone; cases hnone
    refine ⟨hns, ?_⟩
    by_contra hne
    have hlt : (α i).1 + 1 < n := by have := (α i).2; omega
    rw [meteredOutcome_one_of_not_isLaceStart_of_lt hns hlt] at hnone
    cases hnone
  · rintro ⟨hns, heq⟩
    exact meteredOutcome_one_of_not_isLaceStart_of_eq hns heq

/-- Unconditional characterization of `carDisplacement 1 α i = 1`: car `i` is displaced by `1` spot
under a `1`-step meter iff `i` does not start a lace and `(α i).1 + 1 < n`. -/
theorem carDisplacement_one_eq_one_iff {m n : ℕ} {α : Fin m → Fin n} {i : Fin m} :
    carDisplacement 1 α i = 1 ↔ ¬ IsLaceStart α i ∧ (α i).1 + 1 < n := by
  by_cases hs : IsLaceStart α i
  · simp [hs, carDisplacement_of_eq_some (meteredOutcome_one_of_isLaceStart hs)]
  · by_cases hlt : (α i).1 + 1 < n
    · have ho := meteredOutcome_one_of_not_isLaceStart_of_lt hs hlt
      simp [hs, hlt, carDisplacement_of_eq_some ho]
    · have heq : (α i).1 + 1 = n := by have := (α i).2; omega
      have ho := meteredOutcome_one_of_not_isLaceStart_of_eq hs heq
      simp [hs, hlt, carDisplacement_of_eq_none ho]

/-- **Repaired lace-displacement characterization (parking-car form)**: whenever car `i` parks under
a `1`-step meter (`(meteredOutcome 1 α i).isSome`), `carDisplacement 1 α i = 1` iff `i` does not
start a lace in `tupleLaces α`. -/
theorem carDisplacement_one_eq_one_iff_not_isLaceStart {m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (hpark : (meteredOutcome 1 α i).isSome) :
    carDisplacement 1 α i = 1 ↔ ¬ IsLaceStart α i := by
  rw [carDisplacement_one_eq_one_iff]
  refine ⟨And.left, fun hns ↦ ⟨hns, ?_⟩⟩
  by_contra hge
  have heq : (α i).1 + 1 = n := by have := (α i).2; omega
  rw [meteredOutcome_one_of_not_isLaceStart_of_eq hns heq] at hpark
  cases hpark

/-- **Repaired lace-displacement characterization (non-last preference form)**: whenever
`(α i).1 + 1 < n`, `carDisplacement 1 α i = 1` iff `i` does not start a lace in `tupleLaces α`. -/
theorem carDisplacement_one_eq_one_iff_not_isLaceStart_of_lt {m n : ℕ} {α : Fin m → Fin n}
    {i : Fin m} (hlt : (α i).1 + 1 < n) :
    carDisplacement 1 α i = 1 ↔ ¬ IsLaceStart α i :=
  carDisplacement_one_eq_one_iff.trans (and_iff_left hlt)

/-- **Repaired lace-displacement characterization (`MPF` form)**: for any `1`-metered
`(m, n)`-parking function `α` and any car `i : Fin m`, `carDisplacement 1 α i = 1` iff `i` does not
start a lace in `tupleLaces α`. -/
theorem carDisplacement_one_eq_one_iff_not_isLaceStart_of_isMetered {m n : ℕ} {α : Fin m → Fin n}
    (hmpf : IsMeteredParkingFunction 1 α) (i : Fin m) :
    carDisplacement 1 α i = 1 ↔ ¬ IsLaceStart α i :=
  carDisplacement_one_eq_one_iff_not_isLaceStart (isMeteredParkingFunction_iff.mp hmpf i)

/-- **Counterexample to the unguarded displacement-by-one equivalence off `MPF_{m,n}(1)`**: at
`m = 2, n = 2` (`0 < m ≤ n`) and `α = ![1, 1] : Fin 2 → Fin 2` (representing `(2, 2) ∈ [2]^2`),
position `1` is not a lace start (`tupleLaces α = [[1, 1]]`), yet car `1` fails to park
(`meteredOutcome 1 α 1 = none`, so `carDisplacement 1 α 1 = 0 ≠ 1`). -/
theorem not_isLaceStart_and_meteredOutcome_eq_none_two_two :
    ¬ IsLaceStart (![1, 1] : Fin 2 → Fin 2) ⟨1, by decide⟩ ∧
      meteredOutcome 1 (![1, 1] : Fin 2 → Fin 2) ⟨1, by decide⟩ = none := by
  decide

/-- **Lace characterization of `1`-metered `(m, n)`-parking functions**: `α : Fin m → Fin n` is a
`1`-metered parking function if and only if every occurrence of the last spot `n - 1` (`n` in
`1`-indexed coordinates) lies at the start of a lace in `tupleLaces α`. -/
theorem isMeteredParkingFunction_one_iff_laceStart {m n : ℕ} {α : Fin m → Fin n} :
    IsMeteredParkingFunction 1 α ↔ ∀ i : Fin m, (α i).1 = n - 1 → IsLaceStart α i := by
  rw [isMeteredParkingFunction_iff]
  refine forall_congr' fun i ↦ ?_
  have hin : (α i).1 < n := (α i).2
  rw [Option.isSome_iff_ne_none, Ne, meteredOutcome_one_eq_none_iff]
  have hlast : (α i).1 + 1 = n ↔ (α i).1 = n - 1 := by omega
  rw [hlast]; tauto

private lemma forall_listLaceStart_of_eq_iff (w : List ℕ) (c : ℕ) :
    (∀ k (hk : k < w.length), w[k] = c → ListLaceStart w k) ↔
      ∀ L ∈ laceDecomp w, ∀ q (hq : q < L.length), L[q] = c → q = 0 := by
  suffices hgen : ∀ d (w : List ℕ), w.length = d →
      ((∀ k (hk : k < w.length), w[k] = c → ListLaceStart w k) ↔
        ∀ L ∈ laceDecomp w, ∀ q (hq : q < L.length), L[q] = c → q = 0) from hgen w.length w rfl
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd; subst hd; cases w with
    | nil => simp
    | cons x xs =>
      have hsplit : x :: xs = (x :: (extractLaceTail x xs).1) ++ (extractLaceTail x xs).2 := by
        simp [extractLaceTail_append]
      have hlt := Nat.lt_succ_of_le (extractLaceTail_snd_length_le x xs)
      rw [laceDecomp_cons, List.forall_mem_cons, ← ih _ hlt (extractLaceTail x xs).2 rfl]
      constructor
      · intro hall; refine ⟨fun q hq hqc ↦ ?_, fun j hj hjc ↦ ?_⟩
        · have hkj : q < (x :: xs).length := by rw [hsplit, List.length_append]; omega
          have hwq := (listGetElem_eq_of_eq hsplit hkj).trans (List.getElem_append_left hq)
          have hs := (listLaceStart_cons_iff x xs q).mp (hall q hkj (hwq.trans hqc))
          simp only [List.length_cons] at hq; omega
        · let k := ((extractLaceTail x xs).1.length + 1) + j
          have hk : k < (x :: xs).length := by
            rw [hsplit, List.length_append, List.length_cons]; dsimp [k]; omega
          have hwk : (x :: xs)[k] = (extractLaceTail x xs).2[j] := by
            rw [listGetElem_eq_of_eq hsplit hk, List.getElem_append_right
              (by simp only [List.length_cons]; exact Nat.le_add_right _ j)]
            simp only [List.length_cons, k, Nat.add_sub_cancel_left]
          rcases (listLaceStart_cons_iff x xs k).mp (hall k hk (hwk.trans hjc)) with h0 | ⟨_, hsr⟩
          · exact absurd h0 (by dsimp [k]; omega)
          · simpa [k] using hsr
      · rintro ⟨hL₀, hrest⟩ k hk hwk
        rw [listLaceStart_cons_iff]
        rcases lt_or_ge k ((extractLaceTail x xs).1.length + 1) with hk_lt | hk_ge
        · have hk_lt' : k < (x :: (extractLaceTail x xs).1).length := hk_lt
          have hw_eq := (listGetElem_eq_of_eq hsplit hk).trans (List.getElem_append_left hk_lt')
          exact Or.inl (hL₀ k hk_lt' (hw_eq.symm.trans hwk))
        · have hk_ge' : (x :: (extractLaceTail x xs).1).length ≤ k := hk_ge
          refine Or.inr ⟨hk_ge, hrest (k - ((extractLaceTail x xs).1.length + 1)) ?_ ?_⟩
          · rw [hsplit, List.length_append, List.length_cons] at hk; omega
          · have hw_eq : (x :: xs)[k] =
                (extractLaceTail x xs).2[k - ((extractLaceTail x xs).1.length + 1)]'(by
                  rw [hsplit, List.length_append, List.length_cons] at hk; omega) :=
              (listGetElem_eq_of_eq hsplit hk).trans (List.getElem_append_right hk_ge')
            exact hw_eq.symm.trans hwk

/-- **Singleton-lace characterization of `1`-metered `(m, 2)`-parking functions**: for
`α : Fin m → Fin 2`, `α` is a `1`-metered parking function iff every lace in `tupleLaces α`
containing `1` (`2` in `1`-indexed coordinates) has length `1`. -/
theorem isMeteredParkingFunction_one_two_iff_singleton_laces {m : ℕ} {α : Fin m → Fin 2} :
    IsMeteredParkingFunction 1 α ↔ ∀ L ∈ tupleLaces α, 1 ∈ L → L.length = 1 := by
  rw [isMeteredParkingFunction_one_iff_laceStart]
  simp only [Nat.reduceSub]
  let w := List.ofFn fun i : Fin m ↦ (α i).1
  have hbridge : (∀ i : Fin m, (α i).1 = 1 → IsLaceStart α i) ↔
      ∀ k (hk : k < w.length), w[k] = 1 → ListLaceStart w k :=
    ⟨fun h k hk hwk ↦ h ⟨k, by simpa [w] using hk⟩ (by simpa [w] using hwk),
      fun h i hi ↦ h i.1 (by simp [w]) (by simpa [w] using hi)⟩
  rw [hbridge, forall_listLaceStart_of_eq_iff]
  change (∀ L ∈ tupleLaces α, ∀ q (hq : q < L.length), L[q] = 1 → q = 0) ↔ _
  constructor
  · intro hall L hL h1mem
    have hlace := isLace_of_mem_tupleLaces hL
    have hpos := List.length_pos_of_ne_nil hlace.1
    by_contra hne
    have h2 : 2 ≤ L.length := by omega
    by_cases h0 : L[0] = 1
    · have h1 : L[1] = 1 := by simpa [h0] using hlace.2 0 h2
      exact absurd (hall L hL 1 h2 h1) one_ne_zero
    · obtain ⟨q, hq, hq1⟩ := List.getElem_of_mem h1mem
      exact h0 (hall L hL q hq hq1 ▸ hq1)
  · intro hsing L hL q hq hq1
    have hlen1 := hsing L hL (hq1 ▸ List.getElem_mem hq)
    omega


end Papers.arxiv_2406_12941
