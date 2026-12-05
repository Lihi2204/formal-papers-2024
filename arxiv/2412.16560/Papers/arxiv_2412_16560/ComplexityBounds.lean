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

public import Papers.arxiv_2412_16560.SideDistance

import Mathlib.Tactic.Linarith

/-!
# Complexity Bounds: Relating `h` and `ρ`, Concatenation, and Shuffle

Formalization of Sections 3.4–3.6 of Philippe Schnoebelen and Isa Vialard,
"On the piecewise complexity of words" (`arXiv:2412.16560`).

## Main results

* `minimalityIndex_add_one_le_piecewiseComplexity` (Theorem `thm-h-m`): `h(u) ≥ 1 + ρ(u)`.
* `rightDistLetter_le_minimalityIndex` (Lemma `eq-r-leq-rho`): `r(u, a) ≤ ρ(u)` (and mirror).
* `rightDist_append_le`, `leftDist_append_le` (Lemma `eq-sld-extend3`):
  `r(u v, t) ≤ ρ(u) + r(v, t)` and `ℓ(t, u v) ≤ ρ(v) + ℓ(t, u)`.
* `minimalityIndex_append_le`, `piecewiseComplexity_append_le`,
  `piecewiseComplexity_append_le_add_sub_one` (Theorem `thm-add-h-rho`, Convexity, and Eq.
  `eq-add-h`).
* `piecewiseComplexity_le_append_right`, `piecewiseComplexity_le_append_left`,
  `minimalityIndex_le_append_right`, `minimalityIndex_le_append_left` (Theorem `thm-mono-h`,
  Monotonicity).
* `piecewiseComplexity_le_one_add_sup_count` (Eqs. `eq-from-HS-ipl2019`, `eq-hu-leq-1+max-ua`).
* `piecewiseComplexity_le_of_isShuffle` (Proposition `prop-h-mono-shuffle`):
  `w ∈ u ⧢ v → h(w) ≤ h(u) + |v|`.
-/

public section

namespace Papers.arxiv_2412_16560

universe u

variable {A : Type u}

section RelatingHRho

/-- Theorem `thm-h-m`: `1 + ρ(u) ≤ h(u)` for any word `u` over a non-empty alphabet. -/
theorem minimalityIndex_add_one_le_piecewiseComplexity [Nonempty A] (u : List A) :
    minimalityIndex u + 1 ≤ piecewiseComplexity u := by
  by_cases hu : u = []
  · subst hu; simp
  · obtain ⟨u₁, a, u₂, hu_eq, hrho⟩ := exists_split_minimalityIndex hu
    have hsplit : u = (u₁ ++ [a]) ++ u₂ := by simpa [List.append_assoc] using hu_eq
    have hle := sideDist_add_one_le_piecewiseComplexity hsplit a
    rw [rightDistLetter_concat_self] at hle
    omega

end RelatingHRho

section ConcatenationBounds

/-- Helper: splitting a word at the last occurrence of a letter `a ∈ u`. -/
private theorem exists_last_occ_split {u : List A} {a : A} (ha : a ∈ u) :
    ∃ u' u'' : List A, u = u' ++ a :: u'' ∧ a ∉ u'' := by
  classical
  have hrev : a ∈ u.reverse := List.mem_reverse.mpr ha
  have hex : ∃ i : ℕ, ∃ hi : i < u.reverse.length, u.reverse[i] = a := by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hrev
    exact ⟨i, hi, heq⟩
  let idx := Nat.find hex
  have ⟨hidx_lt, hidx_eq⟩ := Nat.find_spec hex
  let r₁ := u.reverse.take idx
  let r₂ := u.reverse.drop (idx + 1)
  have hrev_eq : u.reverse = r₁ ++ a :: r₂ := by
    have h1 := (List.take_append_drop idx u.reverse).symm
    have h2 : u.reverse.drop idx = a :: r₂ := by
      rw [List.drop_eq_getElem_cons hidx_lt, hidx_eq]
    rw [h1, h2]
  have ha_nr1 : a ∉ r₁ := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
    have hj_lt : j < idx := by
      have : r₁.length ≤ idx := List.length_take_le _ _
      omega
    have hj_r : j < u.reverse.length := lt_trans hj_lt hidx_lt
    have hrj : u.reverse[j] = a := by simpa [r₁, List.getElem_take] using hjeq
    exact Nat.find_min hex hj_lt ⟨hj_r, hrj⟩
  refine ⟨r₂.reverse, r₁.reverse, ?_, by simpa using ha_nr1⟩
  have := congrArg List.reverse hrev_eq
  simpa [List.reverse_append] using this

/-- Lemma `eq-r-leq-rho`: for any word `u` and letter `a`, `r(u, a) ≤ ρ(u)`. -/
theorem rightDistLetter_le_minimalityIndex (u : List A) (a : A) :
    rightDistLetter u a ≤ minimalityIndex u := by
  by_cases ha : a ∈ u
  · obtain ⟨u', u'', hu_eq, hna⟩ := exists_last_occ_split ha
    have hr3 := rightDist_last_occ hu_eq hna
    have hle_a : rightDist u' (a :: u'') ≤ rightDist u' [a] := by
      rw [rightDist_eq_iInf_letter]
      exact iInf₂_le a List.mem_cons_self
    have hr_le : rightDist u [a] ≤ 1 + rightDist u' [a] := by
      rw [hr3]
      exact add_le_add_right hle_a 1
    rw [← coe_rightDistLetter, ← coe_rightDistLetter, ← Nat.cast_one, ← Nat.cast_add] at hr_le
    have hnat : rightDistLetter u a ≤ 1 + rightDistLetter u' a := Nat.cast_le.mp hr_le
    have hrho := sideDist_add_one_le_minimalityIndex hu_eq
    omega
  · rw [rightDistLetter_eq_zero_of_not_mem ha]
    exact Nat.zero_le _

/-- Mirror of Lemma `eq-r-leq-rho`: for any letter `a` and word `u`, `ℓ(a, u) ≤ ρ(u)`. -/
theorem leftDistLetter_le_minimalityIndex (a : A) (u : List A) :
    leftDistLetter a u ≤ minimalityIndex u := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, ← minimalityIndex_reverse]
  exact rightDistLetter_le_minimalityIndex u.reverse a

/-- Lemma `eq-sld-extend3` (single-letter case): `r(u ++ v, a) ≤ ρ(u) + r(v, a)`. -/
theorem rightDistLetter_append_le (u v : List A) (a : A) :
    rightDistLetter (u ++ v) a ≤ minimalityIndex u + rightDistLetter v a := by
  classical
  induction v using List.reverseRecOn generalizing a with
  | nil =>
    simpa using rightDistLetter_le_minimalityIndex u a
  | append_singleton v' b ih =>
    rw [← List.append_assoc, rightDistLetter_concat, rightDistLetter_concat]
    split_ifs
    · have := ih a; omega
    · have h1 := ih b
      have h2 := ih a
      omega

/-- Lemma `eq-sld-extend3` (left half, `ENat`): `r(u ++ v, t) ≤ ρ(u) + r(v, t)`. -/
theorem rightDist_append_le (u v t : List A) :
    rightDist (u ++ v) t ≤ (minimalityIndex u : ENat) + rightDist v t := by
  by_cases ht : t = []
  · subst ht; simp
  · rw [rightDist_eq_iInf_letter (u ++ v) t, rightDist_eq_iInf_letter v t]
    have hne : ∃ a, a ∈ t := List.exists_mem_of_ne_nil t ht
    obtain ⟨a₀, ha₀⟩ := hne
    -- Use `le_iInf₂` via `ENat.add_iInf` or check directly for each `a ∈ t`
    have hbound : ∀ a ∈ t, ⨅ x ∈ t, rightDist (u ++ v) [x] ≤
        (minimalityIndex u : ENat) + rightDist v [a] := by
      intro a ha
      refine iInf₂_le_of_le a ha ?_
      rw [← coe_rightDistLetter, ← coe_rightDistLetter, ← Nat.cast_add]
      exact Nat.cast_le.mpr (rightDistLetter_append_le u v a)
    -- Since `(minimalityIndex u : ENat) + ⨅ a ∈ t, f a = ⨅ a ∈ t, (ρ(u) + f a)`:
    have hadd : (minimalityIndex u : ENat) + ⨅ a ∈ t, rightDist v [a] =
        ⨅ a ∈ t, ((minimalityIndex u : ENat) + rightDist v [a]) := by
      apply le_antisymm
      · exact le_iInf₂ fun a ha ↦ add_le_add_right (iInf₂_le a ha) _
      · -- The infimum over the finite non-empty list `t` is attained at some element `a ∈ t`.
        classical
        let S : Finset A := t.toFinset
        have hS : S.Nonempty := ⟨a₀, List.mem_toFinset.mpr ha₀⟩
        obtain ⟨b, hbS, hbmin⟩ := Finset.exists_min_image S (fun a ↦ rightDist v [a]) hS
        have hbt : b ∈ t := List.mem_toFinset.mp hbS
        refine iInf₂_le_of_le b hbt ?_
        refine add_le_add_right ?_ _
        refine le_iInf₂ fun c hc ↦ hbmin c (List.mem_toFinset.mpr hc)
    rw [hadd]
    exact le_iInf₂ hbound

/-- Lemma `eq-sld-extend3` (single-letter mirror): `ℓ(a, u ++ v) ≤ ρ(v) + ℓ(a, u)`. -/
theorem leftDistLetter_append_le (a : A) (u v : List A) :
    leftDistLetter a (u ++ v) ≤ minimalityIndex v + leftDistLetter a u := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse,
    List.reverse_append, ← minimalityIndex_reverse]
  exact rightDistLetter_append_le v.reverse u.reverse a

/-- Lemma `eq-sld-extend3` (right half, `ENat`): `ℓ(t, u ++ v) ≤ ρ(v) + ℓ(t, u)`. -/
theorem leftDist_append_le (t u v : List A) :
    leftDist t (u ++ v) ≤ (minimalityIndex v : ENat) + leftDist t u := by
  rw [leftDist_eq_rightDist_reverse, leftDist_eq_rightDist_reverse, List.reverse_append,
    ← minimalityIndex_reverse]
  exact rightDist_append_le v.reverse u.reverse t.reverse

/-- Theorem `thm-add-h-rho` (Convexity, Eq. `eq-add-rho`):
`ρ(u ++ v) ≤ ρ(u) + ρ(v)` for all `u, v`. -/
theorem minimalityIndex_append_le (u v : List A) :
    minimalityIndex (u ++ v) ≤ minimalityIndex u + minimalityIndex v := by
  by_cases huv : u ++ v = []
  · rw [huv, minimalityIndex_nil]; exact Nat.zero_le _
  · obtain ⟨w₁, a, w₂, hsplit, hrho⟩ := exists_split_minimalityIndex huv
    rw [hrho]
    by_cases hlt : w₁.length < u.length
    · have hu_take : u.take w₁.length = w₁ := by
        have := congrArg (List.take w₁.length) hsplit
        rw [List.take_append_of_le_length (by omega), List.take_left] at this
        exact this
      have hu_get : u[w₁.length]'hlt = a := by
        have := congrArg (fun l ↦ l[w₁.length]?) hsplit
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at this
        simpa using this
      have hu_drop : u.drop (w₁.length + 1) ++ v = w₂ := by
        have := congrArg (List.drop (w₁.length + 1)) hsplit
        rw [List.drop_append_of_le_length (by omega)] at this
        simpa using this
      have hu_split : u = w₁ ++ a :: u.drop (w₁.length + 1) := by
        have h1 := (List.take_append_drop w₁.length u).symm
        rw [hu_take, List.drop_eq_getElem_cons hlt, hu_get] at h1
        exact h1
      have hle_l := leftDistLetter_append_le a (u.drop (w₁.length + 1)) v
      rw [hu_drop] at hle_l
      have hle_u := sideDist_add_one_le_minimalityIndex hu_split
      omega
    · have hge : u.length ≤ w₁.length := by omega
      have hw1_eq : w₁ = u ++ v.take (w₁.length - u.length) := by
        have := congrArg (List.take w₁.length) hsplit
        rw [List.take_append, List.take_of_length_le hge, List.take_left] at this
        exact this.symm
      have hv_lt : w₁.length - u.length < v.length := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        omega
      have hv_get : v[w₁.length - u.length]'hv_lt = a := by
        have := congrArg (fun l ↦ l[w₁.length]?) hsplit
        rw [List.getElem?_append_right hge, List.getElem?_eq_getElem hv_lt] at this
        simpa using this
      have hv_drop : v.drop (w₁.length - u.length + 1) = w₂ := by
        have := congrArg (List.drop (w₁.length + 1)) hsplit
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at this
        have hidx : w₁.length + 1 - u.length = w₁.length - u.length + 1 := by omega
        rw [hidx] at this
        simpa using this
      have hv_split : v = v.take (w₁.length - u.length) ++ a :: w₂ := by
        have h1 := (List.take_append_drop (w₁.length - u.length) v).symm
        rw [List.drop_eq_getElem_cons hv_lt, hv_get, hv_drop] at h1
        exact h1
      have hle_r := rightDistLetter_append_le u (v.take (w₁.length - u.length)) a
      rw [← hw1_eq] at hle_r
      have hle_v := sideDist_add_one_le_minimalityIndex hv_split
      omega

/-- Theorem `thm-add-h-rho` (Convexity, Eq. `eq-add-h-with-rho`):
`h(u ++ v) ≤ max (h(u) + ρ(v)) (ρ(u) + h(v))`. -/
theorem piecewiseComplexity_append_le [Nonempty A] (u v : List A) :
    piecewiseComplexity (u ++ v) ≤
      max (piecewiseComplexity u + minimalityIndex v)
          (minimalityIndex u + piecewiseComplexity v) := by
  obtain ⟨w₁, w₂, a, hsplit, hh⟩ := exists_split_piecewiseComplexity (u ++ v)
  rw [hh]
  by_cases hle : w₁.length ≤ u.length
  · have hu_take : u.take w₁.length = w₁ := by
      have := congrArg (List.take w₁.length) hsplit
      rw [List.take_append_of_le_length hle, List.take_left] at this
      exact this
    have hu_drop : u.drop w₁.length ++ v = w₂ := by
      have := congrArg (List.drop w₁.length) hsplit
      rw [List.drop_append_of_le_length hle, List.drop_left] at this
      exact this
    have hu_split : u = w₁ ++ u.drop w₁.length := by
      have h1 := (List.take_append_drop w₁.length u).symm
      rwa [hu_take] at h1
    have hle_l := leftDistLetter_append_le a (u.drop w₁.length) v
    rw [hu_drop] at hle_l
    have hle_u := sideDist_add_one_le_piecewiseComplexity hu_split a
    exact le_trans (by omega) (le_max_left _ _)
  · have hge : u.length ≤ w₁.length := by omega
    have hw1_eq : w₁ = u ++ v.take (w₁.length - u.length) := by
      have := congrArg (List.take w₁.length) hsplit
      rw [List.take_append, List.take_of_length_le hge, List.take_left] at this
      exact this.symm
    have hw2_eq : w₂ = v.drop (w₁.length - u.length) := by
      have := congrArg (List.drop w₁.length) hsplit
      rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, List.drop_left] at this
      exact this.symm
    have hv_split : v = v.take (w₁.length - u.length) ++ w₂ := by
      rw [hw2_eq]; exact (List.take_append_drop _ v).symm
    have hle_r := rightDistLetter_append_le u (v.take (w₁.length - u.length)) a
    rw [← hw1_eq] at hle_r
    have hle_v := sideDist_add_one_le_piecewiseComplexity hv_split a
    exact le_trans (by omega) (le_max_right _ _)

/-- Equation `eq-add-h`: `h(u ++ v) ≤ h(u) + h(v) - 1`. -/
theorem piecewiseComplexity_append_le_add_sub_one [Nonempty A] (u v : List A) :
    piecewiseComplexity (u ++ v) ≤ piecewiseComplexity u + piecewiseComplexity v - 1 := by
  have h1 := piecewiseComplexity_append_le u v
  have h2 := minimalityIndex_add_one_le_piecewiseComplexity u
  have h3 := minimalityIndex_add_one_le_piecewiseComplexity v
  omega

/-- Theorem `thm-mono-h` (Eq. `eq-mono-h`, left half): `h(u) ≤ h(u ++ v)`. -/
theorem piecewiseComplexity_le_append_right [Nonempty A] (u v : List A) :
    piecewiseComplexity u ≤ piecewiseComplexity (u ++ v) := by
  obtain ⟨u₁, u₂, a, hu_eq, hh⟩ := exists_split_piecewiseComplexity u
  have hsplit : u ++ v = u₁ ++ (u₂ ++ v) := by rw [hu_eq, List.append_assoc]
  have hle_l := leftDistLetter_le_append a u₂ v
  have hle_uv := sideDist_add_one_le_piecewiseComplexity hsplit a
  omega

/-- Theorem `thm-mono-h` (Eq. `eq-mono-h`, right half): `h(v) ≤ h(u ++ v)`. -/
theorem piecewiseComplexity_le_append_left [Nonempty A] (u v : List A) :
    piecewiseComplexity v ≤ piecewiseComplexity (u ++ v) := by
  rw [← piecewiseComplexity_reverse v, ← piecewiseComplexity_reverse (u ++ v), List.reverse_append]
  exact piecewiseComplexity_le_append_right v.reverse u.reverse

/-- Theorem `thm-mono-h` (Eq. `eq-mono-rho`, left half): `ρ(u) ≤ ρ(u ++ v)`. -/
theorem minimalityIndex_le_append_right (u v : List A) :
    minimalityIndex u ≤ minimalityIndex (u ++ v) := by
  by_cases hu : u = []
  · subst hu; simp
  · obtain ⟨u₁, a, u₂, hu_eq, hrho⟩ := exists_split_minimalityIndex hu
    have hsplit : u ++ v = u₁ ++ a :: (u₂ ++ v) := by simp [hu_eq, List.append_assoc]
    have hle_l := leftDistLetter_le_append a u₂ v
    have hle_uv := sideDist_add_one_le_minimalityIndex hsplit
    omega

/-- Theorem `thm-mono-h` (Eq. `eq-mono-rho`, right half): `ρ(v) ≤ ρ(u ++ v)`. -/
theorem minimalityIndex_le_append_left (u v : List A) :
    minimalityIndex v ≤ minimalityIndex (u ++ v) := by
  rw [← minimalityIndex_reverse v, ← minimalityIndex_reverse (u ++ v), List.reverse_append]
  exact minimalityIndex_le_append_right v.reverse u.reverse

end ConcatenationBounds

section ShuffleBounds

/-- Side distance bounded by letter multiplicity: `r(u, a) ≤ |u|_a`. -/
theorem rightDistLetter_le_count [DecidableEq A] (u : List A) (a : A) :
    rightDistLetter u a ≤ u.count a := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u' b ih =>
    rw [rightDistLetter_concat, List.count_append]
    split_ifs with h
    · subst h; simp; omega
    · have hcnt : [b].count a = 0 := List.count_eq_zero.mpr (by simp [h])
      rw [hcnt, Nat.add_zero]
      exact le_trans (min_le_right _ _) ih

/-- Mirror bound: `ℓ(a, u) ≤ |u|_a`. -/
theorem leftDistLetter_le_count [DecidableEq A] (a : A) (u : List A) :
    leftDistLetter a u ≤ u.count a := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, ← List.count_reverse]
  exact rightDistLetter_le_count u.reverse a

/-- Equation `eq-hu-leq-1+max-ua` (Halfon–Schnoebelen 2019 corollary):
`h(u) ≤ 1 + max_{a ∈ A} |u|_a`. -/
theorem piecewiseComplexity_le_one_add_sup_count [Fintype A] [Nonempty A] [DecidableEq A]
    (u : List A) :
    piecewiseComplexity u ≤ 1 + Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ u.count a) := by
  obtain ⟨u₁, u₂, a, hu_eq, hh⟩ := exists_split_piecewiseComplexity u
  have hr := rightDistLetter_le_count u₁ a
  have hl := leftDistLetter_le_count a u₂
  have hcnt : u₁.count a + u₂.count a = u.count a := by rw [hu_eq, List.count_append]
  have hsup := Finset.le_sup' (f := fun b : A ↦ u.count b) (Finset.mem_univ a)
  omega

/-- Equation `eq-from-HS-ipl2019` (two-word form):
if `w ∈ u ⧢ v`, then `h(w) ≤ 1 + max_{a ∈ A} (|u|_a + |v|_a)`. -/
theorem piecewiseComplexity_le_one_add_sup_count_shuffle [Fintype A] [Nonempty A] [DecidableEq A]
    {u v w : List A} (hsh : IsShuffle u v w) :
    piecewiseComplexity w ≤
      1 + Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ u.count a + v.count a) := by
  have h := piecewiseComplexity_le_one_add_sup_count w
  have heq : (fun a : A ↦ w.count a) = (fun a : A ↦ u.count a + v.count a) :=
    funext fun a ↦ hsh.count_eq a
  rwa [heq] at h

/-- Single-letter insertion bound for Proposition `prop-h-mono-shuffle`:
`h(u₁ ++ a :: u₂) ≤ h(u₁ ++ u₂) + 1`. -/
theorem piecewiseComplexity_insert_le [Nonempty A] (u₁ u₂ : List A) (a : A) :
    piecewiseComplexity (u₁ ++ a :: u₂) ≤ piecewiseComplexity (u₁ ++ u₂) + 1 := by
  obtain ⟨w₁, w₂, b, hsplit, hh⟩ := exists_split_piecewiseComplexity (u₁ ++ a :: u₂)
  rw [hh]
  by_cases hle : u₁.length + 1 ≤ w₁.length
  · -- `u₁ ++ [a]` is a prefix of `w₁`
    have hw1_eq : w₁ = u₁ ++ a :: u₂.take (w₁.length - (u₁.length + 1)) := by
      have htake := congrArg (List.take w₁.length) hsplit
      rw [List.take_left] at htake
      have h1 : (u₁ ++ a :: u₂).take w₁.length =
          u₁ ++ (a :: u₂).take (w₁.length - u₁.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [h1] at htake
      have hpos : w₁.length - u₁.length = (w₁.length - (u₁.length + 1)) + 1 := by omega
      rw [hpos, List.take_succ_cons] at htake
      exact htake.symm
    have hw2_eq : w₂ = u₂.drop (w₁.length - (u₁.length + 1)) := by
      have hdrop := congrArg (List.drop w₁.length) hsplit
      rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append] at hdrop
      have hpos : w₁.length - u₁.length = (w₁.length - (u₁.length + 1)) + 1 := by omega
      rw [hpos, List.drop_succ_cons] at hdrop
      exact hdrop.symm
    have hr := rightDistLetter_insert_le u₁ (u₂.take (w₁.length - (u₁.length + 1))) a b
    rw [← hw1_eq] at hr
    have hu_split : u₁ ++ u₂ = (u₁ ++ u₂.take (w₁.length - (u₁.length + 1))) ++ w₂ := by
      rw [hw2_eq, List.append_assoc, List.take_append_drop]
    have hle_u := sideDist_add_one_le_piecewiseComplexity hu_split b
    omega
  · -- `w₁` is a prefix of `u₁`, so `a :: u₂` lies inside `w₂`
    have hw1_le : w₁.length ≤ u₁.length := by omega
    have hw1_eq : w₁ = u₁.take w₁.length := by
      have htake := congrArg (List.take w₁.length) hsplit
      rw [List.take_append_of_le_length hw1_le, List.take_left] at htake
      exact htake.symm
    have hw2_eq : w₂ = u₁.drop w₁.length ++ a :: u₂ := by
      have hdrop := congrArg (List.drop w₁.length) hsplit
      rw [List.drop_append_of_le_length hw1_le, List.drop_left] at hdrop
      exact hdrop.symm
    have hl := leftDistLetter_insert_le b (u₁.drop w₁.length) u₂ a
    rw [← hw2_eq] at hl
    have hu_split : u₁ ++ u₂ = w₁ ++ (u₁.drop w₁.length ++ u₂) := by
      have h1 : u₁ = w₁ ++ u₁.drop w₁.length := by
        have := (List.take_append_drop w₁.length u₁).symm
        rwa [← hw1_eq] at this
      rw [← List.append_assoc, ← h1]
    have hle_u := sideDist_add_one_le_piecewiseComplexity hu_split b
    omega

/-- Proposition `prop-h-mono-shuffle` (Eq. `eq-h-mono-shuffle`):
if `w ∈ u ⧢ v`, then `h(w) ≤ h(u) + |v|`. -/
theorem piecewiseComplexity_le_of_isShuffle [Nonempty A] {u v w : List A}
    (hsh : IsShuffle u v w) :
    piecewiseComplexity w ≤ piecewiseComplexity u + v.length := by
  induction v using List.reverseRecOn generalizing w with
  | nil =>
    rw [isShuffle_nil_right_iff.mp hsh]
    simp
  | append_singleton v' a ih =>
    obtain ⟨w', hsh', h1⟩ := isShuffle_concat_right hsh
    obtain ⟨u₁, u₂, rfl, rfl⟩ := isShuffle_singleton_right_iff.mp h1
    have hstep := piecewiseComplexity_insert_le u₁ u₂ a
    have hih := ih hsh'
    simp only [List.length_append, List.length_singleton]
    omega

end ShuffleBounds

end Papers.arxiv_2412_16560
