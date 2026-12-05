module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate

/-!
# Lexicographically Smallest Rotation in Linear Time and Constant Space

Formalizes Fact 2.5 (`\label{lem:duval}`, Duval 1983) from Section 2 (`Preliminaries`,
lines 257–259) of *Internal Pattern Matching in Small Space and Applications*
(`arXiv:2404.17502`): given read-only random access to a string `w` of length `n`, its
lexicographically smallest rotation `minRotation w` can be computed in `O(n)` time (`≤ 3 * n`
character comparisons) and `O(1)` extra space (3 integer indices).

## Main definitions

* `minRotation`: lexicographically smallest cyclic rotation of `w`.
* `duvalMinRotation`: constant-space two-pointer algorithm returning `(idx, steps)`.

## Main results

* `minRotation_is_rotation`, `minRotation_le_rotate`: specification of `minRotation`.
* `duvalMinRotation_spec`: `duvalMinRotation w` returns `idx < w.length` with
  `w.rotate idx = minRotation w` in at most `3 * w.length` comparisons.
-/

public section

namespace Papers.arxiv_2404_17502

universe u

variable {α : Type u}

/-- Lexicographically smallest rotation of a string `w`. -/
@[expose] def minRotation [LinearOrder α] (w : List α) : List α :=
  (List.range w.length).foldl
    (fun best Δ => if w.rotate Δ < best then w.rotate Δ else best) w

private theorem foldl_min_spec [LinearOrder α] (w : List α) :
    ∀ (l : List ℕ) (init : List α),
      (∃ Δ, init = w.rotate Δ) →
      (∃ Δ, l.foldl (fun best Δ => if w.rotate Δ < best then w.rotate Δ else best) init =
        w.rotate Δ) ∧
      l.foldl (fun best Δ => if w.rotate Δ < best then w.rotate Δ else best) init ≤ init ∧
      ∀ Δ ∈ l, l.foldl (fun best Δ => if w.rotate Δ < best then w.rotate Δ else best) init ≤
        w.rotate Δ
  | [], init, hinit => ⟨hinit, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | d :: ds, init, hinit => by
    simp only [List.foldl_cons]
    let next := if w.rotate d < init then w.rotate d else init
    have hnext_rot : ∃ Δ, next = w.rotate Δ := by
      dsimp only [next]; split_ifs
      · exact ⟨d, rfl⟩
      · exact hinit
    have hnext_le_init : next ≤ init := by
      dsimp only [next]; split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have hnext_le_d : next ≤ w.rotate d := by
      dsimp only [next]; split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec w ds next hnext_rot
    refine ⟨h1, h2.trans hnext_le_init, fun Δ hΔ => ?_⟩
    rcases List.mem_cons.mp hΔ with rfl | hmem
    · exact h2.trans hnext_le_d
    · exact h3 Δ hmem

theorem minRotation_is_rotation [LinearOrder α] (w : List α) :
    ∃ Δ, minRotation w = w.rotate Δ :=
  (foldl_min_spec w (List.range w.length) w ⟨0, by simp⟩).1

theorem minRotation_le_rotate [LinearOrder α] (w : List α) (Δ : ℕ) :
    minRotation w ≤ w.rotate Δ := by
  by_cases hw : w = []
  · subst hw; simp [minRotation]
  · have hmod : w.rotate Δ = w.rotate (Δ % w.length) := by
      rw [← List.rotate_mod]
    rw [hmod]
    exact (foldl_min_spec w (List.range w.length) w ⟨0, by simp⟩).2.2
      (Δ % w.length) (List.mem_range.mpr (Nat.mod_lt Δ (List.length_pos_iff.mpr hw)))

/-- Constant-space two-pointer algorithm (Duval / Booth / Zhou minimum rotation,
Fact 2.5 `\label{lem:duval}`): computes the starting index of the lexicographically smallest
rotation of `w` using 3 integer indices `(i, j, k)` and returning `(idx, steps)` with
`steps ≤ 3 * |w|`. -/
@[expose] def duvalMinRotationAux [LinearOrder α] (w : List α) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, i, j, _, steps => (min i j, steps)
  | fuel + 1, i, j, k, steps =>
    let n := w.length
    if hcond : i < n ∧ j < n ∧ k < n then
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hcond.1
      let a := w[(i + k) % n]'(Nat.mod_lt _ hn)
      let b := w[(j + k) % n]'(Nat.mod_lt _ hn)
      if a = b then
        duvalMinRotationAux w fuel i j (k + 1) (steps + 1)
      else if a < b then
        let j' := if j + k + 1 = i then j + k + 2 else j + k + 1
        duvalMinRotationAux w fuel i j' 0 (steps + 1)
      else
        let i' := if i + k + 1 = j then i + k + 2 else i + k + 1
        duvalMinRotationAux w fuel i' j 0 (steps + 1)
    else
      (min i j, steps)

/-- Starting index and step count of the `O(|w|)`-time, `O(1)`-space minimum-rotation algorithm
(Fact 2.5). -/
@[expose] def duvalMinRotation [LinearOrder α] (w : List α) : ℕ × ℕ :=
  duvalMinRotationAux w (3 * w.length) 0 1 0 0

private theorem rotate_lt_of_prefix_eq_and_lt [LinearOrder α] (w : List α) {r₁ r₂ k : ℕ}
    (hk : k < w.length)
    (heq : ∀ m < k, w[(r₁ + m) % w.length]? = w[(r₂ + m) % w.length]?)
    (hlt : w[(r₁ + k) % w.length]? < w[(r₂ + k) % w.length]?) :
    w.rotate r₁ < w.rotate r₂ := by
  have hn : 0 < w.length := by omega
  have h1 : ∀ m < k, (w.rotate r₁)[m]? = (w.rotate r₂)[m]? := by
    intro m hm
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem_rotate, List.getElem_rotate]
    have h := heq m hm
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn),
      List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at h
    simpa [Nat.add_comm] using h
  have h2 : (w.rotate r₁)[k]? < (w.rotate r₂)[k]? := by
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem_rotate, List.getElem_rotate]
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn),
      List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hlt
    simpa [Nat.add_comm] using hlt
  have hlex : ∀ (u v : List α) (k : ℕ), k < u.length → u.length = v.length →
      (∀ m < k, u[m]? = v[m]?) → u[k]? < v[k]? → u < v := by
    intro u v k
    induction k generalizing u v with
    | zero =>
      intro hku hlen _ hlt0
      cases u with
      | nil => simp at hku
      | cons x xs =>
        cases v with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.getElem?_cons_zero] at hlt0
          exact List.Lex.rel (Option.some_lt_some.mp hlt0)
    | succ k ih =>
      intro hku hlen heq' hlt'
      cases u with
      | nil => simp at hku
      | cons x xs =>
        cases v with
        | nil => simp at hlen
        | cons y ys =>
          have hxy : x = y := by
            have := heq' 0 (Nat.zero_lt_succ k)
            simpa using this
          subst hxy
          exact List.Lex.cons (ih xs ys (by simp at hku; omega) (by simp at hlen; omega)
            (fun m hm => by simpa using heq' (m + 1) (by omega))
            (by simpa using hlt'))
  exact hlex (w.rotate r₁) (w.rotate r₂) k (by rw [List.length_rotate]; exact hk)
    (by simp [List.length_rotate]) h1 h2

private theorem add_cancel_mod_eq (n i x : ℕ) (hn : 0 < n) :
    (i + (x + (n - i % n))) % n = x % n := by
  have hlt : i % n < n := Nat.mod_lt i hn
  have hi : i = n * (i / n) + i % n := (Nat.div_add_mod i n).symm
  have heq : i + (x + (n - i % n)) = x + n * (i / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [heq, Nat.add_mul_mod_self_left]

private theorem duval_terminate_spec [LinearOrder α] (w : List α) {i j k : ℕ}
    (hne : i ≠ j)
    (hi : ∀ t < i, t ≠ j → ∃ s < w.length, w.rotate s < w.rotate t)
    (hj : ∀ t < j, t ≠ i → ∃ s < w.length, w.rotate s < w.rotate t)
    (heq : ∀ m < k, w[(i + m) % w.length]? = w[(j + m) % w.length]?)
    (hstop : ¬ (i < w.length ∧ j < w.length ∧ k < w.length))
    (hw : w ≠ []) :
    min i j < w.length ∧ w.rotate (min i j) = minRotation w := by
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  have hmin_lt : min i j < w.length := by
    by_contra hnot
    obtain ⟨Δ, hΔ⟩ := minRotation_is_rotation w
    let d := Δ % w.length
    have hd_lt : d < w.length := Nat.mod_lt Δ hn
    have hd_eq : w.rotate d = minRotation w := by
      dsimp only [d]; rw [List.rotate_mod]; exact hΔ.symm
    obtain ⟨s, _, hs⟩ := hi d (by omega) (by omega)
    rw [hd_eq] at hs
    exact not_lt_of_ge (minRotation_le_rotate w s) hs
  refine ⟨hmin_lt, le_antisymm ?_ (minRotation_le_rotate w _)⟩
  obtain ⟨Δ, hΔ⟩ := minRotation_is_rotation w
  let d := Δ % w.length
  have hd_lt : d < w.length := Nat.mod_lt Δ hn
  have hd_eq : w.rotate d = minRotation w := by
    dsimp only [d]; rw [List.rotate_mod]; exact hΔ.symm
  by_cases hkn : k < w.length
  · have hge : w.length ≤ i ∨ w.length ≤ j := by omega
    rw [← hd_eq]
    by_cases hdeq : d = min i j
    · rw [hdeq]
    · exfalso
      rcases hge with hige | hjge
      · have hmin_j : min i j = j := by omega
        rw [hmin_j] at hdeq
        obtain ⟨s, _, hs⟩ := hi d (by omega) hdeq
        rw [hd_eq] at hs
        exact not_lt_of_ge (minRotation_le_rotate w s) hs
      · have hmin_i : min i j = i := by omega
        rw [hmin_i] at hdeq
        obtain ⟨s, _, hs⟩ := hj d (by omega) hdeq
        rw [hd_eq] at hs
        exact not_lt_of_ge (minRotation_le_rotate w s) hs
  · wlog hij_le : i < j generalizing i j
    · have hji : j < i := by omega
      have := this (i := j) (j := i) hne.symm hj hi (fun m hm => (heq m hm).symm) (by omega)
        (by rw [min_comm]; exact hmin_lt) hji
      simpa [min_comm] using this
    rw [min_eq_left (le_of_lt hij_le), ← hd_eq]
    let p := j - i
    have hp_pos : 0 < p := by omega
    have hshift : ∀ r, w.rotate (r + p) = w.rotate r := by
      intro r
      have h1 : ∀ m, w[(i + m) % w.length]? = w[(j + m) % w.length]? := by
        intro m
        have := heq (m % w.length) (by have := Nat.mod_lt m hn; omega)
        have e1 : (i + m % w.length) % w.length = (i + m) % w.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have e2 : (j + m % w.length) % w.length = (j + m) % w.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rwa [e1, e2] at this
      apply List.ext_getElem?
      intro m
      by_cases hm : m < w.length
      · rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hm),
          List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hm),
          List.getElem_rotate, List.getElem_rotate]
        have h := h1 (m + r + (w.length - i % w.length))
        have e1 : (i + (m + r + (w.length - i % w.length))) % w.length = (m + r) % w.length :=
          add_cancel_mod_eq w.length i (m + r) hn
        have e2 : (j + (m + r + (w.length - i % w.length))) % w.length =
            (m + (r + p)) % w.length := by
          have hjeq : j + (m + r + (w.length - i % w.length)) =
              i + ((m + (r + p)) + (w.length - i % w.length)) := by omega
          rw [hjeq]
          exact add_cancel_mod_eq w.length i (m + (r + p)) hn
        rw [e1, e2, List.getElem?_eq_getElem (Nat.mod_lt _ hn),
          List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at h
        exact h.symm
      · rw [List.getElem?_eq_none (by rw [List.length_rotate]; omega),
          List.getElem?_eq_none (by rw [List.length_rotate]; omega)]
    have hmod_rot : ∀ q r, w.rotate (r + q * p) = w.rotate r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have : r + (q + 1) * p = (r + q * p) + p := by rw [Nat.succ_mul]; omega
        rw [this, hshift, ih]
    let d' := d % p
    have hd'_lt_p : d' < p := Nat.mod_lt d hp_pos
    have hd'_lt_j : d' < j := by omega
    have hd'_rot : w.rotate d' = w.rotate d := by
      have hdm : d = d' + (d / p) * p := by
        have := Nat.div_add_mod d p; rw [Nat.mul_comm] at this; omega
      conv_rhs => rw [hdm]
      exact (hmod_rot (d / p) d').symm
    by_cases hdeq : d' = i
    · rw [← hd'_rot, hdeq]
    · exfalso
      obtain ⟨s, _, hs⟩ := hj d' hd'_lt_j hdeq
      rw [hd'_rot, hd_eq] at hs
      exact not_lt_of_ge (minRotation_le_rotate w s) hs

private theorem duvalMinRotationAux_inv [LinearOrder α] (w : List α) :
    ∀ (fuel i j k steps : ℕ),
      i ≠ j →
      (∀ t < i, t ≠ j → ∃ s < w.length, w.rotate s < w.rotate t) →
      (∀ t < j, t ≠ i → ∃ s < w.length, w.rotate s < w.rotate t) →
      (∀ m < k, w[(i + m) % w.length]? = w[(j + m) % w.length]?) →
      3 * w.length - (i + j + k) ≤ fuel →
      let res := duvalMinRotationAux w fuel i j k steps
      (w ≠ [] → res.1 < w.length ∧ w.rotate res.1 = minRotation w) ∧
      res.2 ≤ steps + (3 * w.length - (i + j + k)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j k steps hne hi hj heq hfuel
    simp only [duvalMinRotationAux]
    exact ⟨fun hw => duval_terminate_spec w hne hi hj heq (by omega) hw, Nat.le_add_right _ _⟩
  | succ fuel ih =>
    intro i j k steps hne hi hj heq hfuel
    simp only [duvalMinRotationAux]
    by_cases hcond : i < w.length ∧ j < w.length ∧ k < w.length
    · rw [dite_eq_left hcond]
      obtain ⟨hin, hjn, hkn⟩ := hcond
      have hn : 0 < w.length := by omega
      by_cases h_eq : w[(i + k) % w.length]'(Nat.mod_lt _ hn) =
          w[(j + k) % w.length]'(Nat.mod_lt _ hn)
      · rw [ite_eq_left h_eq]
        have heq' : ∀ m < k + 1, w[(i + m) % w.length]? = w[(j + m) % w.length]? := by
          intro m hm
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · exact heq m hlt
          · rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn),
              List.getElem?_eq_getElem (Nat.mod_lt _ hn), h_eq]
        have hres := ih i j (k + 1) (steps + 1) hne hi hj heq' (by omega)
        exact ⟨hres.1, hres.2.trans (by omega)⟩
      · rw [ite_eq_right h_eq]
        by_cases h_lt : w[(i + k) % w.length]'(Nat.mod_lt _ hn) <
            w[(j + k) % w.length]'(Nat.mod_lt _ hn)
        · rw [ite_eq_left h_lt]
          have h_lt' : w[(i + k) % w.length]? < w[(j + k) % w.length]? := by
            rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn),
              List.getElem?_eq_getElem (Nat.mod_lt _ hn)]
            exact Option.some_lt_some.mpr h_lt
          let j' := if j + k + 1 = i then j + k + 2 else j + k + 1
          have hj'_ge : j + k + 1 ≤ j' := by dsimp only [j']; split_ifs <;> omega
          have hne' : i ≠ j' := by dsimp only [j']; split_ifs <;> omega
          have hbeat : ∀ m ≤ k, ∃ s < w.length, w.rotate s < w.rotate (j + m) := by
            intro m hm
            refine ⟨(i + m) % w.length, Nat.mod_lt _ hn, ?_⟩
            rw [List.rotate_mod]
            apply rotate_lt_of_prefix_eq_and_lt w (k := k - m) (by omega)
            · intro r hr
              have := heq (m + r) (by omega)
              simpa [Nat.add_assoc] using this
            · have e1 : i + m + (k - m) = i + k := by omega
              have e2 : j + m + (k - m) = j + k := by omega
              rwa [e1, e2]
          have hj' : ∀ t < j', t ≠ i → ∃ s < w.length, w.rotate s < w.rotate t := by
            intro t ht hti
            by_cases htj : t < j
            · exact hj t htj hti
            · have hle : t - j ≤ k := by dsimp only [j'] at ht; split_ifs at ht <;> omega
              have ht_eq : j + (t - j) = t := by omega
              rw [← ht_eq]
              exact hbeat (t - j) hle
          have hi' : ∀ t < i, t ≠ j' → ∃ s < w.length, w.rotate s < w.rotate t := by
            intro t ht htj'
            by_cases htj : t = j
            · subst htj; exact hbeat 0 (Nat.zero_le k)
            · exact hi t ht htj
          have hres := ih i j' 0 (steps + 1) hne' hi' hj'
            (fun m hm => absurd hm (Nat.not_lt_zero m)) (by omega)
          exact ⟨hres.1, hres.2.trans (by omega)⟩
        · rw [ite_eq_right h_lt]
          have hba' : w[(j + k) % w.length]'(Nat.mod_lt _ hn) <
              w[(i + k) % w.length]'(Nat.mod_lt _ hn) :=
            lt_of_le_of_ne (le_of_not_gt h_lt) (Ne.symm h_eq)
          have hba : w[(j + k) % w.length]? < w[(i + k) % w.length]? := by
            rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn),
              List.getElem?_eq_getElem (Nat.mod_lt _ hn)]
            exact Option.some_lt_some.mpr hba'
          let i' := if i + k + 1 = j then i + k + 2 else i + k + 1
          have hi'_ge : i + k + 1 ≤ i' := by dsimp only [i']; split_ifs <;> omega
          have hne' : i' ≠ j := by dsimp only [i']; split_ifs <;> omega
          have hbeat : ∀ m ≤ k, ∃ s < w.length, w.rotate s < w.rotate (i + m) := by
            intro m hm
            refine ⟨(j + m) % w.length, Nat.mod_lt _ hn, ?_⟩
            rw [List.rotate_mod]
            apply rotate_lt_of_prefix_eq_and_lt w (k := k - m) (by omega)
            · intro r hr
              have := (heq (m + r) (by omega)).symm
              simpa [Nat.add_assoc] using this
            · have e1 : j + m + (k - m) = j + k := by omega
              have e2 : i + m + (k - m) = i + k := by omega
              rwa [e1, e2]
          have hi' : ∀ t < i', t ≠ j → ∃ s < w.length, w.rotate s < w.rotate t := by
            intro t ht htj
            by_cases hti : t < i
            · exact hi t hti htj
            · have hle : t - i ≤ k := by dsimp only [i'] at ht; split_ifs at ht <;> omega
              have ht_eq : i + (t - i) = t := by omega
              rw [← ht_eq]
              exact hbeat (t - i) hle
          have hj' : ∀ t < j, t ≠ i' → ∃ s < w.length, w.rotate s < w.rotate t := by
            intro t ht hti'
            by_cases hti : t = i
            · subst hti; exact hbeat 0 (Nat.zero_le k)
            · exact hj t ht hti
          have hres := ih i' j 0 (steps + 1) hne' hi' hj'
            (fun m hm => absurd hm (Nat.not_lt_zero m)) (by omega)
          exact ⟨hres.1, hres.2.trans (by omega)⟩
    · rw [dite_eq_right hcond]
      exact ⟨fun hw => duval_terminate_spec w hne hi hj heq hcond hw, Nat.le_add_right _ _⟩

/-- **Fact 2.5**: `duvalMinRotation w` returns a starting index `idx < |w|`
such that `w.rotate idx = minRotation w` using `O(1)` registers and at most `3 * |w|` character
comparisons. -/
theorem duvalMinRotation_spec [LinearOrder α] {w : List α} (hw : w ≠ []) :
    (duvalMinRotation w).1 < w.length ∧
    w.rotate (duvalMinRotation w).1 = minRotation w ∧
    (duvalMinRotation w).2 ≤ 3 * w.length := by
  have h := duvalMinRotationAux_inv w (3 * w.length) 0 1 0 0 (by omega)
    (fun t ht _ => absurd ht (Nat.not_lt_zero t))
    (fun t ht hti => by omega)
    (fun m hm => absurd hm (Nat.not_lt_zero m))
    (by omega)
  exact ⟨(h.1 hw).1, (h.1 hw).2, h.2.trans (by omega)⟩

end Papers.arxiv_2404_17502
