module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2405_12435.Basic
public import Papers.arxiv_2405_12435.DirectCases

/-!
# Combinatorial Arrays and Recurrences for Catalan Words Avoiding `11-2`

This module formalizes the combinatorial arrays, recurrences, exponential growth bounds, and
first-level decomposition for `11-2`-avoiding Catalan words in Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`), proved under standard
Lean axioms:

- **Characterization of `11-2`-avoidance** (`avoidsVincular21_112_iff`,
  `avoidsVincular21_112_of_avoidsLevels`): every adjacent level `w[i] = w[i + 1]` bounds all
  subsequent entries `w[k] ≤ w[i]` (`k > i + 1`).
- **Level-free Catalan array `m_n(a)`** (`catalanNoLevelLast`, `m112`, `sum_m112_eq_motzkin`,
  `m112_diag`, `m112_rec`): level-free Catalan words of length `n` ending in `a`, their row sums
  `M_{n-1}`, and their recurrence.
- **Bounded step-word arrays `p_n(a)` and `p_n(a, b)`** (`stepWordsAvoid112`, `p112`,
  `stepWordsAvoid112Start`, `p112Start`, `p112_eq_sum_p112Start`, `p112Start_diag`,
  `p112Start_rec`, `p112Start_le`, `p112_le`): `a`-ary `11-2`-avoiding step words, their initial
  letter refinement, recurrence, and exponential bounds `p_n(a, b) ≤ 4 ^ n * 2 ^ b`.
- **First-level decomposition of `c_n(11-2)`** (`c21_112_eq_motzkin_add_sum`):
  `c_n(11-2) = M_{n-1} + ∑_{i=1}^{n-1} ∑_{j=1}^i m_i(j) p_{n-i-1}(j)`.

## Main declarations

- `Papers.arxiv_2405_12435.avoidsVincular21_112_iff`
- `Papers.arxiv_2405_12435.catalanNoLevelLast`, `Papers.arxiv_2405_12435.m112`
- `Papers.arxiv_2405_12435.sum_m112_eq_motzkin`, `Papers.arxiv_2405_12435.m112_diag`,
  `Papers.arxiv_2405_12435.m112_rec`
- `Papers.arxiv_2405_12435.stepWordsAvoid112`, `Papers.arxiv_2405_12435.p112`
- `Papers.arxiv_2405_12435.stepWordsAvoid112Start`, `Papers.arxiv_2405_12435.p112Start`
- `Papers.arxiv_2405_12435.p112Start_diag`, `Papers.arxiv_2405_12435.p112Start_rec`
- `Papers.arxiv_2405_12435.p112Start_le`, `Papers.arxiv_2405_12435.p112_le`
- `Papers.arxiv_2405_12435.c21_112_eq_motzkin_add_sum`

## Source correspondence

- `main.tex`, Section 3.4 (lines 803–833):
  - Preliminary arrays `m_n(a)`, `p_n(a)`, `p_n(a, b)` (line 805):
    `catalanNoLevelLast`, `m112`, `stepWordsAvoid112`, `p112`, `stepWordsAvoid112Start`,
    `p112Start`.
  - Lemma 3.13 (`\label{11-2lem1}`, `\eqref{11-2leme1}`, `\eqref{11-2leme2}`, lines 807–820):
    `m112_diag`, `m112_rec`, `p112Start_diag`, `p112Start_rec`, `p112_eq_sum_p112Start`,
    `p112_zero`.
  - Lemma 3.14 (`\label{11-2lem2}`, `\eqref{11-2lem2e1}`, lines 824–833):
    `c21_112_eq_motzkin_add_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Characterization of `11-2`-avoidance and list helpers -/

/-- Exact index-level characterization of `AvoidsVincular21 1 1 2`: whenever `w[i] = w[i + 1]`,
every later entry `w[k]` (`k > i + 1`) satisfies `w[k] ≤ w[i]`. -/
theorem avoidsVincular21_112_iff {w : List ℕ} :
    AvoidsVincular21 1 1 2 w ↔
      ∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) =
          w[i + 1]'(Nat.lt_trans hik hk) →
          w[k]'hk ≤ w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) := by
  have hiso : ∀ {x y z : ℕ}, IsTripleOrderIso x y z 1 1 2 ↔ x = y ∧ x < z := fun {x y z} ↦
    ⟨fun ⟨h01, h10, h02, _, _, _⟩ ↦ ⟨by omega, h02.mpr (by omega)⟩,
      fun ⟨hxy, hxz⟩ ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  constructor
  · intro hav i k hik hk heq
    by_contra hgt
    push Not at hgt
    exact hav ⟨i, k, hik, hk, hiso.mpr ⟨heq, hgt⟩⟩
  · rintro hall ⟨i, k, hik, hk, h⟩
    obtain ⟨heq, hlt⟩ := hiso.mp h
    exact Nat.not_le_of_gt hlt (hall i k hik hk heq)

/-- Every level-free word avoids the vincular pattern `11-2`. -/
theorem avoidsVincular21_112_of_avoidsLevels {w : List ℕ} (h : AvoidsLevels w) :
    AvoidsVincular21 1 1 2 w :=
  avoidsVincular21_112_iff.mpr fun i _ hik hk heq ↦
    (h i (Nat.lt_trans hik hk) heq).elim

private lemma avoidsLevels_concat_iff {u : List ℕ} (hu : u ≠ []) (a : ℕ) :
    AvoidsLevels (u ++ [a]) ↔ AvoidsLevels u ∧ u.getLast hu ≠ a := by
  have hlen : 0 < u.length := List.length_pos_iff.mpr hu
  have hgl : u.getLast hu = u[u.length - 1] := List.getLast_eq_getElem hu
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i + 1 < (u ++ [a]).length := by simp; omega
      have hne := h i hi'
      rwa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at hne
    · have hi' : (u.length - 1) + 1 < (u ++ [a]).length := by simp; omega
      have hne := h (u.length - 1) hi'
      have hidx : u.length - 1 + 1 = u.length := by omega
      rw [hgl]
      simpa [hidx, List.getElem_append_left (Nat.sub_lt hlen Nat.zero_lt_one)] using hne
  · rintro ⟨hu_av, hne⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hilt | hieq
    · rw [List.getElem_append_left hilt, List.getElem_append_left (Nat.lt_of_succ_lt hilt)]
      exact hu_av i hilt
    · have hi_eq : i = u.length - 1 := by omega
      subst hi_eq
      have hidx : u.length - 1 + 1 = u.length := by omega
      rw [List.getElem_append_left (by omega)]
      simpa [hidx, ← hgl] using hne

private lemma isStepWord_cons_iff {a : ℕ} {u : List ℕ} :
    IsStepWord (a :: u) ↔ 1 ≤ a ∧ IsStepWord u ∧ ∀ hu : u ≠ [], u.head hu ≤ a + 1 := by
  cases u with
  | nil => simp
  | cons b us =>
    rw [isStepWord_cons_cons]
    constructor
    · rintro ⟨ha, hba, hbu⟩
      exact ⟨ha, hbu, fun _ ↦ hba⟩
    · rintro ⟨ha, hbu, hhead⟩
      exact ⟨ha, hhead (List.cons_ne_nil b us), hbu⟩

private lemma avoidsVincular21_112_cons_of_ne {b c : ℕ} {u : List ℕ} (hbc : b ≠ c) :
    AvoidsVincular21 1 1 2 (b :: c :: u) ↔ AvoidsVincular21 1 1 2 (c :: u) := by
  rw [avoidsVincular21_112_iff, avoidsVincular21_112_iff]
  constructor
  · intro h i k hik hk heq
    have h' := h (i + 1) (k + 1) (by omega) (by simpa using hk)
      (by simpa [List.getElem_cons_succ] using heq)
    simpa [List.getElem_cons_succ] using h'
  · intro h i k hik hk heq
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact (hbc heq).elim
    | succ i' =>
      cases k with
      | zero => omega
      | succ k' =>
        simpa [List.getElem_cons_succ] using
          h i' k' (by omega) (by simpa using hk) (by simpa [List.getElem_cons_succ] using heq)

private lemma avoidsVincular21_112_cons_same {b : ℕ} {u : List ℕ} :
    AvoidsVincular21 1 1 2 (b :: b :: u) ↔
      (∀ x ∈ u, x ≤ b) ∧ AvoidsVincular21 1 1 2 u := by
  rw [avoidsVincular21_112_iff, avoidsVincular21_112_iff]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun i k hik hk heq ↦ ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      have h' := h 0 (m + 2) (by omega) (by simp [hm]) (by simp)
      simpa [List.getElem_cons_succ] using h'
    · have h' := h (i + 2) (k + 2) (by omega) (by simpa using hk)
        (by simpa [List.getElem_cons_succ] using heq)
      simpa [List.getElem_cons_succ] using h'
  · rintro ⟨hle, hu⟩ i k hik hk heq
    rcases i with _ | _ | i'
    · rcases k with _ | _ | k' <;> try omega
      simpa [List.getElem_cons_succ] using hle _ (List.getElem_mem (by simpa using hk))
    · rcases k with _ | _ | k' <;> try omega
      simpa [List.getElem_cons_succ] using hle _ (List.getElem_mem (by simpa using hk))
    · rcases k with _ | _ | k' <;> try omega
      simpa [List.getElem_cons_succ] using
        hu i' k' (by omega) (by simpa using hk) (by simpa [List.getElem_cons_succ] using heq)

private lemma avoidsVincular21_112_cons_max {a : ℕ} {u : List ℕ} (hle : ∀ x ∈ u, x ≤ a) :
    AvoidsVincular21 1 1 2 (a :: u) ↔ AvoidsVincular21 1 1 2 u := by
  rw [avoidsVincular21_112_iff, avoidsVincular21_112_iff]
  constructor
  · intro h i k hik hk heq
    have h' := h (i + 1) (k + 1) (by omega) (by simpa using hk)
      (by simpa [List.getElem_cons_succ] using heq)
    simpa [List.getElem_cons_succ] using h'
  · intro h i k hik hk heq
    cases i with
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        simpa [List.getElem_cons_succ] using hle _ (List.getElem_mem (by simpa using hk))
    | succ i' =>
      cases k with
      | zero => omega
      | succ k' =>
        simpa [List.getElem_cons_succ] using
          h i' k' (by omega) (by simpa using hk) (by simpa [List.getElem_cons_succ] using heq)

private lemma isStepWord_append {u v : List ℕ} (hu : IsStepWord u) (hv : IsStepWord v)
    (hjunc : ∀ (hu_ne : u ≠ []) (hv_ne : v ≠ []), v.head hv_ne ≤ u.getLast hu_ne + 1) :
    IsStepWord (u ++ v) := by
  refine ⟨fun x hx ↦ (List.mem_append.mp hx).elim (hu.1 x) (hv.1 x), fun i hi ↦ ?_⟩
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < u.length
  · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
    exact hu.2 i h1
  · by_cases h2 : i < u.length
    · have hi_eq : i = u.length - 1 := by omega
      have hu_ne : u ≠ [] := by intro h; simp [h] at h2
      have hv_ne : v ≠ [] := by intro h; simp [h] at hi; omega
      have hidx : i + 1 - u.length = 0 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hgl : u[i]'h2 = u.getLast hu_ne := by
        rw [List.getLast_eq_getElem hu_ne]; congr 1
      have hhd : v[i + 1 - u.length]'(by omega) = v.head hv_ne := by
        rw [List.head_eq_getElem_zero hv_ne]; congr 1
      rw [hgl, hhd]
      exact hjunc hu_ne hv_ne
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - u.length = (i - u.length) + 1 := by omega
      have hv_lt : (i - u.length) + 1 < v.length := by omega
      simpa only [hidx] using hv.2 (i - u.length) hv_lt

private lemma isStepWord_drop {w : List ℕ} (hw : IsStepWord w) (k : ℕ) :
    IsStepWord (w.drop k) := by
  refine ⟨fun x hx ↦ hw.1 x (List.mem_of_mem_drop hx), fun i hi ↦ ?_⟩
  simp only [List.length_drop] at hi
  have hlt : k + i + 1 < w.length := by omega
  simpa [List.getElem_drop, Nat.add_assoc] using hw.2 (k + i) hlt

private lemma isCatalanWord_take {w : List ℕ} (hw : IsCatalanWord w) (k : ℕ) :
    IsCatalanWord (w.take k) := by
  refine ⟨⟨fun x hx ↦ hw.1.1 x (List.mem_of_mem_take hx), fun i hi ↦ ?_⟩, fun hne ↦ ?_⟩
  · simp only [List.length_take, lt_min_iff] at hi
    rw [List.getElem_take, List.getElem_take]
    exact hw.1.2 i hi.2
  · have hpos : 0 < (w.take k).length := List.length_pos_iff.mpr hne
    have hk : 0 < k := by simp only [List.length_take, lt_min_iff] at hpos; exact hpos.1
    have hw_ne : w ≠ [] := by intro h; simp [h] at hne
    rw [List.head_eq_getElem_zero hne, List.getElem_take, ← List.head_eq_getElem_zero hw_ne]
    exact hw.2 hw_ne

private lemma avoidsVincular21_112_drop {w : List ℕ} (hw : AvoidsVincular21 1 1 2 w) (k : ℕ) :
    AvoidsVincular21 1 1 2 (w.drop k) := by
  rw [avoidsVincular21_112_iff] at hw ⊢
  intro i m him hm heq
  simp only [List.length_drop] at hm
  have h' := hw (k + i) (k + m) (by omega) (by omega)
    (by simpa [List.getElem_drop, Nat.add_assoc] using heq)
  simpa [List.getElem_drop] using h'

/-! ### Array `m_n(a)` of level-free Catalan words ending in `a` -/

/-- The subset of level-free Catalan words of length `n` ending in `a`. -/
def catalanNoLevelLast (n a : ℕ) : Finset (List ℕ) :=
  (catalanWords n).filter fun w ↦ AvoidsLevels w ∧ w.getLast? = some a

theorem catalanNoLevelLast_def (n a : ℕ) :
    catalanNoLevelLast n a =
      (catalanWords n).filter fun w ↦ AvoidsLevels w ∧ w.getLast? = some a := by
  unfold catalanNoLevelLast; rfl

@[simp, grind =]
theorem mem_catalanNoLevelLast_iff {n a : ℕ} {w : List ℕ} :
    w ∈ catalanNoLevelLast n a ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsLevels w ∧ w.getLast? = some a := by
  simp [catalanNoLevelLast_def, and_assoc]

/-- The count `m_n(a)` of level-free Catalan words of length `n` ending in `a` (`0` unless
`1 ≤ n` and `1 ≤ a ≤ n`). -/
def m112 (n a : ℕ) : ℕ :=
  (catalanNoLevelLast n a).card

theorem m112_def (n a : ℕ) : m112 n a = (catalanNoLevelLast n a).card := by
  unfold m112; rfl

/-- Support condition for `m_n(a)`: vanishes outside `1 ≤ n ∧ 1 ≤ a ∧ a ≤ n`. -/
theorem m112_eq_zero_of_outside {n a : ℕ} (h : ¬ (1 ≤ n ∧ 1 ≤ a ∧ a ≤ n)) : m112 n a = 0 := by
  rw [m112_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hlen, hcat, _, hlast⟩ := mem_catalanNoLevelLast_iff.mp hw
  have hne : w ≠ [] := by rintro rfl; simp at hlast
  have ha_eq : w.getLast hne = a := Option.some.inj (List.getLast?_eq_some_getLast hne ▸ hlast)
  have hm := mem_Icc_of_isCatalanWord hcat (ha_eq ▸ List.getLast_mem hne)
  have hn1 : 1 ≤ n := by have := List.length_pos_iff.mpr hne; omega
  exact h ⟨hn1, hm.1, hlen ▸ hm.2⟩

@[simp]
theorem m112_zero_left (a : ℕ) : m112 0 a = 0 :=
  m112_eq_zero_of_outside (by omega)

@[simp]
theorem m112_zero_right (n : ℕ) : m112 n 0 = 0 :=
  m112_eq_zero_of_outside (by omega)

theorem m112_eq_zero_of_lt {n a : ℕ} (h : n < a) : m112 n a = 0 :=
  m112_eq_zero_of_outside (by omega)

/-- Row sum of `m_n(a)` equals the Motzkin number `M_{n-1}` for `n ≥ 1`. -/
theorem sum_m112_eq_motzkin {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ Finset.Icc 1 n, m112 n a = Nat.motzkin (n - 1) := by
  rw [← card_catalanWords_avoidsLevels_eq_motzkin hn]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ w.getLast?.getD 0) (t := Finset.Icc 1 n)
    fun w hw ↦ by
      obtain ⟨hwc, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      obtain ⟨hlen, hcat⟩ := mem_catalanWords_iff.mp hwc
      have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
      dsimp only
      rw [Finset.mem_coe, List.getLast?_eq_some_getLast hne, Option.getD_some]
      have hm := mem_Icc_of_isCatalanWord hcat (List.getLast_mem hne)
      exact Finset.mem_Icc.mpr ⟨hm.1, hlen ▸ hm.2⟩]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [m112_def, catalanNoLevelLast_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_catalanWords_iff]
  refine ⟨fun ⟨⟨⟨hl, hc⟩, hno⟩, hd⟩ ↦ ?_, fun ⟨⟨hl, hc⟩, hno, hlast⟩ ↦ ?_⟩
  · have hne : w ≠ [] := by rintro rfl; simp at hl; omega
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some] at hd
    exact ⟨⟨hl, hc⟩, hno, hd ▸ List.getLast?_eq_some_getLast hne⟩
  · rw [hlast, Option.getD_some]
    exact ⟨⟨⟨hl, hc⟩, hno⟩, rfl⟩

/-- Diagonal value `m_n(n) = 1` for all `n ≥ 1`: the unique witness is `[1, 2, …, n]`. -/
theorem m112_diag {n : ℕ} (hn : 1 ≤ n) : m112 n n = 1 := by
  rw [m112_def]
  have hset : catalanNoLevelLast n n = {List.range' 1 n} := by
    ext w
    rw [mem_catalanNoLevelLast_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hcat, _, hlast⟩
      have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
      have hlast_eq : w[n - 1]'(by omega) = n := by
        have hgl : w.getLast hne = n :=
          Option.some.inj (List.getLast?_eq_some_getLast hne ▸ hlast)
        simpa [List.getLast_eq_getElem hne, hlen] using hgl
      have hge : ∀ d : ℕ, d ≤ n - 1 → w[n - 1 - d]'(by omega) = n - d := by
        intro d
        induction d with
        | zero => intro _; simpa using hlast_eq
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hstep := hcat.1.2 (n - 1 - (d + 1)) (by omega)
          have hub := getElem_le_add_one_of_isCatalanWord hcat (n - 1 - (d + 1)) (by omega)
          have hidx : n - 1 - (d + 1) + 1 = n - 1 - d := by omega
          simp only [hidx, hprev] at hstep
          omega
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
      have hi' : i < n := by omega
      have hd := hge (n - 1 - i) (by omega)
      have hsub1 : n - 1 - (n - 1 - i) = i := by omega
      have hsub2 : n - (n - 1 - i) = 1 + i := by omega
      simpa [hsub1, hsub2, List.getElem_range'] using hd
    · rintro rfl
      refine ⟨by simp, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
      · intro x hx
        rw [List.mem_range'] at hx
        omega
      · intro i hi
        simp only [List.length_range'] at hi
        simp only [List.getElem_range']
        omega
      · intro hne
        rw [List.head_eq_getElem_zero hne, List.getElem_range']
      · intro i hi
        simp only [List.length_range'] at hi
        simp [List.getElem_range']
      · have hne : List.range' 1 n ≠ [] := by
          rw [List.ne_nil_iff_length_pos, List.length_range']; omega
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
        simp only [List.length_range', List.getElem_range']
        congr 1
        omega
  rw [hset, Finset.card_singleton]

@[simp]
theorem m112_one_one : m112 1 1 = 1 :=
  m112_diag le_rfl

/-- Recurrence for `m_n(a)` when `n ≥ 2` and `1 ≤ a ≤ n - 1`:
`m_n(a) = m_{n-1}(a - 1) + ∑_{i=a+1}^{n-1} m_{n-1}(i)`. -/
theorem m112_rec {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a ≤ n - 1) :
    m112 n a = m112 (n - 1) (a - 1) + ∑ i ∈ Finset.Icc (a + 1) (n - 1), m112 (n - 1) i := by
  rw [m112_def]
  let target : Finset ℕ := insert (a - 1) (Finset.Icc (a + 1) (n - 1))
  have hnotmem : a - 1 ∉ Finset.Icc (a + 1) (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ w.dropLast.getLast?.getD 0) (t := target)
    fun w hw ↦ by
      obtain ⟨hlen, hcat, hno, hlast⟩ := mem_catalanNoLevelLast_iff.mp (Finset.mem_coe.mp hw)
      have hw_ne : w ≠ [] := by rintro rfl; simp at hlen; omega
      have hu_len : w.dropLast.length = n - 1 := by simp [hlen]
      have hu_ne : w.dropLast ≠ [] := by intro h; simp [h] at hu_len; omega
      have hsplit : w.dropLast ++ [a] = w := by
        have ha_eq : w.getLast hw_ne = a :=
          Option.some.inj (List.getLast?_eq_some_getLast hw_ne ▸ hlast)
        simpa [ha_eq] using List.dropLast_append_getLast hw_ne
      rw [← hsplit] at hcat hno
      obtain ⟨hu_cat, _, hab⟩ := (isCatalanWord_concat_iff hu_ne a).mp hcat
      obtain ⟨_, hne_last⟩ := (avoidsLevels_concat_iff hu_ne a).mp hno
      have hm := mem_Icc_of_isCatalanWord hu_cat (List.getLast_mem hu_ne)
      dsimp only
      rw [Finset.mem_coe, List.getLast?_eq_some_getLast hu_ne, Option.getD_some]
      simp only [target, Finset.mem_insert, Finset.mem_Icc]
      omega]
  rw [Finset.sum_insert hnotmem]
  have hfiber : ∀ i ∈ target,
      ((catalanNoLevelLast n a).filter fun w ↦ w.dropLast.getLast?.getD 0 = i).card =
        m112 (n - 1) i := by
    intro i hi
    rw [m112_def]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (catalanNoLevelLast (n - 1) 0).card = 0 := by
        rw [← m112_def, m112_zero_right]
      rw [h1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hw_mem, hdrop⟩ := Finset.mem_filter.mp hw
      obtain ⟨hlen, hcat, _, hlast⟩ := mem_catalanNoLevelLast_iff.mp hw_mem
      have hw_ne : w ≠ [] := by rintro rfl; simp at hlen; omega
      have hu_len : w.dropLast.length = n - 1 := by simp [hlen]
      have hu_ne : w.dropLast ≠ [] := by intro h; simp [h] at hu_len; omega
      have hsplit : w.dropLast ++ [a] = w := by
        have ha_eq : w.getLast hw_ne = a :=
          Option.some.inj (List.getLast?_eq_some_getLast hw_ne ▸ hlast)
        simpa [ha_eq] using List.dropLast_append_getLast hw_ne
      rw [← hsplit] at hcat
      obtain ⟨hu_cat, _, _⟩ := (isCatalanWord_concat_iff hu_ne a).mp hcat
      have hm := mem_Icc_of_isCatalanWord hu_cat (List.getLast_mem hu_ne)
      rw [List.getLast?_eq_some_getLast hu_ne, Option.getD_some] at hdrop
      omega
    · have hi_cond : a ≤ i + 1 ∧ i ≠ a := by
        simp only [target, Finset.mem_insert, Finset.mem_Icc] at hi
        omega
      symm
      refine Finset.card_bij (fun u _ ↦ u ++ [a]) ?_ ?_ ?_
      · intro u hu
        obtain ⟨ulen, ucat, uno, ulast⟩ := mem_catalanNoLevelLast_iff.mp hu
        have hu_ne : u ≠ [] := by rintro rfl; simp at ulen; omega
        have hu_gl : u.getLast hu_ne = i :=
          Option.some.inj (List.getLast?_eq_some_getLast hu_ne ▸ ulast)
        rw [Finset.mem_filter, mem_catalanNoLevelLast_iff]
        refine ⟨⟨by simp [ulen]; omega,
          (isCatalanWord_concat_iff hu_ne a).mpr ⟨ucat, ha1, hu_gl ▸ hi_cond.1⟩,
          (avoidsLevels_concat_iff hu_ne a).mpr ⟨uno, hu_gl ▸ hi_cond.2⟩,
          by simp⟩, ?_⟩
        simp [ulast]
      · intro u₁ _ u₂ _ heq
        exact List.append_inj_left' heq rfl
      · intro w hw
        obtain ⟨hw_mem, hdrop⟩ := Finset.mem_filter.mp hw
        obtain ⟨hlen, hcat, hno, hlast⟩ := mem_catalanNoLevelLast_iff.mp hw_mem
        have hw_ne : w ≠ [] := by rintro rfl; simp at hlen; omega
        have hu_len : w.dropLast.length = n - 1 := by simp [hlen]
        have hu_ne : w.dropLast ≠ [] := by intro h; simp [h] at hu_len; omega
        have hsplit : w.dropLast ++ [a] = w := by
          have ha_eq : w.getLast hw_ne = a :=
            Option.some.inj (List.getLast?_eq_some_getLast hw_ne ▸ hlast)
          simpa [ha_eq] using List.dropLast_append_getLast hw_ne
        rw [← hsplit] at hcat hno
        obtain ⟨hu_cat, _, _⟩ := (isCatalanWord_concat_iff hu_ne a).mp hcat
        obtain ⟨hu_no, _⟩ := (avoidsLevels_concat_iff hu_ne a).mp hno
        rw [List.getLast?_eq_some_getLast hu_ne, Option.getD_some] at hdrop
        refine ⟨w.dropLast, mem_catalanNoLevelLast_iff.mpr
          ⟨hu_len, hu_cat, hu_no, hdrop ▸ List.getLast?_eq_some_getLast hu_ne⟩, hsplit⟩
  rw [hfiber (a - 1) (Finset.mem_insert_self _ _)]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ hfiber i (Finset.mem_insert_of_mem hi)

/-! ### Bounded `11-2`-avoiding step-word arrays `p_n(a)` and `p_n(a, b)` -/

/-- All words of length `n` on the alphabet `{1, …, a}`. -/
def boundedWords112 (a : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (Finset.Icc 1 a).biUnion fun c ↦ (boundedWords112 a n).image (c :: ·)

theorem boundedWords112_def (a : ℕ) :
    boundedWords112 a = fun n ↦
      match n with
      | 0 => {[]}
      | n + 1 => (Finset.Icc 1 a).biUnion fun c ↦ (boundedWords112 a n).image (c :: ·) := by
  funext n
  cases n <;> conv_lhs => unfold boundedWords112

@[simp, grind =]
theorem mem_boundedWords112_iff {a n : ℕ} {w : List ℕ} :
    w ∈ boundedWords112 a n ↔ w.length = n ∧ ∀ x ∈ w, 1 ≤ x ∧ x ≤ a := by
  induction n generalizing w with
  | zero =>
    simp only [boundedWords112, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ n ih =>
    rw [boundedWords112, Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hw⟩
      rw [Finset.mem_Icc] at hc
      rw [Finset.mem_image] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      obtain ⟨hul, hum⟩ := ih.mp hu
      exact ⟨by simp [hul], fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hc) (hum x)⟩
    · rintro ⟨hl, hm⟩
      rcases w with _ | ⟨c, u⟩
      · simp at hl
      · exact ⟨c, Finset.mem_Icc.mpr (hm c List.mem_cons_self), Finset.mem_image.mpr
          ⟨u, ih.mpr ⟨by simpa using hl, fun x hx ↦ hm x (List.mem_cons_of_mem c hx)⟩, rfl⟩⟩

/-- The set `P_{n, a}` of step words of length `n` on `{1, …, a}` avoiding `11-2`. -/
def stepWordsAvoid112 (n a : ℕ) : Finset (List ℕ) :=
  (boundedWords112 a n).filter fun w ↦ IsStepWord w ∧ AvoidsVincular21 1 1 2 w

theorem stepWordsAvoid112_def (n a : ℕ) :
    stepWordsAvoid112 n a =
      (boundedWords112 a n).filter fun w ↦ IsStepWord w ∧ AvoidsVincular21 1 1 2 w := by
  unfold stepWordsAvoid112; rfl

@[simp, grind =]
theorem mem_stepWordsAvoid112_iff {n a : ℕ} {w : List ℕ} :
    w ∈ stepWordsAvoid112 n a ↔
      w.length = n ∧ IsStepWord w ∧ AvoidsVincular21 1 1 2 w ∧ ∀ x ∈ w, x ≤ a := by
  simp only [stepWordsAvoid112_def, Finset.mem_filter, mem_boundedWords112_iff]
  exact ⟨fun ⟨⟨hl, hm⟩, hs, ha⟩ ↦ ⟨hl, hs, ha, fun x hx ↦ (hm x hx).2⟩,
    fun ⟨hl, hs, ha, hle⟩ ↦ ⟨⟨hl, fun x hx ↦ ⟨hs.1 x hx, hle x hx⟩⟩, hs, ha⟩⟩

/-- The count `p_n(a) = |P_{n, a}|` of `11-2`-avoiding step words of length `n` on `{1, …, a}`. -/
def p112 (n a : ℕ) : ℕ :=
  (stepWordsAvoid112 n a).card

theorem p112_def (n a : ℕ) : p112 n a = (stepWordsAvoid112 n a).card := by
  unfold p112; rfl

/-- The subset `P_{n, a, b}` of words in `P_{n, a}` starting with `b`. -/
def stepWordsAvoid112Start (n a b : ℕ) : Finset (List ℕ) :=
  (stepWordsAvoid112 n a).filter fun w ↦ w.head? = some b

theorem stepWordsAvoid112Start_def (n a b : ℕ) :
    stepWordsAvoid112Start n a b =
      (stepWordsAvoid112 n a).filter fun w ↦ w.head? = some b := by
  unfold stepWordsAvoid112Start; rfl

@[simp, grind =]
theorem mem_stepWordsAvoid112Start_iff {n a b : ℕ} {w : List ℕ} :
    w ∈ stepWordsAvoid112Start n a b ↔
      w.length = n ∧ IsStepWord w ∧ AvoidsVincular21 1 1 2 w ∧
        (∀ x ∈ w, x ≤ a) ∧ w.head? = some b := by
  simp [stepWordsAvoid112Start_def, and_assoc]

/-- The count `p_n(a, b) = |P_{n, a, b}|` of words in `P_{n, a}` starting with `b`. -/
def p112Start (n a b : ℕ) : ℕ :=
  (stepWordsAvoid112Start n a b).card

theorem p112Start_def (n a b : ℕ) : p112Start n a b = (stepWordsAvoid112Start n a b).card := by
  unfold p112Start; rfl

@[simp]
theorem p112_zero (a : ℕ) : p112 0 a = 1 := by
  rw [p112_def]
  have hset : stepWordsAvoid112 0 a = {[]} := by
    ext w
    simp only [mem_stepWordsAvoid112_iff, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, by rintro rfl; exact ⟨rfl, isStepWord_nil,
      avoidsVincular21_112_of_avoidsLevels avoidsLevels_nil, by simp⟩⟩
  rw [hset, Finset.card_singleton]

theorem p112Start_eq_zero_of_outside {n a b : ℕ} (h : ¬ (1 ≤ n ∧ 1 ≤ b ∧ b ≤ a)) :
    p112Start n a b = 0 := by
  rw [p112Start_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hlen, hstep, _, hle, hhead⟩ := mem_stepWordsAvoid112Start_iff.mp hw
  rcases w with _ | ⟨c, u⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hc1 := hstep.1 c List.mem_cons_self
    have hca := hle c List.mem_cons_self
    simp only [List.length_cons] at hlen
    exact h ⟨by omega, hc1, hca⟩

@[simp]
theorem p112Start_zero_left (a b : ℕ) : p112Start 0 a b = 0 :=
  p112Start_eq_zero_of_outside (by omega)

theorem p112Start_one {a b : ℕ} (hb1 : 1 ≤ b) (hba : b ≤ a) : p112Start 1 a b = 1 := by
  rw [p112Start_def]
  have hset : stepWordsAvoid112Start 1 a b = {[b]} := by
    ext w
    rw [mem_stepWordsAvoid112Start_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _, _, _, hhead⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [hhead]
    · rintro rfl
      exact ⟨rfl, isStepWord_singleton.mpr hb1,
        avoidsVincular21_112_of_avoidsLevels (avoidsLevels_singleton b),
        fun x hx ↦ (List.mem_singleton.mp hx) ▸ hba, rfl⟩
  rw [hset, Finset.card_singleton]

/-- Partition of `p_n(a)` by starting letter `b ∈ {1, …, a}` for `n ≥ 1`. -/
theorem p112_eq_sum_p112Start {n a : ℕ} (hn : 1 ≤ n) :
    p112 n a = ∑ b ∈ Finset.Icc 1 a, p112Start n a b := by
  rw [p112_def, Finset.card_eq_sum_card_fiberwise (f := fun w ↦ w.head?.getD 0)
    (t := Finset.Icc 1 a) fun w hw ↦ by
      obtain ⟨hlen, hstep, _, hle⟩ := mem_stepWordsAvoid112_iff.mp (Finset.mem_coe.mp hw)
      rcases w with _ | ⟨c, u⟩
      · simp at hlen; omega
      · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨hstep.1 c List.mem_cons_self, hle c List.mem_cons_self⟩)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [p112Start_def, stepWordsAvoid112Start_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_stepWordsAvoid112_iff]
  refine ⟨fun ⟨⟨hl, hs, ha, hle⟩, hd⟩ ↦ ?_, fun ⟨⟨hl, hs, ha, hle⟩, hh⟩ ↦ ?_⟩
  · rcases w with _ | ⟨c, u⟩
    · simp at hl; omega
    · simp only [List.head?_cons, Option.getD_some] at hd
      exact ⟨⟨hl, hs, ha, hle⟩, by simp [hd]⟩
  · rw [hh, Option.getD_some]
    exact ⟨⟨hl, hs, ha, hle⟩, rfl⟩

/-- Diagonal identity `p_n(a, a) = p_{n-1}(a)` for all `a, n ≥ 1`. -/
theorem p112Start_diag {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    p112Start n a a = p112 (n - 1) a := by
  rw [p112Start_def, p112_def]
  symm
  refine Finset.card_bij (fun u _ ↦ a :: u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨ulen, ustep, uav, ule⟩ := mem_stepWordsAvoid112_iff.mp hu
    rw [mem_stepWordsAvoid112Start_iff]
    refine ⟨by simp [ulen]; omega,
      isStepWord_cons_iff.mpr ⟨ha, ustep, fun hne ↦ (ule _ (List.head_mem hne)).trans (by omega)⟩,
      (avoidsVincular21_112_cons_max ule).mpr uav,
      fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ le_rfl) (ule x), rfl⟩
  · intro u₁ _ u₂ _ heq
    exact List.cons.inj heq |>.2
  · intro w hw
    obtain ⟨wlen, wstep, wav, wle, whead⟩ := mem_stepWordsAvoid112Start_iff.mp hw
    rcases w with _ | ⟨c, u⟩
    · simp at whead
    · simp only [List.head?_cons, Option.some.injEq] at whead
      obtain rfl : a = c := whead.symm
      have ule : ∀ x ∈ u, x ≤ a := fun x hx ↦ wle x (List.mem_cons_of_mem a hx)
      refine ⟨u, mem_stepWordsAvoid112_iff.mpr ⟨by simp at wlen; omega,
        (isStepWord_cons_iff.mp wstep).2.1, (avoidsVincular21_112_cons_max ule).mp wav, ule⟩, rfl⟩

/-- Recurrence for `p_n(a, b)` when `n ≥ 2` and `1 ≤ b ≤ a - 1`:
`p_n(a, b) = p_{n-1}(a, b + 1) + p_{n-2}(b) + ∑_{i=1}^{b-1} p_{n-1}(a, i)`. -/
theorem p112Start_rec {n a b : ℕ} (hn : 2 ≤ n) (hb1 : 1 ≤ b) (hba : b ≤ a - 1) :
    p112Start n a b =
      p112Start (n - 1) a (b + 1) + p112 (n - 2) b +
        ∑ i ∈ Finset.Icc 1 (b - 1), p112Start (n - 1) a i := by
  rw [p112Start_def]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ (w.drop 1).head?.getD 0)
    (t := Finset.Icc 1 (b + 1)) fun w hw ↦ by
      obtain ⟨wlen, wstep, _, _, whead⟩ := mem_stepWordsAvoid112Start_iff.mp (Finset.mem_coe.mp hw)
      rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
      · simp at wlen; omega
      · simp at wlen; omega
      · simp only [List.head?_cons, Option.some.injEq] at whead
        obtain rfl : b = x := whead.symm
        obtain ⟨_, hstep, hsub⟩ := isStepWord_cons_cons.mp wstep
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hsub.1 y List.mem_cons_self, hstep⟩)]
  have hsplit_t : Finset.Icc 1 (b + 1) =
      insert (b + 1) (insert b (Finset.Icc 1 (b - 1))) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_t, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← add_assoc]
  have hfiber_ne : ∀ c : ℕ, c ≤ b + 1 → c ≠ b →
      ((stepWordsAvoid112Start n a b).filter fun w ↦ (w.drop 1).head?.getD 0 = c).card =
        p112Start (n - 1) a c := by
    intro c hcb hne
    rw [p112Start_def]
    symm
    refine Finset.card_bij (fun u _ ↦ b :: u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨ulen, ustep, uav, ule, uhead⟩ := mem_stepWordsAvoid112Start_iff.mp hu
      rcases u with _ | ⟨y, ys⟩
      · simp at uhead
      · simp only [List.head?_cons, Option.some.injEq] at uhead
        obtain rfl : c = y := uhead.symm
        rw [Finset.mem_filter, mem_stepWordsAvoid112Start_iff]
        refine ⟨⟨by simp [ulen]; omega,
          isStepWord_cons_cons.mpr ⟨hb1, hcb, ustep⟩,
          (avoidsVincular21_112_cons_of_ne hne.symm).mpr uav,
          fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ by omega) (ule x), rfl⟩, by simp⟩
    · intro u₁ _ u₂ _ heq
      exact List.cons.inj heq |>.2
    · intro w hw
      obtain ⟨hw_mem, hsec⟩ := Finset.mem_filter.mp hw
      obtain ⟨wlen, wstep, wav, wle, whead⟩ := mem_stepWordsAvoid112Start_iff.mp hw_mem
      rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simp at wlen; omega
      · simp at wlen; omega
      · simp only [List.head?_cons, Option.some.injEq] at whead
        obtain rfl : b = x := whead.symm
        simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.getD_some] at hsec
        obtain rfl : c = y := hsec.symm
        refine ⟨c :: ys, mem_stepWordsAvoid112Start_iff.mpr ⟨by simp at wlen ⊢; omega,
          (isStepWord_cons_cons.mp wstep).2.2,
          (avoidsVincular21_112_cons_of_ne hne.symm).mp wav,
          fun x hx ↦ wle x (List.mem_cons_of_mem b hx), rfl⟩, rfl⟩
  have hfiber_eq :
      ((stepWordsAvoid112Start n a b).filter fun w ↦ (w.drop 1).head?.getD 0 = b).card =
        p112 (n - 2) b := by
    rw [p112_def]
    symm
    refine Finset.card_bij (fun u _ ↦ b :: b :: u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨ulen, ustep, uav, ule⟩ := mem_stepWordsAvoid112_iff.mp hu
      rw [Finset.mem_filter, mem_stepWordsAvoid112Start_iff]
      refine ⟨⟨by simp [ulen]; omega,
        isStepWord_cons_cons.mpr ⟨hb1, by omega,
          isStepWord_cons_iff.mpr ⟨hb1, ustep,
            fun hne ↦ (ule _ (List.head_mem hne)).trans (by omega)⟩⟩,
        avoidsVincular21_112_cons_same.mpr ⟨ule, uav⟩,
        fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · omega
            · exact (ule x hx'').trans (by omega), rfl⟩, by simp⟩
    · intro u₁ _ u₂ _ heq
      exact List.cons.inj (List.cons.inj heq).2 |>.2
    · intro w hw
      obtain ⟨hw_mem, hsec⟩ := Finset.mem_filter.mp hw
      obtain ⟨wlen, wstep, wav, _, whead⟩ := mem_stepWordsAvoid112Start_iff.mp hw_mem
      rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
      · simp at wlen; omega
      · simp at wlen; omega
      · simp only [List.head?_cons, Option.some.injEq] at whead
        obtain rfl : b = x := whead.symm
        simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.getD_some] at hsec
        obtain rfl : b = y := hsec.symm
        obtain ⟨ule, uav⟩ := avoidsVincular21_112_cons_same.mp wav
        have ustep : IsStepWord u :=
          (isStepWord_cons_iff.mp (isStepWord_cons_cons.mp wstep).2.2).2.1
        refine ⟨u, mem_stepWordsAvoid112_iff.mpr ⟨by simp at wlen; omega, ustep, uav, ule⟩, rfl⟩
  rw [hfiber_ne (b + 1) le_rfl (by omega), hfiber_eq]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦
    hfiber_ne i (by rw [Finset.mem_Icc] at hi; omega) (by rw [Finset.mem_Icc] at hi; omega)

/-! ### Exponential growth bounds for `p_n(a, b)` and `p_n(a)` -/

private lemma sum_two_pow_Icc_le (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, 2 ^ i ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

/-- Uniform exponential bound `p_n(a, b) ≤ 4 ^ n * 2 ^ b`, independent of the alphabet size `a`. -/
theorem p112Start_le (n a b : ℕ) : p112Start n a b ≤ 4 ^ n * 2 ^ b := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hdom : 1 ≤ n ∧ 1 ≤ b ∧ b ≤ a
    · obtain ⟨hn1, hb1, hba⟩ := hdom
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rw [p112Start_one hb1 hba]
        have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
        nlinarith
      · have hn_ge2 : 2 ≤ n := hn2
        rcases eq_or_lt_of_le hba with rfl | hblt
        · rw [p112Start_diag hn1 hb1, p112_eq_sum_p112Start (by omega)]
          calc ∑ i ∈ Finset.Icc 1 b, p112Start (n - 1) b i
              ≤ ∑ i ∈ Finset.Icc 1 b, 4 ^ (n - 1) * 2 ^ i :=
                Finset.sum_le_sum fun i _ ↦ ih (n - 1) (by omega) b i
            _ = 4 ^ (n - 1) * ∑ i ∈ Finset.Icc 1 b, 2 ^ i := (Finset.mul_sum ..).symm
            _ ≤ 4 ^ (n - 1) * 2 ^ (b + 1) :=
                Nat.mul_le_mul_left _ (sum_two_pow_Icc_le b)
            _ ≤ 4 ^ n * 2 ^ b := by
                have h4 : 4 ^ n = 4 * 4 ^ (n - 1) := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
                have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
                rw [h4, h2]
                calc 4 ^ (n - 1) * (2 * 2 ^ b) = 2 * (4 ^ (n - 1) * 2 ^ b) := by ring
                  _ ≤ 4 * (4 ^ (n - 1) * 2 ^ b) := Nat.mul_le_mul_right _ (by omega)
                  _ = 4 * 4 ^ (n - 1) * 2 ^ b := by ring
        · rw [p112Start_rec hn_ge2 hb1 (by omega)]
          have h1 : p112Start (n - 1) a (b + 1) ≤ 2 * 4 ^ (n - 1) * 2 ^ b := by
            have hle := ih (n - 1) (by omega) a (b + 1)
            rw [pow_succ' 2 b] at hle
            linarith
          have h2 : p112 (n - 2) b ≤ 4 ^ (n - 1) * 2 ^ b := by
            by_cases hn3 : n = 2
            · subst hn3
              simp only [Nat.sub_self, p112_zero]
              have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
              calc 1 ≤ 1 * 2 ^ b := by omega
                _ ≤ 4 ^ (2 - 1) * 2 ^ b := Nat.mul_le_mul_right _ (by norm_num)
            · rw [p112_eq_sum_p112Start (by omega)]
              calc ∑ i ∈ Finset.Icc 1 b, p112Start (n - 2) b i
                  ≤ ∑ i ∈ Finset.Icc 1 b, 4 ^ (n - 2) * 2 ^ i :=
                    Finset.sum_le_sum fun i _ ↦ ih (n - 2) (by omega) b i
                _ = 4 ^ (n - 2) * ∑ i ∈ Finset.Icc 1 b, 2 ^ i := (Finset.mul_sum ..).symm
                _ ≤ 4 ^ (n - 2) * 2 ^ (b + 1) :=
                    Nat.mul_le_mul_left _ (sum_two_pow_Icc_le b)
                _ ≤ 4 ^ (n - 1) * 2 ^ b := by
                    have h4 : 4 ^ (n - 1) = 4 * 4 ^ (n - 2) := by
                      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
                    have h2' : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
                    rw [h4, h2']
                    calc 4 ^ (n - 2) * (2 * 2 ^ b) = 2 * (4 ^ (n - 2) * 2 ^ b) := by ring
                      _ ≤ 4 * (4 ^ (n - 2) * 2 ^ b) := Nat.mul_le_mul_right _ (by omega)
                      _ = 4 * 4 ^ (n - 2) * 2 ^ b := by ring
          have h3 : ∑ i ∈ Finset.Icc 1 (b - 1), p112Start (n - 1) a i ≤ 4 ^ (n - 1) * 2 ^ b := by
            calc ∑ i ∈ Finset.Icc 1 (b - 1), p112Start (n - 1) a i
                ≤ ∑ i ∈ Finset.Icc 1 (b - 1), 4 ^ (n - 1) * 2 ^ i :=
                  Finset.sum_le_sum fun i _ ↦ ih (n - 1) (by omega) a i
              _ = 4 ^ (n - 1) * ∑ i ∈ Finset.Icc 1 (b - 1), 2 ^ i := (Finset.mul_sum ..).symm
              _ ≤ 4 ^ (n - 1) * 2 ^ (b - 1 + 1) :=
                  Nat.mul_le_mul_left _ (sum_two_pow_Icc_le (b - 1))
              _ = 4 ^ (n - 1) * 2 ^ b := by rw [Nat.sub_add_cancel hb1]
          have h4 : 4 ^ n = 4 * 4 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          rw [h4]
          linarith
    · rw [p112Start_eq_zero_of_outside hdom]
      exact Nat.zero_le _

/-- Exponential bound `p_n(a) ≤ 4 ^ n * 2 ^ (a + 1)`. -/
theorem p112_le (n a : ℕ) : p112 n a ≤ 4 ^ n * 2 ^ (a + 1) := by
  cases n with
  | zero =>
    rw [p112_zero, pow_zero, one_mul]
    exact Nat.one_le_pow (a + 1) 2 (by omega)
  | succ n =>
    rw [p112_eq_sum_p112Start (Nat.succ_pos n)]
    calc ∑ b ∈ Finset.Icc 1 a, p112Start (n + 1) a b
        ≤ ∑ b ∈ Finset.Icc 1 a, 4 ^ (n + 1) * 2 ^ b :=
          Finset.sum_le_sum fun b _ ↦ p112Start_le (n + 1) a b
      _ = 4 ^ (n + 1) * ∑ b ∈ Finset.Icc 1 a, 2 ^ b := (Finset.mul_sum ..).symm
      _ ≤ 4 ^ (n + 1) * 2 ^ (a + 1) := Nat.mul_le_mul_left _ (sum_two_pow_Icc_le a)

/-! ### First-level decomposition of `c_n(11-2)` -/

/-- Set of adjacent-level indices in `w`. -/
private def levelIndices (w : List ℕ) : Finset ℕ :=
  (Finset.range (w.length - 1)).filter fun r ↦ w[r]? = w[r + 1]?

/-- Index of the first adjacent level `w[r] = w[r + 1]` in `w`, or `0` if none exists. -/
private def firstLevelIdx (w : List ℕ) : ℕ :=
  if h : (levelIndices w).Nonempty then (levelIndices w).min' h else 0

private lemma levelIndices_nonempty_of_not_avoidsLevels {w : List ℕ} (h : ¬ AvoidsLevels w) :
    (levelIndices w).Nonempty := by
  have h' : ¬ ∀ i (hi : i + 1 < w.length), w[i] ≠ w[i + 1] := h
  push Not at h'
  obtain ⟨r, hr, heq⟩ := h'
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hr), List.getElem?_eq_getElem hr, heq]⟩⟩

private lemma firstLevelIdx_spec {w : List ℕ} (h : ¬ AvoidsLevels w) :
    firstLevelIdx w + 1 < w.length ∧
      w[firstLevelIdx w]? = w[firstLevelIdx w + 1]? ∧
      ∀ s : ℕ, s < firstLevelIdx w → w[s]? ≠ w[s + 1]? := by
  have hne := levelIndices_nonempty_of_not_avoidsLevels h
  have hdef : firstLevelIdx w = (levelIndices w).min' hne := by
    unfold firstLevelIdx
    split_ifs
    rfl
  have hm := Finset.mem_filter.mp (Finset.min'_mem (levelIndices w) hne)
  have hlt : firstLevelIdx w + 1 < w.length := by
    have := Finset.mem_range.mp hm.1
    omega
  refine ⟨hlt, hdef ▸ hm.2, fun s hs heq ↦ ?_⟩
  have hs_mem : s ∈ levelIndices w :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
  have hle : firstLevelIdx w ≤ s := hdef ▸ Finset.min'_le (levelIndices w) s hs_mem
  omega

private lemma firstLevelIdx_eq_of {w : List ℕ} {r : ℕ} (hr : r + 1 < w.length)
    (heq : w[r]? = w[r + 1]?) (hmin : ∀ s : ℕ, s < r → w[s]? ≠ w[s + 1]?) :
    firstLevelIdx w = r := by
  have hnot : ¬ AvoidsLevels w := fun hav ↦ by
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hr), List.getElem?_eq_getElem hr] at heq
    exact hav r hr (Option.some.inj heq)
  obtain ⟨_, hfl_eq, hfl_min⟩ := firstLevelIdx_spec hnot
  rcases lt_trichotomy (firstLevelIdx w) r with hlt | hEq | hgt
  · exact (hmin (firstLevelIdx w) hlt hfl_eq).elim
  · exact hEq
  · exact (hfl_min r hgt heq).elim

private lemma getElem_append_singleton_append_left {u v : List ℕ} {j r : ℕ} (hr : r < u.length) :
    (u ++ [j] ++ v)[r]'(by simp; omega) = u[r]'hr := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hr]

private lemma getElem_append_singleton_append_mid {u v : List ℕ} {j : ℕ} :
    (u ++ [j] ++ v)[u.length]'(by simp) = j := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
  simp

private lemma getElem_append_singleton_append_right {u v : List ℕ} {j k : ℕ}
    (hk1 : u.length + 1 ≤ k) (hk2 : k < (u ++ [j] ++ v).length) :
    (u ++ [j] ++ v)[k]'hk2 = v[k - (u.length + 1)]'(by simp at hk2; omega) := by
  have hlen : (u ++ [j]).length = u.length + 1 := by simp
  rw [List.getElem_append_right (by omega)]
  congr 1
  simp

/-- First-level decomposition of `c_n(11-2)` for `n ≥ 1`:
`c_n(11-2) = M_{n-1} + ∑_{i=1}^{n-1} ∑_{j=1}^i m_i(j) p_{n-i-1}(j)`. -/
theorem c21_112_eq_motzkin_add_sum {n : ℕ} (hn : 1 ≤ n) :
    c21 1 1 2 n =
      Nat.motzkin (n - 1) +
        ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 i, m112 i j * p112 (n - i - 1) j := by
  change (catalanAvoid21 1 1 2 n).card = _
  rw [← Finset.card_filter_add_card_filter_not (s := catalanAvoid21 1 1 2 n) (p := AvoidsLevels)]
  congr 1
  · rw [← card_catalanWords_avoidsLevels_eq_motzkin hn]
    congr 1
    ext w
    simp only [Finset.mem_filter, mem_catalanAvoid21_iff, mem_catalanWords_iff]
    exact ⟨fun ⟨⟨hl, hc, _⟩, hno⟩ ↦ ⟨⟨hl, hc⟩, hno⟩,
      fun ⟨⟨hl, hc⟩, hno⟩ ↦ ⟨⟨hl, hc, avoidsVincular21_112_of_avoidsLevels hno⟩, hno⟩⟩
  · let dom :=
      (Finset.Icc 1 (n - 1)).sigma fun i ↦
        (Finset.Icc 1 i).sigma fun j ↦
          catalanNoLevelLast i j ×ˢ stepWordsAvoid112 (n - i - 1) j
    have hcard_dom :
        dom.card =
          ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 i, m112 i j * p112 (n - i - 1) j := by
      simp only [dom, Finset.card_sigma, Finset.card_product, m112_def, p112_def]
    rw [← hcard_dom]
    symm
    refine Finset.card_bij (fun p _ ↦ p.2.2.1 ++ [p.2.1] ++ p.2.2.2) ?_ ?_ ?_
    · rintro ⟨i, j, u, v⟩ hp
      simp only [dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_catalanNoLevelLast_iff, mem_stepWordsAvoid112_iff] at hp
      obtain ⟨⟨hi1, hin⟩, ⟨hj1, hji⟩, ⟨ulen, ucat, uno, ulast⟩, ⟨vlen, vstep, vav, vle⟩⟩ := hp
      have hu_ne : u ≠ [] := by rintro rfl; simp at ulen; omega
      have hu_gl : u.getLast hu_ne = j :=
        Option.some.inj (List.getLast?_eq_some_getLast hu_ne ▸ ulast)
      have huj_cat : IsCatalanWord (u ++ [j]) :=
        (isCatalanWord_concat_iff hu_ne j).mpr ⟨ucat, hj1, by omega⟩
      have hw_len : (u ++ [j] ++ v).length = n := by simp [ulen, vlen]; omega
      have hw_cat : IsCatalanWord (u ++ [j] ++ v) := by
        refine ⟨isStepWord_append huj_cat.1 vstep fun _ hv_ne ↦ ?_, fun _ ↦ ?_⟩
        · simp only [List.getLast_append_singleton]
          exact (vle _ (List.head_mem hv_ne)).trans (by omega)
        · rw [List.head_append_of_ne_nil (by simp)]
          exact huj_cat.2 (by simp)
      have hj_idx : (u ++ [j] ++ v)[i]'(by omega) = j := by
        simp [ulen]
      have hu_last_idx : (u ++ [j] ++ v)[i - 1]'(by omega) = j := by
        rw [getElem_append_singleton_append_left (by omega)]
        refine Eq.trans ?_ hu_gl
        rw [List.getLast_eq_getElem hu_ne]
        congr 1
        omega
      have hw_av : AvoidsVincular21 1 1 2 (u ++ [j] ++ v) := by
        rw [avoidsVincular21_112_iff]
        intro r k hrk hk heq
        by_cases hr1 : r + 1 < i
        · rw [getElem_append_singleton_append_left (by omega),
            getElem_append_singleton_append_left (by omega)] at heq
          exact (uno r (by omega) heq).elim
        · by_cases hr2 : r ≤ i
          · have hwr : (u ++ [j] ++ v)[r]'(by omega) = j := by
              rcases eq_or_lt_of_le hr2 with rfl | hlt
              · exact hj_idx
              · have hreq : r = i - 1 := by omega
                subst hreq
                exact hu_last_idx
            have hwk : (u ++ [j] ++ v)[k]'hk = v[k - (u.length + 1)]'(by omega) :=
              getElem_append_singleton_append_right (by omega) hk
            rw [hwr, hwk]
            exact vle _ (List.getElem_mem (by omega))
          · have h1 := getElem_append_singleton_append_right (u := u) (v := v) (j := j)
              (k := r) (by omega) (by omega)
            have h2 := getElem_append_singleton_append_right (u := u) (v := v) (j := j)
              (k := r + 1) (by omega) (by omega)
            have h3 := getElem_append_singleton_append_right (u := u) (v := v) (j := j)
              (k := k) (by omega) hk
            rw [h1, h2] at heq
            rw [h1, h3]
            have hidx : r + 1 - (u.length + 1) = (r - (u.length + 1)) + 1 := by omega
            simp only [hidx] at heq
            exact avoidsVincular21_112_iff.mp vav (r - (u.length + 1)) (k - (u.length + 1))
              (by omega) (by omega) heq
      have hw_not_no : ¬ AvoidsLevels (u ++ [j] ++ v) := by
        intro hno
        have hlt : (i - 1) + 1 < (u ++ [j] ++ v).length := by omega
        have h2 : (u ++ [j] ++ v)[(i - 1) + 1]'hlt = j := by
          have hidx : i - 1 + 1 = i := by omega
          simpa [hidx] using hj_idx
        exact hno (i - 1) hlt (hu_last_idx.trans h2.symm)
      rw [Finset.mem_filter, mem_catalanAvoid21_iff]
      exact ⟨⟨hw_len, hw_cat, hw_av⟩, hw_not_no⟩
    · rintro ⟨i₁, j₁, u₁, v₁⟩ hp₁ ⟨i₂, j₂, u₂, v₂⟩ hp₂ heq
      simp only [dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_catalanNoLevelLast_iff, mem_stepWordsAvoid112_iff] at hp₁ hp₂
      have hfl : ∀ (i j : ℕ) (u v : List ℕ), 1 ≤ i → i ≤ n - 1 → u.length = i →
          AvoidsLevels u → u.getLast? = some j → firstLevelIdx (u ++ [j] ++ v) = i - 1 := by
        intro i j u v hi1 _ ulen uno ulast
        have hu_ne : u ≠ [] := by rintro rfl; simp at ulen; omega
        have hu_gl : u.getLast hu_ne = j :=
          Option.some.inj (List.getLast?_eq_some_getLast hu_ne ▸ ulast)
        have hlen_lt : (i - 1) + 1 < (u ++ [j] ++ v).length := by simp [ulen]; omega
        refine firstLevelIdx_eq_of hlen_lt ?_ fun s hs ↦ ?_
        · rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlen_lt),
            List.getElem?_eq_getElem hlen_lt]
          congr 1
          have h1 : (u ++ [j] ++ v)[i - 1]'(Nat.lt_of_succ_lt hlen_lt) = j := by
            rw [getElem_append_singleton_append_left (by omega), ← hu_gl,
              List.getLast_eq_getElem hu_ne]
            congr 1
            omega
          have h2 : (u ++ [j] ++ v)[i - 1 + 1]'hlen_lt = j := by
            have hidx : i - 1 + 1 = u.length := by omega
            simp [hidx]
          exact h1.trans h2.symm
        · rw [List.getElem?_eq_getElem (by simp [ulen]; omega),
            List.getElem?_eq_getElem (by simp [ulen]; omega)]
          intro hopt
          have hval := Option.some.inj hopt
          rw [getElem_append_singleton_append_left (by omega),
            getElem_append_singleton_append_left (by omega)] at hval
          exact uno s (by omega) hval
      have hfl1 := hfl i₁ j₁ u₁ v₁ hp₁.1.1 hp₁.1.2 hp₁.2.2.1.1 hp₁.2.2.1.2.2.1 hp₁.2.2.1.2.2.2
      have hfl2 := hfl i₂ j₂ u₂ v₂ hp₂.1.1 hp₂.1.2 hp₂.2.2.1.1 hp₂.2.2.1.2.2.1 hp₂.2.2.1.2.2.2
      have hi_eq : i₁ = i₂ := by
        have : i₁ - 1 = i₂ - 1 := hfl1.symm.trans ((congrArg firstLevelIdx heq).trans hfl2)
        omega
      subst hi_eq
      have hu_eq : u₁ = u₂ := by
        have htake := congrArg (List.take i₁) heq
        simp only [List.append_assoc, List.take_left' hp₁.2.2.1.1,
          List.take_left' hp₂.2.2.1.1] at htake
        exact htake
      subst hu_eq
      have htail : j₁ :: v₁ = j₂ :: v₂ := by
        simpa [List.append_assoc] using heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj htail
      rfl
    · intro w hw
      obtain ⟨hw_mem, hw_not_no⟩ := Finset.mem_filter.mp hw
      obtain ⟨wlen, wcat, wav⟩ := mem_catalanAvoid21_iff.mp hw_mem
      obtain ⟨hfl_lt, hfl_eq_opt, hfl_min⟩ := firstLevelIdx_spec hw_not_no
      have hfl_eq :
          w[firstLevelIdx w]'(Nat.lt_of_succ_lt hfl_lt) = w[firstLevelIdx w + 1]'hfl_lt := by
        rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hfl_lt),
          List.getElem?_eq_getElem hfl_lt] at hfl_eq_opt
        exact Option.some.inj hfl_eq_opt
      set r := firstLevelIdx w
      set i := r + 1
      set j := w[r]'(Nat.lt_of_succ_lt hfl_lt)
      set u := w.take i
      set v := w.drop (i + 1)
      have hi1 : 1 ≤ i := by omega
      have hin : i ≤ n - 1 := by omega
      have hj1 : 1 ≤ j := wcat.1.1 _ (List.getElem_mem _)
      have hji : j ≤ i := getElem_le_add_one_of_isCatalanWord wcat r (Nat.lt_of_succ_lt hfl_lt)
      have hu_len : u.length = i := by simp [u, wlen]; omega
      have hu_no : AvoidsLevels u := by
        intro s hs hsu
        have hs' : s < r := by omega
        rw [List.getElem_take, List.getElem_take] at hsu
        refine hfl_min s hs' ?_
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hsu]
      have hu_last : u.getLast? = some j := by
        have hu_ne : u ≠ [] := by rintro h; simp [h] at hu_len
        rw [List.getLast?_eq_some_getLast hu_ne, List.getLast_eq_getElem hu_ne]
        congr 1
        simp only [u, hu_len, List.getElem_take]
        congr 1
      have hv_len : v.length = n - i - 1 := by simp [v, wlen]; omega
      have hv_le : ∀ x ∈ v, x ≤ j := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        simp only [v, List.length_drop] at hm
        have hkm : i + 1 + m < w.length := by omega
        have hle := avoidsVincular21_112_iff.mp wav r (i + 1 + m) (by omega) hkm hfl_eq
        simpa [v, List.getElem_drop] using hle
      have hrecon : u ++ [j] ++ v = w := by
        have hmid : [j] ++ v = w.drop i := by
          have hwi : w[i]'hfl_lt = j := hfl_eq.symm
          rw [← hwi]
          simp [v]
        rw [List.append_assoc, hmid, List.take_append_drop]
      refine ⟨⟨i, j, u, v⟩, ?_, hrecon⟩
      simp only [dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_catalanNoLevelLast_iff, mem_stepWordsAvoid112_iff]
      exact ⟨⟨hi1, hin⟩, ⟨hj1, hji⟩,
        ⟨hu_len, isCatalanWord_take wcat i, hu_no, hu_last⟩,
        ⟨hv_len, isStepWord_drop wcat.1 (i + 1), avoidsVincular21_112_drop wav (i + 1), hv_le⟩⟩

end Papers.arxiv_2405_12435
