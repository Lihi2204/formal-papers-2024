module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v1),
   https://arxiv.org/abs/2403.12195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12195.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Concrete PackIt! Witnesses and Fast Coordinate Verifier (`arXiv:2403.12195v1`)

Formalizes concrete PackIt! board witnesses under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using a verified `O(K^2)` coordinate rectangle checker
(`checkRectPacking`) instead of grid-size finset enumeration:
- Soundness of `checkValidPrefix` (`isValidSequenceFrom_of_checkValidPrefix`) and
  `checkRectPacking` (`admitsPerfectPacking_of_checkRectPacking`) via `card_usedAfter_of_valid`
  and `Finset.eq_of_subset_of_card_le`.
- `fig:example-game` (a) imperfect `5 × 5` sequence (`imperfectExample5x5_valid`,
  `imperfectExample5x5_uncovered`, `imperfectExample5x5_not_perfect`,
  `imperfectExample5x5_no_extension`) and (b) perfect `5 × 5` packing
  (`admitsPerfectPacking_five`).
- Trivial perfect packings for `n ∈ {0, 1, 2, 3, 4}`.
- SAT-generated appendix perfect packings for `n ∈ {24, 36, 50}` (`fig-24.tex`, `fig-36.tex`,
  `fig-50.tex`).
- Small two-player game witnesses (`twoPlayerFirstWins_one`, `not_twoPlayerFirstWins_zero`).

## Source correspondence

- `intro.tex` (lines 12--79): `fig:example-game`.
- `sat.tex` (line 214): `tab:sat-results` caption
  ($n \in \{1, \ldots, 4\}$).
- `fig-24.tex`, `fig-36.tex`, `fig-50.tex`: appendix packings
  for $24 \times 24$, $36 \times 36$, and $50 \times 50$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid

/-! ### Section 1: Fast Coordinate Packing Verifier -/

/-- Converts a coordinate tuple `(x, y, w, h)` with positive dimensions into a `GenIntRect 2`. -/
def toRect (r : ℕ × ℕ × ℕ × ℕ) : GenIntRect 2 :=
  mkGridRect r.1 r.2.1 (max 1 r.2.2.1) (max 1 r.2.2.2)
    (Nat.le_max_left 1 _) (Nat.le_max_left 1 _)

/-- Definitional unfolding of `toRect`. -/
lemma toRect_def (r : ℕ × ℕ × ℕ × ℕ) :
    toRect r = mkGridRect r.1 r.2.1 (max 1 r.2.2.1) (max 1 r.2.2.2)
      (Nat.le_max_left 1 _) (Nat.le_max_left 1 _) := rfl

/-- Converts a list of `(x, y, w, h)` coordinate tuples into PackIt! rectangle moves. -/
def toMoves (ms : List (ℕ × ℕ × ℕ × ℕ)) : List (GenIntRect 2) :=
  ms.map toRect

/-- Definitional unfolding of `toMoves`. -/
lemma toMoves_def (ms : List (ℕ × ℕ × ℕ × ℕ)) : toMoves ms = ms.map toRect := rfl

@[simp] lemma toMoves_nil : toMoves [] = [] := rfl

@[simp] lemma toMoves_cons (r : ℕ × ℕ × ℕ × ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) :
    toMoves (r :: ms) = toRect r :: toMoves ms := rfl

@[simp] lemma toMoves_append (ms₁ ms₂ : List (ℕ × ℕ × ℕ × ℕ)) :
    toMoves (ms₁ ++ ms₂) = toMoves ms₁ ++ toMoves ms₂ := List.map_append

@[simp] lemma length_toMoves (ms : List (ℕ × ℕ × ℕ × ℕ)) :
    (toMoves ms).length = ms.length := List.length_map ..

/-- Area `w * h` of a coordinate tuple `(x, y, w, h)`. -/
def rectArea (r : ℕ × ℕ × ℕ × ℕ) : ℕ := r.2.2.1 * r.2.2.2

/-- Definitional unfolding of `rectArea`. -/
lemma rectArea_def (r : ℕ × ℕ × ℕ × ℕ) : rectArea r = r.2.2.1 * r.2.2.2 := rfl

/-- Boolean disjointness test for two coordinate rectangles `(x₁, y₁, w₁, h₁)` and
`(x₂, y₂, w₂, h₂)`. -/
def coordDisjointBool (a b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble (a.1 + a.2.2.1) b.1 || Nat.ble (b.1 + b.2.2.1) a.1 ||
    Nat.ble (a.2.1 + a.2.2.2) b.2.1 || Nat.ble (b.2.1 + b.2.2.2) a.2.1

/-- Definitional unfolding of `coordDisjointBool`. -/
lemma coordDisjointBool_def (a b : ℕ × ℕ × ℕ × ℕ) :
    coordDisjointBool a b =
      (Nat.ble (a.1 + a.2.2.1) b.1 || Nat.ble (b.1 + b.2.2.1) a.1 ||
        Nat.ble (a.2.1 + a.2.2.2) b.2.1 || Nat.ble (b.2.1 + b.2.2.2) a.2.1) := rfl

/-- Boolean equivalence for `coordDisjointBool`. -/
@[simp, grind =] lemma coordDisjointBool_iff {a b : ℕ × ℕ × ℕ × ℕ} :
    coordDisjointBool a b = true ↔
      a.1 + a.2.2.1 ≤ b.1 ∨ b.1 + b.2.2.1 ≤ a.1 ∨
        a.2.1 + a.2.2.2 ≤ b.2.1 ∨ b.2.1 + b.2.2.2 ≤ a.2.1 := by
  simp only [coordDisjointBool_def, Bool.or_eq_true, Nat.ble_eq, or_assoc]

/-- Boolean containment and positivity test for `(x, y, w, h)` inside `m × n`. -/
def rectFitsBool (m n : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 1 r.2.2.1 && Nat.ble 1 r.2.2.2 &&
    Nat.ble (r.1 + r.2.2.1) m && Nat.ble (r.2.1 + r.2.2.2) n

/-- Definitional unfolding of `rectFitsBool`. -/
lemma rectFitsBool_def (m n : ℕ) (r : ℕ × ℕ × ℕ × ℕ) :
    rectFitsBool m n r =
      (Nat.ble 1 r.2.2.1 && Nat.ble 1 r.2.2.2 &&
        Nat.ble (r.1 + r.2.2.1) m && Nat.ble (r.2.1 + r.2.2.2) n) := rfl

/-- Boolean equivalence for `rectFitsBool`. -/
@[simp, grind =] lemma rectFitsBool_iff {m n : ℕ} {r : ℕ × ℕ × ℕ × ℕ} :
    rectFitsBool m n r = true ↔
      1 ≤ r.2.2.1 ∧ 1 ≤ r.2.2.2 ∧ r.1 + r.2.2.1 ≤ m ∧ r.2.1 + r.2.2.2 ≤ n := by
  simp only [rectFitsBool_def, Bool.and_eq_true, Nat.ble_eq, and_assoc]

/-- Boolean single-turn validity check at turn `t` on an `m × n` grid. -/
def checkTurnRectBool (m n t : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 1 t && rectFitsBool m n r &&
    (Nat.beq (rectArea r) t || Nat.beq (rectArea r) (t + 1))

/-- Definitional unfolding of `checkTurnRectBool`. -/
lemma checkTurnRectBool_def (m n t : ℕ) (r : ℕ × ℕ × ℕ × ℕ) :
    checkTurnRectBool m n t r =
      (Nat.ble 1 t && rectFitsBool m n r &&
        (Nat.beq (rectArea r) t || Nat.beq (rectArea r) (t + 1))) := rfl

/-- Boolean equivalence for `checkTurnRectBool`. -/
@[simp, grind =] lemma checkTurnRectBool_iff {m n t : ℕ} {r : ℕ × ℕ × ℕ × ℕ} :
    checkTurnRectBool m n t r = true ↔
      1 ≤ t ∧ 1 ≤ r.2.2.1 ∧ 1 ≤ r.2.2.2 ∧
        r.1 + r.2.2.1 ≤ m ∧ r.2.1 + r.2.2.2 ≤ n ∧
        (rectArea r = t ∨ rectArea r = t + 1) := by
  simp only [checkTurnRectBool_def, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
    rectFitsBool_iff, and_assoc]

/-- Tail-recursive verifier checking turn bounds and pairwise disjointness against `prev`. -/
def checkPrefixAux (m n : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | t, prev, r :: rest =>
    checkTurnRectBool m n t r &&
      prev.all (fun p ↦ coordDisjointBool r p) &&
      checkPrefixAux m n (t + 1) (r :: prev) rest

/-- Fast `O(K^2)` validity checker for a sequence of coordinate rectangles starting at
`startTurn`. -/
def checkValidPrefix (m n startTurn : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  checkPrefixAux m n startTurn [] ms

/-- Definitional unfolding of `checkValidPrefix`. -/
lemma checkValidPrefix_def (m n startTurn : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) :
    checkValidPrefix m n startTurn ms = checkPrefixAux m n startTurn [] ms := rfl

/-- Fast `O(K^2)` perfect-packing verifier on `m × n` for a list of `(x, y, w, h)` tuples. -/
def checkRectPacking (m n : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  checkValidPrefix m n 1 ms && Nat.beq (ms.map rectArea).sum (m * n)

/-- Definitional unfolding of `checkRectPacking`. -/
lemma checkRectPacking_def (m n : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) :
    checkRectPacking m n ms =
      (checkValidPrefix m n 1 ms && Nat.beq (ms.map rectArea).sum (m * n)) := rfl

private lemma toRect_card_of_pos {r : ℕ × ℕ × ℕ × ℕ}
    (hw : 1 ≤ r.2.2.1) (hh : 1 ≤ r.2.2.2) :
    (toRect r).toFinset.card = rectArea r := by
  rw [toRect, card_toFinset_mkGridRect, Nat.max_eq_right hw, Nat.max_eq_right hh, rectArea]

private lemma rectFits_toRect_of_bounds {m n : ℕ} {r : ℕ × ℕ × ℕ × ℕ}
    (hw : 1 ≤ r.2.2.1) (hh : 1 ≤ r.2.2.2) (hx : r.1 + r.2.2.1 ≤ m) (hy : r.2.1 + r.2.2.2 ≤ n) :
    rectFits m n (toRect r) := by
  rw [toRect, rectFits_mkGridRect_iff, Nat.max_eq_right hw, Nat.max_eq_right hh]
  exact ⟨hx, hy⟩

private lemma disjoint_toRect_of_coordDisjointBool {a b : ℕ × ℕ × ℕ × ℕ}
    (ha : 1 ≤ a.2.2.1 ∧ 1 ≤ a.2.2.2) (hb : 1 ≤ b.2.2.1 ∧ 1 ≤ b.2.2.2)
    (h : coordDisjointBool a b = true) :
    Disjoint (toRect a).toFinset (toRect b).toFinset := by
  rw [coordDisjointBool_iff] at h
  rw [Finset.disjoint_left]
  intro p hpa hpb
  rw [toRect, GenIntRect.mem_toFinset] at hpa hpb
  have ha0 := hpa 0
  have ha1 := hpa 1
  have hb0 := hpb 0
  have hb1 := hpb 1
  simp only [mkGridRect_lower_zero, mkGridRect_lower_one, mkGridRect_upper_zero,
    mkGridRect_upper_one, Nat.max_eq_right ha.1, Nat.max_eq_right ha.2,
    Nat.max_eq_right hb.1, Nat.max_eq_right hb.2] at ha0 ha1 hb0 hb1
  omega

private lemma checkPrefixAux_sound {m n startTurn : ℕ} :
    ∀ (rest pref prev : List (ℕ × ℕ × ℕ × ℕ)) (t : ℕ),
      IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) startTurn (toMoves pref) →
      startTurn + pref.length = t →
      (∀ p ∈ prev, 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2) →
      (∀ x ∈ usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves pref),
        ∃ p ∈ prev, x ∈ (toRect p).toFinset) →
      checkPrefixAux m n t prev rest = true →
      IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) startTurn
        (toMoves (pref ++ rest)) ∧
        (∀ r ∈ rest, 1 ≤ r.2.2.1 ∧ 1 ≤ r.2.2.2)
  | [], pref, _, _, hpref, _, _, _, _ =>
    ⟨by simpa using hpref, fun _ hr ↦ nomatch hr⟩
  | r :: rest, pref, prev, t, hpref, ht, hprev_pos, hprev_cov, hchk => by
    simp only [checkPrefixAux, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hturn, hdisj_all⟩, hrest⟩
    rw [checkTurnRectBool_iff] at hturn
    rcases hturn with ⟨ht1, hw, hh, hxm, hyn, harea⟩
    have hfit : rectFits m n (toRect r) := rectFits_toRect_of_bounds hw hh hxm hyn
    have hcard : (toRect r).toFinset.card = t ∨ (toRect r).toFinset.card = t + 1 := by
      rw [toRect_card_of_pos hw hh]
      exact harea
    have hpref' :
        IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) startTurn
          (toMoves (pref ++ [r])) := by
      intro i hi
      dsimp only
      have hlen_eq : (toMoves (pref ++ [r])).length = pref.length + 1 := by simp
      have hlt_or_eq : i < pref.length ∨ i = pref.length := by omega
      rcases hlt_or_eq with hi_lt | rfl
      · have hip : i < (toMoves pref).length := by simpa using hi_lt
        have hstep := hpref i hip
        dsimp only at hstep
        have hget : (toMoves (pref ++ [r]))[i]'hi = (toMoves pref)[i]'hip := by
          simp [List.getElem_append_left hip]
        have htake : (toMoves (pref ++ [r])).take i = (toMoves pref).take i := by
          simp [List.take_append_of_le_length hip.le]
        rw [hget, htake]
        exact hstep
      · have hip_eq : (toMoves pref).length = pref.length := length_toMoves pref
        have hget : (toMoves (pref ++ [r]))[pref.length]'hi = toRect r := by
          simp [hip_eq]
        have htake : (toMoves (pref ++ [r])).take pref.length = toMoves pref := by
          simp [hip_eq]
        rw [hget, htake, ht]
        refine ⟨ht1, hfit, hcard, ?_⟩
        rw [Finset.disjoint_left]
        intro x hxr hxused
        obtain ⟨p, hp, hxp⟩ := hprev_cov x hxused
        have hcd := List.all_eq_true.mp hdisj_all p hp
        have hd := disjoint_toRect_of_coordDisjointBool ⟨hw, hh⟩ (hprev_pos p hp) hcd
        exact Finset.disjoint_left.mp hd hxr hxp
    have ht' : startTurn + (pref ++ [r]).length = t + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hprev_pos' : ∀ p ∈ r :: prev, 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hw, hh⟩
      · exact hprev_pos p hp
    have hprev_cov' :
        ∀ x ∈ usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves (pref ++ [r])),
          ∃ p ∈ r :: prev, x ∈ (toRect p).toFinset := by
      intro x hx
      rw [mem_usedAfter_iff, matrixUsedCells_false] at hx
      rcases hx with hxfalse | ⟨R, hRm, hxR⟩
      · simp at hxfalse
      · rw [toMoves_append, toMoves_cons, toMoves_nil, List.mem_append,
          List.mem_singleton] at hRm
        rcases hRm with hRm | rfl
        · have hx' :
              x ∈ usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves pref) := by
            rw [mem_usedAfter_iff]
            exact Or.inr ⟨R, hRm, hxR⟩
          obtain ⟨p, hp, hxp⟩ := hprev_cov x hx'
          exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        · exact ⟨r, List.mem_cons_self, hxR⟩
    obtain ⟨hval, hpos⟩ :=
      checkPrefixAux_sound rest (pref ++ [r]) (r :: prev) (t + 1)
        hpref' ht' hprev_pos' hprev_cov' hrest
    refine ⟨by simpa [List.append_assoc] using hval, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hw, hh⟩
    · exact hpos s hs

/-- Soundness of `checkValidPrefix` for valid PackIt! move sequences from an empty board. -/
theorem isValidSequenceFrom_of_checkValidPrefix {m n startTurn : ℕ}
    {ms : List (ℕ × ℕ × ℕ × ℕ)} (h : checkValidPrefix m n startTurn ms = true) :
    IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) startTurn (toMoves ms) := by
  have hnil :
      IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) startTurn (toMoves []) :=
    isValidSequenceFrom_nil m n _ startTurn
  have hcov :
      ∀ x ∈ usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves []),
        ∃ p ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), x ∈ (toRect p).toFinset := by
    intro x hx
    simp at hx
  exact (checkPrefixAux_sound ms [] [] startTurn hnil (by simp)
    (fun _ hp ↦ nomatch hp) hcov h).1

private lemma sum_fin_getElem_eq_sum_map {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f L[i.1]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]

private lemma map_card_toMoves_eq {ms : List (ℕ × ℕ × ℕ × ℕ)}
    (hpos : ∀ r ∈ ms, 1 ≤ r.2.2.1 ∧ 1 ≤ r.2.2.2) :
    ((toMoves ms).map fun R ↦ R.toFinset.card) = ms.map rectArea := by
  induction ms with
  | nil => simp
  | cons r rs ih =>
    simp only [toMoves_cons, List.map_cons]
    have hr := hpos r List.mem_cons_self
    rw [toRect_card_of_pos hr.1 hr.2, ih (fun s hs ↦ hpos s (List.mem_cons_of_mem _ hs))]

/-- Soundness of `checkRectPacking` for producing an explicit `IsPerfectPacking`. -/
theorem isPerfectPacking_of_checkRectPacking (m n : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ))
    (h : checkRectPacking m n ms = true) :
    IsPerfectPacking m n (toMoves ms) := by
  rw [checkRectPacking_def, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨hpre, hsum⟩
  have hnil :
      IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) 1 (toMoves []) :=
    isValidSequenceFrom_nil m n _ 1
  have hcov0 :
      ∀ x ∈ usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves []),
        ∃ p ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), x ∈ (toRect p).toFinset := by
    intro x hx
    simp at hx
  obtain ⟨hval, hpos⟩ :=
    checkPrefixAux_sound ms [] [] 1 hnil (by simp) (fun _ hp ↦ nomatch hp) hcov0 hpre
  rw [List.nil_append] at hval
  refine ⟨hval, ?_⟩
  have hfit_all : ∀ R ∈ toMoves ms, rectFits m n R := by
    intro R hR
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hR
    exact (hval i hi).2.1
  have hsub :
      usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves ms) ⊆
        gridBoxFinset m n :=
    usedAfter_subset_gridBoxFinset _ (toMoves ms) hfit_all
  have hcard :
      (gridBoxFinset m n).card ≤
        (usedAfter (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) (toMoves ms)).card := by
    rw [card_gridBoxFinset, card_usedAfter_of_valid hval, matrixUsedCells_false,
      Finset.card_empty, zero_add,
      sum_fin_getElem_eq_sum_map (toMoves ms) (fun R ↦ R.toFinset.card),
      map_card_toMoves_eq hpos, hsum]
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- Soundness of `checkRectPacking` for `AdmitsPerfectPacking m n` without `Finset` enumeration. -/
theorem admitsPerfectPacking_of_checkRectPacking (m n : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ))
    (h : checkRectPacking m n ms = true) :
    AdmitsPerfectPacking m n :=
  ⟨toMoves ms, isPerfectPacking_of_checkRectPacking m n ms h⟩

/-! ### Section 2: `fig:example-game` and Trivial Packings (`n ∈ {0, 1, 2, 3, 4, 5}`) -/

/-- The 6-move `5 × 5` PackIt! sequence from `fig:example-game` (a), leaving `(0, 2)` uncovered. -/
def imperfectExample5x5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 3, 1, 2), (1, 2, 1, 3), (2, 2, 1, 3), (3, 0, 1, 5), (4, 0, 1, 5), (0, 0, 3, 2)]

/-- The `fig:example-game` (a) sequence is a valid 6-turn PackIt! move sequence on `5 × 5`. -/
theorem imperfectExample5x5_valid :
    IsValidSequenceFrom 5 5 (Matrix.of fun _ _ ↦ false) 1 (toMoves imperfectExample5x5) :=
  isValidSequenceFrom_of_checkValidPrefix rfl

/-- Cell `(0, 2)` remains uncovered after playing `fig:example-game` (a). -/
theorem imperfectExample5x5_uncovered :
    (![(0 : ℤ), 2] : Fin 2 → ℤ) ∉
      usedAfter (Matrix.of fun (_ : Fin 5) (_ : Fin 5) ↦ false)
        (toMoves imperfectExample5x5) := by
  rw [mem_usedAfter_iff, matrixUsedCells_false]
  simp only [Finset.notMem_empty, false_or, not_exists, not_and]
  intro R hR hmem
  simp only [imperfectExample5x5, toMoves, toRect, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hR
  rcases hR with ⟨r, hr, rfl⟩
  rw [GenIntRect.mem_toFinset] at hmem
  have h0 := hmem 0
  have h1 := hmem 1
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mkGridRect_lower_zero, mkGridRect_lower_one, mkGridRect_upper_zero,
      mkGridRect_upper_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 <;> omega

/-- The `fig:example-game` (a) sequence is not a perfect packing of `5 × 5`. -/
theorem imperfectExample5x5_not_perfect :
    ¬ IsPerfectPacking 5 5 (toMoves imperfectExample5x5) := by
  intro ⟨_, hcov⟩
  apply imperfectExample5x5_uncovered
  rw [hcov, mem_gridBoxFinset_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- The `fig:example-game` (a) sequence cannot be extended by any valid turn-7 rectangle
on `5 × 5`. -/
theorem imperfectExample5x5_no_extension :
    ¬ ∃ R : GenIntRect 2,
      IsValidSequenceFrom 5 5 (Matrix.of fun _ _ ↦ false) 1
        (toMoves imperfectExample5x5 ++ [R]) := by
  rintro ⟨R, hval⟩
  have hfit_all : ∀ S ∈ toMoves imperfectExample5x5 ++ [R], rectFits 5 5 S := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    exact (hval i hi).2.1
  have hsub :
      usedAfter (Matrix.of fun (_ : Fin 5) (_ : Fin 5) ↦ false)
          (toMoves imperfectExample5x5 ++ [R]) ⊆
        gridBoxFinset 5 5 :=
    usedAfter_subset_gridBoxFinset _ _ hfit_all
  have hle :
      (usedAfter (Matrix.of fun (_ : Fin 5) (_ : Fin 5) ↦ false)
          (toMoves imperfectExample5x5 ++ [R])).card ≤
        25 := by
    simpa [card_gridBoxFinset] using Finset.card_le_card hsub
  have hcard :
      (usedAfter (Matrix.of fun (_ : Fin 5) (_ : Fin 5) ↦ false)
          (toMoves imperfectExample5x5 ++ [R])).card =
        24 + R.toFinset.card := by
    rw [card_usedAfter_of_valid hval, matrixUsedCells_false, Finset.card_empty, zero_add,
      sum_fin_getElem_eq_sum_map (toMoves imperfectExample5x5 ++ [R]) (fun S ↦ S.toFinset.card),
      List.map_append, List.sum_append]
    have hsum6 : ((toMoves imperfectExample5x5).map fun S ↦ S.toFinset.card).sum = 24 := by
      rw [map_card_toMoves_eq]
      · rfl
      · intro r hr
        simp only [imperfectExample5x5, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hsum6]
  have hlast := hval 6 (by simp [imperfectExample5x5])
  have hRget : (toMoves imperfectExample5x5 ++ [R])[6]'(by simp [imperfectExample5x5]) = R := by
    simp [imperfectExample5x5]
  rw [hRget] at hlast
  have hRcard : R.toFinset.card = 7 ∨ R.toFinset.card = 8 := hlast.2.2.1
  omega

/-- The 6-move `5 × 5` perfect PackIt! packing from `fig:example-game` (b). -/
def perfectExample5x5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 4, 2, 1), (2, 2, 1, 3), (0, 2, 2, 2), (3, 0, 1, 5), (4, 0, 1, 5), (0, 0, 3, 2)]

/-- `perfectExample5x5` is a perfect packing of the `5 × 5` grid. -/
theorem perfectExample5x5_isPerfectPacking :
    IsPerfectPacking 5 5 (toMoves perfectExample5x5) :=
  isPerfectPacking_of_checkRectPacking 5 5 perfectExample5x5 rfl

/-- The `5 × 5` grid admits a perfect packing (`fig:example-game` (b)). -/
theorem admitsPerfectPacking_five : AdmitsPerfectPacking 5 5 :=
  admitsPerfectPacking_of_checkRectPacking 5 5 perfectExample5x5 rfl

/-- The degenerate `0 × 0` grid admits the empty perfect packing. -/
theorem admitsPerfectPacking_zero : AdmitsPerfectPacking 0 0 :=
  admitsPerfectPacking_of_checkRectPacking 0 0 [] rfl

/-- The `1 × 1` grid admits a trivial 1-move perfect packing (`tab:sat-results`). -/
theorem admitsPerfectPacking_one : AdmitsPerfectPacking 1 1 :=
  admitsPerfectPacking_of_checkRectPacking 1 1 [(0, 0, 1, 1)] rfl

/-- The `2 × 2` grid admits a trivial 2-move perfect packing (`tab:sat-results`). -/
theorem admitsPerfectPacking_two : AdmitsPerfectPacking 2 2 :=
  admitsPerfectPacking_of_checkRectPacking 2 2 [(0, 0, 1, 2), (1, 0, 1, 2)] rfl

/-- The `3 × 3` grid admits a trivial 3-move perfect packing (`tab:sat-results`). -/
theorem admitsPerfectPacking_three : AdmitsPerfectPacking 3 3 :=
  admitsPerfectPacking_of_checkRectPacking 3 3
    [(0, 0, 1, 2), (0, 2, 3, 1), (1, 0, 2, 2)] rfl

/-- The `4 × 4` grid admits a trivial 5-move perfect packing (`tab:sat-results`). -/
theorem admitsPerfectPacking_four : AdmitsPerfectPacking 4 4 :=
  admitsPerfectPacking_of_checkRectPacking 4 4
    [(0, 0, 1, 1), (0, 1, 1, 2), (1, 0, 1, 3), (0, 3, 4, 1), (2, 0, 2, 3)] rfl

/-! ### Section 3: Appendix Perfect Packings (`n ∈ {24, 36, 50}`) -/

/-- Perfect PackIt! packing of the `24 × 24` grid (33 rectangles) from `fig:solved-24`. -/
def packing24 : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 18, 2, 1), (2, 17, 1, 3), (21, 16, 1, 4), (17, 13, 1, 5), (1, 21, 6, 1), (22, 16, 1, 7),
  (1, 6, 8, 1), (0, 5, 9, 1), (1, 10, 1, 10), (17, 0, 1, 11), (2, 10, 12, 1), (1, 7, 13, 1),
  (3, 17, 14, 1), (5, 18, 14, 1), (7, 21, 15, 1), (0, 6, 1, 16), (3, 19, 17, 1), (18, 0, 1, 18),
  (19, 0, 1, 19), (20, 0, 1, 20), (1, 20, 21, 1), (0, 22, 22, 1), (0, 23, 23, 1), (23, 0, 1, 24),
  (9, 2, 5, 5), (1, 8, 13, 2), (0, 2, 9, 3), (0, 0, 14, 2), (2, 15, 15, 2), (2, 13, 15, 2),
  (21, 0, 2, 16), (2, 11, 16, 2), (14, 0, 3, 11)
]

/-- `packing24` is a perfect packing of the `24 × 24` grid. -/
theorem packing24_isPerfectPacking : IsPerfectPacking 24 24 (toMoves packing24) :=
  isPerfectPacking_of_checkRectPacking 24 24 packing24 rfl

/-- The `24 × 24` grid admits a perfect packing (`fig:solved-24`). -/
theorem admitsPerfectPacking_twentyFour : AdmitsPerfectPacking 24 24 :=
  admitsPerfectPacking_of_checkRectPacking 24 24 packing24 rfl

/-- Perfect PackIt! packing of the `36 × 36` grid (50 rectangles) from `fig:solved-36`. -/
def packing36 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13, 26, 1, 2), (24, 23, 3, 1), (7, 5, 1, 4), (12, 5, 1, 5), (25, 32, 6, 1), (10, 5, 1, 7),
  (20, 9, 8, 1), (0, 26, 1, 9), (26, 0, 10, 1), (3, 3, 1, 11), (4, 28, 12, 1), (3, 2, 13, 1),
  (27, 10, 1, 14), (20, 8, 15, 1), (10, 12, 1, 16), (18, 7, 17, 1), (3, 14, 1, 18),
  (12, 10, 1, 18), (7, 9, 1, 19), (16, 2, 20, 1), (13, 5, 1, 21), (3, 32, 22, 1), (11, 5, 1, 23),
  (6, 4, 1, 24), (1, 0, 25, 1), (0, 0, 1, 26), (4, 31, 27, 1), (35, 7, 1, 28), (7, 4, 29, 1),
  (6, 3, 30, 1), (2, 2, 1, 31), (1, 2, 1, 32), (2, 33, 33, 1), (1, 34, 34, 1), (1, 1, 35, 1),
  (0, 35, 36, 1), (22, 10, 2, 19), (20, 10, 2, 19), (24, 10, 3, 13), (4, 29, 20, 2),
  (14, 7, 2, 21), (18, 8, 2, 21), (16, 7, 2, 22), (14, 5, 22, 2), (28, 9, 3, 15), (8, 5, 2, 23),
  (31, 9, 2, 24), (33, 9, 2, 24), (24, 24, 7, 7), (4, 3, 2, 25)
]

/-- `packing36` is a perfect packing of the `36 × 36` grid. -/
theorem packing36_isPerfectPacking : IsPerfectPacking 36 36 (toMoves packing36) :=
  isPerfectPacking_of_checkRectPacking 36 36 packing36 rfl

/-- The `36 × 36` grid admits a perfect packing (`fig:solved-36`). -/
theorem admitsPerfectPacking_thirtySix : AdmitsPerfectPacking 36 36 :=
  admitsPerfectPacking_of_checkRectPacking 36 36 packing36 rfl

/-- Perfect PackIt! packing of the `50 × 50` grid (70 rectangles) from `fig:solved-50`. -/
def packing50 : List (ℕ × ℕ × ℕ × ℕ) := [
  (17, 41, 2, 1), (19, 41, 3, 1), (11, 9, 1, 4), (33, 3, 1, 5), (34, 48, 6, 1), (29, 14, 7, 1),
  (0, 42, 1, 8), (27, 37, 1, 9), (12, 42, 10, 1), (41, 38, 1, 11), (46, 37, 1, 12),
  (41, 26, 1, 12), (47, 37, 1, 13), (41, 12, 1, 14), (4, 2, 1, 15), (3, 1, 1, 16), (7, 43, 17, 1),
  (5, 2, 1, 18), (29, 28, 1, 19), (20, 13, 20, 1), (33, 28, 1, 21), (2, 44, 22, 1),
  (27, 14, 1, 23), (5, 20, 1, 24), (16, 12, 25, 1), (1, 45, 26, 1), (1, 46, 27, 1),
  (19, 13, 1, 28), (16, 13, 1, 29), (11, 13, 1, 30), (26, 14, 1, 31), (12, 9, 32, 1),
  (28, 14, 1, 33), (10, 9, 1, 34), (10, 8, 35, 1), (40, 13, 1, 36), (42, 12, 1, 37),
  (7, 2, 38, 1), (43, 10, 1, 39), (44, 9, 1, 40), (0, 1, 1, 41), (6, 2, 1, 42), (2, 1, 1, 43),
  (1, 1, 1, 44), (4, 1, 45, 1), (1, 49, 46, 1), (45, 2, 1, 47), (48, 2, 1, 48), (0, 0, 49, 1),
  (49, 0, 1, 50), (7, 5, 3, 17), (7, 3, 26, 2), (3, 17, 2, 27), (20, 14, 2, 27), (34, 3, 11, 5),
  (17, 13, 2, 28), (30, 28, 3, 19), (22, 14, 2, 29), (14, 12, 2, 30), (12, 12, 2, 30),
  (24, 14, 2, 31), (12, 10, 31, 2), (7, 22, 3, 21), (1, 47, 32, 2), (29, 15, 5, 13),
  (34, 15, 2, 33), (38, 14, 2, 34), (36, 14, 2, 34), (10, 5, 23, 3), (46, 2, 2, 35)
]

/-- `packing50` is a perfect packing of the `50 × 50` grid. -/
theorem packing50_isPerfectPacking : IsPerfectPacking 50 50 (toMoves packing50) :=
  isPerfectPacking_of_checkRectPacking 50 50 packing50 rfl

/-- The `50 × 50` grid admits a perfect packing (`fig:solved-50`). -/
theorem admitsPerfectPacking_fifty : AdmitsPerfectPacking 50 50 :=
  admitsPerfectPacking_of_checkRectPacking 50 50 packing50 rfl

/-! ### Section 4: Small Two-Player Game Witnesses -/

/-- On the `1 × 1` grid, the first player wins two-player PackIt! by placing `1 × 1` on turn `1`. -/
theorem twoPlayerFirstWins_one : TwoPlayerFirstWins 1 1 := by
  rw [twoPlayerFirstWins_def, firstPlayerWinsFrom_iff]
  refine ⟨le_rfl, mkGridRect 0 0 1 1 le_rfl le_rfl, ?_, Or.inl (by simp),
    Finset.disjoint_empty_right _, ?_⟩
  · rw [rectFits_mkGridRect_iff]; omega
  · rw [firstPlayerWinsFrom_iff]
    rintro ⟨_, S, hSfit, hScard, _⟩
    have hside := sideCard_le_of_rectFits hSfit
    have harea : S.toFinset.card = S.sideCard 0 * S.sideCard 1 := by
      rw [GenIntRect.card_toFinset, Fin.prod_univ_two]
    have hle1 : S.toFinset.card ≤ 1 := by
      rw [harea]
      have hmul := Nat.mul_le_mul hside.1 hside.2
      omega
    omega

/-- On the empty `0 × 0` grid, the first player has no legal turn-1 move and therefore loses. -/
theorem not_twoPlayerFirstWins_zero : ¬ TwoPlayerFirstWins 0 0 := by
  rw [twoPlayerFirstWins_def, firstPlayerWinsFrom_iff]
  rintro ⟨_, R, hRfit, _⟩
  obtain ⟨x, hxR⟩ := R.nonempty_toFinset
  have hx0 := mem_gridBoxFinset_iff.mp (hRfit hxR)
  omega

/-- Non-vacuity and non-triviality of `TwoPlayerFirstWins`: true on `1 × 1` and false on `0 × 0`. -/
theorem twoPlayerFirstWins_one_and_not_zero :
    TwoPlayerFirstWins 1 1 ∧ ¬ TwoPlayerFirstWins 0 0 :=
  ⟨twoPlayerFirstWins_one, not_twoPlayerFirstWins_zero⟩

end Papers.arxiv_2403_12195
