module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard J. Nowakowski, Ethan J. Saunders,
   "Mis\`ere Cricket Pitch", arXiv:2411.17518, https://arxiv.org/abs/2411.17518. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17518.OneSideAndOddTails
public import Mathlib.Data.ENat.Basic

import Mathlib.Data.List.FinRange

/-!
# Second-Pitch Cricket Pitch Classification and Basic Strategy

This module formalizes Section 2.1, Section 4, and the §1.1 challenge example of
"Misère Cricket Pitch" (`arXiv:2411.17518`), proved under standard Lean axioms:

1. **Candidate indices and values (`IsMinOddIndex`, `minOddPos`, `minOddVal`)**: formalizes the
   rightmost/outermost minimal odd index `m(γ)` and its value `M(γ)` in `ℕ∞`, together with
   characterization lemmas and worked examples.
2. **Basic strategy (`CricketPitch.leftBasicMove`, `CricketPitch.rightBasicMove`)**: formalizes
   Left's and Right's basic rolling moves targeting `m(α)` and `m(β)`.
3. **Second-pitch theorem (`second_pitch`)**: proves the main classification for nonempty reduced
   positions `(N, N)` into `L`, `R`, `N`, and `P`, via strong induction on `bumpSum`.
4. **Section 4 comments and §1.1 challenge examples**: verifies the concrete worked positions from
   Sections 1.1 and 4.
-/

public section

namespace Papers.arxiv_2411_17518

/-! ### 1. Candidate indices `m(γ)` and minimal odd values `M(γ)` -/

/-- A 0-based index `i` of `γ` is a minimal-odd candidate if `γ[i]` is odd and `γ[i] ≤ γ[j]` for
every index `j < i` closer to the roller. -/
def IsMinOddIndex (γ : List ℕ+) (i : Fin γ.length) : Prop :=
  Odd γ[i].val ∧ ∀ j : Fin γ.length, j < i → γ[i] ≤ γ[j]

/-- Definitional unfolding of `IsMinOddIndex`. -/
theorem isMinOddIndex_def (γ : List ℕ+) (i : Fin γ.length) :
    IsMinOddIndex γ i = (Odd γ[i].val ∧ ∀ j : Fin γ.length, j < i → γ[i] ≤ γ[j]) := by rfl

/-- Characterization of `IsMinOddIndex`. -/
theorem isMinOddIndex_iff {γ : List ℕ+} {i : Fin γ.length} :
    IsMinOddIndex γ i ↔ Odd γ[i].val ∧ ∀ j : Fin γ.length, j < i → γ[i] ≤ γ[j] := by rfl

/-- Decidability of `IsMinOddIndex`. -/
instance instDecidableIsMinOddIndex (γ : List ℕ+) (i : Fin γ.length) :
    Decidable (IsMinOddIndex γ i) :=
  let _ : Decidable (Odd γ[i].val) := decidable_of_iff (γ[i].val % 2 = 1) Nat.odd_iff.symm
  decidable_of_iff (Odd γ[i].val ∧ ∀ j : Fin γ.length, j < i → γ[i] ≤ γ[j])
    isMinOddIndex_iff.symm

/-- The 1-based position `m(γ) ∈ ℕ∞` of the largest minimal-odd candidate index in `γ`, or `⊤` if
no candidate exists. -/
def minOddPos (γ : List ℕ+) : ℕ∞ :=
  match (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
  | none => ⊤
  | some i => ((i.1 + 1 : ℕ) : ℕ∞)

/-- The bump value `M(γ) ∈ ℕ∞` at the largest minimal-odd candidate `m(γ)`, or `⊤` if no
candidate exists. -/
def minOddVal (γ : List ℕ+) : ℕ∞ :=
  match (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
  | none => ⊤
  | some i => (γ[i].val : ℕ∞)

/-- Definitional unfolding of `minOddPos`. -/
theorem minOddPos_def (γ : List ℕ+) :
    minOddPos γ =
      match (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
      | none => ⊤
      | some i => ((i.1 + 1 : ℕ) : ℕ∞) := by rfl

/-- Definitional unfolding of `minOddVal`. -/
theorem minOddVal_def (γ : List ℕ+) :
    minOddVal γ =
      match (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
      | none => ⊤
      | some i => (γ[i].val : ℕ∞) := by rfl

private theorem find_reverse_finRange_eq_none_iff (γ : List ℕ+) :
    (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) = none ↔
      ∀ i : Fin γ.length, ¬ IsMinOddIndex γ i := by
  rw [List.find?_eq_none]
  constructor
  · intro h i
    have hi : i ∈ (List.finRange γ.length).reverse :=
      List.mem_reverse.mpr (List.mem_finRange i)
    simpa using h i hi
  · intro h i _
    simpa using h i

private theorem getElem_reverse_finRange {n k : ℕ} (hk : k < (List.finRange n).reverse.length) :
    ((List.finRange n).reverse[k]).1 = n - 1 - k := by
  rw [List.getElem_reverse]
  simp only [List.length_finRange] at hk ⊢
  rw [List.getElem_finRange]
  simp

private theorem find_reverse_finRange_eq_some_iff (γ : List ℕ+) (i : Fin γ.length) :
    (List.finRange γ.length).reverse.find? (fun j ↦ decide (IsMinOddIndex γ j)) = some i ↔
      IsMinOddIndex γ i ∧ ∀ j : Fin γ.length, IsMinOddIndex γ j → j ≤ i := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hdec, k, hk, hget, hprev⟩
    have hi : IsMinOddIndex γ i := by simpa using hdec
    refine ⟨hi, fun j hj ↦ ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hk' : γ.length - 1 - j.1 < (List.finRange γ.length).reverse.length := by
      simp only [List.length_reverse, List.length_finRange]
      omega
    have hki : i.1 = γ.length - 1 - k := by
      rw [← hget]
      exact getElem_reverse_finRange hk
    have hk'k : γ.length - 1 - j.1 < k := by omega
    have hget' : (List.finRange γ.length).reverse[γ.length - 1 - j.1] = j := by
      ext
      rw [getElem_reverse_finRange hk']
      omega
    have hfalse := hprev (γ.length - 1 - j.1) hk'k
    rw [hget'] at hfalse
    simp [hj] at hfalse
  · rintro ⟨hi, hmax⟩
    refine ⟨by simp [hi], γ.length - 1 - i.1, ?_, ?_, fun k' hk' ↦ ?_⟩
    · simp only [List.length_reverse, List.length_finRange]
      omega
    · ext
      have hk : γ.length - 1 - i.1 < (List.finRange γ.length).reverse.length := by
        simp only [List.length_reverse, List.length_finRange]
        omega
      rw [getElem_reverse_finRange hk]
      omega
    · have hk'_len : k' < (List.finRange γ.length).reverse.length := by
        simp only [List.length_reverse, List.length_finRange] at hk' ⊢
        omega
      set j : Fin γ.length := (List.finRange γ.length).reverse[k']
      have hj_val : j.1 = γ.length - 1 - k' := getElem_reverse_finRange hk'_len
      have hj_gt : i < j := by
        change i.1 < j.1
        rw [hj_val]
        omega
      have hj_not : ¬ IsMinOddIndex γ j := fun hj ↦ absurd (hmax j hj) (not_le_of_gt hj_gt)
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hj_not

/-- `minOddPos γ = ⊤` iff `γ` has no minimal-odd candidate index. -/
theorem minOddPos_eq_top_iff {γ : List ℕ+} :
    minOddPos γ = ⊤ ↔ ∀ i : Fin γ.length, ¬ IsMinOddIndex γ i := by
  rw [minOddPos_def, ← find_reverse_finRange_eq_none_iff]
  cases (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
  | none => simp
  | some i => simp

/-- `minOddVal γ = ⊤` iff `γ` has no minimal-odd candidate index. -/
theorem minOddVal_eq_top_iff {γ : List ℕ+} :
    minOddVal γ = ⊤ ↔ ∀ i : Fin γ.length, ¬ IsMinOddIndex γ i := by
  rw [minOddVal_def, ← find_reverse_finRange_eq_none_iff]
  cases (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
  | none => simp
  | some i => simp

/-- `minOddPos γ = ⊤` iff `minOddVal γ = ⊤`. -/
theorem minOddPos_eq_top_iff_minOddVal_eq_top {γ : List ℕ+} :
    minOddPos γ = ⊤ ↔ minOddVal γ = ⊤ := by
  rw [minOddPos_eq_top_iff, minOddVal_eq_top_iff]

/-- `minOddPos γ < ⊤` iff `minOddVal γ < ⊤`. -/
theorem minOddPos_lt_top_iff_minOddVal_lt_top {γ : List ℕ+} :
    minOddPos γ < ⊤ ↔ minOddVal γ < ⊤ := by
  simp only [lt_top_iff_ne_top, ne_eq, minOddPos_eq_top_iff_minOddVal_eq_top]

/-- Characterization of `minOddPos γ = ((i.1 + 1 : ℕ) : ℕ∞)` as `i` being the largest
minimal-odd candidate in `γ`. -/
theorem minOddPos_eq_coe_iff {γ : List ℕ+} {i : Fin γ.length} :
    minOddPos γ = ((i.1 + 1 : ℕ) : ℕ∞) ↔
      IsMinOddIndex γ i ∧ ∀ j : Fin γ.length, IsMinOddIndex γ j → j ≤ i := by
  rw [minOddPos_def, ← find_reverse_finRange_eq_some_iff]
  cases h : (List.finRange γ.length).reverse.find? (fun j ↦ decide (IsMinOddIndex γ j)) with
  | none =>
    simp
  | some j =>
    simp only [Option.some.injEq, ENat.natCast_inj]
    constructor
    · intro hji
      have hjeq : j = i := Fin.ext (by omega)
      subst hjeq
      rfl
    · intro hji
      subst hji
      rfl

/-- If `minOddPos γ = ((i.1 + 1 : ℕ) : ℕ∞)`, then `minOddVal γ = (γ[i].val : ℕ∞)`. -/
theorem minOddVal_eq_of_minOddPos_eq {γ : List ℕ+} {i : Fin γ.length}
    (hpos : minOddPos γ = ((i.1 + 1 : ℕ) : ℕ∞)) : minOddVal γ = (γ[i].val : ℕ∞) := by
  have hfind := (find_reverse_finRange_eq_some_iff γ i).mpr (minOddPos_eq_coe_iff.mp hpos)
  rw [minOddVal_def, hfind]

/-- If `minOddPos γ < ⊤`, there exists a largest minimal-odd candidate realizing `minOddPos` and
`minOddVal`. -/
theorem exists_isMinOddIndex_of_minOddPos_lt_top {γ : List ℕ+} (hlt : minOddPos γ < ⊤) :
    ∃ i : Fin γ.length,
      IsMinOddIndex γ i ∧ (∀ j : Fin γ.length, IsMinOddIndex γ j → j ≤ i) ∧
        minOddPos γ = ((i.1 + 1 : ℕ) : ℕ∞) ∧ minOddVal γ = (γ[i].val : ℕ∞) := by
  have hne : (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) ≠
      none := by
    intro hnone
    have htop : minOddPos γ = ⊤ := by
      rw [minOddPos_def, hnone]
    exact hlt.ne htop
  cases hfind : (List.finRange γ.length).reverse.find? (fun i ↦ decide (IsMinOddIndex γ i)) with
  | none => exact (hne hfind).elim
  | some i =>
    obtain ⟨hi, hmax⟩ := (find_reverse_finRange_eq_some_iff γ i).mp hfind
    exact ⟨i, hi, hmax, by rw [minOddPos_def, hfind], by rw [minOddVal_def, hfind]⟩

/-- If `minOddVal γ < ⊤`, there exists a largest minimal-odd candidate realizing `minOddPos` and
`minOddVal`. -/
theorem exists_isMinOddIndex_of_minOddVal_lt_top {γ : List ℕ+} (hlt : minOddVal γ < ⊤) :
    ∃ i : Fin γ.length,
      IsMinOddIndex γ i ∧ (∀ j : Fin γ.length, IsMinOddIndex γ j → j ≤ i) ∧
        minOddPos γ = ((i.1 + 1 : ℕ) : ℕ∞) ∧ minOddVal γ = (γ[i].val : ℕ∞) :=
  exists_isMinOddIndex_of_minOddPos_lt_top (minOddPos_lt_top_iff_minOddVal_lt_top.mpr hlt)

/-- `minOddVal γ` is bounded above by the value at any minimal-odd candidate index. -/
theorem minOddVal_le_of_isMinOddIndex {γ : List ℕ+} {i : Fin γ.length}
    (hi : IsMinOddIndex γ i) : minOddVal γ ≤ (γ[i].val : ℕ∞) := by
  have hlt : minOddVal γ < ⊤ := by
    rw [lt_top_iff_ne_top, ne_eq, minOddVal_eq_top_iff]
    push Not
    exact ⟨i, hi⟩
  obtain ⟨m, hm, hmax, _, hval⟩ := exists_isMinOddIndex_of_minOddVal_lt_top hlt
  rw [hval, ENat.natCast_le_natCast]
  rcases eq_or_lt_of_le (hmax i hi) with rfl | hlt_idx
  · exact le_rfl
  · exact hm.2 i hlt_idx

/-- If every minimal-odd candidate of `γ` has value at least `v`, then `(v : ℕ∞) ≤ minOddVal γ`. -/
theorem le_minOddVal_of_forall {γ : List ℕ+} {v : ℕ}
    (hv : ∀ i : Fin γ.length, IsMinOddIndex γ i → v ≤ γ[i].val) :
    (v : ℕ∞) ≤ minOddVal γ := by
  by_cases htop : minOddVal γ = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨i, hi, _, _, hval⟩ :=
      exists_isMinOddIndex_of_minOddVal_lt_top (lt_top_iff_ne_top.mpr htop)
    rw [hval, ENat.natCast_le_natCast]
    exact hv i hi

/-- Every `minOddVal γ` is at least `1`. -/
theorem one_le_minOddVal (γ : List ℕ+) : (1 : ℕ∞) ≤ minOddVal γ :=
  le_minOddVal_of_forall fun i _ ↦ γ[i].pos

/-- Every finite value `minOddVal γ = (v : ℕ∞)` is odd. -/
theorem odd_of_minOddVal_eq {γ : List ℕ+} {v : ℕ} (hv : minOddVal γ = (v : ℕ∞)) : Odd v := by
  have hlt : minOddVal γ < ⊤ := by
    rw [hv]
    exact ENat.natCast_lt_top v
  obtain ⟨i, hi, _, _, hval⟩ := exists_isMinOddIndex_of_minOddVal_lt_top hlt
  rw [hval, ENat.natCast_inj] at hv
  exact hv ▸ hi.1

/-- On a reduced sequence, any minimal-odd candidate index cannot be the last index. -/
theorem succ_lt_length_of_isMinOddIndex_of_seqIsReduced {γ : List ℕ+}
    (hred : SeqIsReduced γ) {i : Fin γ.length} (hi : IsMinOddIndex γ i) :
    i.1 + 1 < γ.length := by
  by_contra hge
  have hlast_idx : i.1 = γ.length - 1 := by omega
  have hne : γ ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)
  have heven : Even (γ.getLast hne).val := (seqIsReduced_iff.mp hred) hne
  have hget : γ.getLast hne = γ[i] := by
    rw [List.getLast_eq_getElem]
    congr 1
    exact hlast_idx.symm
  rw [hget] at heven
  exact (Nat.not_even_iff_odd.mpr hi.1) heven

/-- On a reduced sequence with `minOddPos γ < ⊤`, we have `minOddPos γ < (γ.length : ℕ∞)`. -/
theorem minOddPos_lt_length_of_seqIsReduced {γ : List ℕ+}
    (hred : SeqIsReduced γ) (hlt : minOddPos γ < ⊤) : minOddPos γ < (γ.length : ℕ∞) := by
  obtain ⟨i, hi, _, hpos, _⟩ := exists_isMinOddIndex_of_minOddPos_lt_top hlt
  rw [hpos, ENat.natCast_lt_natCast]
  exact succ_lt_length_of_isMinOddIndex_of_seqIsReduced hred hi

/-- If `(1 : ℕ∞) < minOddVal γ`, then every bump in `γ` has height at least `2`. -/
theorem two_le_of_lt_minOddVal {γ : List ℕ+} (hlt : (1 : ℕ∞) < minOddVal γ) :
    ∀ x ∈ γ, 2 ≤ x.val := by
  intro x hx
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hx
  by_contra hlt2
  have h1 : γ[i].val = 1 := by
    have := γ[i].pos
    omega
  let idx : Fin γ.length := ⟨i, hi_lt⟩
  have hcand : IsMinOddIndex γ idx := by
    refine ⟨by simp [idx, h1], fun j _ ↦ ?_⟩
    change γ[idx].val ≤ γ[j].val
    rw [show γ[idx].val = 1 from h1]
    exact γ[j].pos
  have hle := minOddVal_le_of_isMinOddIndex hcand
  have hval1 : (γ[idx].val : ℕ∞) = 1 := by
    change ((γ[i].val : ℕ) : ℕ∞) = 1
    rw [h1]
    exact ENat.natCast_one
  rw [hval1] at hle
  exact not_lt_of_ge hle hlt

/-- If `minOddVal γ = ⊤`, then every bump in `γ` has height at least `2`. -/
theorem two_le_of_minOddVal_eq_top {γ : List ℕ+} (htop : minOddVal γ = ⊤) :
    ∀ x ∈ γ, 2 ≤ x.val :=
  two_le_of_lt_minOddVal (htop ▸ ENat.one_lt_top)

/-- If `minOddVal α = ⊤` and `α[i]` is odd, then there is an even entry `α[p] < α[i]` closer to
the roller (`p < i`). -/
theorem exists_even_lt_of_minOddVal_eq_top {α : List ℕ+} (htop : minOddVal α = ⊤)
    {i : Fin α.length} (hodd : Odd α[i].val) :
    ∃ p : Fin α.length, p < i ∧ Even α[p].val ∧ α[p] < α[i] := by
  induction hn : i.1 using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    have hnot : ¬ IsMinOddIndex α i := (minOddVal_eq_top_iff.mp htop) i
    rw [isMinOddIndex_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj_lt, hj_val⟩ := hnot hodd
    by_cases hj_even : Even α[j].val
    · exact ⟨j, hj_lt, hj_even, hj_val⟩
    · have hj_odd : Odd α[j].val := Nat.not_even_iff_odd.mp hj_even
      have hjn : j.1 < n := by
        rw [← hn]
        exact hj_lt
      obtain ⟨p, hp_lt, hp_even, hp_val⟩ := ih j.1 hjn hj_odd rfl
      exact ⟨p, hp_lt.trans hj_lt, hp_even, hp_val.trans hj_val⟩

/-- Minimal-odd evaluation on `1,2,1,5,3 ⊙ 5,3,2,3`: `m(α) = 5`, `M(α) = 1`, `m(β) = 2`, and
`M(β) = 3`. -/
theorem minOdd_example_one :
    let G : CricketPitch := ⟨[3, 5, 1, 2, 1], [5, 3, 2, 3]⟩
    minOddPos G.left = 5 ∧ minOddVal G.left = 1 ∧
      minOddPos G.right = 2 ∧ minOddVal G.right = 3 := by
  decide

/-- Minimal-odd evaluation on `2,3,1,2 ⊙ 2,3`: `m(α) = 2`, `M(α) = 1`, and
`m(β) = M(β) = ⊤`. -/
theorem minOdd_example_two :
    let G : CricketPitch := ⟨[2, 1, 3, 2], [2, 3]⟩
    minOddPos G.left = 2 ∧ minOddVal G.left = 1 ∧
      minOddPos G.right = ⊤ ∧ minOddVal G.right = ⊤ := by
  decide

/-! ### 2. Basic strategy for Left and Right -/

namespace CricketPitch

/-- Number of left bumps rolled over by Left's basic strategy: `m(α)` when `M(α) > 1`, `m(α) + 1`
when `M(α) = 1`, and `0` when `m(α) = ⊤`. -/
def leftBasicSteps (G : CricketPitch) : ℕ :=
  match (List.finRange G.left.length).reverse.find? (fun i ↦ decide (IsMinOddIndex G.left i)) with
  | none => 0
  | some i => if G.left[i].val = 1 then i.1 + 2 else i.1 + 1

/-- Definitional unfolding of `CricketPitch.leftBasicSteps`. -/
theorem leftBasicSteps_def (G : CricketPitch) :
    G.leftBasicSteps =
      match (List.finRange G.left.length).reverse.find?
        (fun i ↦ decide (IsMinOddIndex G.left i)) with
      | none => 0
      | some i => if G.left[i].val = 1 then i.1 + 2 else i.1 + 1 := by rfl

/-- Left's basic strategy move, rolling left by `leftBasicSteps G` bumps. -/
def leftBasicMove (G : CricketPitch) : CricketPitch :=
  G.rollLeft G.leftBasicSteps

/-- Definitional unfolding of `CricketPitch.leftBasicMove`. -/
theorem leftBasicMove_def (G : CricketPitch) :
    G.leftBasicMove = G.rollLeft G.leftBasicSteps := by rfl

/-- Number of right bumps rolled over by Right's basic strategy. -/
def rightBasicSteps (G : CricketPitch) : ℕ :=
  G.swap.leftBasicSteps

/-- Definitional unfolding of `CricketPitch.rightBasicSteps`. -/
theorem rightBasicSteps_def (G : CricketPitch) :
    G.rightBasicSteps = G.swap.leftBasicSteps := by rfl

/-- Right's basic strategy move, rolling right by `rightBasicSteps G` bumps. -/
def rightBasicMove (G : CricketPitch) : CricketPitch :=
  G.rollRight G.rightBasicSteps

/-- Definitional unfolding of `CricketPitch.rightBasicMove`. -/
theorem rightBasicMove_def (G : CricketPitch) :
    G.rightBasicMove = G.rollRight G.rightBasicSteps := by rfl

/-- Swapping commutes with the basic strategy moves. -/
theorem rightBasicMove_eq_swap_leftBasicMove (G : CricketPitch) :
    G.rightBasicMove = G.swap.leftBasicMove.swap := by
  rw [rightBasicMove_def, rightBasicSteps_def, leftBasicMove_def, rollRight_def]

/-- Characterization of `leftBasicSteps` when `i` is the largest minimal-odd index of `G.left`. -/
theorem leftBasicSteps_eq_of_minOddPos_eq {G : CricketPitch} {i : Fin G.left.length}
    (hpos : minOddPos G.left = ((i.1 + 1 : ℕ) : ℕ∞)) :
    G.leftBasicSteps = if G.left[i].val = 1 then i.1 + 2 else i.1 + 1 := by
  have hfind := (find_reverse_finRange_eq_some_iff G.left i).mpr (minOddPos_eq_coe_iff.mp hpos)
  rw [leftBasicSteps_def, hfind]

/-- When `G.left` is reduced and `minOddVal G.left < ⊤`, Left's basic move rolls over between `1`
and `G.left.length` bumps. -/
theorem leftBasicSteps_bounds {G : CricketPitch} (hred : SeqIsReduced G.left)
    (hlt : minOddVal G.left < ⊤) :
    1 ≤ G.leftBasicSteps ∧ G.leftBasicSteps ≤ G.left.length := by
  obtain ⟨i, hi, _, hpos, _⟩ := exists_isMinOddIndex_of_minOddVal_lt_top hlt
  rw [leftBasicSteps_eq_of_minOddPos_eq hpos]
  have hsucc : i.1 + 1 < G.left.length :=
    succ_lt_length_of_isMinOddIndex_of_seqIsReduced hred hi
  split_ifs <;> omega

end CricketPitch

/-! ### 3. Second-pitch classification -/

private theorem seqIsReduced_append_of_ne_nil {a b : List ℕ+} (hb : b ≠ [])
    (hred : SeqIsReduced b) : SeqIsReduced (a ++ b) := by
  rw [seqIsReduced_iff]
  intro hab
  rw [List.getLast_append_of_ne_nil hab hb]
  exact (seqIsReduced_iff.mp hred) hb

private theorem exists_min_fin {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) :
    ∃ p : Fin n, ∀ q : Fin n, f p ≤ f q := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, Nat.zero_lt_one⟩, fun q ↦ ?_⟩
      have hq : q = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hq]
    | succ k =>
      obtain ⟨p, hp⟩ := ih (Nat.succ_pos k) (fun q ↦ f q.castSucc)
      by_cases hle : f p.castSucc ≤ f (Fin.last (k + 1))
      · refine ⟨p.castSucc, fun q ↦ ?_⟩
        refine Fin.lastCases hle (fun q' ↦ hp q') q
      · refine ⟨Fin.last (k + 1), fun q ↦ ?_⟩
        refine Fin.lastCases le_rfl (fun q' ↦ ?_) q
        have hlt := Nat.lt_of_not_ge hle
        exact le_trans (Nat.le_of_lt hlt) (hp q')

private theorem odd_add_two_le_of_lt {a b : ℕ} (ha : Odd a) (hb : Odd b) (hlt : a < b) :
    a + 2 ≤ b := by
  rw [Nat.odd_iff] at ha hb
  omega

private theorem cleanList_rev_sub_one_spec {l : List ℕ+} (h2 : ∀ x ∈ l, 2 ≤ x.val) :
    let d := cleanList (l.reverse.map fun x ↦ x.val - 1)
    d.length = l.length ∧
      ∀ (k : ℕ) (hk : k < d.length) (hk' : l.length - 1 - k < l.length),
        d[k].val = l[l.length - 1 - k].val - 1 := by
  have hpos : ∀ y ∈ l.reverse.map (fun x : ℕ+ ↦ x.val - 1), 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx2 := h2 x (List.mem_reverse.mp hx)
    omega
  have hmap : (cleanList (l.reverse.map fun x ↦ x.val - 1)).map (·.val) =
      l.reverse.map (fun x ↦ x.val - 1) := cleanList_of_forall_pos hpos
  have hlen : (cleanList (l.reverse.map fun x ↦ x.val - 1)).length = l.length := by
    have h1 := congrArg List.length hmap
    simp only [List.length_map, List.length_reverse] at h1
    exact h1
  refine ⟨hlen, fun k hk hk' ↦ ?_⟩
  have hget : ((cleanList (l.reverse.map fun x ↦ x.val - 1)).map (·.val))[k]'(by
      rw [List.length_map]; exact hk) =
      (l.reverse.map (fun x : ℕ+ ↦ x.val - 1))[k]'(by
        rw [List.length_map, List.length_reverse]; omega) := by
    simp only [hmap]
  rw [List.getElem_map, List.getElem_map, List.getElem_reverse] at hget
  exact hget

private theorem minOddVal_roll_prefix_le_drop {β tail : List ℕ+} {r w : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ β.length) (hβ2 : ∀ x ∈ β, 2 ≤ x.val)
    (hw_β : ((w + 2 : ℕ) : ℕ∞) ≤ minOddVal β)
    (htail : minOddVal tail ≤ (w : ℕ∞)) :
    let d := cleanList ((β.take r).reverse.map fun x ↦ x.val - 1)
    minOddVal (d ++ tail) < ⊤ ∧ minOddVal (d ++ tail) ≤ minOddVal (β.drop r) := by
  dsimp only
  set d : List ℕ+ := cleanList ((β.take r).reverse.map fun x ↦ x.val - 1)
  have htake2 : ∀ x ∈ β.take r, 2 ≤ x.val := fun x hx ↦ hβ2 x (List.mem_of_mem_take hx)
  obtain ⟨hd_len, hd_get⟩ := cleanList_rev_sub_one_spec htake2
  have htake_len : (β.take r).length = r := List.length_take_of_le hr2
  have hd_len' : d.length = r := hd_len.trans htake_len
  have hd_val : ∀ (k : ℕ) (hk : k < d.length) (hk' : r - 1 - k < β.length),
      d[k].val = β[r - 1 - k].val - 1 := by
    intro k hk hk'
    have hk_take : (β.take r).length - 1 - k < (β.take r).length := by omega
    have h1 := hd_get k hk hk_take
    rw [List.getElem_take] at h1
    change d[k].val = (β[(β.take r).length - 1 - k]'_).val - 1 at h1
    have hidx : (β.take r).length - 1 - k = r - 1 - k := by omega
    rw [h1]
    simp only [hidx]
  obtain ⟨p, hp⟩ :=
    exists_min_fin hr1 (fun q : Fin r ↦ (β[q.1]'(Nat.lt_of_lt_of_le q.isLt hr2)).val)
  set m : ℕ := (β[p.1]'(Nat.lt_of_lt_of_le p.isLt hr2)).val
  have hm_le : ∀ (j : ℕ) (hj : j < r), m ≤ (β[j]'(Nat.lt_of_lt_of_le hj hr2)).val :=
    fun j hj ↦ hp ⟨j, hj⟩
  have hm2 : 2 ≤ m := hβ2 _ (List.getElem_mem _)
  have hcand_drop : ∀ u : Fin (β.drop r).length, IsMinOddIndex (β.drop r) u →
      m < (β.drop r)[u].val ∨ w + 2 ≤ (β.drop r)[u].val := by
    intro u hu
    by_cases hxm : (β.drop r)[u].val ≤ m
    · refine Or.inr ?_
      have hidx_lt : r + u.1 < β.length := by
        have hu_lt : u.1 < β.length - r := by simpa [List.length_drop] using u.isLt
        omega
      let idx : Fin β.length := ⟨r + u.1, hidx_lt⟩
      have hget_u : (β.drop r)[u] = β[idx] := by
        change (β.drop r)[u.1] = β[r + u.1]
        exact List.getElem_drop
      have hcand_β : IsMinOddIndex β idx := by
        refine ⟨hget_u ▸ hu.1, fun j hj ↦ ?_⟩
        by_cases hjr : j.1 < r
        · change β[idx].val ≤ β[j].val
          rw [← hget_u]
          exact le_trans hxm (hm_le j.1 hjr)
        · have hj' : j.1 - r < (β.drop r).length := by
            rw [List.length_drop]; omega
          have hlt' : (⟨j.1 - r, hj'⟩ : Fin (β.drop r).length) < u := by
            change j.1 - r < u.1
            have : j.1 < r + u.1 := hj
            omega
          have hle' := hu.2 ⟨j.1 - r, hj'⟩ hlt'
          change (β.drop r)[u.1] ≤ (β.drop r)[j.1 - r] at hle'
          rw [List.getElem_drop, List.getElem_drop] at hle'
          have hadd : r + (j.1 - r) = j.1 := by omega
          simpa [idx, hadd] using hle'
      have hle_val := hw_β.trans (minOddVal_le_of_isMinOddIndex hcand_β)
      rw [ENat.natCast_le_natCast] at hle_val
      rw [hget_u]
      exact hle_val
    · exact Or.inl (Nat.lt_of_not_ge hxm)
  by_cases hmw : w + 1 ≤ m
  · have htail_lt : minOddVal tail < ⊤ := lt_of_le_of_lt htail (ENat.natCast_lt_top w)
    obtain ⟨k, hk, _, _, hk_val⟩ := exists_isMinOddIndex_of_minOddVal_lt_top htail_lt
    have hk_le_w : tail[k].val ≤ w := by
      rw [hk_val, ENat.natCast_le_natCast] at htail
      exact htail
    let idx : Fin (d ++ tail).length := ⟨d.length + k.1, by rw [List.length_append]; omega⟩
    have hget_idx : (d ++ tail)[idx] = tail[k] := by
      change (d ++ tail)[d.length + k.1] = tail[k]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    have hcand : IsMinOddIndex (d ++ tail) idx := by
      refine ⟨hget_idx ▸ hk.1, fun j hj ↦ ?_⟩
      change (d ++ tail)[idx].val ≤ ((d ++ tail)[j.1]'j.isLt).val
      rw [hget_idx]
      by_cases hjd : j.1 < d.length
      · rw [List.getElem_append_left hjd]
        have hlt_β : r - 1 - j.1 < β.length := by omega
        have hlt_r : r - 1 - j.1 < r := by omega
        rw [hd_val j.1 hjd hlt_β]
        have hmj := hm_le (r - 1 - j.1) hlt_r
        omega
      · rw [List.getElem_append_right (Nat.le_of_not_lt hjd)]
        have hj' : j.1 - d.length < tail.length := by
          have hj_lt : j.1 < d.length + tail.length := by simpa [List.length_append] using j.isLt
          omega
        have hlt' : (⟨j.1 - d.length, hj'⟩ : Fin tail.length) < k := by
          change j.1 - d.length < k.1
          have : j.1 < d.length + k.1 := hj
          omega
        exact hk.2 ⟨j.1 - d.length, hj'⟩ hlt'
    have hle_left : minOddVal (d ++ tail) ≤ (w : ℕ∞) := by
      calc minOddVal (d ++ tail) ≤ ((d ++ tail)[idx].val : ℕ∞) :=
            minOddVal_le_of_isMinOddIndex hcand
        _ = (tail[k].val : ℕ∞) := by rw [hget_idx]
        _ ≤ (w : ℕ∞) := ENat.natCast_le_natCast.mpr hk_le_w
    have hle_right : (w : ℕ∞) ≤ minOddVal (β.drop r) := by
      refine le_minOddVal_of_forall fun u hu ↦ ?_
      rcases hcand_drop u hu with hlt | hge <;> omega
    exact ⟨lt_of_le_of_lt hle_left (ENat.natCast_lt_top w), hle_left.trans hle_right⟩
  · have hm_le_w : m ≤ w := by omega
    have hm_even : Even m := by
      by_contra hnot
      have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot
      let idx : Fin β.length := ⟨p.1, Nat.lt_of_lt_of_le p.isLt hr2⟩
      have hcand_β : IsMinOddIndex β idx := by
        refine ⟨hm_odd, fun j hj ↦ ?_⟩
        exact hm_le j.1 (Nat.lt_trans hj p.isLt)
      have hle_val := hw_β.trans (minOddVal_le_of_isMinOddIndex hcand_β)
      rw [ENat.natCast_le_natCast] at hle_val
      change w + 2 ≤ m at hle_val
      omega
    have hm1_odd : Odd (m - 1) := by
      rw [Nat.even_iff] at hm_even
      rw [Nat.odd_iff]
      omega
    have hpos_d : r - 1 - p.1 < d.length := by omega
    have hpos_lt : r - 1 - p.1 < (d ++ tail).length := Nat.lt_of_lt_of_le hpos_d (by simp)
    let idx : Fin (d ++ tail).length := ⟨r - 1 - p.1, hpos_lt⟩
    have hget_idx : (d ++ tail)[idx].val = m - 1 := by
      change ((d ++ tail)[r - 1 - p.1]'hpos_lt).val = m - 1
      rw [List.getElem_append_left hpos_d, hd_val (r - 1 - p.1) hpos_d (by omega)]
      have heq : r - 1 - (r - 1 - p.1) = p.1 := by omega
      simp only [m, heq]
    have hcand : IsMinOddIndex (d ++ tail) idx := by
      refine ⟨hget_idx ▸ hm1_odd, fun j hj ↦ ?_⟩
      change (d ++ tail)[idx].val ≤ ((d ++ tail)[j.1]'j.isLt).val
      have hjd : j.1 < d.length := Nat.lt_trans hj hpos_d
      rw [hget_idx, List.getElem_append_left hjd, hd_val j.1 hjd (by omega)]
      have hmj := hm_le (r - 1 - j.1) (by omega)
      omega
    have hle_left : minOddVal (d ++ tail) ≤ ((m - 1 : ℕ) : ℕ∞) := by
      calc minOddVal (d ++ tail) ≤ ((d ++ tail)[idx].val : ℕ∞) :=
            minOddVal_le_of_isMinOddIndex hcand
        _ = ((m - 1 : ℕ) : ℕ∞) := by rw [hget_idx]
    have hle_right : ((m - 1 : ℕ) : ℕ∞) ≤ minOddVal (β.drop r) := by
      refine le_minOddVal_of_forall fun u hu ↦ ?_
      rcases hcand_drop u hu with hlt | hge <;> omega
    exact ⟨lt_of_le_of_lt hle_left (ENat.natCast_lt_top _), hle_left.trans hle_right⟩

private theorem minOddVal_roll_prefix_of_eq_top {α β : List ℕ+} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ α.length) (htop : minOddVal α = ⊤) :
    let d := cleanList ((α.take k).reverse.map fun x ↦ x.val - 1)
    minOddVal (d ++ β) < ⊤ ∧ minOddVal (d ++ β) ≤ minOddVal (α.drop k) := by
  dsimp only
  set d : List ℕ+ := cleanList ((α.take k).reverse.map fun x ↦ x.val - 1)
  have hα2 : ∀ x ∈ α, 2 ≤ x.val := two_le_of_minOddVal_eq_top htop
  have htake2 : ∀ x ∈ α.take k, 2 ≤ x.val := fun x hx ↦ hα2 x (List.mem_of_mem_take hx)
  obtain ⟨hd_len, hd_get⟩ := cleanList_rev_sub_one_spec htake2
  have htake_len : (α.take k).length = k := List.length_take_of_le hk2
  have hd_len' : d.length = k := hd_len.trans htake_len
  have hd_val : ∀ (j : ℕ) (hj : j < d.length) (hj' : k - 1 - j < α.length),
      d[j].val = α[k - 1 - j].val - 1 := by
    intro j hj hj'
    have hj_take : (α.take k).length - 1 - j < (α.take k).length := by omega
    have h1 := hd_get j hj hj_take
    rw [List.getElem_take] at h1
    change d[j].val = (α[(α.take k).length - 1 - j]'_).val - 1 at h1
    have hidx : (α.take k).length - 1 - j = k - 1 - j := by omega
    rw [h1]
    simp only [hidx]
  obtain ⟨p, hp⟩ :=
    exists_min_fin hk1 (fun q : Fin k ↦ (α[q.1]'(Nat.lt_of_lt_of_le q.isLt hk2)).val)
  set m : ℕ := (α[p.1]'(Nat.lt_of_lt_of_le p.isLt hk2)).val
  have hm_le : ∀ (j : ℕ) (hj : j < k), m ≤ (α[j]'(Nat.lt_of_lt_of_le hj hk2)).val :=
    fun j hj ↦ hp ⟨j, hj⟩
  have hm2 : 2 ≤ m := hα2 _ (List.getElem_mem _)
  have hm_even : Even m := by
    by_contra hnot
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot
    let idx : Fin α.length := ⟨p.1, Nat.lt_of_lt_of_le p.isLt hk2⟩
    have hcand : IsMinOddIndex α idx := ⟨hm_odd, fun j hj ↦ hm_le j.1 (Nat.lt_trans hj p.isLt)⟩
    exact (minOddVal_eq_top_iff.mp htop) idx hcand
  have hm1_odd : Odd (m - 1) := by
    rw [Nat.even_iff] at hm_even
    rw [Nat.odd_iff]
    omega
  have hpos_d : k - 1 - p.1 < d.length := by omega
  have hpos_lt : k - 1 - p.1 < (d ++ β).length := Nat.lt_of_lt_of_le hpos_d (by simp)
  let idx : Fin (d ++ β).length := ⟨k - 1 - p.1, hpos_lt⟩
  have hget_idx : (d ++ β)[idx].val = m - 1 := by
    change ((d ++ β)[k - 1 - p.1]'hpos_lt).val = m - 1
    rw [List.getElem_append_left hpos_d, hd_val (k - 1 - p.1) hpos_d (by omega)]
    have heq : k - 1 - (k - 1 - p.1) = p.1 := by omega
    simp only [m, heq]
  have hcand : IsMinOddIndex (d ++ β) idx := by
    refine ⟨hget_idx ▸ hm1_odd, fun j hj ↦ ?_⟩
    change (d ++ β)[idx].val ≤ ((d ++ β)[j.1]'j.isLt).val
    have hjd : j.1 < d.length := Nat.lt_trans hj hpos_d
    rw [hget_idx, List.getElem_append_left hjd, hd_val j.1 hjd (by omega)]
    have hmj := hm_le (k - 1 - j.1) (by omega)
    omega
  have hle_left : minOddVal (d ++ β) ≤ ((m - 1 : ℕ) : ℕ∞) := by
    calc minOddVal (d ++ β) ≤ ((d ++ β)[idx].val : ℕ∞) :=
          minOddVal_le_of_isMinOddIndex hcand
      _ = ((m - 1 : ℕ) : ℕ∞) := by rw [hget_idx]
  have hle_right : ((m - 1 : ℕ) : ℕ∞) ≤ minOddVal (α.drop k) := by
    refine le_minOddVal_of_forall fun u hu ↦ ?_
    by_contra hlt
    have hxm : (α.drop k)[u].val ≤ m := by omega
    have hidx_lt : k + u.1 < α.length := by
      have hu_lt : u.1 < α.length - k := by simpa [List.length_drop] using u.isLt
      omega
    let idxα : Fin α.length := ⟨k + u.1, hidx_lt⟩
    have hget_u : (α.drop k)[u] = α[idxα] := by
      change (α.drop k)[u.1] = α[k + u.1]
      exact List.getElem_drop
    have hcandα : IsMinOddIndex α idxα := by
      refine ⟨hget_u ▸ hu.1, fun j hj ↦ ?_⟩
      by_cases hjk : j.1 < k
      · change α[idxα].val ≤ α[j].val
        rw [← hget_u]
        exact le_trans hxm (hm_le j.1 hjk)
      · have hj' : j.1 - k < (α.drop k).length := by
          rw [List.length_drop]; omega
        have hlt' : (⟨j.1 - k, hj'⟩ : Fin (α.drop k).length) < u := by
          change j.1 - k < u.1
          have : j.1 < k + u.1 := hj
          omega
        have hle' := hu.2 ⟨j.1 - k, hj'⟩ hlt'
        change (α.drop k)[u.1] ≤ (α.drop k)[j.1 - k] at hle'
        rw [List.getElem_drop, List.getElem_drop] at hle'
        have hadd : k + (j.1 - k) = j.1 := by omega
        simpa [idxα, hadd] using hle'
    exact (minOddVal_eq_top_iff.mp htop) idxα hcandα
  exact ⟨lt_of_le_of_lt hle_left (ENat.natCast_lt_top _), hle_left.trans hle_right⟩

/-- When `G.left` is reduced, `minOddVal G.left < ⊤`, and `minOddVal G.left ≤ minOddVal G.right`,
Left's basic strategy move `G.leftBasicMove` leaves Right unable to win moving first. -/
theorem leftBasicMove_winsRightFirst_eq_false {G : CricketPitch}
    (hred : SeqIsReduced G.left) (hlt : minOddVal G.left < ⊤)
    (hle : minOddVal G.left ≤ minOddVal G.right) :
    G.leftBasicMove.winsRightFirst = false := by
  induction hn : G.bumpSum using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    obtain ⟨i, hi, hmax, hpos, hval⟩ := exists_isMinOddIndex_of_minOddVal_lt_top hlt
    have hsucc : i.1 + 1 < G.left.length :=
      succ_lt_length_of_isMinOddIndex_of_seqIsReduced hred hi
    have hsteps := CricketPitch.leftBasicSteps_eq_of_minOddPos_eq hpos
    set v : ℕ := G.left[i].val
    have hv_odd : Odd v := hi.1
    by_cases hv1 : v = 1
    · -- Base case: `M(α) = 1`; Left rolls over `i + 2` bumps (`a_ℓ = 1` and `a_{ℓ+1}`).
      have hnext_ge2 : 2 ≤ G.left[i.1 + 1].val := by
        by_contra hlt2
        have hnext1 : G.left[i.1 + 1].val = 1 := by
          have := G.left[i.1 + 1].pos
          omega
        let i' : Fin G.left.length := ⟨i.1 + 1, hsucc⟩
        have hi' : IsMinOddIndex G.left i' := by
          refine ⟨by simp [i', hnext1], fun j _ ↦ ?_⟩
          change G.left[i'].val ≤ G.left[j].val
          rw [show G.left[i'].val = 1 from hnext1]
          exact G.left[j].pos
        have hle_i := hmax i' hi'
        change i.1 + 1 ≤ i.1 at hle_i
        omega
      have hG1_eq : G.leftBasicMove =
          ⟨G.left.drop (i.1 + 2),
            [Nat.toPNat (G.left[i.1 + 1].val - 1) (by omega)]⟩ := by
        rw [CricketPitch.leftBasicMove_def, hsteps]
        simp only [hv1, ↓reduceIte]
        apply CricketPitch.ext
        · simp [CricketPitch.rollLeft_left]
        · rw [CricketPitch.rollLeft_right]
          have htake : G.left.take (i.1 + 2) =
              G.left.take i.1 ++ [G.left[i.1], G.left[i.1 + 1]] := by
            rw [List.take_succ_eq_append_getElem hsucc,
              List.take_succ_eq_append_getElem i.isLt, List.append_assoc]
            rfl
          simp only [htake, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, List.map_cons]
          have h0 : G.left[i.1].val - 1 = 0 := by
            change v - 1 = 0
            omega
          rw [cleanList_pos_cons (by omega), h0, cleanList_zero_cons]
      rw [hG1_eq, CricketPitch.winsRightFirst_eq_false_iff]
      refine ⟨by simp, fun j ↦ ?_⟩
      have hj0 : j.1 = 0 := by
        have := j.isLt
        simp only [List.length_singleton] at this
        omega
      rw [hj0]
      set k : ℕ+ := Nat.toPNat (G.left[i.1 + 1].val - 1) (by omega)
      have hk_val : k.val = G.left[i.1 + 1].val - 1 := rfl
      by_cases hk1 : k.val = 1
      · have hG2_left :
            ((⟨G.left.drop (i.1 + 2), [k]⟩ : CricketPitch).rollRight 1).left = [] := by
          simp only [CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
            List.cons_append]
          rw [show k.val - 1 = 0 by omega, cleanList_zero_cons]
        exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl hG2_left)
      · have hk_gt1 : 0 < k.val - 1 := by
          have := k.pos
          omega
        have hG2_eq :
            (⟨G.left.drop (i.1 + 2), [k]⟩ : CricketPitch).rollRight 1 =
              ⟨Nat.toPNat (k.val - 1) hk_gt1 :: G.left.drop (i.1 + 2), []⟩ := by
          apply CricketPitch.ext
          · simp only [CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
              List.cons_append]
            rw [cleanList_pos_cons hk_gt1, cleanList_map_val]
          · simp [CricketPitch.rollRight_right]
        rw [hG2_eq]
        refine winsLeftFirst_left_only_of_exists_even ?_
        by_cases hdrop : G.left.drop (i.1 + 2) = []
        · refine ⟨Nat.toPNat (k.val - 1) hk_gt1, List.mem_cons_self, ?_⟩
          have hlen : G.left.length = i.1 + 2 := by
            have := List.drop_eq_nil_iff.mp hdrop
            omega
          have hne : G.left ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast_even : Even (G.left.getLast hne).val := (seqIsReduced_iff.mp hred) hne
          have hlast_eq : G.left.getLast hne = G.left[i.1 + 1] := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          rw [hlast_eq] at hlast_even
          change Even (k.val - 1)
          rw [hk_val]
          rw [Nat.even_iff] at hlast_even ⊢
          omega
        · have hred_drop : SeqIsReduced (G.left.drop (i.1 + 2)) := hred.tail_drop (i.1 + 2)
          exact ⟨(G.left.drop (i.1 + 2)).getLast hdrop,
            List.mem_cons_of_mem _ (List.getLast_mem hdrop),
            (seqIsReduced_iff.mp hred_drop) hdrop⟩
    · -- Inductive case: `M(α) ≥ 3`; Left rolls over `i + 1` bumps.
      have hv_ge3 : 3 ≤ v := by
        rw [Nat.odd_iff] at hv_odd
        omega
      have hα_take_ge : ∀ x ∈ G.left.take (i.1 + 1), v ≤ x.val := by
        intro x hx
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_take_of_le (by omega)] at hj_lt
        rw [List.getElem_take]
        by_cases hjeq : j = i.1
        · subst hjeq; exact le_rfl
        · exact hi.2 ⟨j, by omega⟩ (show (⟨j, by omega⟩ : Fin G.left.length) < i by
            change j < i.1; omega)
      have hα_take_ge2 : ∀ x ∈ G.left.take (i.1 + 1), 2 ≤ x.val :=
        fun x hx ↦ le_trans (by omega) (hα_take_ge x hx)
      have hβ2 : ∀ x ∈ G.right, 2 ≤ x.val := by
        refine two_le_of_lt_minOddVal ?_
        have h1lt : (1 : ℕ∞) < (v : ℕ∞) := by
          rw [← ENat.natCast_one, ENat.natCast_lt_natCast]
          omega
        exact lt_of_lt_of_le (hval ▸ h1lt) hle
      set c : List ℕ+ := cleanList ((G.left.take (i.1 + 1)).reverse.map fun x ↦ x.val - 1)
      obtain ⟨hc_len, hc_get⟩ := cleanList_rev_sub_one_spec hα_take_ge2
      have htake_len : (G.left.take (i.1 + 1)).length = i.1 + 1 :=
        List.length_take_of_le (by omega)
      have hc_len' : c.length = i.1 + 1 := hc_len.trans htake_len
      have hc_val : ∀ (k : ℕ) (hk : k < c.length) (hk' : i.1 - k < G.left.length),
          c[k].val = G.left[i.1 - k].val - 1 := by
        intro k hk hk'
        have hk_take : (G.left.take (i.1 + 1)).length - 1 - k < (G.left.take (i.1 + 1)).length := by
          omega
        have h1 := hc_get k hk hk_take
        rw [List.getElem_take] at h1
        change c[k].val = (G.left[(G.left.take (i.1 + 1)).length - 1 - k]'_).val - 1 at h1
        have hidx : (G.left.take (i.1 + 1)).length - 1 - k = i.1 - k := by omega
        rw [h1]
        simp only [hidx]
      have hc_ge : ∀ y ∈ c, v - 1 ≤ y.val := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [hc_val k hk (by omega)]
        have hmem : G.left[i.1 - k]'(by omega) ∈ G.left.take (i.1 + 1) := by
          rw [List.mem_iff_getElem]
          refine ⟨i.1 - k, by omega, ?_⟩
          rw [List.getElem_take]
        have hge := hα_take_ge _ hmem
        omega
      have hc_ge2 : ∀ y ∈ c, 2 ≤ y.val := fun y hy ↦ le_trans (by omega) (hc_ge y hy)
      have hc_pos : ∀ y ∈ ((G.left.take (i.1 + 1)).reverse.map fun x ↦ x.val - 1), 0 < y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have hx2 := hα_take_ge2 x (List.mem_reverse.mp hx)
        omega
      set G₁ : CricketPitch := ⟨G.left.drop (i.1 + 1), c ++ G.right⟩
      have hG1_eq : G.leftBasicMove = G₁ := by
        rw [CricketPitch.leftBasicMove_def, hsteps]
        simp only [hv1, ↓reduceIte]
        apply CricketPitch.ext
        · simp [G₁, CricketPitch.rollLeft_left]
        · rw [CricketPitch.rollLeft_right, cleanList_append_of_pos hc_pos, cleanList_map_val]
      have hG1_bump : G₁.bumpSum < G.bumpSum := by
        rw [← hG1_eq, CricketPitch.leftBasicMove_def, hsteps]
        simp only [hv1, ↓reduceIte]
        exact CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt
      have hdrop_ne : G.left.drop (i.1 + 1) ≠ [] := by
        rw [List.ne_nil_iff_length_pos, List.length_drop]
        omega
      have hdrop_red : SeqIsReduced (G.left.drop (i.1 + 1)) := hred.tail_drop (i.1 + 1)
      have hG1_right_ne : G₁.right ≠ [] := by
        change c ++ G.right ≠ []
        rw [List.ne_nil_iff_length_pos, List.length_append]
        omega
      rw [hG1_eq, CricketPitch.winsRightFirst_eq_false_iff]
      refine ⟨hG1_right_ne, fun j ↦ ?_⟩
      set r : ℕ := j.1 + 1
      have hr1 : 1 ≤ r := Nat.succ_pos j.1
      have hr2 : r ≤ (c ++ G.right).length := Nat.succ_le_of_lt j.isLt
      have hcr2 : ∀ y ∈ c ++ G.right, 2 ≤ y.val := fun y hy ↦
        (List.mem_append.mp hy).elim (hc_ge2 y) (hβ2 y)
      set d : List ℕ+ := cleanList (((c ++ G.right).take r).reverse.map fun x ↦ x.val - 1)
      have hd_pos : ∀ y ∈ (((c ++ G.right).take r).reverse.map fun x ↦ x.val - 1), 0 < y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have hx2 := hcr2 x (List.mem_of_mem_take (List.mem_reverse.mp hx))
        omega
      have hG2_eq : G₁.rollRight r = ⟨d ++ G.left.drop (i.1 + 1), (c ++ G.right).drop r⟩ := by
        apply CricketPitch.ext
        · rw [CricketPitch.rollRight_left, cleanList_append_of_pos hd_pos, cleanList_map_val]
        · simp [G₁, CricketPitch.rollRight_right]
      have hG2_red : SeqIsReduced (G₁.rollRight r).left := by
        rw [hG2_eq]
        exact seqIsReduced_append_of_ne_nil hdrop_ne hdrop_red
      have hG2_bump : (G₁.rollRight r).bumpSum < n := by
        have hlt2 : (G₁.rollRight r).bumpSum < G₁.bumpSum :=
          CricketPitch.bumpSum_rollRight_lt hr1 j.isLt
        omega
      suffices hmin : minOddVal (G₁.rollRight r).left < ⊤ ∧
          minOddVal (G₁.rollRight r).left ≤ minOddVal (G₁.rollRight r).right by
        have hbm := ih _ hG2_bump hG2_red hmin.1 hmin.2 rfl
        have hbounds := CricketPitch.leftBasicSteps_bounds hG2_red hmin.1
        refine (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inr
          ⟨⟨(G₁.rollRight r).leftBasicSteps - 1, by omega⟩, ?_⟩)
        have hsub : (G₁.rollRight r).leftBasicSteps - 1 + 1 = (G₁.rollRight r).leftBasicSteps := by
          omega
        rw [hsub, ← CricketPitch.leftBasicMove_def]
        exact hbm
      rw [hG2_eq]
      dsimp only
      have hv2_odd : Odd (v - 2) := by
        rw [Nat.odd_iff] at hv_odd ⊢
        omega
      by_cases hrc : r ≤ c.length
      · -- Subcase 1: Right stops inside or at the end of `c`.
        have htake_eq : (c ++ G.right).take r = c.take r := List.take_append_of_le_length hrc
        have hdrop_eq : (c ++ G.right).drop r = c.drop r ++ G.right :=
          List.drop_append_of_le_length hrc
        have hctake2 : ∀ x ∈ c.take r, 2 ≤ x.val := fun x hx ↦ hc_ge2 x (List.mem_of_mem_take hx)
        obtain ⟨hd_len, hd_get⟩ := cleanList_rev_sub_one_spec hctake2
        have hctake_len : (c.take r).length = r := List.length_take_of_le hrc
        have hd_eq : d = cleanList ((c.take r).reverse.map fun x ↦ x.val - 1) := by
          simp only [d, htake_eq]
        have hd_len' : d.length = r := by rw [hd_eq]; exact hd_len.trans hctake_len
        have hd_val : ∀ (k : ℕ) (hk : k < d.length) (hk' : r - 1 - k < c.length),
            d[k].val = c[r - 1 - k].val - 1 := by
          intro k hk hk'
          have hk_d : k < (cleanList ((c.take r).reverse.map fun x ↦ x.val - 1)).length := by
            rw [← hd_eq]; exact hk
          have h1 := hd_get k hk_d (by omega)
          rw [List.getElem_take] at h1
          have h1' : d[k].val = (c[(c.take r).length - 1 - k]'(by omega)).val - 1 := by
            simpa only [← hd_eq] using h1
          have hidx : (c.take r).length - 1 - k = r - 1 - k := by omega
          rw [h1']
          simp only [hidx]
        have hr1_lt : r - 1 < (d ++ G.left.drop (i.1 + 1)).length := by
          rw [List.length_append, hd_len']; omega
        let idx : Fin (d ++ G.left.drop (i.1 + 1)).length := ⟨r - 1, hr1_lt⟩
        have hget_idx : (d ++ G.left.drop (i.1 + 1))[idx].val = v - 2 := by
          change ((d ++ G.left.drop (i.1 + 1))[r - 1]'hr1_lt).val = v - 2
          rw [List.getElem_append_left (by omega), hd_val (r - 1) (by omega) (by omega)]
          have h0 : r - 1 - (r - 1) = 0 := by omega
          simp only [h0]
          rw [hc_val 0 (by omega) (by omega)]
          have hi0 : i.1 - 0 = i.1 := Nat.sub_zero i.1
          simp only [hi0]
          change G.left[i].val - 1 - 1 = v - 2
          change v - 1 - 1 = v - 2
          omega
        have hcand : IsMinOddIndex (d ++ G.left.drop (i.1 + 1)) idx := by
          refine ⟨hget_idx ▸ hv2_odd, fun k hk ↦ ?_⟩
          change (d ++ G.left.drop (i.1 + 1))[idx].val ≤
            ((d ++ G.left.drop (i.1 + 1))[k.1]'k.isLt).val
          have hkd : k.1 < d.length := by
            have : k.1 < r - 1 := hk
            omega
          rw [hget_idx, List.getElem_append_left hkd, hd_val k.1 hkd (by omega)]
          have hge := hc_ge (c[r - 1 - k.1]'(by omega)) (List.getElem_mem _)
          omega
        have hle_left : minOddVal (d ++ G.left.drop (i.1 + 1)) ≤ ((v - 2 : ℕ) : ℕ∞) := by
          calc minOddVal (d ++ G.left.drop (i.1 + 1)) ≤
                ((d ++ G.left.drop (i.1 + 1))[idx].val : ℕ∞) :=
              minOddVal_le_of_isMinOddIndex hcand
            _ = ((v - 2 : ℕ) : ℕ∞) := by rw [hget_idx]
        have hle_right : ((v - 2 : ℕ) : ℕ∞) ≤ minOddVal ((c ++ G.right).drop r) := by
          rw [hdrop_eq]
          refine le_minOddVal_of_forall fun u hu ↦ ?_
          by_cases huc : u.1 < (c.drop r).length
          · change v - 2 ≤ (c.drop r ++ G.right)[u.1].val
            rw [List.getElem_append_left huc]
            have hge := hc_ge ((c.drop r)[u.1]'huc) (List.mem_of_mem_drop (List.getElem_mem _))
            omega
          · have hu' : u.1 - (c.drop r).length < G.right.length := by
              have hu_lt : u.1 < (c.drop r).length + G.right.length := by
                simpa [List.length_append] using u.isLt
              omega
            let q : Fin G.right.length := ⟨u.1 - (c.drop r).length, hu'⟩
            have hget_u : (c.drop r ++ G.right)[u] = G.right[q] := by
              change (c.drop r ++ G.right)[u.1] = G.right[u.1 - (c.drop r).length]
              exact List.getElem_append_right (Nat.le_of_not_lt huc)
            have hcand_β : IsMinOddIndex G.right q := by
              refine ⟨hget_u ▸ hu.1, fun q' hq' ↦ ?_⟩
              have hlt_u : (⟨(c.drop r).length + q'.1, by rw [List.length_append]; omega⟩ :
                  Fin (c.drop r ++ G.right).length) < u := by
                change (c.drop r).length + q'.1 < u.1
                have : q'.1 < u.1 - (c.drop r).length := hq'
                omega
              have hle' := hu.2 _ hlt_u
              rw [hget_u] at hle'
              simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hle'
            have hval_β : (v : ℕ∞) ≤ (G.right[q].val : ℕ∞) :=
              (hval ▸ hle).trans (minOddVal_le_of_isMinOddIndex hcand_β)
            rw [ENat.natCast_le_natCast] at hval_β
            rw [hget_u]
            omega
        exact ⟨lt_of_le_of_lt hle_left (ENat.natCast_lt_top _), hle_left.trans hle_right⟩
      · -- Subcase 2: Right crosses into `G.right` by `t = r - c.length ≥ 1` bumps.
        set t : ℕ := r - c.length
        have ht1 : 1 ≤ t := by omega
        have ht2 : t ≤ G.right.length := by
          rw [List.length_append] at hr2
          omega
        set d_c : List ℕ+ := cleanList (c.reverse.map fun x ↦ x.val - 1)
        set d_β : List ℕ+ := cleanList ((G.right.take t).reverse.map fun x ↦ x.val - 1)
        have hdβ_pos : ∀ y ∈ ((G.right.take t).reverse.map fun x ↦ x.val - 1), 0 < y := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hx2 := hβ2 x (List.mem_of_mem_take (List.mem_reverse.mp hx))
          omega
        have hd_split : d = d_β ++ d_c := by
          have htake_eq : (c ++ G.right).take r = c ++ G.right.take t := by
            rw [List.take_append, List.take_of_length_le (by omega)]
          simp only [d, d_β, d_c, htake_eq, List.reverse_append, List.map_append,
            cleanList_append_of_pos hdβ_pos]
        have hdrop_eq : (c ++ G.right).drop r = G.right.drop t := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        obtain ⟨hdc_len, hdc_get⟩ := cleanList_rev_sub_one_spec hc_ge2
        have hdc_len' : d_c.length = c.length := hdc_len
        have hc1_lt : c.length - 1 < (d_c ++ G.left.drop (i.1 + 1)).length := by
          rw [List.length_append, hdc_len']; omega
        let idx_c : Fin (d_c ++ G.left.drop (i.1 + 1)).length := ⟨c.length - 1, hc1_lt⟩
        have hget_idxc : (d_c ++ G.left.drop (i.1 + 1))[idx_c].val = v - 2 := by
          change ((d_c ++ G.left.drop (i.1 + 1))[c.length - 1]'hc1_lt).val = v - 2
          rw [List.getElem_append_left (by omega), hdc_get (c.length - 1) (by omega) (by omega)]
          have h0 : c.length - 1 - (c.length - 1) = 0 := by omega
          simp only [h0]
          rw [hc_val 0 (by omega) (by omega)]
          have hi0 : i.1 - 0 = i.1 := Nat.sub_zero i.1
          simp only [hi0]
          change G.left[i].val - 1 - 1 = v - 2
          change v - 1 - 1 = v - 2
          omega
        have hcand_c : IsMinOddIndex (d_c ++ G.left.drop (i.1 + 1)) idx_c := by
          refine ⟨hget_idxc ▸ hv2_odd, fun k hk ↦ ?_⟩
          change (d_c ++ G.left.drop (i.1 + 1))[idx_c].val ≤
            ((d_c ++ G.left.drop (i.1 + 1))[k.1]'k.isLt).val
          have hkd : k.1 < d_c.length := by
            have : k.1 < c.length - 1 := hk
            omega
          rw [hget_idxc, List.getElem_append_left hkd, hdc_get k.1 hkd (by omega)]
          have hge := hc_ge (c[c.length - 1 - k.1]'(by omega)) (List.getElem_mem _)
          omega
        have htail_le : minOddVal (d_c ++ G.left.drop (i.1 + 1)) ≤ ((v - 2 : ℕ) : ℕ∞) := by
          calc minOddVal (d_c ++ G.left.drop (i.1 + 1)) ≤
                ((d_c ++ G.left.drop (i.1 + 1))[idx_c].val : ℕ∞) :=
              minOddVal_le_of_isMinOddIndex hcand_c
            _ = ((v - 2 : ℕ) : ℕ∞) := by rw [hget_idxc]
        have hw_β : (((v - 2) + 2 : ℕ) : ℕ∞) ≤ minOddVal G.right := by
          have hv_eq : (v - 2) + 2 = v := by omega
          rw [hv_eq, ← hval]
          exact hle
        rw [hd_split, List.append_assoc, hdrop_eq]
        exact minOddVal_roll_prefix_le_drop ht1 ht2 hβ2 hw_β htail_le

/-- Symmetry of `leftBasicMove_winsRightFirst_eq_false` for Right's basic strategy. -/
theorem rightBasicMove_winsLeftFirst_eq_false {G : CricketPitch}
    (hred : SeqIsReduced G.right) (hlt : minOddVal G.right < ⊤)
    (hle : minOddVal G.right ≤ minOddVal G.left) :
    G.rightBasicMove.winsLeftFirst = false := by
  have h := leftBasicMove_winsRightFirst_eq_false (G := G.swap)
    (by simpa [CricketPitch.swap_left] using hred)
    (by simpa [CricketPitch.swap_left] using hlt)
    (by simpa [CricketPitch.swap_left, CricketPitch.swap_right] using hle)
  rw [CricketPitch.rightBasicMove_eq_swap_leftBasicMove, CricketPitch.winsLeftFirst_swap]
  exact h

/-- If `G.left` is reduced and `minOddVal G.left ≤ minOddVal G.right` with `minOddVal G.left < ⊤`,
then Left wins moving first. -/
theorem winsLeftFirst_of_minOddVal_le {G : CricketPitch}
    (hred : SeqIsReduced G.left) (hlt : minOddVal G.left < ⊤)
    (hle : minOddVal G.left ≤ minOddVal G.right) :
    G.winsLeftFirst = true := by
  have hbounds := CricketPitch.leftBasicSteps_bounds hred hlt
  refine (CricketPitch.winsLeftFirst_eq_true_iff G).mpr
    (Or.inr ⟨⟨G.leftBasicSteps - 1, by omega⟩, ?_⟩)
  have hsub : G.leftBasicSteps - 1 + 1 = G.leftBasicSteps := by omega
  rw [hsub, ← CricketPitch.leftBasicMove_def]
  exact leftBasicMove_winsRightFirst_eq_false hred hlt hle

/-- If `G.right` is reduced and `minOddVal G.right ≤ minOddVal G.left` with
`minOddVal G.right < ⊤`, then Right wins moving first. -/
theorem winsRightFirst_of_minOddVal_le {G : CricketPitch}
    (hred : SeqIsReduced G.right) (hlt : minOddVal G.right < ⊤)
    (hle : minOddVal G.right ≤ minOddVal G.left) :
    G.winsRightFirst = true := by
  rw [CricketPitch.winsRightFirst_def]
  exact winsLeftFirst_of_minOddVal_le (G := G.swap)
    (by simpa [CricketPitch.swap_left] using hred)
    (by simpa [CricketPitch.swap_left] using hlt)
    (by simpa [CricketPitch.swap_left, CricketPitch.swap_right] using hle)

/-- If `G.left` is reduced, `G.right ≠ []`, and `minOddVal G.left < minOddVal G.right`, then
Right loses moving first (so Left wins moving second). -/
theorem winsRightFirst_eq_false_of_minOddVal_lt {G : CricketPitch}
    (hred : SeqIsReduced G.left) (hRne : G.right ≠ [])
    (hlt : minOddVal G.left < minOddVal G.right) :
    G.winsRightFirst = false := by
  have hLlt : minOddVal G.left < ⊤ := lt_of_lt_of_le hlt le_top
  obtain ⟨i, hi, _, _, hval⟩ := exists_isMinOddIndex_of_minOddVal_lt_top hLlt
  set v : ℕ := G.left[i].val
  have hv_odd : Odd v := hi.1
  have hLne : G.left ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)
  have hβ2 : ∀ x ∈ G.right, 2 ≤ x.val :=
    two_le_of_lt_minOddVal (lt_of_le_of_lt (one_le_minOddVal G.left) hlt)
  have hv2_le : ((v + 2 : ℕ) : ℕ∞) ≤ minOddVal G.right := by
    by_cases htop : minOddVal G.right = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨j, hj, _, _, hvalR⟩ :=
        exists_isMinOddIndex_of_minOddVal_lt_top (lt_top_iff_ne_top.mpr htop)
      rw [hvalR, ENat.natCast_le_natCast]
      rw [hval, hvalR, ENat.natCast_lt_natCast] at hlt
      exact odd_add_two_le_of_lt hv_odd hj.1 hlt
  rw [CricketPitch.winsRightFirst_eq_false_iff]
  refine ⟨hRne, fun j ↦ ?_⟩
  set r : ℕ := j.1 + 1
  have hr1 : 1 ≤ r := Nat.succ_pos j.1
  have hr2 : r ≤ G.right.length := Nat.succ_le_of_lt j.isLt
  set d : List ℕ+ := cleanList ((G.right.take r).reverse.map fun x ↦ x.val - 1)
  have hd_pos : ∀ y ∈ ((G.right.take r).reverse.map fun x ↦ x.val - 1), 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx2 := hβ2 x (List.mem_of_mem_take (List.mem_reverse.mp hx))
    omega
  have hG1_eq : G.rollRight r = ⟨d ++ G.left, G.right.drop r⟩ := by
    apply CricketPitch.ext
    · rw [CricketPitch.rollRight_left, cleanList_append_of_pos hd_pos, cleanList_map_val]
    · simp [CricketPitch.rollRight_right]
  rw [hG1_eq]
  have hmin := minOddVal_roll_prefix_le_drop hr1 hr2 hβ2 hv2_le (hval.le)
  exact winsLeftFirst_of_minOddVal_le (seqIsReduced_append_of_ne_nil hLne hred) hmin.1 hmin.2

/-- If `G.left ≠ []`, `G.right ≠ []`, `G.right` is reduced, and `minOddVal G.left = ⊤`, then Left
loses moving first. -/
theorem winsLeftFirst_eq_false_of_minOddVal_eq_top {G : CricketPitch}
    (hLne : G.left ≠ []) (hRne : G.right ≠ []) (hredR : SeqIsReduced G.right)
    (htop : minOddVal G.left = ⊤) :
    G.winsLeftFirst = false := by
  have hα2 : ∀ x ∈ G.left, 2 ≤ x.val := two_le_of_minOddVal_eq_top htop
  rw [CricketPitch.winsLeftFirst_eq_false_iff]
  refine ⟨hLne, fun i ↦ ?_⟩
  set k : ℕ := i.1 + 1
  have hk1 : 1 ≤ k := Nat.succ_pos i.1
  have hk2 : k ≤ G.left.length := Nat.succ_le_of_lt i.isLt
  set d : List ℕ+ := cleanList ((G.left.take k).reverse.map fun x ↦ x.val - 1)
  have hd_pos : ∀ y ∈ ((G.left.take k).reverse.map fun x ↦ x.val - 1), 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx2 := hα2 x (List.mem_of_mem_take (List.mem_reverse.mp hx))
    omega
  have hG1_eq : G.rollLeft k = ⟨G.left.drop k, d ++ G.right⟩ := by
    apply CricketPitch.ext
    · simp [CricketPitch.rollLeft_left]
    · rw [CricketPitch.rollLeft_right, cleanList_append_of_pos hd_pos, cleanList_map_val]
  rw [hG1_eq]
  have hmin := minOddVal_roll_prefix_of_eq_top (β := G.right) hk1 hk2 htop
  exact winsRightFirst_of_minOddVal_le (seqIsReduced_append_of_ne_nil hRne hredR) hmin.1 hmin.2

/-- If `G` is a reduced board with `G.right ≠ []` and `minOddVal G.left < minOddVal G.right`, then
`G.outcome = .L`. -/
theorem second_pitch_L {G : CricketPitch} (hred : G.IsReduced)
    (hR : G.right ≠ []) (hlt : minOddVal G.left < minOddVal G.right) :
    G.outcome = .L := by
  have hred' := CricketPitch.isReduced_iff.mp hred
  refine CricketPitch.outcome_eq_L_iff.mpr ⟨?_, ?_⟩
  · exact winsLeftFirst_of_minOddVal_le hred'.1 (lt_of_lt_of_le hlt le_top) hlt.le
  · exact winsRightFirst_eq_false_of_minOddVal_lt hred'.1 hR hlt

/-- If `G` is a reduced board with `G.left ≠ []` and `minOddVal G.right < minOddVal G.left`, then
`G.outcome = .R`. -/
theorem second_pitch_R {G : CricketPitch} (hred : G.IsReduced) (hL : G.left ≠ [])
    (hgt : minOddVal G.right < minOddVal G.left) :
    G.outcome = .R := by
  have h := second_pitch_L (G := G.swap) hred.swap
    (by simpa [CricketPitch.swap_right] using hL)
    (by simpa [CricketPitch.swap_left, CricketPitch.swap_right] using hgt)
  rw [CricketPitch.outcome_swap] at h
  have h2 := congrArg SetTheory.PGame.MisereOutcome.swap h
  simpa using h2

/-- If `G` is a reduced board with `minOddVal G.left = minOddVal G.right < ⊤`, then
`G.outcome = .N`. -/
theorem second_pitch_N {G : CricketPitch} (hred : G.IsReduced)
    (heq : minOddVal G.left = minOddVal G.right) (hlt : minOddVal G.left < ⊤) :
    G.outcome = .N := by
  have hred' := CricketPitch.isReduced_iff.mp hred
  refine CricketPitch.outcome_eq_N_iff.mpr ⟨?_, ?_⟩
  · exact winsLeftFirst_of_minOddVal_le hred'.1 hlt heq.le
  · exact winsRightFirst_of_minOddVal_le hred'.2 (heq ▸ hlt) heq.ge

/-- If `G` is a nonempty reduced board with `minOddVal G.left = minOddVal G.right = ⊤`, then
`G.outcome = .P`. -/
theorem second_pitch_P {G : CricketPitch} (hred : G.IsReduced) (hL : G.left ≠ [])
    (hR : G.right ≠ []) (hLtop : minOddVal G.left = ⊤) (hRtop : minOddVal G.right = ⊤) :
    G.outcome = .P := by
  have hred' := CricketPitch.isReduced_iff.mp hred
  refine CricketPitch.outcome_eq_P_iff.mpr ⟨?_, ?_⟩
  · exact winsLeftFirst_eq_false_of_minOddVal_eq_top hL hR hred'.2 hLtop
  · rw [CricketPitch.winsRightFirst_def]
    exact winsLeftFirst_eq_false_of_minOddVal_eq_top (G := G.swap)
      (by simpa [CricketPitch.swap_left] using hR)
      (by simpa [CricketPitch.swap_right] using hL)
      (by simpa [CricketPitch.swap_right] using hred'.1)
      (by simpa [CricketPitch.swap_left] using hRtop)

/-- Complete misère outcome classification for any reduced Cricket Pitch position `G = α ⊙ β` with
both sides nonempty in terms of `minOddVal G.left` and `minOddVal G.right`. -/
theorem second_pitch {G : CricketPitch} (hred : G.IsReduced) (hL : G.left ≠ [])
    (hR : G.right ≠ []) :
    (minOddVal G.left < minOddVal G.right → G.outcome = .L) ∧
    (minOddVal G.right < minOddVal G.left → G.outcome = .R) ∧
    (minOddVal G.left = minOddVal G.right → minOddVal G.left < ⊤ → G.outcome = .N) ∧
    (minOddVal G.left = ⊤ → minOddVal G.right = ⊤ → G.outcome = .P) :=
  ⟨second_pitch_L hred hR,
   second_pitch_R hred hL,
   second_pitch_N hred,
   second_pitch_P hred hL hR⟩

/-- Bidirectional outcome characterization for any nonempty reduced Cricket Pitch position. -/
theorem second_pitch_iff {G : CricketPitch} (hred : G.IsReduced) (hL : G.left ≠ [])
    (hR : G.right ≠ []) :
    (G.outcome = .L ↔ minOddVal G.left < minOddVal G.right) ∧
    (G.outcome = .R ↔ minOddVal G.right < minOddVal G.left) ∧
    (G.outcome = .N ↔ minOddVal G.left = minOddVal G.right ∧ minOddVal G.left < ⊤) ∧
    (G.outcome = .P ↔ minOddVal G.left = ⊤ ∧ minOddVal G.right = ⊤) := by
  rcases lt_trichotomy (minOddVal G.left) (minOddVal G.right) with hlt | heq | hgt
  · have ho := second_pitch_L hred hR hlt
    refine ⟨⟨fun _ ↦ hlt, fun _ ↦ ho⟩,
      ⟨fun c ↦ (by rw [ho] at c; cases c), fun c ↦ (not_lt_of_gt hlt c).elim⟩,
      ⟨fun c ↦ (by rw [ho] at c; cases c), fun ⟨c, _⟩ ↦ (hlt.ne c).elim⟩,
      ⟨fun c ↦ (by rw [ho] at c; cases c), fun ⟨c1, c2⟩ ↦ (hlt.ne (c1.trans c2.symm)).elim⟩⟩
  · by_cases htop : minOddVal G.left = ⊤
    · have hRtop : minOddVal G.right = ⊤ := heq.symm.trans htop
      have ho := second_pitch_P hred hL hR htop hRtop
      refine ⟨⟨fun c ↦ (by rw [ho] at c; cases c), fun c ↦ (c.ne heq).elim⟩,
        ⟨fun c ↦ (by rw [ho] at c; cases c), fun c ↦ (c.ne heq.symm).elim⟩,
        ⟨fun c ↦ (by rw [ho] at c; cases c), fun ⟨_, c⟩ ↦ (c.ne htop).elim⟩,
        ⟨fun _ ↦ ⟨htop, hRtop⟩, fun _ ↦ ho⟩⟩
    · have hlt : minOddVal G.left < ⊤ := lt_top_iff_ne_top.mpr htop
      have ho := second_pitch_N hred heq hlt
      refine ⟨⟨fun c ↦ (by rw [ho] at c; cases c), fun c ↦ (c.ne heq).elim⟩,
        ⟨fun c ↦ (by rw [ho] at c; cases c), fun c ↦ (c.ne heq.symm).elim⟩,
        ⟨fun _ ↦ ⟨heq, hlt⟩, fun _ ↦ ho⟩,
        ⟨fun c ↦ (by rw [ho] at c; cases c), fun ⟨c, _⟩ ↦ (htop c).elim⟩⟩
  · have ho := second_pitch_R hred hL hgt
    refine ⟨⟨fun c ↦ (by rw [ho] at c; cases c), fun c ↦ (not_lt_of_gt hgt c).elim⟩,
      ⟨fun _ ↦ hgt, fun _ ↦ ho⟩,
      ⟨fun c ↦ (by rw [ho] at c; cases c), fun ⟨c, _⟩ ↦ (hgt.ne c.symm).elim⟩,
      ⟨fun c ↦ (by rw [ho] at c; cases c), fun ⟨c1, c2⟩ ↦ (hgt.ne (c2.trans c1.symm)).elim⟩⟩

/-! ### 4. Worked challenge positions -/

/-- `1,1,6,2,4,5 ⊙ 4,3,3,4,6` reduces to `6,2,4,5 ⊙ 4,3,3,4,6` with `M(α) = 5` and `M(β) = 3`,
so its outcome is `R` and Right wins by rolling right over `3` bumps (`b_1, b_2, b_3`). -/
theorem challenge_example_one :
    let G : CricketPitch := ⟨[5, 4, 2, 6, 1, 1], [4, 3, 3, 4, 6]⟩
    let G_red : CricketPitch := ⟨[5, 4, 2, 6], [4, 3, 3, 4, 6]⟩
    G.outcome = G_red.outcome ∧
      minOddVal G_red.left = 5 ∧ minOddVal G_red.right = 3 ∧
      G.outcome = .R ∧ (G_red.rollRight 3).winsLeftFirst = false ∧
      (G.rollRight 3).winsLeftFirst = false := by
  dsimp only
  let G : CricketPitch := ⟨[5, 4, 2, 6, 1, 1], [4, 3, 3, 4, 6]⟩
  let G_red : CricketPitch := ⟨[5, 4, 2, 6], [4, 3, 3, 4, 6]⟩
  have hG_eq : G = ⟨[5, 4, 2, 6] ++ [1, 1], [4, 3, 3, 4, 6]⟩ := rfl
  have hodd : ∀ x ∈ ([1, 1] : List ℕ+), Odd x.val := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  have hout_eq : G.outcome = G_red.outcome := by
    rw [hG_eq]
    exact outcome_append_all_odd_left (by simp) hodd
  have hMα : minOddVal G_red.left = 5 := by decide
  have hMβ : minOddVal G_red.right = 3 := by decide
  have hred : G_red.IsReduced := by
    rw [CricketPitch.isReduced_iff]
    exact ⟨by simp only [G_red, seqIsReduced_cons_cons, seqIsReduced_singleton]; decide,
      by simp only [G_red, seqIsReduced_cons_cons, seqIsReduced_singleton]; decide⟩
  have hR_out : G_red.outcome = .R :=
    second_pitch_R hred (by simp [G_red]) (by rw [hMα, hMβ]; decide)
  have hsteps : G_red.rightBasicSteps = 3 := by
    rw [CricketPitch.rightBasicSteps_def, CricketPitch.swap_mk]
    decide
  have hmove_red : (G_red.rollRight 3).winsLeftFirst = false := by
    have hbm := rightBasicMove_winsLeftFirst_eq_false (G := G_red)
      (CricketPitch.isReduced_iff.mp hred).2 (by rw [hMβ]; exact ENat.natCast_lt_top 3)
      (by rw [hMα, hMβ]; decide)
    rw [CricketPitch.rightBasicMove_def, hsteps] at hbm
    exact hbm
  have hpos3 : ∀ y ∈ ([2, 2, 3] : List ℕ), 0 < y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  have hroll_red : G_red.rollRight 3 = ⟨[2, 2, 3, 5, 4, 2, 6], [4, 6]⟩ := by
    apply CricketPitch.ext
    · rw [CricketPitch.rollRight_left]
      change cleanList ([2, 2, 3] ++ ([5, 4, 2, 6] : List ℕ+).map (·.val)) = _
      rw [cleanList_append_of_pos hpos3, cleanList_map_val]
      rw [cleanList_succ_cons, cleanList_succ_cons, cleanList_succ_cons, cleanList_nil]
      rfl
    · rw [CricketPitch.rollRight_right]; rfl
  have hroll_G : G.rollRight 3 = ⟨[2, 2, 3, 5, 4, 2, 6] ++ [1, 1], [4, 6]⟩ := by
    apply CricketPitch.ext
    · rw [CricketPitch.rollRight_left]
      change cleanList ([2, 2, 3] ++ ([5, 4, 2, 6, 1, 1] : List ℕ+).map (·.val)) = _
      rw [cleanList_append_of_pos hpos3, cleanList_map_val]
      rw [cleanList_succ_cons, cleanList_succ_cons, cleanList_succ_cons, cleanList_nil]
      rfl
    · rw [CricketPitch.rollRight_right]; rfl
  have hmove_G : (G.rollRight 3).winsLeftFirst = false := by
    rw [hroll_G]
    have hswap := outcome_append_all_odd_left (α := [2, 2, 3, 5, 4, 2, 6])
      (β := [4, 6]) (γ := [1, 1]) (by simp) hodd
    have hL_eq : (⟨[2, 2, 3, 5, 4, 2, 6] ++ [1, 1], [4, 6]⟩ : CricketPitch).winsLeftFirst =
        (⟨[2, 2, 3, 5, 4, 2, 6], [4, 6]⟩ : CricketPitch).winsLeftFirst := by
      have h1 := CricketPitch.outcome_def
        (⟨[2, 2, 3, 5, 4, 2, 6] ++ [1, 1], [4, 6]⟩ : CricketPitch)
      have h2 := CricketPitch.outcome_def (⟨[2, 2, 3, 5, 4, 2, 6], [4, 6]⟩ : CricketPitch)
      rw [h1, h2] at hswap
      cases ha : (⟨[2, 2, 3, 5, 4, 2, 6] ++ [1, 1], [4, 6]⟩ : CricketPitch).winsLeftFirst <;>
        cases hb : (⟨[2, 2, 3, 5, 4, 2, 6], [4, 6]⟩ : CricketPitch).winsLeftFirst <;>
        cases hc : (⟨[2, 2, 3, 5, 4, 2, 6] ++ [1, 1], [4, 6]⟩ : CricketPitch).winsRightFirst <;>
        cases hd : (⟨[2, 2, 3, 5, 4, 2, 6], [4, 6]⟩ : CricketPitch).winsRightFirst <;>
        simp_all
    rw [hL_eq, ← hroll_red]
    exact hmove_red
  exact ⟨hout_eq, hMα, hMβ, hout_eq.trans hR_out, hmove_red, hmove_G⟩

/-- The reduced board `6,4,2,1 ⊙ 2,3,5,7,8` has `M(α) = 1` and `M(β) = ⊤`, so its outcome is `L`
and Left wins by rolling left over `2` bumps (`a_1, a_2`). -/
theorem challenge_example_two_sec4 :
    let G : CricketPitch := ⟨[1, 2, 4, 6], [2, 3, 5, 7, 8]⟩
    G.IsReduced ∧ minOddVal G.left = 1 ∧ minOddVal G.right = ⊤ ∧
      G.outcome = .L ∧ (G.rollLeft 2).winsRightFirst = false := by
  dsimp only
  let G : CricketPitch := ⟨[1, 2, 4, 6], [2, 3, 5, 7, 8]⟩
  have hred : G.IsReduced := by
    rw [CricketPitch.isReduced_iff]
    exact ⟨by simp only [G, seqIsReduced_cons_cons, seqIsReduced_singleton]; decide,
      by simp only [G, seqIsReduced_cons_cons, seqIsReduced_singleton]; decide⟩
  have hMα : minOddVal G.left = 1 := by decide
  have hMβ : minOddVal G.right = ⊤ := by decide
  have hout : G.outcome = .L :=
    second_pitch_L hred (by simp [G]) (by rw [hMα, hMβ]; exact ENat.one_lt_top)
  have hsteps : G.leftBasicSteps = 2 := by decide
  have hmove : (G.rollLeft 2).winsRightFirst = false := by
    have hbm := leftBasicMove_winsRightFirst_eq_false (G := G)
      (CricketPitch.isReduced_iff.mp hred).1 (by rw [hMα]; exact ENat.one_lt_top)
      (by rw [hMα, hMβ]; exact le_top)
    rw [CricketPitch.leftBasicMove_def, hsteps] at hbm
    exact hbm
  exact ⟨hred, hMα, hMβ, hout, hmove⟩

/-- The reduced board `6,4,2,1 ⊙ 1,3,5,7,8` has `M(α) = M(β) = 1`, so its outcome is `N`
(in particular not `L`), with Left winning moving first via `rollLeft 2` and Right winning moving
first via `rollRight 2`. -/
theorem challenge_example_two_sec1 :
    let G : CricketPitch := ⟨[1, 2, 4, 6], [1, 3, 5, 7, 8]⟩
    G.IsReduced ∧ minOddVal G.left = 1 ∧ minOddVal G.right = 1 ∧
      G.outcome = .N ∧ G.outcome ≠ .L ∧
      (G.rollLeft 2).winsRightFirst = false ∧ (G.rollRight 2).winsLeftFirst = false := by
  dsimp only
  let G : CricketPitch := ⟨[1, 2, 4, 6], [1, 3, 5, 7, 8]⟩
  have hred : G.IsReduced := by
    rw [CricketPitch.isReduced_iff]
    exact ⟨by simp only [G, seqIsReduced_cons_cons, seqIsReduced_singleton]; decide,
      by simp only [G, seqIsReduced_cons_cons, seqIsReduced_singleton]; decide⟩
  have hMα : minOddVal G.left = 1 := by decide
  have hMβ : minOddVal G.right = 1 := by decide
  have hout : G.outcome = .N :=
    second_pitch_N hred (hMα.trans hMβ.symm) (by rw [hMα]; exact ENat.one_lt_top)
  have hLsteps : G.leftBasicSteps = 2 := by decide
  have hRsteps : G.rightBasicSteps = 2 := by
    rw [CricketPitch.rightBasicSteps_def, CricketPitch.swap_mk]
    decide
  have hLmove : (G.rollLeft 2).winsRightFirst = false := by
    have hbm := leftBasicMove_winsRightFirst_eq_false (G := G)
      (CricketPitch.isReduced_iff.mp hred).1 (by rw [hMα]; exact ENat.one_lt_top)
      (by rw [hMα, hMβ])
    rw [CricketPitch.leftBasicMove_def, hLsteps] at hbm
    exact hbm
  have hRmove : (G.rollRight 2).winsLeftFirst = false := by
    have hbm := rightBasicMove_winsLeftFirst_eq_false (G := G)
      (CricketPitch.isReduced_iff.mp hred).2 (by rw [hMβ]; exact ENat.one_lt_top)
      (by rw [hMα, hMβ])
    rw [CricketPitch.rightBasicMove_def, hRsteps] at hbm
    exact hbm
  exact ⟨hred, hMα, hMβ, hout, by rw [hout]; decide, hLmove, hRmove⟩

end Papers.arxiv_2411_17518
