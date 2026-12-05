module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Parlett, "Fixed Point Homing
   Shuffles", arXiv:2410.22548, https://arxiv.org/abs/2410.22548, DOI:
   https://doi.org/10.46298/dmtcs.14653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.LadderDuality
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2410_22548.Core

/-!
# Homing Shuffle Examples, One-Line Notation, and Interval Identities

This module formalizes Sections 1.1, 2, and 3 of Jonathan Parlett, *Fixed Point Homing Shuffles*
(`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI `10.46298/dmtcs.14653`, `main.tex`, lines
104--262) in Lean under standard Lean axioms.

## Main declarations

- `oneLine`, `oneLineList`, `oneLine_injective`, `oneLineList_injective`, `s3_swap_oneLineList`:
  1-based one-line notation for permutations of `Fin n` and explicit `S_3` transposition check.
- `isHomingShuffle_iff_oneLine`: 1-based one-line characterization of `IsHomingShuffle`.
- `transpositionShuffle_apply_eq`, `transpositionShuffle_examp1_trajectory`: transposition shuffle
  laws and `S_5` trajectory of `(2, 3, 4, 1, 5)`.
- `mckinleyShuffle_apply_eq`, `mckinleyShuffle_s5_trajectory`, `perm34215`,
  `mckinleyShuffle_intro_trajectory`: McKinley's shuffle laws and `S_5` trajectories.
- `prefixRevPerm_val_eq_prefixRevIdx`, `prefixRevPerm_oneLine`: coordinate bridge to
  `ProbabilityTheory.prefixRevIdx` and 1-based prefix reflection `r_m`.
- `topswopsShuffle_apply_eq`, `topswopsShuffle_s5_trajectory`, `topswopsShuffle_intro_trajectory`,
  `perm43215`, `topswopsShuffle_perm43215`: Conway's topswops shuffle laws, `S_5` trajectories
  terminating without sorting, and single-step check on `(4, 3, 2, 1, 5)`.
- `prop1_tail_interval`, `prop1_prefix_closed`, `prop1_prefix_open`,
  `prop1_tail_interval_oneLine`, `prop1_prefix_closed_oneLine`, `prop1_prefix_open_oneLine`,
  `prop1_tail_interval_nat`, `prop1_prefix_closed_nat`, `prop1_prefix_open_nat`: interval and
  prefix image invariance identities (Proposition 3.6).

## Source correspondence

- Section 1.1 (Card Games, `main.tex`, lines 104--113): `topswopsShuffle_intro_trajectory`,
  `mckinleyShuffle_intro_trajectory`, `topswopsShuffle_perm43215`.
- Section 2 (Notations, `main.tex`, lines 120--129): `oneLine`, `oneLineList`,
  `s3_swap_oneLineList`.
- Section 3, Definition 3.1 (`main.tex`, lines 135--143): `isHomingShuffle_iff_oneLine`.
- Section 3, Example 3.2 (`main.tex`, lines 148--170): `transpositionShuffle_apply_eq`,
  `transpositionShuffle_examp1_trajectory`.
- Section 3, McKinley's Shuffle (`main.tex`, lines 172--193): `mckinleyShuffle_apply_eq`,
  `mckinleyShuffle_s5_trajectory`.
- Section 3, Reflections `r_m` (`main.tex`, lines 196--206): `prefixRevPerm_val_eq_prefixRevIdx`,
  `prefixRevPerm_oneLine`.
- Section 3, Topswops (`main.tex`, lines 208--224): `topswopsShuffle_apply_eq`,
  `topswopsShuffle_s5_trajectory`.
- Section 3, Proposition 3.6 (`main.tex`, lines 227--262): `prop1_tail_interval`,
  `prop1_prefix_closed`, `prop1_prefix_open`, and their `oneLine` and `ℕ`-interval forms.
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm PaperLib.Equiv.Perm

/-! ### Section 2: One-line notation -/

section OneLine

/-- The 1-based one-line notation `i ↦ w(i) + 1` of a permutation `w : Perm (Fin n)`. -/
def oneLine {n : ℕ} (w : Perm (Fin n)) : Fin n → ℕ :=
  fun i ↦ (w i : ℕ) + 1

theorem oneLine_def {n : ℕ} (w : Perm (Fin n)) :
    oneLine w = fun i ↦ (w i : ℕ) + 1 := rfl

@[simp, grind =] theorem oneLine_apply {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    oneLine w i = (w i : ℕ) + 1 := rfl

@[simp] theorem oneLine_one {n : ℕ} (i : Fin n) :
    oneLine (1 : Perm (Fin n)) i = (i : ℕ) + 1 := rfl

theorem oneLine_mul {n : ℕ} (a b : Perm (Fin n)) (i : Fin n) :
    oneLine (a * b) i = oneLine a (b i) := rfl

/-- Distinct permutations have distinct one-line notations. -/
theorem oneLine_injective {n : ℕ} : Function.Injective (oneLine (n := n)) := by
  intro u v huv
  ext i
  have h := congrFun huv i
  simp only [oneLine_apply, Nat.add_right_cancel_iff] at h
  exact h

/-- The 1-based one-line list `[w 0 + 1, ..., w (n - 1) + 1]` of `w : Perm (Fin n)`. -/
def oneLineList {n : ℕ} (w : Perm (Fin n)) : List ℕ :=
  List.ofFn (oneLine w)

theorem oneLineList_def {n : ℕ} (w : Perm (Fin n)) :
    oneLineList w = List.ofFn (oneLine w) := rfl

@[simp] theorem oneLineList_length {n : ℕ} (w : Perm (Fin n)) :
    (oneLineList w).length = n := by
  simp [oneLineList_def]

@[simp] theorem oneLineList_getElem {n : ℕ} (w : Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (oneLineList w)[i]'(by simpa using hi) = (w ⟨i, hi⟩ : ℕ) + 1 := by
  simp [oneLineList_def]

/-- Distinct permutations have distinct one-line lists. -/
theorem oneLineList_injective {n : ℕ} : Function.Injective (oneLineList (n := n)) := by
  intro u v huv
  apply oneLine_injective
  funext i
  have h := congrArg (fun l : List ℕ ↦ l[i.1]?) huv
  simpa [oneLineList_def] using h

/-- Section 2 one-line example: the transposition `t_{1,2}` in `S_3` has one-line notation
`(2, 1, 3)`. -/
theorem s3_swap_oneLineList : oneLineList (Equiv.swap (0 : Fin 3) 1) = [2, 1, 3] := by
  decide

end OneLine

/-! ### Section 3: One-line homing-shuffle characterization and small-deck trajectories -/

section HomingShuffleExamples

/-- One-line formulation of `IsHomingShuffle`. -/
theorem isHomingShuffle_iff_oneLine {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n)) :
    IsHomingShuffle F ↔
      ∀ w : Perm (Fin n),
        let k := w 0
        oneLine (F w) k = oneLine w 0 ∧ ∀ i : Fin n, k < i → oneLine (F w) i = oneLine w i := by
  rw [isHomingShuffle_iff]
  refine forall_congr' fun w ↦ and_congr ?_ (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
  · simp [oneLine_apply, Fin.ext_iff]
  · simp [oneLine_apply, Fin.ext_iff]

private lemma not_homingSorts_of_terminates_ne_one {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)}
    (hterm : HomingTerminates F w 3)
    (h0 : w ≠ 1) (h1 : F^[1] w ≠ 1) (h2 : F^[2] w ≠ 1) (h3 : F^[3] w ≠ 1) :
    ¬ HomingSorts F w := by
  rintro ⟨m, hm⟩
  rcases le_or_gt 3 m with hm3 | hm3
  · rw [hF.iterate_eq_of_homingTerminates hterm hm3] at hm
    exact h3 hm
  · match m with
    | 0 => exact h0 hm
    | 1 => exact h1 hm
    | 2 => exact h2 hm

/-- Defining homing and tail-preservation identities for `transpositionShuffle`. -/
theorem transpositionShuffle_apply_eq {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    transpositionShuffle w (w 0) = w 0 ∧
      ∀ {i : Fin n}, w 0 < i → transpositionShuffle w i = w i :=
  ⟨transpositionShuffle_apply_apply_zero w, fun hi ↦
    transpositionShuffle_apply_of_ne w
      (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) hi)) hi.ne'⟩

/-- In 1-based notation, `Fin.cycleRange (3 : Fin 5)` represents `(2, 3, 4, 1, 5)`. -/
theorem oneLineList_cycleRange_three :
    oneLineList (Fin.cycleRange (3 : Fin 5)) = [2, 3, 4, 1, 5] := by
  decide

/-- Three-step trajectory of `transpositionShuffle` on `w = (2, 3, 4, 1, 5)` in `S_5`. -/
theorem transpositionShuffle_examp1_trajectory :
    let w : Perm (Fin 5) := Fin.cycleRange 3
    oneLineList w = [2, 3, 4, 1, 5] ∧
      oneLineList (transpositionShuffle^[1] w) = [3, 2, 4, 1, 5] ∧
      oneLineList (transpositionShuffle^[2] w) = [4, 2, 3, 1, 5] ∧
      oneLineList (transpositionShuffle^[3] w) = [1, 2, 3, 4, 5] ∧
      transpositionShuffle^[3] w = 1 ∧
      HomingTerminates transpositionShuffle w 3 ∧
      HomingSorts transpositionShuffle w := by
  refine ⟨oneLineList_cycleRange_three, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [homingTerminates_iff]
    decide
  · exact ⟨3, by decide⟩

/-- Defining homing, tail-preservation, and prefix-shift identities for `mckinleyShuffle`. -/
theorem mckinleyShuffle_apply_eq {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    mckinleyShuffle w (w 0) = w 0 ∧
      (∀ {i : Fin n}, w 0 < i → mckinleyShuffle w i = w i) ∧
      (∀ {i : Fin n}, i < w 0 → mckinleyShuffle w i = w (i + 1)) :=
  ⟨mckinleyShuffle_apply_apply_zero w,
    fun hi ↦ mckinleyShuffle_apply_of_gt w hi,
    fun hi ↦ mckinleyShuffle_apply_of_lt w hi⟩

/-- Seven-step trajectory of `mckinleyShuffle` on `w = (2, 3, 4, 1, 5)` in `S_5`. -/
theorem mckinleyShuffle_s5_trajectory :
    let w : Perm (Fin 5) := Fin.cycleRange 3
    oneLineList w = [2, 3, 4, 1, 5] ∧
      oneLineList (mckinleyShuffle^[1] w) = [3, 2, 4, 1, 5] ∧
      oneLineList (mckinleyShuffle^[2] w) = [2, 4, 3, 1, 5] ∧
      oneLineList (mckinleyShuffle^[3] w) = [4, 2, 3, 1, 5] ∧
      oneLineList (mckinleyShuffle^[4] w) = [2, 3, 1, 4, 5] ∧
      oneLineList (mckinleyShuffle^[5] w) = [3, 2, 1, 4, 5] ∧
      oneLineList (mckinleyShuffle^[6] w) = [2, 1, 3, 4, 5] ∧
      oneLineList (mckinleyShuffle^[7] w) = [1, 2, 3, 4, 5] ∧
      mckinleyShuffle^[7] w = 1 ∧
      HomingTerminates mckinleyShuffle w 7 ∧
      HomingSorts mckinleyShuffle w := by
  let w : Perm (Fin 5) := Fin.cycleRange 3
  have h1 : mckinleyShuffle^[1] w = Equiv.swap 0 2 * Equiv.swap 2 3 := by decide
  have h2 : mckinleyShuffle^[2] w = Equiv.swap 0 1 * Equiv.swap 1 3 := by
    rw [Function.iterate_succ_apply', h1]; decide
  have h3 : mckinleyShuffle^[3] w = Equiv.swap 0 3 := by
    rw [Function.iterate_succ_apply', h2]; decide
  have h4 : mckinleyShuffle^[4] w = Fin.cycleRange 2 := by
    rw [Function.iterate_succ_apply', h3]; decide
  have h5 : mckinleyShuffle^[5] w = Equiv.swap 0 2 := by
    rw [Function.iterate_succ_apply', h4]; decide
  have h6 : mckinleyShuffle^[6] w = Equiv.swap 0 1 := by
    rw [Function.iterate_succ_apply', h5]; decide
  have h7 : mckinleyShuffle^[7] w = 1 := by
    rw [Function.iterate_succ_apply', h6]; decide
  refine ⟨oneLineList_cycleRange_three, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, ⟨7, h7⟩⟩
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide
  · rw [h5]; decide
  · rw [h6]; decide
  · rw [h7]; decide
  · rw [homingTerminates_iff, h7]; rfl

/-- The `S_5` permutation `(3, 4, 2, 1, 5)` from the introductory card-game traces. -/
def perm34215 : Perm (Fin 5) :=
  Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3

theorem perm34215_def :
    perm34215 = Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 := rfl

@[simp] theorem oneLineList_perm34215 : oneLineList perm34215 = [3, 4, 2, 1, 5] := by
  decide

/-- Five-step trajectory of `mckinleyShuffle` on `(3, 4, 2, 1, 5)` from Section 1.1. -/
theorem mckinleyShuffle_intro_trajectory :
    oneLineList perm34215 = [3, 4, 2, 1, 5] ∧
      oneLineList (mckinleyShuffle^[1] perm34215) = [4, 2, 3, 1, 5] ∧
      oneLineList (mckinleyShuffle^[2] perm34215) = [2, 3, 1, 4, 5] ∧
      oneLineList (mckinleyShuffle^[3] perm34215) = [3, 2, 1, 4, 5] ∧
      oneLineList (mckinleyShuffle^[4] perm34215) = [2, 1, 3, 4, 5] ∧
      oneLineList (mckinleyShuffle^[5] perm34215) = [1, 2, 3, 4, 5] ∧
      mckinleyShuffle^[5] perm34215 = 1 ∧
      HomingTerminates mckinleyShuffle perm34215 5 ∧
      HomingSorts mckinleyShuffle perm34215 := by
  have h1 : mckinleyShuffle^[1] perm34215 = Equiv.swap 0 3 := by decide
  have h2 : mckinleyShuffle^[2] perm34215 = Fin.cycleRange 2 := by
    rw [Function.iterate_succ_apply', h1]; decide
  have h3 : mckinleyShuffle^[3] perm34215 = Equiv.swap 0 2 := by
    rw [Function.iterate_succ_apply', h2]; decide
  have h4 : mckinleyShuffle^[4] perm34215 = Equiv.swap 0 1 := by
    rw [Function.iterate_succ_apply', h3]; decide
  have h5 : mckinleyShuffle^[5] perm34215 = 1 := by
    rw [Function.iterate_succ_apply', h4]; decide
  refine ⟨oneLineList_perm34215, ?_, ?_, ?_, ?_, ?_, h5, ?_, ⟨5, h5⟩⟩
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide
  · rw [h5]; decide
  · rw [homingTerminates_iff, h5]; rfl

/-- Coordinate bridge identifying `Equiv.Perm.prefixRevPerm m` on `Fin n` with
`ProbabilityTheory.prefixRevIdx (m.1 + 1)`. -/
theorem prefixRevPerm_val_eq_prefixRevIdx {n : ℕ} (m i : Fin n) :
    (prefixRevPerm m i).1 = ProbabilityTheory.prefixRevIdx (m.1 + 1) i.1 := by
  rw [prefixRevPerm_val_eq, ProbabilityTheory.prefixRevIdx_apply]
  have hlt : i.1 < m.1 + 1 ↔ i ≤ m := by
    rw [Fin.le_iff_val_le_val]
    omega
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, ite_eq_left (hlt.mpr hi)]
    omega
  · rw [ite_eq_right hi, ite_eq_right fun h ↦ hi (hlt.mp h)]

/-- Unified 1-based formula `r_m(i) = m - i + 1` for `i ≤ m` and `i` otherwise. -/
theorem prefixRevPerm_oneLine {n : ℕ} (m i : Fin n) :
    oneLine (prefixRevPerm m) i =
      if i ≤ m then (m.1 + 1) - (i.1 + 1) + 1 else i.1 + 1 := by
  rw [oneLine_apply, prefixRevPerm_val_eq]
  split_ifs with hi
  · have hle : i.1 ≤ m.1 := Fin.le_iff_val_le_val.mp hi
    omega
  · rfl

/-- Defining homing and tail-preservation identities for `topswopsShuffle`. -/
theorem topswopsShuffle_apply_eq {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    topswopsShuffle w (w 0) = w 0 ∧
      ∀ {i : Fin n}, w 0 < i → topswopsShuffle w i = w i :=
  ⟨topswopsShuffle_apply_apply_zero w, fun hi ↦ topswopsShuffle_apply_of_gt w hi⟩

/-- Three-step topswops trajectory on `w = (2, 3, 4, 1, 5)`, terminating at `(1, 3, 2, 4, 5)`
without sorting. -/
theorem topswopsShuffle_s5_trajectory :
    let w : Perm (Fin 5) := Fin.cycleRange 3
    oneLineList w = [2, 3, 4, 1, 5] ∧
      oneLineList (topswopsShuffle^[1] w) = [3, 2, 4, 1, 5] ∧
      oneLineList (topswopsShuffle^[2] w) = [4, 2, 3, 1, 5] ∧
      oneLineList (topswopsShuffle^[3] w) = [1, 3, 2, 4, 5] ∧
      HomingTerminates topswopsShuffle w 3 ∧
      ¬ HomingSorts topswopsShuffle w := by
  have hterm : HomingTerminates topswopsShuffle (Fin.cycleRange (3 : Fin 5)) 3 := by
    rw [homingTerminates_iff]
    decide
  refine ⟨oneLineList_cycleRange_three, by decide, by decide, by decide, hterm, ?_⟩
  exact not_homingSorts_of_terminates_ne_one isHomingShuffle_topswopsShuffle hterm
    (by decide) (by decide) (by decide) (by decide)

/-- Three-step topswops trajectory on `(3, 4, 2, 1, 5)` from Section 1.1, terminating at
`(1, 3, 2, 4, 5)` without sorting. -/
theorem topswopsShuffle_intro_trajectory :
    oneLineList perm34215 = [3, 4, 2, 1, 5] ∧
      oneLineList (topswopsShuffle^[1] perm34215) = [2, 4, 3, 1, 5] ∧
      oneLineList (topswopsShuffle^[2] perm34215) = [4, 2, 3, 1, 5] ∧
      oneLineList (topswopsShuffle^[3] perm34215) = [1, 3, 2, 4, 5] ∧
      HomingTerminates topswopsShuffle perm34215 3 ∧
      ¬ HomingSorts topswopsShuffle perm34215 := by
  have hterm : HomingTerminates topswopsShuffle perm34215 3 := by
    rw [homingTerminates_iff]
    decide
  refine ⟨oneLineList_perm34215, by decide, by decide, by decide, hterm, ?_⟩
  exact not_homingSorts_of_terminates_ne_one isHomingShuffle_topswopsShuffle hterm
    (by decide) (by decide) (by decide) (by decide)

/-- The `S_5` permutation `(4, 3, 2, 1, 5)`. -/
def perm43215 : Perm (Fin 5) :=
  Equiv.swap 0 3 * Equiv.swap 1 2

theorem perm43215_def :
    perm43215 = Equiv.swap 0 3 * Equiv.swap 1 2 := rfl

@[simp] theorem oneLineList_perm43215 : oneLineList perm43215 = [4, 3, 2, 1, 5] := by
  decide

/-- Topswops sends `(4, 3, 2, 1, 5)` directly to the identity `(1, 2, 3, 4, 5)` in one step. -/
theorem topswopsShuffle_perm43215 :
    oneLineList (topswopsShuffle perm43215) = [1, 2, 3, 4, 5] ∧
      topswopsShuffle perm43215 = 1 :=
  ⟨by decide, by decide⟩

end HomingShuffleExamples

/-! ### Section 3: Proposition `prop1` (Interval and prefix image invariance) -/

section IntervalInvariance

/-- A homing shuffle fixes the image of `[i, j]` whenever `w 0 < i` (generalizing the source's
`i ≤ j` condition; for `j < i` both intervals are empty). -/
theorem prop1_tail_interval {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) {i j : Fin n} (hi : w 0 < i) :
    (Finset.Icc i j).image (F w) = (Finset.Icc i j).image w := by
  refine Finset.image_congr fun k hk ↦ ?_
  exact hF.apply_of_gt w (lt_of_lt_of_le hi (Finset.mem_Icc.mp hk).1)

/-- A homing shuffle fixes the image of `[0, i]` whenever `w 0 ≤ i`. -/
theorem prop1_prefix_closed {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) {i : Fin n} (hi : w 0 ≤ i) :
    (Finset.Iic i).image (F w) = (Finset.Iic i).image w := by
  have hiff : ∀ (σ : Perm (Fin n)) (y : Fin n),
      y ∈ (Finset.Iic i).image σ ↔ ¬ ∃ x : Fin n, i < x ∧ σ x = y := by
    intro σ y
    simp only [Finset.mem_image, Finset.mem_Iic, not_exists, not_and]
    refine ⟨fun ⟨x, hxi, hxy⟩ x' hx' hxy' ↦ ?_, fun h ↦ ?_⟩
    · exact hx'.not_ge (σ.injective (hxy'.trans hxy.symm) ▸ hxi)
    · refine ⟨σ.symm y, not_lt.mp fun hlt ↦ h (σ.symm y) hlt (σ.apply_symm_apply y), ?_⟩
      exact σ.apply_symm_apply y
  ext y
  rw [hiff (F w) y, hiff w y]
  refine not_congr (exists_congr fun x ↦ and_congr_right fun hx ↦ ?_)
  rw [hF.apply_of_gt w (lt_of_le_of_lt hi hx)]

/-- Under a homing shuffle, the image of `[0, w 0)` under `F w` equals the image of `[0, w 0]`
under `w` with `w 0` removed. -/
theorem prop1_prefix_open {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    (Finset.Iio (w 0)).image (F w) = (Finset.Iic (w 0)).image w \ {w 0} := by
  have hIio : Finset.Iio (w 0) = (Finset.Iic (w 0)).erase (w 0) := by
    ext x
    simp [lt_iff_le_and_ne]
  rw [hIio, Finset.image_erase (F w).injective, hF.apply_apply_zero w, Finset.erase_eq,
    prop1_prefix_closed hF w le_rfl]

private lemma succ_val_injective (n : ℕ) :
    Function.Injective (fun x : Fin n ↦ x.1 + 1) :=
  fun _ _ h ↦ Fin.ext (Nat.succ.inj h)

private lemma image_succ_val_eq_image_oneLine {n : ℕ} (s : Finset (Fin n)) (σ : Perm (Fin n)) :
    (s.image σ).image (fun x : Fin n ↦ x.1 + 1) = s.image (oneLine σ) := by
  rw [Finset.image_image]
  rfl

/-- One-line version of `prop1_tail_interval` (generalizing the source's `i ≤ j` condition). -/
theorem prop1_tail_interval_oneLine {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) {i j : Fin n} (hi : w 0 < i) :
    (Finset.Icc i j).image (oneLine (F w)) = (Finset.Icc i j).image (oneLine w) := by
  rw [← image_succ_val_eq_image_oneLine, ← image_succ_val_eq_image_oneLine,
    prop1_tail_interval hF w hi]

/-- One-line version of `prop1_prefix_closed`. -/
theorem prop1_prefix_closed_oneLine {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) {i : Fin n} (hi : w 0 ≤ i) :
    (Finset.Iic i).image (oneLine (F w)) = (Finset.Iic i).image (oneLine w) := by
  rw [← image_succ_val_eq_image_oneLine, ← image_succ_val_eq_image_oneLine,
    prop1_prefix_closed hF w hi]

/-- One-line version of `prop1_prefix_open`. -/
theorem prop1_prefix_open_oneLine {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    (Finset.Iio (w 0)).image (oneLine (F w)) =
      (Finset.Iic (w 0)).image (oneLine w) \ {oneLine w 0} := by
  rw [← image_succ_val_eq_image_oneLine, prop1_prefix_open hF w,
    Finset.image_sdiff _ _ (succ_val_injective n), image_succ_val_eq_image_oneLine,
    Finset.image_singleton]
  rfl

/-- 1-based `ℕ`-interval form of `prop1_tail_interval` for `w 0 + 1 < a` (generalizing the
source's `a ≤ b ≤ n` conditions). -/
theorem prop1_tail_interval_nat {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) {a b : ℕ} (ha : (w 0 : ℕ) + 1 < a) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc a b).image (oneLine (F w)) =
      (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc a b).image (oneLine w) := by
  refine Finset.image_congr fun i hi ↦ ?_
  have hai : a ≤ i.1 + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).2).1
  have hgt : w 0 < i := Fin.lt_def.mpr (by omega)
  rw [oneLine_apply, oneLine_apply, hF.apply_of_gt w hgt]

/-- 1-based `ℕ`-interval form of `prop1_prefix_closed` for `w 0 + 1 ≤ a` (generalizing the
source's `a ≤ n` condition). -/
theorem prop1_prefix_closed_nat {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) {a : ℕ} (ha : (w 0 : ℕ) + 1 ≤ a) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 a).image (oneLine (F w)) =
      (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 a).image (oneLine w) := by
  let ia : Fin n := ⟨min a n - 1, by
    have hlt := (w 0).isLt
    omega⟩
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 a) =
      Finset.Iic ia := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_Iic,
      Fin.le_iff_val_le_val, ia]
    have hi := i.isLt
    have hlt := (w 0).isLt
    omega
  rw [hfilt]
  exact prop1_prefix_closed_oneLine hF w (Fin.le_iff_val_le_val.mpr (by
    dsimp [ia]
    have hlt := (w 0).isLt
    omega))

/-- 1-based `ℕ`-interval form of `prop1_prefix_open` for `[k - 1]` and `[k]`. -/
theorem prop1_prefix_open_nat {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 (w 0).1).image
        (oneLine (F w)) =
      (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 ((w 0).1 + 1)).image
          (oneLine w) \ {(w 0 : ℕ) + 1} := by
  have hIio : (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 (w 0).1) =
      Finset.Iio (w 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_Iio,
      Fin.lt_def]
    omega
  have hIic : (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ Finset.Icc 1 ((w 0).1 + 1)) =
      Finset.Iic (w 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_Iic,
      Fin.le_iff_val_le_val]
    omega
  rw [hIio, hIic]
  exact prop1_prefix_open_oneLine hF w

end IntervalInvariance

end Papers.arxiv_2410_22548
