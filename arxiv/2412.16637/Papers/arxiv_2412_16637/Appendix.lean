module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, Vojtěch Rödl, and William J. Wesley, "A lower bound on the Ramsey number
R_k(k+1,k+1)", arXiv:2412.16637v4, https://arxiv.org/abs/2412.16637 (also published in Advances in
Combinatorics 2026:3, DOI: 10.19086/aic.2026.3). Original paper copyright (c) 2024–2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.ShiftGraph

/-!
# Off-Diagonal Hypergraph and Ordered Path Ramsey Lower Bounds

This module formalizes the Appendix of Pudlák, Rödl, and Wesley (`arXiv:2412.16637v4`), deriving
off-diagonal lower bounds on `Finset.hypergraphRamsey₂` and `Finset.shiftPathRamsey₂` from
`3`-colorings of finite shift graphs `Finset.shiftGraph`, together with the iterated tower bounds
stated in the Abstract.

## Main declarations

- `Finset.RamseyLowerBound.shiftPathRamsey_three_two_eq`: exact identity
  `P_l(2, 2, 2) = s(l) + 1` for `1 ≤ l`.
- `Finset.RamseyLowerBound.shiftGraph_zero_chromaticNumber_le_three`,
  `Finset.RamseyLowerBound.not_bddAbove_shiftColorable_three_zero`,
  `Finset.RamseyLowerBound.not_exists_max_shiftColorable_three_zero`: counterexample showing that
  `s(k - 4)` is undefined at `k = 4` because `shiftGraph N 0` is `3`-colorable for every `N`.
- `Finset.RamseyLowerBound.fiveWindowColor`, `Finset.RamseyLowerBound.IsRedTypeI`,
  `Finset.RamseyLowerBound.IsRedTypeII`, `Finset.RamseyLowerBound.twoThreePathColoring`,
  `Finset.RamseyLowerBound.no_red_shiftPath_two_twoThreePathColoring`,
  `Finset.RamseyLowerBound.no_blue_shiftPath_three_twoThreePathColoring`,
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_shiftPathRamsey₂_two_three`,
  `Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_add_two`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_add_two_all`:
  off-diagonal `(2, 3)`-path and `(k + 1, k + 2)`-clique lower bounds for `k ≥ 5`
  (`s(k - 4) ≤ P_k(2, 3) ≤ R_k(k + 1, k + 2)`) and tower lower bound
  `4 * tower (k - 7) 2 ≤ R_k(k + 1, k + 2)`.
- `Finset.RamseyLowerBound.monotoneStepColoring`,
  `Finset.RamseyLowerBound.no_mono_shiftPath_three_monotoneStepColoring`,
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_shiftPathRamsey₂_three_three`,
  `Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_three_three`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_two_add_two`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_two_add_two_all`:
  diagonal `(3, 3)`-path and `(k + 2, k + 2)`-clique lower bounds
  (`s(k - 1) ≤ P_k(3, 3) ≤ R_k(k + 2, k + 2)`) and tower lower bound
  `4 * tower (k - 4) 2 ≤ R_k(k + 2, k + 2)`.
- `Finset.RamseyLowerBound.zeroClassColoring`,
  `Finset.RamseyLowerBound.no_red_clique_zeroClassColoring`,
  `Finset.RamseyLowerBound.no_blue_clique_zeroClassColoring`,
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_hypergraphRamsey₂_two_mul_add_one`,
  `Finset.RamseyLowerBound.shiftColorMax_three_le_hypergraphRamsey₂_two_mul_add_one`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_two_mul_add_one`:
  off-diagonal `(k + 1, 2k + 1)`-clique lower bound (`s(k) ≤ R_k(k + 1, 2k + 1)`) and tower lower
  bound `4 * tower (k - 3) 2 ≤ R_k(k + 1, 2k + 1)`.

## Source correspondence

Corresponds to `on_ramsey4.tex`:
- Abstract (`on_ramsey4.tex`, line 96):
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_add_two`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_add_two_all`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_two_add_two`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_two_add_two_all`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_two_mul_add_one`.
- Section 1, equation (2) (`on_ramsey4.tex`, lines 124–126): used via
  `Finset.shiftPathRamsey₂_le_hypergraphRamsey₂` in
  `shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three` and
  `shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_three_three`.
- Appendix remark (`on_ramsey4.tex`, line 292):
  `Finset.RamseyLowerBound.shiftPathRamsey_three_two_eq`.
- Appendix Proposition, item 1 (`on_ramsey4.tex`, lines 294–297, 303–324):
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_shiftPathRamsey₂_two_three`,
  `Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three`
  (repaired to `5 ≤ k`).
- Appendix Proposition, item 2 (`on_ramsey4.tex`, lines 294–298, 326–335):
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_shiftPathRamsey₂_three_three`,
  `Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_three_three`.
- Appendix Proposition, item 3 (`on_ramsey4.tex`, lines 294–299, 337–340):
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_hypergraphRamsey₂_two_mul_add_one`,
  `Finset.RamseyLowerBound.shiftColorMax_three_le_hypergraphRamsey₂_two_mul_add_one`.
-/

public section

namespace Papers.«arxiv_2412_16637»

open _root_.Finset

namespace Finset.RamseyLowerBound

/-! ### 1. Shared Window Helpers and the `3`-Color Path Identity -/

section Helpers

private lemma consecWindow_orderEmbOfFin_consecWindow {N m k w i j : ℕ}
    (z : Fin m ↪o Fin N) (hi : i + k ≤ m) (hj : j + w ≤ k) :
    consecWindow ((consecWindow z k i hi).1.orderEmbOfFin (consecWindow z k i hi).2) w j hj =
      consecWindow z w (i + j) (by omega) := by
  let X := consecWindow z k i hi
  let W₁ := consecWindow (X.1.orderEmbOfFin X.2) w j hj
  let W₂ := consecWindow z w (i + j) (by omega)
  apply Subtype.ext
  rw [← map_orderEmbOfFin_univ W₁.1 W₁.2, ← map_orderEmbOfFin_univ W₂.1 W₂.2]
  have hfun : W₁.1.orderEmbOfFin W₁.2 = W₂.1.orderEmbOfFin W₂.2 :=
    DFunLike.ext _ _ fun r ↦ by
      simp only [W₁, W₂, X, orderEmbOfFin_consecWindow]
      exact congrArg z (Fin.ext (by dsimp; omega))
  rw [hfun]

private lemma min_le_hypergraphRamsey₂ (k s t : ℕ) : min s t ≤ hypergraphRamsey₂ k s t := by
  have hR : IsHypergraphRamsey k (Fin (hypergraphRamsey₂ k s t))
      (Fin.cases s (fun _ : Fin 1 ↦ t)) :=
    isHypergraphRamsey_fin_two_iff.mpr (isHypergraphRamsey₂_hypergraphRamsey₂ k s t)
  obtain ⟨i, hi⟩ := exists_le_of_isHypergraphRamsey hR
  fin_cases i
  · exact (min_le_left s t).trans hi
  · exact (min_le_right s t).trans hi

/-- For `1 ≤ l`, the `3`-color ordered shift-path Ramsey number for paths of length `2` equals
`shiftColorMax 3 l + 1`. -/
theorem shiftPathRamsey_three_two_eq {l : ℕ} (hl : 1 ≤ l) :
    shiftPathRamsey l (fun _ : Fin 3 ↦ 2) = shiftColorMax 3 l + 1 :=
  shiftPathRamsey_const_two_eq_shiftColorMax_add_one hl

end Helpers

/-! ### 2. Boundary Counterexample at `k = 4` (`k - 4 = 0`) -/

section CounterexampleZero

/-- For every `N : ℕ`, the `0`-uniform shift graph `shiftGraph N 0` is `3`-colorable (it has a
single vertex `∅` and no edges), so its chromatic number is at most `3`. -/
theorem shiftGraph_zero_chromaticNumber_le_three (N : ℕ) :
    (shiftGraph N 0).chromaticNumber ≤ 3 := by
  have hcol : (shiftGraph N 0).Colorable 3 :=
    ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun hadj ↦
      ((shiftGraph_adj.mp hadj).elim (not_shiftDir_zero _ _) (not_shiftDir_zero _ _)).elim⟩
  exact hcol.chromaticNumber_le

/-- The set of `N : ℕ` for which `(shiftGraph N 0).chromaticNumber ≤ 3` is unbounded above,
witnessing why `s(k - 4)` is undefined at `k = 4`. -/
theorem not_bddAbove_shiftColorable_three_zero :
    ¬ BddAbove {N : ℕ | (shiftGraph N 0).chromaticNumber ≤ 3} :=
  not_bddAbove_iff.mpr fun B ↦
    ⟨B + 1, shiftGraph_zero_chromaticNumber_le_three (B + 1), Nat.lt_succ_self B⟩

/-- There is no maximum `M : ℕ` with `(shiftGraph M 0).chromaticNumber ≤ 3`. -/
theorem not_exists_max_shiftColorable_three_zero :
    ¬ ∃ M : ℕ, (shiftGraph M 0).chromaticNumber ≤ 3 ∧
      ∀ N : ℕ, (shiftGraph N 0).chromaticNumber ≤ 3 → N ≤ M := by
  rintro ⟨M, _, hmax⟩
  exact absurd (hmax (M + 1) (shiftGraph_zero_chromaticNumber_le_three (M + 1))) (by omega)

end CounterexampleZero

/-! ### 3. Off-Diagonal `(2, 3)`-Path and `(k + 1, k + 2)`-Clique Bounds (`5 ≤ k`) -/

section TwoThreePath

/-- The `j`-th consecutive `(k - 4)`-subset color (`j : Fin 5`) of a `k`-element subset `X`
(`5 ≤ k`) under a `3`-coloring `φ` of `shiftGraph N (k - 4)`. -/
def fiveWindowColor {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    (X : {e : Finset (Fin N) // e.card = k}) (j : Fin 5) : Fin 3 :=
  φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 4) j.1 (by have := j.2; omega))

/-- Definitional equality for `Finset.RamseyLowerBound.fiveWindowColor`. -/
lemma fiveWindowColor_def {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    (X : {e : Finset (Fin N) // e.card = k}) (j : Fin 5) :
    fiveWindowColor hk φ X j =
      φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 4) j.1 (by have := j.2; omega)) := by rfl

@[simp, grind =]
lemma fiveWindowColor_apply {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    (X : {e : Finset (Fin N) // e.card = k}) (j : Fin 5) :
    fiveWindowColor hk φ X j =
      φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 4) j.1 (by have := j.2; omega)) := by rfl

/-- Type I red condition on `5` consecutive `(k - 4)`-subset colors: `c 1 < c 2 ∧ c 3 < c 2`
(corresponding to `c_2 < c_3 > c_4` in `1`-based indexing). -/
def IsRedTypeI (c : Fin 5 → Fin 3) : Prop :=
  c 1 < c 2 ∧ c 3 < c 2

/-- Definitional equality for `Finset.RamseyLowerBound.IsRedTypeI`. -/
lemma isRedTypeI_def (c : Fin 5 → Fin 3) : IsRedTypeI c = (c 1 < c 2 ∧ c 3 < c 2) := by rfl

@[grind =]
lemma isRedTypeI_iff {c : Fin 5 → Fin 3} : IsRedTypeI c ↔ c 1 < c 2 ∧ c 3 < c 2 := by rfl

/-- Decidability of `IsRedTypeI`. -/
scoped instance instDecidableIsRedTypeI (c : Fin 5 → Fin 3) : Decidable (IsRedTypeI c) :=
  decidable_of_iff' _ isRedTypeI_iff

/-- Type II red condition on `5` consecutive `(k - 4)`-subset colors:
`c 1 < c 0 ∧ c 2 < c 1 ∧ c 2 < c 3 ∧ c 3 < c 4` (corresponding to `c_1 > c_2 > c_3 < c_4 < c_5` in
`1`-based indexing). -/
def IsRedTypeII (c : Fin 5 → Fin 3) : Prop :=
  c 1 < c 0 ∧ c 2 < c 1 ∧ c 2 < c 3 ∧ c 3 < c 4

/-- Definitional equality for `Finset.RamseyLowerBound.IsRedTypeII`. -/
lemma isRedTypeII_def (c : Fin 5 → Fin 3) :
    IsRedTypeII c = (c 1 < c 0 ∧ c 2 < c 1 ∧ c 2 < c 3 ∧ c 3 < c 4) := by rfl

@[grind =]
lemma isRedTypeII_iff {c : Fin 5 → Fin 3} :
    IsRedTypeII c ↔ c 1 < c 0 ∧ c 2 < c 1 ∧ c 2 < c 3 ∧ c 3 < c 4 := by rfl

/-- Decidability of `IsRedTypeII`. -/
scoped instance instDecidableIsRedTypeII (c : Fin 5 → Fin 3) : Decidable (IsRedTypeII c) :=
  decidable_of_iff' _ isRedTypeII_iff

/-- Explicit `2`-coloring of `k`-element subsets of `Fin N` (`5 ≤ k`) induced by a `3`-coloring
`φ` of `shiftGraph N (k - 4)`: color `0` (red) if the `5` consecutive `(k - 4)`-subset colors
satisfy `IsRedTypeI` or `IsRedTypeII`, and color `1` (blue) otherwise. -/
def twoThreePathColoring {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3)) :
    {e : Finset (Fin N) // e.card = k} → Fin 2 :=
  fun X ↦
    if IsRedTypeI (fiveWindowColor hk φ X) ∨ IsRedTypeII (fiveWindowColor hk φ X)
    then 0 else 1

/-- Definitional equality for `Finset.RamseyLowerBound.twoThreePathColoring`. -/
lemma twoThreePathColoring_def {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3)) :
    twoThreePathColoring hk φ = fun X ↦
      if IsRedTypeI (fiveWindowColor hk φ X) ∨ IsRedTypeII (fiveWindowColor hk φ X)
      then 0 else 1 := by rfl

@[simp, grind =]
lemma twoThreePathColoring_apply {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    (X : {e : Finset (Fin N) // e.card = k}) :
    twoThreePathColoring hk φ X =
      if IsRedTypeI (fiveWindowColor hk φ X) ∨ IsRedTypeII (fiveWindowColor hk φ X)
      then 0 else 1 := by rfl

private lemma twoThreePathColoring_eq_zero_iff {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    {X : {e : Finset (Fin N) // e.card = k}} :
    twoThreePathColoring hk φ X = 0 ↔
      IsRedTypeI (fiveWindowColor hk φ X) ∨ IsRedTypeII (fiveWindowColor hk φ X) := by
  rw [twoThreePathColoring_apply, ite_eq_left_iff]
  simp only [show (1 : Fin 2) ≠ 0 by decide, imp_false, Decidable.not_not]

private lemma twoThreePathColoring_eq_one_iff {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    {X : {e : Finset (Fin N) // e.card = k}} :
    twoThreePathColoring hk φ X = 1 ↔
      ¬ IsRedTypeI (fiveWindowColor hk φ X) ∧ ¬ IsRedTypeII (fiveWindowColor hk φ X) := by
  rw [twoThreePathColoring_apply, ite_eq_right_iff]
  simp only [show (0 : Fin 2) ≠ 1 by decide, imp_false, not_or]

private lemma fiveWindowColor_consecWindow {N m k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    (z : Fin m ↪o Fin N) (i : ℕ) (hi : i + k ≤ m) (j : Fin 5) :
    fiveWindowColor hk φ (consecWindow z k i hi) j =
      φ (consecWindow z (k - 4) (i + j.1) (by have := j.2; omega)) := by
  rw [fiveWindowColor_apply]
  exact congrArg φ (consecWindow_orderEmbOfFin_consecWindow z hi (by have := j.2; omega))

/-- `twoThreePathColoring` contains no `0`-monochromatic (red) ordered shift path of `2` vertices:
if `ShiftDir X Y`, then `X` and `Y` cannot both receive color `0`. -/
theorem no_red_shiftPath_two_twoThreePathColoring {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    {X Y : {e : Finset (Fin N) // e.card = k}}
    (hXY : ShiftDir X Y) (hX : twoThreePathColoring hk φ X = 0)
    (hY : twoThreePathColoring hk φ Y = 0) : False := by
  let p : Fin 2 → {e : Finset (Fin N) // e.card = k} := fun i ↦ if i = 0 then X else Y
  have hp : IsShiftPath p := isShiftPath_iff.mpr fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    simpa [p] using hXY
  obtain ⟨z, hz⟩ := (isShiftPath_iff_exists_orderEmb (by omega : 1 ≤ k) (by omega : 1 ≤ 2)).mp hp
  have hX' := (twoThreePathColoring_eq_zero_iff hk φ).mp hX
  have hY' := (twoThreePathColoring_eq_zero_iff hk φ).mp hY
  have hp0 : X = consecWindow z k 0 (by omega) := by simpa [p] using hz 0
  have hp1 : Y = consecWindow z k 1 (by omega) := by simpa [p] using hz 1
  rw [hp0] at hX'
  rw [hp1] at hY'
  simp only [isRedTypeI_iff, isRedTypeII_iff, fiveWindowColor_consecWindow] at hX' hY'
  let c : Fin 6 → Fin 3 := fun t ↦ φ (consecWindow z (k - 4) t.1 (by have := t.2; omega))
  change (c 1 < c 2 ∧ c 3 < c 2) ∨ (c 1 < c 0 ∧ c 2 < c 1 ∧ c 2 < c 3 ∧ c 3 < c 4) at hX'
  change (c 2 < c 3 ∧ c 4 < c 3) ∨ (c 2 < c 1 ∧ c 3 < c 2 ∧ c 3 < c 4 ∧ c 4 < c 5) at hY'
  simp only [Fin.lt_def] at hX' hY'
  omega

/-- `twoThreePathColoring` contains no `1`-monochromatic (blue) ordered shift path of `3`
vertices. -/
theorem no_blue_shiftPath_three_twoThreePathColoring {N k : ℕ} (hk : 5 ≤ k)
    (φ : (shiftGraph N (k - 4)).Coloring (Fin 3))
    {p : Fin 3 → {e : Finset (Fin N) // e.card = k}}
    (hp : IsShiftPath p) (hblue : ∀ i : Fin 3, twoThreePathColoring hk φ (p i) = 1) : False := by
  obtain ⟨z, hz⟩ := (isShiftPath_iff_exists_orderEmb (by omega : 1 ≤ k) (by omega : 1 ≤ 3)).mp hp
  let d : ℕ → ℕ := fun t ↦
    if ht : t < 7 then (φ (consecWindow z (k - 4) t (by omega))).1 else 0
  have hd_eq : ∀ (t : ℕ) (ht : t < 7),
      (φ (consecWindow z (k - 4) t (by omega))).1 = d t := fun t ht ↦ by
    simp only [d, ht, ↓reduceDIte]
  have hd_lt : ∀ t < 7, d t < 3 := fun t ht ↦ by
    rw [← hd_eq t ht]; exact (φ _).2
  have hd_ne : ∀ t < 6, d t ≠ d (t + 1) := fun t ht ↦ by
    rw [← hd_eq t (by omega), ← hd_eq (t + 1) (by omega)]
    exact Fin.val_ne_of_ne (φ.valid (shiftGraph_adj.mpr (Or.inl
      (shiftDir_consecWindow z (by omega : 1 ≤ k - 4) (i := t) (by omega)))))
  have hb : ∀ (i : ℕ) (hi : i < 3),
      ¬ (d (i + 1) < d (i + 2) ∧ d (i + 3) < d (i + 2)) ∧
      ¬ (d (i + 1) < d i ∧ d (i + 2) < d (i + 1) ∧
         d (i + 2) < d (i + 3) ∧ d (i + 3) < d (i + 4)) := fun i hi ↦ by
    have h1 := (twoThreePathColoring_eq_one_iff hk φ).mp (hblue ⟨i, hi⟩)
    rw [hz ⟨i, hi⟩] at h1
    simp only [isRedTypeI_iff, isRedTypeII_iff, fiveWindowColor_consecWindow, Fin.lt_def] at h1
    simp only [show (0 : Fin 5).1 = 0 from rfl, show (1 : Fin 5).1 = 1 from rfl,
      show (2 : Fin 5).1 = 2 from rfl, show (3 : Fin 5).1 = 3 from rfl,
      show (4 : Fin 5).1 = 4 from rfl, add_zero] at h1
    rwa [hd_eq i (by omega), hd_eq (i + 1) (by omega), hd_eq (i + 2) (by omega),
      hd_eq (i + 3) (by omega), hd_eq (i + 4) (by omega)] at h1
  have h0I := (hb 0 (by omega)).1
  have h1 := hb 1 (by omega)
  have h2I := (hb 2 (by omega)).1
  have hn12 := hd_ne 1 (by omega)
  have hn23 := hd_ne 2 (by omega)
  have hn34 := hd_ne 3 (by omega)
  have hn45 := hd_ne 4 (by omega)
  have hb1 := hd_lt 1 (by omega); have hb2 := hd_lt 2 (by omega); have hb3 := hd_lt 3 (by omega)
  have hb4 := hd_lt 4 (by omega); have hb5 := hd_lt 5 (by omega)
  simp only [Nat.reduceAdd, zero_add] at h0I h1 h2I hn12 hn23 hn34 hn45
  omega

/-- Strict lower bound `shiftColorMax 3 (k - 4) < shiftPathRamsey₂ k 2 3` for all `5 ≤ k`. -/
theorem shiftColorMax_three_lt_shiftPathRamsey₂_two_three {k : ℕ} (hk : 5 ≤ k) :
    shiftColorMax 3 (k - 4) < shiftPathRamsey₂ k 2 3 := by
  by_contra! hle
  obtain ⟨φ⟩ := colorable_shiftGraph_shiftColorMax (q := 3) (k := k - 4) (by omega)
  have hP := (shiftPathRamsey₂_le_iff (by omega : 1 ≤ k)).mp hle
  rcases isShiftPathRamsey₂_iff.mp hP (twoThreePathColoring hk φ) with
    ⟨p, hp, hred⟩ | ⟨q, hq, hblue⟩
  · exact no_red_shiftPath_two_twoThreePathColoring hk φ
      (isShiftPath_iff.mp hp 0 (by omega)) (hred 0) (hred 1)
  · exact no_blue_shiftPath_three_twoThreePathColoring hk φ hq hblue

/-- For every `5 ≤ k`, `shiftColorMax 3 (k - 4) ≤ shiftPathRamsey₂ k 2 3` and
`shiftPathRamsey₂ k 2 3 ≤ hypergraphRamsey₂ k (k + 1) (k + 2)`. -/
theorem shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three {k : ℕ}
    (hk : 5 ≤ k) :
    shiftColorMax 3 (k - 4) ≤ shiftPathRamsey₂ k 2 3 ∧
      shiftPathRamsey₂ k 2 3 ≤ hypergraphRamsey₂ k (k + 1) (k + 2) :=
  ⟨Nat.le_of_lt (shiftColorMax_three_lt_shiftPathRamsey₂_two_three hk),
    shiftPathRamsey₂_le_hypergraphRamsey₂ (by omega) (by omega) (by omega)⟩

/-- Iterated tower lower bound `4 * tower (k - 7) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 2)` for
`8 ≤ k`. -/
theorem four_mul_tower_le_hypergraphRamsey₂_add_one_add_two {k : ℕ} (hk : 8 ≤ k) :
    4 * tower (k - 7) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 2) := by
  have htw : 4 * tower (k - 7) 2 ≤ shiftColorMax 3 (k - 4) := by
    rw [show k - 7 = (k - 4) - 3 by omega]
    exact four_mul_tower_le_shiftColorMax_three (by omega)
  have hprop :=
    shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three (by omega : 5 ≤ k)
  exact htw.trans (hprop.1.trans hprop.2)

/-- Iterated tower lower bound `4 * tower (k - 7) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 2)` for all
`4 ≤ k` (using `4 ≤ k + 1 ≤ hypergraphRamsey₂ k (k + 1) (k + 2)` when `4 ≤ k ≤ 7` and
`k - 7 = 0`). -/
theorem four_mul_tower_le_hypergraphRamsey₂_add_one_add_two_all {k : ℕ} (hk : 4 ≤ k) :
    4 * tower (k - 7) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 2) := by
  rcases lt_or_ge k 8 with hlt | hge
  · rw [show k - 7 = 0 by omega, tower_zero]
    have hmin := min_le_hypergraphRamsey₂ k (k + 1) (k + 2)
    omega
  · exact four_mul_tower_le_hypergraphRamsey₂_add_one_add_two hge

end TwoThreePath

/-! ### 4. Diagonal `(3, 3)`-Path and `(k + 2, k + 2)`-Clique Bounds -/

section ThreeThreePath

/-- Explicit `2`-coloring of `k`-element subsets of `Fin N` (`2 ≤ k`) induced by a `3`-coloring
`φ` of `shiftGraph N (k - 1)`: color `0` (red) if the initial `(k - 1)`-subset color is strictly
less than the terminal `(k - 1)`-subset color, and color `1` (blue) otherwise. -/
def monotoneStepColoring {N k : ℕ} (hk : 2 ≤ k)
    (φ : (shiftGraph N (k - 1)).Coloring (Fin 3)) :
    {e : Finset (Fin N) // e.card = k} → Fin 2 :=
  fun X ↦
    if φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 1) 0 (by omega)) <
        φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 1) 1 (by omega))
    then 0 else 1

/-- Definitional equality for `Finset.RamseyLowerBound.monotoneStepColoring`. -/
lemma monotoneStepColoring_def {N k : ℕ} (hk : 2 ≤ k)
    (φ : (shiftGraph N (k - 1)).Coloring (Fin 3)) :
    monotoneStepColoring hk φ = fun X ↦
      if φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 1) 0 (by omega)) <
          φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 1) 1 (by omega))
      then 0 else 1 := by rfl

@[simp, grind =]
lemma monotoneStepColoring_apply {N k : ℕ} (hk : 2 ≤ k)
    (φ : (shiftGraph N (k - 1)).Coloring (Fin 3))
    (X : {e : Finset (Fin N) // e.card = k}) :
    monotoneStepColoring hk φ X =
      if φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 1) 0 (by omega)) <
          φ (consecWindow (X.1.orderEmbOfFin X.2) (k - 1) 1 (by omega))
      then 0 else 1 := by rfl

/-- `monotoneStepColoring` contains no monochromatic ordered shift path of `3` vertices in either
color. -/
theorem no_mono_shiftPath_three_monotoneStepColoring {N k : ℕ} (hk : 2 ≤ k)
    (φ : (shiftGraph N (k - 1)).Coloring (Fin 3)) (a : Fin 2)
    {p : Fin 3 → {e : Finset (Fin N) // e.card = k}}
    (hp : IsShiftPath p) (hmono : ∀ i : Fin 3, monotoneStepColoring hk φ (p i) = a) : False := by
  obtain ⟨z, hz⟩ := (isShiftPath_iff_exists_orderEmb (by omega : 1 ≤ k) (by omega : 1 ≤ 3)).mp hp
  let d : ℕ → ℕ := fun t ↦
    if ht : t < 4 then (φ (consecWindow z (k - 1) t (by omega))).1 else 0
  have hd_eq : ∀ (t : ℕ) (ht : t < 4),
      (φ (consecWindow z (k - 1) t (by omega))).1 = d t := fun t ht ↦ by
    simp only [d, ht, ↓reduceDIte]
  have hd_lt : ∀ t < 4, d t < 3 := fun t ht ↦ by
    rw [← hd_eq t ht]; exact (φ _).2
  have hd_ne : ∀ t < 3, d t ≠ d (t + 1) := fun t ht ↦ by
    rw [← hd_eq t (by omega), ← hd_eq (t + 1) (by omega)]
    exact Fin.val_ne_of_ne (φ.valid (shiftGraph_adj.mpr (Or.inl
      (shiftDir_consecWindow z (by omega : 1 ≤ k - 1) (i := t) (by omega)))))
  have hwin : ∀ (i : ℕ) (hi : i < 3),
      (if d i < d (i + 1) then (0 : Fin 2) else 1) = a := fun i hi ↦ by
    have hmi := hmono ⟨i, hi⟩
    rw [hz ⟨i, hi⟩, monotoneStepColoring_apply,
      consecWindow_orderEmbOfFin_consecWindow z (by omega) (by omega),
      consecWindow_orderEmbOfFin_consecWindow z (by omega) (by omega)] at hmi
    simpa only [Fin.lt_def, add_zero, hd_eq i (by omega), hd_eq (i + 1) (by omega)] using hmi
  have hw0 := hwin 0 (by omega); have hw1 := hwin 1 (by omega); have hw2 := hwin 2 (by omega)
  have hn0 := hd_ne 0 (by omega); have hn1 := hd_ne 1 (by omega); have hn2 := hd_ne 2 (by omega)
  have hb0 := hd_lt 0 (by omega); have hb1 := hd_lt 1 (by omega)
  have hb2 := hd_lt 2 (by omega); have hb3 := hd_lt 3 (by omega)
  simp only [Nat.reduceAdd, zero_add] at hw0 hw1 hw2 hn0 hn1 hn2
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ite_eq_left_iff, imp_false,
      Decidable.not_not] at hw0 hw1 hw2
    omega
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ite_eq_right_iff, imp_false] at hw0 hw1 hw2
    omega

/-- Strict lower bound `shiftColorMax 3 (k - 1) < shiftPathRamsey₂ k 3 3` for all `2 ≤ k`. -/
theorem shiftColorMax_three_lt_shiftPathRamsey₂_three_three {k : ℕ} (hk : 2 ≤ k) :
    shiftColorMax 3 (k - 1) < shiftPathRamsey₂ k 3 3 := by
  by_contra! hle
  obtain ⟨φ⟩ := colorable_shiftGraph_shiftColorMax (q := 3) (k := k - 1) (by omega)
  have hP := (shiftPathRamsey₂_le_iff (by omega : 1 ≤ k)).mp hle
  rcases isShiftPathRamsey₂_iff.mp hP (monotoneStepColoring hk φ) with
    ⟨p, hp, hred⟩ | ⟨q, hq, hblue⟩
  · exact no_mono_shiftPath_three_monotoneStepColoring hk φ 0 hp hred
  · exact no_mono_shiftPath_three_monotoneStepColoring hk φ 1 hq hblue

/-- For every `4 ≤ k`, `shiftColorMax 3 (k - 1) ≤ shiftPathRamsey₂ k 3 3` and
`shiftPathRamsey₂ k 3 3 ≤ hypergraphRamsey₂ k (k + 2) (k + 2)`. -/
theorem shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_three_three {k : ℕ}
    (hk : 4 ≤ k) :
    shiftColorMax 3 (k - 1) ≤ shiftPathRamsey₂ k 3 3 ∧
      shiftPathRamsey₂ k 3 3 ≤ hypergraphRamsey₂ k (k + 2) (k + 2) :=
  ⟨Nat.le_of_lt (shiftColorMax_three_lt_shiftPathRamsey₂_three_three (by omega)),
    shiftPathRamsey₂_le_hypergraphRamsey₂ (by omega) (by omega) (by omega)⟩

/-- Iterated tower lower bound `4 * tower (k - 4) 2 ≤ hypergraphRamsey₂ k (k + 2) (k + 2)` for
`5 ≤ k`. -/
theorem four_mul_tower_le_hypergraphRamsey₂_add_two_add_two {k : ℕ} (hk : 5 ≤ k) :
    4 * tower (k - 4) 2 ≤ hypergraphRamsey₂ k (k + 2) (k + 2) := by
  have htw : 4 * tower (k - 4) 2 ≤ shiftColorMax 3 (k - 1) := by
    rw [show k - 4 = (k - 1) - 3 by omega]
    exact four_mul_tower_le_shiftColorMax_three (by omega)
  have hprop :=
    shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_three_three (by omega : 4 ≤ k)
  exact htw.trans (hprop.1.trans hprop.2)

/-- Iterated tower lower bound `4 * tower (k - 4) 2 ≤ hypergraphRamsey₂ k (k + 2) (k + 2)` for all
`4 ≤ k` (using `4 ≤ k + 2 ≤ hypergraphRamsey₂ k (k + 2) (k + 2)` when `k = 4`). -/
theorem four_mul_tower_le_hypergraphRamsey₂_add_two_add_two_all {k : ℕ} (hk : 4 ≤ k) :
    4 * tower (k - 4) 2 ≤ hypergraphRamsey₂ k (k + 2) (k + 2) := by
  rcases lt_or_ge k 5 with hlt | hge
  · rw [show k - 4 = 0 by omega, tower_zero]
    have hmin := min_le_hypergraphRamsey₂ k (k + 2) (k + 2)
    omega
  · exact four_mul_tower_le_hypergraphRamsey₂_add_two_add_two hge

end ThreeThreePath

/-! ### 5. Off-Diagonal `(k + 1, 2k + 1)`-Clique Bound via Odd Shift Cycles -/

section OddCycleBound

/-- Explicit `2`-coloring of `k`-element subsets of `Fin N` induced by a `3`-coloring `φ` of
`shiftGraph N k`: color `0` (red) when `φ X = 0`, and color `1` (blue) otherwise. -/
def zeroClassColoring {N k : ℕ} (φ : (shiftGraph N k).Coloring (Fin 3)) :
    {e : Finset (Fin N) // e.card = k} → Fin 2 :=
  fun X ↦ if φ X = 0 then 0 else 1

/-- Definitional equality for `Finset.RamseyLowerBound.zeroClassColoring`. -/
lemma zeroClassColoring_def {N k : ℕ} (φ : (shiftGraph N k).Coloring (Fin 3)) :
    zeroClassColoring φ = fun X ↦ if φ X = 0 then 0 else 1 := by rfl

@[simp, grind =]
lemma zeroClassColoring_apply {N k : ℕ} (φ : (shiftGraph N k).Coloring (Fin 3))
    (X : {e : Finset (Fin N) // e.card = k}) :
    zeroClassColoring φ X = if φ X = 0 then 0 else 1 := by rfl

/-- `zeroClassColoring` admits no `0`-monochromatic (red) `(k + 1)`-subset of `Fin N` when
`1 ≤ k`. -/
theorem no_red_clique_zeroClassColoring {N k : ℕ} (hk : 1 ≤ k)
    (φ : (shiftGraph N k).Coloring (Fin 3)) {S : Finset (Fin N)} (hScard : S.card = k + 1) :
    ¬ IsUniformMono k (zeroClassColoring φ) 0 S := by
  intro hmono
  let y := S.orderEmbOfFin hScard
  let X₀ := consecWindow y k 0 (by omega)
  let X₁ := consecWindow y k 1 (by omega)
  have hS_eq : univ.map y.toEmbedding = S := map_orderEmbOfFin_univ S hScard
  have h0 : zeroClassColoring φ X₀ = 0 :=
    isUniformMono_iff.mp hmono X₀.1 X₀.2 ((consecWindow_subset y k 0 _).trans hS_eq.le)
  have h1 : zeroClassColoring φ X₁ = 0 :=
    isUniformMono_iff.mp hmono X₁.1 X₁.2 ((consecWindow_subset y k 1 _).trans hS_eq.le)
  rw [zeroClassColoring_apply] at h0 h1
  split_ifs at h0 with hφ0
  · split_ifs at h1 with hφ1
    · exact φ.valid (shiftGraph_adj.mpr (Or.inl (shiftDir_consecWindow y hk (i := 0) (by omega))))
        (hφ0.trans hφ1.symm)
    · exact absurd h1 (by decide)
  · exact absurd h0 (by decide)

/-- `zeroClassColoring` admits no `1`-monochromatic (blue) `(2 * k + 1)`-subset of `Fin N` for
`1 ≤ k`, because restricting `φ` to its `k`-subsets yields a `2`-coloring of
`shiftGraph (2 * k + 1) k`, contradicting `not_colorable_two_shiftGraph`. -/
theorem no_blue_clique_zeroClassColoring {N k : ℕ} (hk : 1 ≤ k)
    (φ : (shiftGraph N k).Coloring (Fin 3)) {T : Finset (Fin N)} (hTcard : T.card = 2 * k + 1) :
    ¬ IsUniformMono k (zeroClassColoring φ) 1 T := by
  intro hmono
  let y := T.orderEmbOfFin hTcard
  have hT_eq : univ.map y.toEmbedding = T := map_orderEmbOfFin_univ T hTcard
  let emb : {e : Finset (Fin (2 * k + 1)) // e.card = k} → {e : Finset (Fin N) // e.card = k} :=
    fun e ↦ ⟨e.1.map y.toEmbedding, (card_map _).trans e.2⟩
  have hne0 : ∀ e, φ (emb e) ≠ 0 := fun e ↦ by
    have hce : zeroClassColoring φ (emb e) = 1 :=
      isUniformMono_iff.mp hmono (emb e).1 (emb e).2
        ((map_subset_map.mpr (subset_univ e.1)).trans hT_eq.le)
    rw [zeroClassColoring_apply] at hce
    split_ifs at hce with hφ
    · exact absurd hce (by decide)
    · exact hφ
  have hdir_map : ∀ {u v : {e : Finset (Fin (2 * k + 1)) // e.card = k}},
      ShiftDir u v → ShiftDir (emb u) (emb v) := by
    intro u v huv
    rw [shiftDir_iff_orderEmbOfFin hk] at huv ⊢
    have hord : ∀ U : {e : Finset (Fin (2 * k + 1)) // e.card = k},
        (emb U).1.orderEmbOfFin (emb U).2 = (U.1.orderEmbOfFin U.2).trans y := fun U ↦
      (orderEmbOfFin_unique' ((card_map _).trans U.2) fun i ↦
        mem_map.mpr ⟨_, orderEmbOfFin_mem U.1 U.2 i, rfl⟩).symm
    rw [hord u, hord v]
    exact ⟨y.strictMono huv.1, fun i hi ↦ congrArg y (huv.2 i hi)⟩
  let g : {e : Finset (Fin (2 * k + 1)) // e.card = k} → Fin 2 := fun e ↦
    ⟨(φ (emb e)).1 - 1, by have := (φ (emb e)).2; omega⟩
  have hcol2 : (shiftGraph (2 * k + 1) k).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk g fun {u v} hadj heq ↦ ?_⟩
    have hadj' : (shiftGraph N k).Adj (emb u) (emb v) :=
      shiftGraph_adj.mpr ((shiftGraph_adj.mp hadj).elim (fun h ↦ Or.inl (hdir_map h))
        (fun h ↦ Or.inr (hdir_map h)))
    have hne_val : (φ (emb u)).1 ≠ (φ (emb v)).1 := Fin.val_ne_of_ne (φ.valid hadj')
    have hn0a := Fin.val_ne_of_ne (hne0 u)
    have hn0b := Fin.val_ne_of_ne (hne0 v)
    have heq_val := congrArg Fin.val heq
    dsimp only [g] at heq_val
    omega
  exact not_colorable_two_shiftGraph hk le_rfl hcol2

/-- Strict lower bound `shiftColorMax 3 k < hypergraphRamsey₂ k (k + 1) (2 * k + 1)` when
`1 ≤ k`. -/
theorem shiftColorMax_three_lt_hypergraphRamsey₂_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    shiftColorMax 3 k < hypergraphRamsey₂ k (k + 1) (2 * k + 1) := by
  by_contra! hle
  obtain ⟨φ⟩ := colorable_shiftGraph_shiftColorMax (q := 3) (k := k) hk
  have hR := hypergraphRamsey₂_le_iff.mp hle
  rcases isHypergraphRamsey₂_iff.mp hR (zeroClassColoring φ) with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · exact no_red_clique_zeroClassColoring hk φ hScard hSmono
  · exact no_blue_clique_zeroClassColoring hk φ hTcard hTmono

/-- Lower bound `shiftColorMax 3 k ≤ hypergraphRamsey₂ k (k + 1) (2 * k + 1)` for all `4 ≤ k`. -/
theorem shiftColorMax_three_le_hypergraphRamsey₂_two_mul_add_one {k : ℕ} (hk : 4 ≤ k) :
    shiftColorMax 3 k ≤ hypergraphRamsey₂ k (k + 1) (2 * k + 1) :=
  Nat.le_of_lt (shiftColorMax_three_lt_hypergraphRamsey₂_two_mul_add_one (by omega))

/-- Iterated tower lower bound `4 * tower (k - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (2 * k + 1)` for
`4 ≤ k`. -/
theorem four_mul_tower_le_hypergraphRamsey₂_add_one_two_mul_add_one {k : ℕ} (hk : 4 ≤ k) :
    4 * tower (k - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (2 * k + 1) :=
  (four_mul_tower_le_shiftColorMax_three hk).trans
    (shiftColorMax_three_le_hypergraphRamsey₂_two_mul_add_one hk)

end OddCycleBound

end Finset.RamseyLowerBound

end Papers.«arxiv_2412_16637»
