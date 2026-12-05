module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Colmenarejo, Aleyah Dawkins, Jennifer
   Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner,
   "On the Lucky and Displacement Statistics of Stirling Permutations", arXiv:2403.03280,
   https://arxiv.org/abs/2403.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03280.StirlingPermutation

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Lucky Sets and Extremely Unlucky Stirling Permutations

This module formalizes Sections 1 and 2.1 of Colmenarejo, Dawkins, Elder, Harris, Harry, Kara,
Smith, and Tenner, *On the Lucky and Displacement Statistics of Stirling Permutations*
(`arXiv:2403.03280`).

A Stirling permutation `w : Combinatorics.StirlingPermutation n` embeds into a parking function
`w.toParking : Fin (2 * n) → Fin (2 * n)` (zero-indexed cars `0, ..., 2n - 1` preferring spots
`0, ..., n - 1`). We define the lucky car set `luckySet w`, lucky count `lucky w`, one-based
lucky set `oneBasedLuckySet w`, admissible lucky sets `IsAdmissible`, and the predicates
`IsExtremelyUnlucky` and `IsExtremelyLucky`. We prove the foundational lucky-car bounds and
occurrence constraints, give counterexamples and the sharp repair for the paper's prefix
small-value lemma (`lem:early small values ruin luck`), characterize extremely unlucky Stirling
permutations, and prove their `(n - 1)!` enumeration via restricted pair insertion.

## Main declarations

* `Papers.arxiv_2403_03280.luckySet`, `Papers.arxiv_2403_03280.lucky`,
  `Papers.arxiv_2403_03280.oneBasedLuckySet`, `Papers.arxiv_2403_03280.IsAdmissible`,
  `Papers.arxiv_2403_03280.IsExtremelyUnlucky`, `Papers.arxiv_2403_03280.IsExtremelyLucky`:
  core definitions and characterizing APIs.
* `Papers.arxiv_2403_03280.zero_mem_luckySet`,
  `Papers.arxiv_2403_03280.firstPos_zero_mem_luckySet`,
  `Papers.arxiv_2403_03280.isFirstOcc_of_mem_luckySet`,
  `Papers.arxiv_2403_03280.not_mem_luckySet_of_isSecondOcc`,
  `Papers.arxiv_2403_03280.last_not_mem_luckySet`,
  `Papers.arxiv_2403_03280.lucky_pos`, `Papers.arxiv_2403_03280.lucky_le_n`,
  `Papers.arxiv_2403_03280.injOn_of_mem_luckySet`:
  range bounds `1 ≤ lucky w ≤ n` and first-occurrence restrictions on lucky cars.
* `Papers.arxiv_2403_03280.w₂₂₁₃₃₁`, `Papers.arxiv_2403_03280.prefix_lt_w₂₂₁₃₃₁`,
  `Papers.arxiv_2403_03280.two_mem_luckySet_w₂₂₁₃₃₁`,
  `Papers.arxiv_2403_03280.w₃₃₂₂₁₁`, `Papers.arxiv_2403_03280.prefix_lt_w₃₃₂₂₁₁`,
  `Papers.arxiv_2403_03280.four_mem_luckySet_w₃₃₂₂₁₁`,
  `Papers.arxiv_2403_03280.not_mem_luckySet_of_prefix_lt`:
  two counterexamples to the unamended statement of `lem:early small values ruin luck` and its
  sharp repaired statement.
* `Papers.arxiv_2403_03280.isExtremelyUnlucky_iff_prefix_lt`,
  `Papers.arxiv_2403_03280.isExtremelyUnlucky_iff_zero_lt_firstPos`,
  `Papers.arxiv_2403_03280.extremelyUnluckyInsertEquiv`,
  `Papers.arxiv_2403_03280.card_extremelyUnlucky`:
  characterization and `(n - 1)!` enumeration of extremely unlucky Stirling permutations.

## Source correspondence

* `main.tex`:
  - Section 1 (`defn:lucky`, `defn:stirling permutations`, admissible lucky sets): `luckySet`,
    `lucky`, `oneBasedLuckySet`, `IsAdmissible`, `isStirlingPermutation_123321`,
    `not_isStirlingPermutation_123231`.
  - Section 2 intro (`lem:lucky_range`, `rem:2n never lucky`): `zero_mem_luckySet`,
    `firstPos_zero_mem_luckySet`, `lucky_pos`, `lucky_le_n`, `isFirstOcc_of_mem_luckySet`,
    `not_mem_luckySet_of_isSecondOcc`, `last_not_mem_luckySet`.
  - Section 2.1 (`defn:unlucky stirling`, `lem:early small values ruin luck`,
    `cor:extremely unlucky iff`, `thm:extremely unlucky`, `ex:extremely unlucky`):
    `IsExtremelyUnlucky`, `not_mem_luckySet_of_prefix_lt`,
    `isExtremelyUnlucky_iff_prefix_lt`, `isExtremelyUnlucky_iff_zero_lt_firstPos`,
    `extremelyUnluckyInsertEquiv`, `card_extremelyUnlucky`, `w₁₁₂₂₃₃`, `w₁₁₂₃₃₂`,
    `w₁₁₂₂₃₅₅₄₆₆₄₃`, `w₁₁₂₂₃₅₅₄₆₆₄₃_toFun`, `isStirlingPermutation_112235546643`,
    `isExtremelyUnlucky_w₁₁₂₂₃₅₅₄₆₆₄₃`.

## Formalization Notes

* `lem:early small values ruin luck` (`main.tex`,
  `arXiv:2403.03280`): the lemma assumes `x ∈ [2n]` and `w(i) < x` for all `i ≤ x`, and
  concludes `x ∉ Lucky(w)`. In fact the proof shows that spot `x` is claimed before the first
  occurrence of value `x` arrives, so any car preferring spot `x` is unlucky (`j ∉ Lucky(w)` when
  `w(j) = x`), rather than car `x` itself. For `x ≤ n`, `w = 221331 ∈ Q_3` satisfies `w(i) < 3`
  for `i ≤ 3` (`prefix_lt_w₂₂₁₃₃₁`) while car `3` is lucky (`two_mem_luckySet_w₂₂₁₃₃₁`); for
  `x > n`, `w = 332211 ∈ Q_3` satisfies `w(i) < 5` for `i ≤ 5` (`prefix_lt_w₃₃₂₂₁₁`) while car `5`
  is lucky (`four_mem_luckySet_w₃₃₂₂₁₁`). The sharp repaired statement is
  `not_mem_luckySet_of_prefix_lt`.
-/

public section

namespace Papers.arxiv_2403_03280

open Combinatorics

/-! ### Core paper definitions -/

section CoreDefinitions

/-- The zero-indexed set of lucky car positions of a Stirling permutation `w`. -/
@[expose] noncomputable def luckySet {n : ℕ} (w : StirlingPermutation n) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ IsLuckyCar w.isParkingFunction_toParking i

/-- Definitional unfolding of `luckySet`. -/
theorem luckySet_def {n : ℕ} (w : StirlingPermutation n) :
    luckySet w = Finset.univ.filter fun i ↦ IsLuckyCar w.isParkingFunction_toParking i :=
  rfl

/-- Membership characterization for `luckySet`. -/
@[simp, grind =]
theorem mem_luckySet {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    i ∈ luckySet w ↔ IsLuckyCar w.isParkingFunction_toParking i := by
  simp [luckySet_def]

/-- Car `i` is in `luckySet w` if and only if it parks in its preferred spot `w.toParking i`. -/
theorem mem_luckySet_iff_parkingOutcome_eq {n : ℕ} (w : StirlingPermutation n)
    (i : Fin (2 * n)) :
    i ∈ luckySet w ↔ parkingOutcome w.isParkingFunction_toParking i = w.toParking i :=
  (mem_luckySet w i).trans (isLuckyCar_iff_parkingOutcome_eq w.isParkingFunction_toParking i)

/-- Car `i` is in `luckySet w` if and only if no earlier car `j < i` parks in
`w.toParking i`. -/
theorem mem_luckySet_iff_forall_lt_ne {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    i ∈ luckySet w ↔
      ∀ j : Fin (2 * n), j < i →
        parkingOutcome w.isParkingFunction_toParking j ≠ w.toParking i := by
  rw [mem_luckySet_iff_parkingOutcome_eq]
  constructor
  · intro hi j hj heq
    exact hj.ne ((parkingOutcome w.isParkingFunction_toParking).injective (heq.trans hi.symm))
  · intro hforall
    have hle₁ := (isLeast_parkingOutcome w.isParkingFunction_toParking i).2 ⟨le_rfl, hforall⟩
    have hle₂ := le_parkingOutcome w.isParkingFunction_toParking i
    exact le_antisymm hle₁ hle₂

/-- Car `i` is not in `luckySet w` if and only if some earlier car `j < i` parks in
`w.toParking i`. -/
theorem not_mem_luckySet_iff_exists_lt_eq {n : ℕ} (w : StirlingPermutation n)
    (i : Fin (2 * n)) :
    i ∉ luckySet w ↔
      ∃ j : Fin (2 * n), j < i ∧
        parkingOutcome w.isParkingFunction_toParking j = w.toParking i := by
  rw [mem_luckySet_iff_forall_lt_ne]
  push Not
  rfl

/-- The number of lucky cars of a Stirling permutation `w`. -/
@[expose] noncomputable def lucky {n : ℕ} (w : StirlingPermutation n) : ℕ :=
  (luckySet w).card

/-- Definitional unfolding of `lucky`. -/
theorem lucky_def {n : ℕ} (w : StirlingPermutation n) : lucky w = (luckySet w).card :=
  rfl

/-- Trivial upper bound: at most `2 * n` cars are lucky. -/
theorem lucky_le_two_mul {n : ℕ} (w : StirlingPermutation n) : lucky w ≤ 2 * n := by
  rw [lucky_def]
  simpa using Finset.card_le_univ (luckySet w)

/-- The one-based lucky car set `{i + 1 | i ∈ luckySet w}` matching one-indexed paper notation. -/
@[expose] noncomputable def oneBasedLuckySet {n : ℕ} (w : StirlingPermutation n) : Finset ℕ :=
  (luckySet w).image fun i ↦ i.1 + 1

/-- Definitional unfolding of `oneBasedLuckySet`. -/
theorem oneBasedLuckySet_def {n : ℕ} (w : StirlingPermutation n) :
    oneBasedLuckySet w = (luckySet w).image fun i ↦ i.1 + 1 :=
  rfl

/-- Membership characterization for `oneBasedLuckySet`. -/
@[simp, grind =]
theorem mem_oneBasedLuckySet {n : ℕ} (w : StirlingPermutation n) (k : ℕ) :
    k ∈ oneBasedLuckySet w ↔ ∃ i ∈ luckySet w, i.1 + 1 = k := by
  simp [oneBasedLuckySet_def]

/-- The one-based lucky set has the same cardinality as `luckySet w`. -/
theorem card_oneBasedLuckySet {n : ℕ} (w : StirlingPermutation n) :
    (oneBasedLuckySet w).card = lucky w := by
  rw [oneBasedLuckySet_def, lucky_def]
  refine Finset.card_image_of_injective (luckySet w) fun i j h ↦ ?_
  exact Fin.ext (Nat.succ.inj h)

/-- A subset `S ⊆ Fin (2 * n)` is *admissible* if it occurs as `luckySet w` for some Stirling
permutation `w : StirlingPermutation n`. -/
@[expose] def IsAdmissible (n : ℕ) (S : Finset (Fin (2 * n))) : Prop :=
  ∃ w : StirlingPermutation n, luckySet w = S

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (n : ℕ) (S : Finset (Fin (2 * n))) :
    IsAdmissible n S = (∃ w : StirlingPermutation n, luckySet w = S) :=
  rfl

/-- Characterization of `IsAdmissible`. -/
theorem isAdmissible_iff (n : ℕ) (S : Finset (Fin (2 * n))) :
    IsAdmissible n S ↔ ∃ w : StirlingPermutation n, luckySet w = S :=
  Iff.rfl

/-- A Stirling permutation `w` is *extremely unlucky* if car `0` is its unique lucky car (when
`0 < n`; vacuously true for `n = 0`). -/
@[expose] def IsExtremelyUnlucky {n : ℕ} (w : StirlingPermutation n) : Prop :=
  ∀ i : Fin (2 * n), i ∈ luckySet w ↔ i.1 = 0

/-- Definitional unfolding of `IsExtremelyUnlucky`. -/
theorem isExtremelyUnlucky_def {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyUnlucky w = (∀ i : Fin (2 * n), i ∈ luckySet w ↔ i.1 = 0) :=
  rfl

/-- Characterization of `IsExtremelyUnlucky`. -/
theorem isExtremelyUnlucky_iff {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyUnlucky w ↔ ∀ i : Fin (2 * n), i ∈ luckySet w ↔ i.1 = 0 :=
  Iff.rfl

/-- Decidability instance for `IsExtremelyUnlucky`. -/
noncomputable instance instDecidableIsExtremelyUnlucky {n : ℕ} (w : StirlingPermutation n) :
    Decidable (IsExtremelyUnlucky w) :=
  decidable_of_iff (∀ i : Fin (2 * n), i ∈ luckySet w ↔ i.1 = 0)
    (isExtremelyUnlucky_iff w).symm

/-- For `0 < n`, `w` is extremely unlucky if and only if `luckySet w` is the singleton `{0}`. -/
theorem isExtremelyUnlucky_iff_eq_singleton {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    IsExtremelyUnlucky w ↔ luckySet w = {⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩} := by
  rw [isExtremelyUnlucky_iff, Finset.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Fin.ext_iff]

/-- A Stirling permutation `w : StirlingPermutation n` is *extremely lucky* if `lucky w = n`. -/
@[expose] def IsExtremelyLucky {n : ℕ} (w : StirlingPermutation n) : Prop :=
  lucky w = n

/-- Definitional unfolding of `IsExtremelyLucky`. -/
theorem isExtremelyLucky_def {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyLucky w = (lucky w = n) :=
  rfl

/-- Characterization of `IsExtremelyLucky`. -/
theorem isExtremelyLucky_iff {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyLucky w ↔ lucky w = n :=
  Iff.rfl

/-- Decidability instance for `IsExtremelyLucky`. -/
noncomputable instance instDecidableIsExtremelyLucky {n : ℕ} (w : StirlingPermutation n) :
    Decidable (IsExtremelyLucky w) :=
  decidable_of_iff (lucky w = n) (isExtremelyLucky_iff w).symm

end CoreDefinitions

/-! ### Range of lucky cars and occurrence constraints -/

section LuckyRange

/-- Car `0` (one-based car `1`) is always lucky when `0 < n`. -/
theorem zero_mem_luckySet {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ ∈ luckySet w :=
  (mem_luckySet w _).mpr
    (isLuckyCar_zero w.isParkingFunction_toParking (Nat.mul_pos Nat.zero_lt_two hn))

/-- The first car preferring spot `0` (one-based spot `1`) is always lucky when `0 < n`. -/
theorem firstPos_zero_mem_luckySet {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    w.firstPos ⟨0, hn⟩ ∈ luckySet w := by
  rw [mem_luckySet_iff_forall_lt_ne]
  intro j hj heq
  have hle : w.toParking j ≤ parkingOutcome w.isParkingFunction_toParking j :=
    le_parkingOutcome w.isParkingFunction_toParking j
  rw [heq] at hle
  have hj0 : w j = ⟨0, hn⟩ := by
    ext
    have h0 : (w.toParking (w.firstPos ⟨0, hn⟩)).1 = 0 := by
      simp [StirlingPermutation.toParking_apply]
    have hval : (w j).1 ≤ (w.toParking (w.firstPos ⟨0, hn⟩)).1 := hle
    rw [h0] at hval
    exact Nat.eq_zero_of_le_zero hval
  exact not_le_of_gt hj (w.firstPos_le_of_eq hj0)

private theorem exists_le_parkingOutcome_eq {m : ℕ} {x : Fin m → Fin m}
    (hx : IsParkingFunction x) (j : Fin m) :
    ∃ k : Fin m, k ≤ j ∧ parkingOutcome hx k = x j := by
  have hle := le_parkingOutcome hx j
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨j, le_rfl, heq.symm⟩
  · refine ⟨(parkingOutcome hx).symm (x j), ?_, (parkingOutcome hx).apply_symm_apply (x j)⟩
    exact (parkingOutcome_symm_lt_of_lt hx le_rfl hlt).le

/-- Every lucky car of a Stirling permutation is a first occurrence of its preferred spot. -/
theorem isFirstOcc_of_mem_luckySet {n : ℕ} {w : StirlingPermutation n} {i : Fin (2 * n)}
    (hi : i ∈ luckySet w) : w.IsFirstOcc i := by
  by_contra hnot
  rw [w.isFirstOcc_iff] at hnot
  have hj_le : w.firstPos (w i) ≤ i := w.firstPos_le_of_eq rfl
  have hj_lt : w.firstPos (w i) < i := lt_of_le_of_ne hj_le fun heq ↦ hnot heq.symm
  obtain ⟨k, hkj, hk⟩ :=
    exists_le_parkingOutcome_eq w.isParkingFunction_toParking (w.firstPos (w i))
  have hki : k < i := lt_of_le_of_lt hkj hj_lt
  have hpark : w.toParking (w.firstPos (w i)) = w.toParking i := by
    simp [StirlingPermutation.toParking_apply]
  exact ((mem_luckySet_iff_forall_lt_ne w i).mp hi k hki) (hk.trans hpark)

/-- Any car whose preference is the second occurrence of a value is unlucky. -/
theorem not_mem_luckySet_of_isSecondOcc {n : ℕ} {w : StirlingPermutation n} {i : Fin (2 * n)}
    (hi : w.IsSecondOcc i) : i ∉ luckySet w := fun hlucky ↦
  (w.not_isFirstOcc_iff i).mpr hi (isFirstOcc_of_mem_luckySet hlucky)

/-- The last car `2 * n - 1` (one-based car `2n`) is never lucky when `0 < n`. -/
theorem last_not_mem_luckySet {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    ⟨2 * n - 1, Nat.sub_lt (Nat.mul_pos Nat.zero_lt_two hn) Nat.zero_lt_one⟩ ∉ luckySet w := by
  refine not_mem_luckySet_of_isSecondOcc ?_
  rw [w.isSecondOcc_iff_forall_le]
  intro j _
  change j.1 ≤ 2 * n - 1
  omega

/-- Distinct lucky cars of `w` have distinct preferred spots. -/
theorem injOn_of_mem_luckySet {n : ℕ} (w : StirlingPermutation n) :
    Set.InjOn w (luckySet w) := by
  intro i₁ hi₁ i₂ hi₂ heq
  have hf₁ := isFirstOcc_of_mem_luckySet hi₁
  have hf₂ := isFirstOcc_of_mem_luckySet hi₂
  rw [StirlingPermutation.isFirstOcc_iff] at hf₁ hf₂
  rw [hf₁, hf₂, heq]

/-- Every Stirling permutation of order `n ≥ 1` has at least `1` lucky car. -/
theorem lucky_pos {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) : 1 ≤ lucky w := by
  rw [lucky_def]
  exact Finset.card_pos.mpr ⟨_, zero_mem_luckySet hn w⟩

/-- Every Stirling permutation of order `n` has at most `n` lucky cars. -/
theorem lucky_le_n {n : ℕ} (w : StirlingPermutation n) : lucky w ≤ n := by
  rw [lucky_def]
  have hle : (luckySet w).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card_of_injOn w (fun _ _ ↦ Finset.mem_univ _) (injOn_of_mem_luckySet w)
  simpa using hle

/-- For `0 < n`, `w` is extremely unlucky if and only if `lucky w = 1`. -/
theorem isExtremelyUnlucky_iff_lucky_eq_one {n : ℕ} (hn : 0 < n)
    (w : StirlingPermutation n) :
    IsExtremelyUnlucky w ↔ lucky w = 1 := by
  rw [isExtremelyUnlucky_iff_eq_singleton hn, lucky_def]
  constructor
  · intro h
    rw [h, Finset.card_singleton]
  · intro hcard
    have hmem := zero_mem_luckySet hn w
    exact (Finset.card_eq_one.mp hcard).elim fun a ha ↦ by
      rw [ha, Finset.mem_singleton] at hmem
      rw [ha, hmem]

end LuckyRange

/-! ### Prefix small-value lemma (erratum and repair) and extremely unlucky enumeration -/

section ExtremelyUnlucky

/-- Counterexample 1 to the unamended prefix small-value lemma (`x ≤ n`): the one-based word
`221331` in order `3`, represented zero-indexed as `![1, 1, 0, 2, 2, 0]`. -/
@[expose] def w₂₂₁₃₃₁ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![1, 1, 0, 2, 2, 0]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₂₂₁₃₃₁`. -/
@[simp, grind =]
theorem w₂₂₁₃₃₁_apply (i : Fin (2 * 3)) :
    w₂₂₁₃₃₁ i = (![1, 1, 0, 2, 2, 0] : Fin (2 * 3) → Fin 3) i :=
  rfl

/-- In `w₂₂₁₃₃₁`, the first three entries (one-based indices `≤ 3`) are all strictly less than `3`
(zero-indexed `< 2`). -/
theorem prefix_lt_w₂₂₁₃₃₁ :
    ∀ i : Fin (2 * 3), i ≤ ⟨2, by omega⟩ → (w₂₂₁₃₃₁ i).1 < 2 := by
  decide

/-- In `w₂₂₁₃₃₁`, car `3` (zero-indexed `2`) is nonetheless lucky, refuting the unamended conclusion
of the prefix small-value lemma for `x ≤ n`. -/
theorem two_mem_luckySet_w₂₂₁₃₃₁ : ⟨2, by omega⟩ ∈ luckySet w₂₂₁₃₃₁ := by
  rw [mem_luckySet_iff_parkingOutcome_eq]
  have hcar : parkCar? w₂₂₁₃₃₁.toParking ⟨2, by omega⟩ = some ⟨0, by omega⟩ := by decide
  rw [parkCar?_eq_some_parkingOutcome w₂₂₁₃₃₁.isParkingFunction_toParking ⟨2, by omega⟩,
    Option.some.injEq] at hcar
  rw [hcar]
  decide

/-- Counterexample 2 to the unamended prefix small-value lemma (`x > n`): the one-based word
`332211` in order `3`, represented zero-indexed as `![2, 2, 1, 1, 0, 0]`. -/
@[expose] def w₃₃₂₂₁₁ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![2, 2, 1, 1, 0, 0]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₃₃₂₂₁₁`. -/
@[simp, grind =]
theorem w₃₃₂₂₁₁_apply (i : Fin (2 * 3)) :
    w₃₃₂₂₁₁ i = (![2, 2, 1, 1, 0, 0] : Fin (2 * 3) → Fin 3) i :=
  rfl

/-- In `w₃₃₂₂₁₁`, the first five entries (one-based indices `≤ 5`) are all strictly less than `5`
(zero-indexed `< 4`). -/
theorem prefix_lt_w₃₃₂₂₁₁ :
    ∀ i : Fin (2 * 3), i ≤ ⟨4, by omega⟩ → (w₃₃₂₂₁₁ i).1 < 4 := by
  decide

/-- In `w₃₃₂₂₁₁`, car `5` (zero-indexed `4`) is nonetheless lucky, refuting the unamended conclusion
of the prefix small-value lemma for `x > n`. -/
theorem four_mem_luckySet_w₃₃₂₂₁₁ : ⟨4, by omega⟩ ∈ luckySet w₃₃₂₂₁₁ := by
  rw [mem_luckySet_iff_parkingOutcome_eq]
  have hcar : parkCar? w₃₃₂₂₁₁.toParking ⟨4, by omega⟩ = some ⟨0, by omega⟩ := by decide
  rw [parkCar?_eq_some_parkingOutcome w₃₃₂₂₁₁.isParkingFunction_toParking ⟨4, by omega⟩,
    Option.some.injEq] at hcar
  rw [hcar]
  decide

/-- **Repaired prefix small-value lemma**: if every car at zero-based index `i ≤ x` prefers a spot
strictly before `x` (`(w i).1 < x.1`), then every car `j` preferring spot `x` (`w j = x`) is
unlucky (`j ∉ luckySet w`). -/
theorem not_mem_luckySet_of_prefix_lt {n : ℕ} (w : StirlingPermutation n) (x : Fin n)
    (h : ∀ i : Fin (2 * n), i.1 ≤ x.1 → (w i).1 < x.1) :
    ∀ j : Fin (2 * n), w j = x → j ∉ luckySet w := by
  intro j hj
  have hxj : x.1 < j.1 := by
    by_contra hle
    exact absurd (hj ▸ h j (not_lt.mp hle)) (lt_irrefl x.1)
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 ≤ x.1
  have hScard : S.card = x.1 + 1 := by
    rw [← Finset.card_range (x.1 + 1)]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun m hm ↦ ?_)
    have hm' : m ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  have hex : ∃ i₀ ∈ S, x.1 ≤ (parkingOutcome w.isParkingFunction_toParking i₀).1 := by
    by_contra hlt
    push Not at hlt
    have hcard_le : S.card ≤ (Finset.range x.1).card :=
      Finset.card_le_card_of_injOn
        (fun i ↦ (parkingOutcome w.isParkingFunction_toParking i).1)
        (fun i hi ↦ Finset.mem_range.mpr (hlt i hi))
        (fun i₁ _ i₂ _ heq ↦
          (parkingOutcome w.isParkingFunction_toParking).injective (Fin.ext heq))
    rw [hScard, Finset.card_range] at hcard_le
    omega
  rcases hex with ⟨i₀, hi₀S, hxle⟩
  have hi₀ : i₀.1 ≤ x.1 := (Finset.mem_filter.mp hi₀S).2
  let s : Fin (2 * n) := ⟨x.1, by omega⟩
  have hs_pref : s = w.toParking j := by
    ext
    simp [s, StirlingPermutation.toParking_apply, hj]
  have hlt_pref : w.toParking i₀ < s := by
    rw [Fin.lt_def, StirlingPermutation.toParking_apply, Fin.val_castLE]
    exact h i₀ hi₀
  have hle_out : s ≤ parkingOutcome w.isParkingFunction_toParking i₀ := hxle
  rw [not_mem_luckySet_iff_exists_lt_eq]
  rcases eq_or_lt_of_le hle_out with heq | hlt
  · exact ⟨i₀, Fin.lt_def.mpr (lt_of_le_of_lt hi₀ hxj), heq.symm.trans hs_pref⟩
  · have hk_lt : (parkingOutcome w.isParkingFunction_toParking).symm s < i₀ :=
      parkingOutcome_symm_lt_of_lt w.isParkingFunction_toParking hlt_pref.le hlt
    refine ⟨(parkingOutcome w.isParkingFunction_toParking).symm s, ?_, ?_⟩
    · exact lt_of_lt_of_le hk_lt (Fin.le_def.mpr (le_of_lt (lt_of_le_of_lt hi₀ hxj)))
    · exact ((parkingOutcome w.isParkingFunction_toParking).apply_symm_apply s).trans hs_pref

/-- Both occurrences of `x` are unlucky under the prefix small-value hypothesis. -/
theorem firstPos_not_mem_luckySet_of_prefix_lt {n : ℕ} (w : StirlingPermutation n) (x : Fin n)
    (h : ∀ i : Fin (2 * n), i.1 ≤ x.1 → (w i).1 < x.1) :
    w.firstPos x ∉ luckySet w :=
  not_mem_luckySet_of_prefix_lt w x h (w.firstPos x) (w.apply_firstPos x)

/-- The second occurrence of `x` is unlucky under the prefix small-value hypothesis. -/
theorem secondPos_not_mem_luckySet_of_prefix_lt {n : ℕ} (w : StirlingPermutation n) (x : Fin n)
    (h : ∀ i : Fin (2 * n), i.1 ≤ x.1 → (w i).1 < x.1) :
    w.secondPos x ∉ luckySet w :=
  not_mem_luckySet_of_prefix_lt w x h (w.secondPos x) (w.apply_secondPos x)

/-- A Stirling permutation `w : StirlingPermutation n` is extremely unlucky if and only if for
every positive spot `x : Fin n` (`0 < x.1`), every car `i` with `i.1 ≤ x.1` prefers a spot
strictly before `x` (`(w i).1 < x.1`). -/
theorem isExtremelyUnlucky_iff_prefix_lt {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyUnlucky w ↔
      ∀ x : Fin n, 0 < x.1 → ∀ i : Fin (2 * n), i.1 ≤ x.1 → (w i).1 < x.1 := by
  constructor
  · intro hw
    have hw0 : ∀ hn : 0 < n, w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = ⟨0, hn⟩ := fun hn ↦ by
      have hf := firstPos_zero_mem_luckySet hn w
      have hf0 : (w.firstPos ⟨0, hn⟩).1 = 0 := (hw (w.firstPos ⟨0, hn⟩)).mp hf
      have hfeq : w.firstPos ⟨0, hn⟩ = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ := Fin.ext hf0
      rw [← hfeq, w.apply_firstPos]
    have hmain : ∀ m : ℕ, 0 < m → m < n →
        ∀ i : Fin (2 * n), i.1 ≤ m → (w i).1 < m := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm0 hmn
        have hlt_m : ∀ j : Fin (2 * n), j.1 < m → (w j).1 < m := fun j hj ↦ by
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq, hw0 (lt_trans hm0 hmn)]
            exact hm0
          · have hy : 0 < j.1 := Nat.pos_of_ne_zero hj0
            exact lt_trans (ih j.1 hj hy (lt_trans hj hmn) j le_rfl) hj
        have hle_j : ∀ j : Fin (2 * n), j.1 < m → (w.toParking j).1 ≤ j.1 := fun j hj ↦ by
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [StirlingPermutation.toParking_apply, hjeq, hw0 (lt_trans hm0 hmn)]
          · have hy : 0 < j.1 := Nat.pos_of_ne_zero hj0
            have hlt := ih j.1 hj hy (lt_trans hj hmn) j le_rfl
            rw [StirlingPermutation.toParking_apply, Fin.val_castLE]
            exact Nat.le_of_lt (lt_of_lt_of_le hlt le_rfl)
        have hout_eq : ∀ j : Fin (2 * n), j.1 < m →
            (parkingOutcome w.isParkingFunction_toParking j).1 = j.1 := fun j ↦ by
          induction j using WellFoundedLT.induction with
          | ind j ihj =>
            intro hj
            have hle_to : w.toParking j ≤ j := hle_j j hj
            have hne_prev : ∀ k : Fin (2 * n), k < j →
                parkingOutcome w.isParkingFunction_toParking k ≠ j := fun k hkj heq ↦ by
              have hkm : k.1 < m := lt_trans hkj hj
              have hval := ihj k hkj hkm
              rw [heq] at hval
              exact hkj.ne (Fin.ext hval.symm)
            have hle_out := (isLeast_parkingOutcome w.isParkingFunction_toParking j).2
              ⟨hle_to, hne_prev⟩
            refine le_antisymm hle_out (not_lt.mp fun hlt ↦ ?_)
            let k : Fin (2 * n) :=
              ⟨(parkingOutcome w.isParkingFunction_toParking j).1, by omega⟩
            have hkj : k < j := hlt
            have hkm : k.1 < m := lt_trans hkj hj
            have hval := ihj k hkj hkm
            have heq_out : parkingOutcome w.isParkingFunction_toParking k =
                parkingOutcome w.isParkingFunction_toParking j := Fin.ext hval
            exact hkj.ne ((parkingOutcome w.isParkingFunction_toParking).injective heq_out)
        intro i hi
        rcases eq_or_lt_of_le hi with him | hlt
        · by_contra hge
          have hge' : m ≤ (w i).1 := not_lt.mp hge
          have hlucky : i ∈ luckySet w := by
            rw [mem_luckySet_iff_forall_lt_ne]
            intro k hki heq
            have hkm : k.1 < m := by omega
            have hval := hout_eq k hkm
            have heq_val : (parkingOutcome w.isParkingFunction_toParking k).1 = (w i).1 := by
              have h' := congrArg Fin.val heq
              rw [StirlingPermutation.toParking_apply, Fin.val_castLE] at h'
              exact h'
            omega
          have hi0 : i.1 = 0 := (hw i).mp hlucky
          omega
        · exact hlt_m i hlt
    intro x hx i hi
    exact hmain x.1 hx x.isLt i hi
  · intro h i
    constructor
    · intro hi
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact Fin.elim0 (by simpa using i)
        · exact hpos
      rcases Nat.eq_zero_or_pos (w i).1 with hv0 | hvpos
      · have hwi : w i = ⟨0, hn⟩ := Fin.ext hv0
        have hf : w.IsFirstOcc i := isFirstOcc_of_mem_luckySet hi
        rw [StirlingPermutation.isFirstOcc_iff, hwi] at hf
        have hw0 : w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = ⟨0, hn⟩ := by
          rcases Nat.lt_trichotomy n 1 with hlt | rfl | hgt
          · omega
          · exact Subsingleton.elim _ _
          · have h1 := h ⟨1, hgt⟩ Nat.zero_lt_one ⟨0, by omega⟩ (by simp)
            change (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 < 1 at h1
            exact Fin.ext (Nat.lt_one_iff.mp h1)
        have hle := w.firstPos_le_of_eq hw0
        rw [← hf] at hle
        exact Nat.eq_zero_of_le_zero hle
      · exact absurd hi (not_mem_luckySet_of_prefix_lt w (w i) (h (w i) hvpos) i rfl)
    · intro hi0
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact Fin.elim0 (by simpa using i)
        · exact hpos
      have hieq : i = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ := Fin.ext hi0
      rw [hieq]
      exact zero_mem_luckySet hn w

/-- First-occurrence formulation of `isExtremelyUnlucky_iff_prefix_lt` for `1 ≤ n`: `w` is
extremely unlucky if and only if `w 0 = 0`, `w 1 = 0`, and `x.1 < (w.firstPos x).1` for every
positive `x : Fin n`. -/
theorem isExtremelyUnlucky_iff_zero_lt_firstPos_of_pos {n : ℕ} (hn : 1 ≤ n)
    (w : StirlingPermutation n) :
    IsExtremelyUnlucky w ↔
      w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = ⟨0, hn⟩ ∧
        w ⟨1, by omega⟩ = ⟨0, hn⟩ ∧
        ∀ x : Fin n, 0 < x.1 → x.1 < (w.firstPos x).1 := by
  rw [isExtremelyUnlucky_iff_prefix_lt]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · exact Subsingleton.elim _ _
      · have h0 := h ⟨1, hn2⟩ Nat.zero_lt_one ⟨0, by omega⟩ (by simp)
        exact Fin.ext (Nat.lt_one_iff.mp h0)
    · rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · exact Subsingleton.elim _ _
      · have h1 := h ⟨1, hn2⟩ Nat.zero_lt_one ⟨1, by omega⟩ (by simp)
        exact Fin.ext (Nat.lt_one_iff.mp h1)
    · intro x hx
      by_contra hle
      have hlt := h x hx (w.firstPos x) (not_lt.mp hle)
      rw [w.apply_firstPos] at hlt
      exact lt_irrefl x.1 hlt
  · rintro ⟨_, _, hfp⟩ x hx i hi
    rcases Nat.eq_zero_or_pos (w i).1 with h0 | hpos
    · omega
    · have h1 : (w i).1 < (w.firstPos (w i)).1 := hfp (w i) hpos
      have h2 : (w.firstPos (w i)).1 ≤ i.1 := w.firstPos_le_of_eq rfl
      omega

/-- First-occurrence characterization of `IsExtremelyUnlucky` across all `n : ℕ`. -/
theorem isExtremelyUnlucky_iff_zero_lt_firstPos {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyUnlucky w ↔
      n = 0 ∨ ∃ hn : 1 ≤ n,
        w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = ⟨0, hn⟩ ∧
          w ⟨1, by omega⟩ = ⟨0, hn⟩ ∧
          ∀ x : Fin n, 0 < x.1 → x.1 < (w.firstPos x).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _ i
      exact Fin.elim0 (by simpa using i)
  · constructor
    · intro hw
      exact Or.inr ⟨hn, (isExtremelyUnlucky_iff_zero_lt_firstPos_of_pos hn w).mp hw⟩
    · rintro (h0 | ⟨hn', h⟩)
      · exact absurd h0 (Nat.ne_of_gt hn)
      · exact (isExtremelyUnlucky_iff_zero_lt_firstPos_of_pos hn' w).mpr h

/-- Entry `0` of an extremely unlucky Stirling permutation (`1 ≤ n`) is `0`. -/
theorem apply_zero_eq_zero_of_isExtremelyUnlucky {n : ℕ} (hn : 1 ≤ n)
    {w : StirlingPermutation n} (hw : IsExtremelyUnlucky w) :
    w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = ⟨0, hn⟩ :=
  ((isExtremelyUnlucky_iff_zero_lt_firstPos_of_pos hn w).mp hw).1

/-- Entry `1` of an extremely unlucky Stirling permutation (`1 ≤ n`) is `0`. -/
theorem apply_one_eq_zero_of_isExtremelyUnlucky {n : ℕ} (hn : 1 ≤ n)
    {w : StirlingPermutation n} (hw : IsExtremelyUnlucky w) :
    w ⟨1, by omega⟩ = ⟨0, hn⟩ :=
  ((isExtremelyUnlucky_iff_zero_lt_firstPos_of_pos hn w).mp hw).2.1

/-- Inserting two adjacent copies of `Fin.last m` at gap `k` with `m + 1 ≤ k.1` preserves
`IsExtremelyUnlucky`. -/
theorem isExtremelyUnlucky_insertPair_iff {m : ℕ}
    (w : StirlingPermutation m) (k : Fin (2 * m + 1)) (hk : m + 1 ≤ k.1) :
    IsExtremelyUnlucky (w.insertPair k) ↔ IsExtremelyUnlucky w := by
  rw [isExtremelyUnlucky_iff_prefix_lt, isExtremelyUnlucky_iff_prefix_lt]
  constructor
  · intro hz x hx i hi
    have hik : i.1 < k.1 := by omega
    have hval := w.insertPair_apply_lt k (i := ⟨i.1, by omega⟩) hik
    have hz' := hz x.castSucc hx ⟨i.1, by omega⟩ hi
    rw [hval] at hz'
    exact hz'
  · intro hw y hy i hi
    have hik : i.1 < k.1 := by
      have hym : y.1 ≤ m := Nat.lt_succ_iff.mp y.isLt
      omega
    have hval := w.insertPair_apply_lt k hik
    rw [hval]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp y.isLt) with hym | hym
    · exact hw ⟨y.1, hym⟩ hy ⟨i.1, by omega⟩ hi
    · rw [hym]
      exact (w ⟨i.1, by omega⟩).isLt

private theorem succ_le_snd_symm_insertPairEquiv {m : ℕ} (hm : 1 ≤ m)
    {z : StirlingPermutation (m + 1)} (hz : IsExtremelyUnlucky z) :
    m + 1 ≤ ((insertPairEquiv m).symm z).2.1 := by
  let p := (insertPairEquiv m).symm z
  have hp_eq : p.1.insertPair p.2 = z := by
    rw [← insertPairEquiv_apply]
    exact (insertPairEquiv m).apply_symm_apply z
  have hfp_val : (z.firstPos (Fin.last m)).1 = p.2.1 := by
    have hfp := congrArg
      (fun u : StirlingPermutation (m + 1) ↦ (u.firstPos (Fin.last m)).1) hp_eq.symm
    rw [p.1.firstPos_insertPair_last] at hfp
    exact hfp
  have hz_pref := (isExtremelyUnlucky_iff_prefix_lt z).mp hz (Fin.last m) hm
  by_contra hlt
  have hle : (z.firstPos (Fin.last m)).1 ≤ m := by
    rw [hfp_val]
    exact Nat.lt_succ_iff.mp (not_le.mp hlt)
  have hbad := hz_pref (z.firstPos (Fin.last m)) hle
  rw [z.apply_firstPos] at hbad
  exact lt_irrefl m hbad

/-- **Bijective step for enumerating extremely unlucky Stirling permutations**: for `m ≥ 1`,
inserting two adjacent copies of `m` at one of the `m` gaps `m + 1, ..., 2m` gives a bijection
between `{ w : StirlingPermutation m // IsExtremelyUnlucky w } × Fin m` and
`{ w : StirlingPermutation (m + 1) // IsExtremelyUnlucky w }`. -/
def extremelyUnluckyInsertEquiv (m : ℕ) (hm : 1 ≤ m) :
    { w : StirlingPermutation m // IsExtremelyUnlucky w } × Fin m ≃
      { w : StirlingPermutation (m + 1) // IsExtremelyUnlucky w } where
  toFun p :=
    let k : Fin (2 * m + 1) := ⟨m + 1 + p.2.1, by omega⟩
    ⟨p.1.1.insertPair k,
      (isExtremelyUnlucky_insertPair_iff p.1.1 k (by simp [k])).mpr p.1.2⟩
  invFun z :=
    let p := (insertPairEquiv m).symm z.1
    have hp_eq : p.1.insertPair p.2 = z.1 := by
      rw [← insertPairEquiv_apply]
      exact (insertPairEquiv m).apply_symm_apply z.1
    have hk_ge : m + 1 ≤ p.2.1 := succ_le_snd_symm_insertPairEquiv hm z.2
    have hw_unlucky : IsExtremelyUnlucky p.1 := by
      have hz' : IsExtremelyUnlucky (p.1.insertPair p.2) := hp_eq.symm ▸ z.2
      exact (isExtremelyUnlucky_insertPair_iff p.1 p.2 hk_ge).mp hz'
    ⟨⟨p.1, hw_unlucky⟩, ⟨p.2.1 - (m + 1), by omega⟩⟩
  left_inv p := by
    rcases p with ⟨⟨w, hw⟩, r⟩
    dsimp only
    let k : Fin (2 * m + 1) := ⟨m + 1 + r.1, by omega⟩
    have hinv : (insertPairEquiv m).symm (w.insertPair k) = (w, k) := by
      rw [← insertPairEquiv_apply m (w, k)]
      exact (insertPairEquiv m).symm_apply_apply (w, k)
    refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
    · exact congrArg Prod.fst hinv
    · have hk_val : ((insertPairEquiv m).symm (w.insertPair k)).2.1 = k.1 :=
        congrArg Fin.val (congrArg Prod.snd hinv)
      dsimp only
      rw [hk_val]
      simp only [k]
      omega
  right_inv z := by
    rcases z with ⟨z, hz⟩
    dsimp only
    let p := (insertPairEquiv m).symm z
    have hp_eq : p.1.insertPair p.2 = z := by
      rw [← insertPairEquiv_apply]
      exact (insertPairEquiv m).apply_symm_apply z
    have hk_ge : m + 1 ≤ p.2.1 := succ_le_snd_symm_insertPairEquiv hm hz
    have hk_eq : (⟨m + 1 + (p.2.1 - (m + 1)), by omega⟩ : Fin (2 * m + 1)) = p.2 := by
      ext
      dsimp only
      omega
    refine Subtype.ext ?_
    change p.1.insertPair ⟨m + 1 + (p.2.1 - (m + 1)), _⟩ = z
    rw [hk_eq, hp_eq]

/-- Pointwise evaluation of `extremelyUnluckyInsertEquiv`. -/
@[simp, grind =]
theorem extremelyUnluckyInsertEquiv_apply (m : ℕ) (hm : 1 ≤ m)
    (p : { w : StirlingPermutation m // IsExtremelyUnlucky w } × Fin m) :
    (extremelyUnluckyInsertEquiv m hm p).1 = p.1.1.insertPair ⟨m + 1 + p.2.1, by omega⟩ := by
  change ((extremelyUnluckyInsertEquiv m hm).toFun p).1 = p.1.1.insertPair ⟨m + 1 + p.2.1, _⟩
  rfl

/-- **Enumeration of extremely unlucky Stirling permutations**: for every `n ≥ 1`, there are
`(n - 1)!` extremely unlucky Stirling permutations of order `n`. -/
theorem card_extremelyUnlucky {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card { w : StirlingPermutation n // IsExtremelyUnlucky w } = Nat.factorial (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  induction m with
  | zero =>
    rw [Nat.factorial_zero]
    let huniq : Unique { w : StirlingPermutation 1 // IsExtremelyUnlucky w } :=
      { default := ⟨canonStirling 1, (isExtremelyUnlucky_iff_prefix_lt (canonStirling 1)).mpr
          fun x hx ↦ by omega⟩
        uniq := fun ⟨w, _⟩ ↦ Subtype.ext (StirlingPermutation.ext (funext fun i ↦
          Subsingleton.elim (w i) (canonStirling 1 i))) }
    exact Fintype.card_unique
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [Nat.factorial_succ, mul_comm, ← ih hm1]
    calc
      Fintype.card { w : StirlingPermutation (m + 2) // IsExtremelyUnlucky w }
          = Fintype.card ({ w : StirlingPermutation (m + 1) // IsExtremelyUnlucky w } ×
              Fin (m + 1)) :=
            Fintype.card_congr (extremelyUnluckyInsertEquiv (m + 1) hm1).symm
      _ = Fintype.card { w : StirlingPermutation (m + 1) // IsExtremelyUnlucky w } * (m + 1) := by
            rw [Fintype.card_prod, Fintype.card_fin]

end ExtremelyUnlucky

/-! ### Concrete examples from Sections 1 and 2.1 -/

section Examples

/-- Positive witness from Section 1: `123321` (`![0, 1, 2, 2, 1, 0]`) is a Stirling permutation
of order `3`. -/
theorem isStirlingPermutation_123321 :
    IsStirlingPermutation (n := 3) (![0, 1, 2, 2, 1, 0] : Fin (2 * 3) → Fin 3) := by
  decide

/-- Negative witness from Section 1: `123231` (`![0, 1, 2, 1, 2, 0]`) is not a Stirling permutation
of order `3`, since `1` (`2` one-based) lies between the two occurrences of `2` (`3` one-based). -/
theorem not_isStirlingPermutation_123231 :
    ¬ IsStirlingPermutation (n := 3) (![0, 1, 2, 1, 2, 0] : Fin (2 * 3) → Fin 3) := by
  decide

/-- The extremely unlucky Stirling permutation `112233` in order `3`, represented zero-indexed as
`![0, 0, 1, 1, 2, 2]`. -/
@[expose] def w₁₁₂₂₃₃ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![0, 0, 1, 1, 2, 2]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₁₁₂₂₃₃`. -/
@[simp, grind =]
theorem w₁₁₂₂₃₃_apply (i : Fin (2 * 3)) :
    w₁₁₂₂₃₃ i = (![0, 0, 1, 1, 2, 2] : Fin (2 * 3) → Fin 3) i :=
  rfl

/-- `w₁₁₂₂₃₃` (`112233`) is extremely unlucky. -/
theorem isExtremelyUnlucky_w₁₁₂₂₃₃ : IsExtremelyUnlucky w₁₁₂₂₃₃ :=
  (isExtremelyUnlucky_iff_prefix_lt w₁₁₂₂₃₃).mpr (by decide)

/-- The extremely unlucky Stirling permutation `112332` in order `3`, represented zero-indexed as
`![0, 0, 1, 2, 2, 1]`. -/
@[expose] def w₁₁₂₃₃₂ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![0, 0, 1, 2, 2, 1]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₁₁₂₃₃₂`. -/
@[simp, grind =]
theorem w₁₁₂₃₃₂_apply (i : Fin (2 * 3)) :
    w₁₁₂₃₃₂ i = (![0, 0, 1, 2, 2, 1] : Fin (2 * 3) → Fin 3) i :=
  rfl

/-- `w₁₁₂₃₃₂` (`112332`) is extremely unlucky. -/
theorem isExtremelyUnlucky_w₁₁₂₃₃₂ : IsExtremelyUnlucky w₁₁₂₃₃₂ :=
  (isExtremelyUnlucky_iff_prefix_lt w₁₁₂₃₃₂).mpr (by decide)

/-- The order-`6` extremely unlucky Stirling permutation `112235546643` from Section 2.1,
represented zero-indexed as `![0, 0, 1, 1, 2, 4, 4, 3, 5, 5, 3, 2]`. -/
@[expose] def w₁₁₂₂₃₅₅₄₆₆₄₃ : StirlingPermutation 6 :=
  let f : Fin (2 * 6) → Fin 6 := ![0, 0, 1, 1, 2, 4, 4, 3, 5, 5, 3, 2]
  have hf : IsStirlingPermutation f := by
    rw [isStirlingPermutation_iff]
    refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · fin_cases v <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [f]
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- The underlying zero-indexed word of `w₁₁₂₂₃₅₅₄₆₆₄₃` equals
`![0, 0, 1, 1, 2, 4, 4, 3, 5, 5, 3, 2]`. -/
theorem w₁₁₂₂₃₅₅₄₆₆₄₃_toFun :
    (w₁₁₂₂₃₅₅₄₆₆₄₃ : Fin (2 * 6) → Fin 6) = ![0, 0, 1, 1, 2, 4, 4, 3, 5, 5, 3, 2] :=
  rfl

/-- `![0, 0, 1, 1, 2, 4, 4, 3, 5, 5, 3, 2]` (`112235546643`) is a Stirling permutation of
order `6`. -/
theorem isStirlingPermutation_112235546643 :
    IsStirlingPermutation (n := 6) (![0, 0, 1, 1, 2, 4, 4, 3, 5, 5, 3, 2] : Fin (2 * 6) → Fin 6) :=
  w₁₁₂₂₃₅₅₄₆₆₄₃.isStirlingPermutation

/-- `w₁₁₂₂₃₅₅₄₆₆₄₃` (`112235546643`) is extremely unlucky. -/
theorem isExtremelyUnlucky_w₁₁₂₂₃₅₅₄₆₆₄₃ : IsExtremelyUnlucky w₁₁₂₂₃₅₅₄₆₆₄₃ :=
  (isExtremelyUnlucky_iff_prefix_lt w₁₁₂₂₃₅₅₄₆₆₄₃).mpr (by decide)

end Examples

end Papers.arxiv_2403_03280
