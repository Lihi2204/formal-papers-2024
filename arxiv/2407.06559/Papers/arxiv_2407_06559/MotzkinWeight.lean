module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Order.Chain.SymmetricChain
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Motzkin Path Weights, Symmetric Boolean Decompositions, and Jordan Chain Supports

This module formalizes the foundational definitions and results from Sections 1 and 4 of
Jonathan D. Farley and Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"*
(`arXiv:2407.06559`):

1. **Motzkin paths and $q$-weights**: closed Motzkin paths `MotzkinPath n` from `(0, 0)` to
   `(n, 0)`, step counts (`upCount`, `downCount`, `levelCount`), step balancing
   (`upCount_eq_downCount`, `two_mul_downCount_add_levelCount`), step and path weights
   (`motzkinStepWeight`, `motzkinWeight`, specialization `q = 1` as the product of down-step
   heights), and the concrete nine-step example `uhdhuuhddPath` (`UHDHUUHDD`).
2. **Graded posets, symmetric Boolean subsets, SBD, and SCD**: rank functions
   (`IsRankFunction`), symmetric Boolean subsets (`IsSymmetricBooleanSubset`), rank-level
   binomial counts (`isSymmetricBooleanSubset_rank_card`), symmetric Boolean decompositions
   (`IsSymmetricBooleanDecomp`, supporting infinite posets and index types), the binomial and
   power-of-two counting identities (`card_rankLayer_eq_sum_sbd`, `card_eq_sum_pow_sbd`),
   derivation of a symmetric chain decomposition
   (`exists_isSymmetricChainDecomp_of_isSymmetricBooleanDecomp`), and equivalence between
   `Order.IsSymmetricChain` and covering sequences.
3. **Linear analogs and Section 4 questions**: the up operator `upOp` on `α →₀ ℂ`, rank
   homogeneity (`IsHomogeneousOfRank`, `IsHomogeneous`, `homRank`), symmetric Jordan chains and
   bases (`IsSymmetricJordanChain`, `IsSymmetricJordanBasis`, `IsOrthogonalJordanBasis`), chain
   and decomposition support (`ChainSupportedBy`, `SjbSupportsScd`), the inductive BTK chain
   decomposition (`btkChainDecomp`), and the Section 4 support questions
   (`ChainProdSjbSupportsScdQuestion`, `SubspaceSjbSupportsScdQuestion`), together with concrete
   non-vacuity witnesses on `Finset (Fin 2)` and `Fin 2 → Fin 2`.

## Main declarations

- `MotzkinPath`, `upCount`, `downCount`, `levelCount`, `upCount_eq_downCount`,
  `two_mul_downCount_add_levelCount`, `two_mul_downCount_le`.
- `motzkinStepWeight`, `motzkinWeight`, `motzkinWeight_eq_prod`, `RingHom.map_motzkinWeight`,
  `motzkinWeight_one_eq_prod_down_height`, `uhdhuuhddPath`, `motzkinWeight_uhdhuuhddPath`.
- `IsRankFunction`, `IsSymmetricBooleanSubset`, `isSymmetricBooleanSubset_card`,
  `isSymmetricBooleanSubset_rank_card`, `IsSymmetricBooleanDecomp`, `card_rankLayer_eq_sum_sbd`,
  `card_eq_sum_pow_sbd`, `exists_isSymmetricChainDecomp_of_isSymmetricBooleanDecomp`,
  `isSymmetricChain_iff_exists_covBy`.
- `upOp`, `IsHomogeneousOfRank`, `IsHomogeneous`, `homRank`, `IsSymmetricJordanChain`,
  `IsSymmetricJordanChain.linearIndependent`, `IsSymmetricJordanBasis`, `stdInner`,
  `IsOrthogonalJordanBasis`, `ChainSupportedBy`, `SjbSupportsScd`, `btkChainDecomp`,
  `ChainProdSjbSupportsScdQuestion`, `SubspaceSjbSupportsScdQuestion`.

## Source correspondence

- `bp.tex`, Section 1 (symmetric chains, symmetric Boolean
  subsets and decompositions, rank-number and cardinality identities, Motzkin paths, step/path
  weights, and the `UHDHUUHDD` example).
- `bp.tex`, Section 4 (up operator, homogeneous vectors,
  symmetric Jordan chains and bases—formalizing the chain recurrence as `upOp J[i] = J[i + 1]`
  for `i + 1 < J.length` so ranks strictly increase and elements are linearly independent—chain
  and decomposition support, and the chain-product and subspace-lattice support questions).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06559

open scoped Finset

/-! ### Motzkin paths, step counts, and weights -/

section MotzkinPaths

/-- A closed Motzkin path of length `n` from `(0, 0)` to `(n, 0)` in `ℕ × ℕ`. -/
abbrev MotzkinPath (n : ℕ) : Type := Combinatorics.MotzkinPath n 0 0

/-- Number of up steps `(1, 1)` in a Motzkin path `P : MotzkinPath n`. -/
def upCount {n : ℕ} (P : MotzkinPath n) : ℕ :=
  #(Finset.univ.filter fun t : Fin n ↦ P.step t = .up)

/-- Number of down steps `(1, -1)` in a Motzkin path `P : MotzkinPath n`. -/
def downCount {n : ℕ} (P : MotzkinPath n) : ℕ :=
  #(Finset.univ.filter fun t : Fin n ↦ P.step t = .down)

/-- Number of horizontal (level) steps `(1, 0)` in a Motzkin path `P : MotzkinPath n`. -/
def levelCount {n : ℕ} (P : MotzkinPath n) : ℕ :=
  #(Finset.univ.filter fun t : Fin n ↦ P.step t = .level)

theorem upCount_def {n : ℕ} (P : MotzkinPath n) :
    upCount P = #(Finset.univ.filter fun t : Fin n ↦ P.step t = .up) := rfl
theorem downCount_def {n : ℕ} (P : MotzkinPath n) :
    downCount P = #(Finset.univ.filter fun t : Fin n ↦ P.step t = .down) := rfl
theorem levelCount_def {n : ℕ} (P : MotzkinPath n) :
    levelCount P = #(Finset.univ.filter fun t : Fin n ↦ P.step t = .level) := rfl
@[simp, grind =] theorem upCount_zero (P : MotzkinPath 0) : upCount P = 0 := by simp [upCount_def]
@[simp, grind =] theorem downCount_zero (P : MotzkinPath 0) : downCount P = 0 := by
  simp [downCount_def]
@[simp, grind =] theorem levelCount_zero (P : MotzkinPath 0) : levelCount P = 0 := by
  simp [levelCount_def]

private def stepCount {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l)
    (s : Combinatorics.MotzkinStep) : ℕ := #(Finset.univ.filter fun t : Fin p ↦ ω.step t = s)

private lemma stepCount_cons {p j k l : ℕ} (s₀ : Combinatorics.MotzkinStep)
    (hs₀ : s₀.nextHeight? j = some k) (tail : Combinatorics.MotzkinPath p k l)
    (s : Combinatorics.MotzkinStep) :
    stepCount (Combinatorics.MotzkinPath.cons s₀ hs₀ tail) s =
      (if s₀ = s then 1 else 0) + stepCount tail s := by
  simp only [stepCount, Finset.card_filter, Fin.sum_univ_succ,
    Combinatorics.MotzkinPath.step_cons_zero, Combinatorics.MotzkinPath.step_cons_succ]; rfl

private lemma stepCount_balance {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    j + stepCount ω .up = l + stepCount ω .down ∧
      stepCount ω .up + stepCount ω .down + stepCount ω .level = p := by
  induction ω with
  | nil j => simp [stepCount]
  | @cons p j k l s hs tail ih =>
    rw [stepCount_cons, stepCount_cons, stepCount_cons]; cases s with
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs; simp only [↓reduceIte, reduceCtorEq]; omega
    | level =>
      obtain rfl : j = k := Option.some.inj hs; simp only [↓reduceIte, reduceCtorEq]; omega
    | down =>
      cases j with | zero => simp at hs | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs; simp only [↓reduceIte, reduceCtorEq]; omega

/-- Every closed Motzkin path from `(0, 0)` to `(n, 0)` has equally many up steps and down
steps. -/
theorem upCount_eq_downCount {n : ℕ} (P : MotzkinPath n) : upCount P = downCount P := by
  have h := (stepCount_balance P).1; change 0 + upCount P = 0 + downCount P at h; omega

/-- Every closed Motzkin path `P : MotzkinPath n` satisfies `2 * downCount P + levelCount P = n`. -/
theorem two_mul_downCount_add_levelCount {n : ℕ} (P : MotzkinPath n) :
    2 * downCount P + levelCount P = n := by
  have h1 := upCount_eq_downCount P; have h2 := (stepCount_balance P).2
  change upCount P + downCount P + levelCount P = n at h2; omega

/-- The number of down steps in `P : MotzkinPath n` satisfies `2 * downCount P ≤ n`. -/
theorem two_mul_downCount_le {n : ℕ} (P : MotzkinPath n) : 2 * downCount P ≤ n := by
  have h := two_mul_downCount_add_levelCount P; omega

/-- Step weight starting at height `y` for parameter `q : R`. -/
def motzkinStepWeight {R : Type*} [Semiring R] (q : R) (y : ℕ)
    (s : Combinatorics.MotzkinStep) : R :=
  match s with
  | .up => 1 | .level => q ^ y
  | .down => match y with | 0 => 0 | j + 1 => ∑ r ∈ Finset.range (j + 1), q ^ (j + r)

theorem motzkinStepWeight_def {R : Type*} [Semiring R] (q : R) (y : ℕ)
    (s : Combinatorics.MotzkinStep) :
    motzkinStepWeight q y s =
      match s with
      | .up => 1 | .level => q ^ y
      | .down => match y with | 0 => 0 | j + 1 => ∑ r ∈ Finset.range (j + 1), q ^ (j + r) := rfl

@[simp, grind =] theorem motzkinStepWeight_up {R : Type*} [Semiring R] (q : R) (y : ℕ) :
    motzkinStepWeight q y .up = 1 := rfl
@[simp, grind =] theorem motzkinStepWeight_level {R : Type*} [Semiring R] (q : R) (y : ℕ) :
    motzkinStepWeight q y .level = q ^ y := rfl
@[simp, grind =] theorem motzkinStepWeight_down_zero {R : Type*} [Semiring R] (q : R) :
    motzkinStepWeight q 0 .down = 0 := rfl
@[simp, grind =] theorem motzkinStepWeight_down_succ {R : Type*} [Semiring R] (q : R) (j : ℕ) :
    motzkinStepWeight q (j + 1) .down = ∑ r ∈ Finset.range (j + 1), q ^ (j + r) := rfl
@[simp, grind =] theorem motzkinStepWeight_one_down {R : Type*} [Semiring R] (y : ℕ) :
    motzkinStepWeight (1 : R) y .down = (y : R) := by cases y <;> simp

theorem RingHom.map_motzkinStepWeight {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (q : R) (y : ℕ) (s : Combinatorics.MotzkinStep) :
    f (motzkinStepWeight q y s) = motzkinStepWeight (f q) y s := by
  cases s with | up => simp | level => simp | down => cases y <;> simp [map_sum]

/-- The `q`-weight `w(P, q)` of a closed Motzkin path `P : MotzkinPath n`. -/
def motzkinWeight {R : Type*} [CommSemiring R] (q : R) {n : ℕ} (P : MotzkinPath n) : R :=
  P.weight (fun y ↦ motzkinStepWeight q y .level) (fun y ↦ motzkinStepWeight q y .down)

theorem motzkinWeight_def {R : Type*} [CommSemiring R] (q : R) {n : ℕ} (P : MotzkinPath n) :
    motzkinWeight q P =
      P.weight (fun y ↦ motzkinStepWeight q y .level) (fun y ↦ motzkinStepWeight q y .down) := rfl
@[simp, grind =] theorem motzkinWeight_zero {R : Type*} [CommSemiring R] (q : R)
    (P : MotzkinPath 0) : motzkinWeight q P = 1 := by cases P; rfl
theorem motzkinWeight_eq_prod {R : Type*} [CommSemiring R] (q : R) {n : ℕ} (P : MotzkinPath n) :
    motzkinWeight q P = ∏ t : Fin n, motzkinStepWeight q (P.height t.castSucc) (P.step t) := by
  rw [motzkinWeight_def, Combinatorics.MotzkinPath.weight_eq_prod]
  exact Finset.prod_congr rfl fun t _ ↦ by cases P.step t <;> rfl
theorem RingHom.map_motzkinWeight {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (q : R) {n : ℕ} (P : MotzkinPath n) :
    f (motzkinWeight q P) = motzkinWeight (f q) P := by
  rw [motzkinWeight_eq_prod, motzkinWeight_eq_prod, map_prod]
  exact Finset.prod_congr rfl fun t _ ↦ RingHom.map_motzkinStepWeight f q _ _

/-- At `q = 1`, `motzkinWeight (1 : ℕ) P` equals the product of down-step starting heights. -/
theorem motzkinWeight_one_eq_prod_down_height {n : ℕ} (P : MotzkinPath n) :
    motzkinWeight (1 : ℕ) P =
      ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ P.step t = .down), P.height t.castSucc := by
  let S := Finset.univ.filter (fun t : Fin n ↦ P.step t = .down)
  rw [motzkinWeight_eq_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun t : Fin n ↦ P.step t = .down)]
  have hdown : ∏ t ∈ S, motzkinStepWeight (1 : ℕ) (P.height t.castSucc) (P.step t) =
      ∏ t ∈ S, P.height t.castSucc :=
    Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]; simp
  have hother : ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ P.step t = .down),
      motzkinStepWeight (1 : ℕ) (P.height t.castSucc) (P.step t) = 1 :=
    Finset.prod_eq_one fun t ht ↦ by
      have hne : P.step t ≠ .down := (Finset.mem_filter.mp ht).2
      cases hst : P.step t with
      | up => simp | level => simp | down => exact absurd hst hne
  change (∏ t ∈ S, motzkinStepWeight (1 : ℕ) (P.height t.castSucc) (P.step t)) * _ = _
  rw [hdown, hother, mul_one]

/-- The Motzkin path `UHDHUUHDD ∈ ℳ(9)`. -/
def uhdhuuhddPath : MotzkinPath 9 :=
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 0) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 1) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 0) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 0) <|
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 0) <|
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 1) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 2) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 0) (.nil 0)

/-- The weight of `UHDHUUHDD` equals `q ^ 3 * (q + q ^ 2)`. -/
theorem motzkinWeight_uhdhuuhddPath {R : Type*} [CommSemiring R] (q : R) :
    motzkinWeight q uhdhuuhddPath = q ^ 3 * (q + q ^ 2) := by
  rw [motzkinWeight_def, uhdhuuhddPath]
  repeat rw [Combinatorics.MotzkinPath.weight_cons]
  rw [Combinatorics.MotzkinPath.weight_nil]
  repeat rw [Combinatorics.MotzkinStep.weight_up]
  repeat rw [Combinatorics.MotzkinStep.weight_level]
  repeat rw [Combinatorics.MotzkinStep.weight_down]
  simp only [motzkinStepWeight_level, motzkinStepWeight_down_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]; ring

theorem downCount_uhdhuuhddPath : downCount uhdhuuhddPath = 3 := by decide
theorem levelCount_uhdhuuhddPath : levelCount uhdhuuhddPath = 3 := by decide
theorem motzkinWeight_one_uhdhuuhddPath : motzkinWeight (1 : ℕ) uhdhuuhddPath = 2 := by
  simpa using motzkinWeight_uhdhuuhddPath (1 : ℕ)

end MotzkinPaths

/-! ### Graded posets, symmetric Boolean subsets, SBD, and SCD -/

section SymmetricBoolean

/-- A rank function `r : α → ℕ` of top rank `n` on a partial order `α`. -/
def IsRankFunction {α : Type*} [PartialOrder α] (r : α → ℕ) (n : ℕ) : Prop :=
  (∀ x, r x ≤ n) ∧ (∀ x y, x < y → r x < r y) ∧ (∀ x y, x ⋖ y → r y = r x + 1)

theorem isRankFunction_def {α : Type*} [PartialOrder α] (r : α → ℕ) (n : ℕ) :
    IsRankFunction r n =
      ((∀ x, r x ≤ n) ∧ (∀ x y, x < y → r x < r y) ∧ (∀ x y, x ⋖ y → r y = r x + 1)) := rfl
@[simp, grind =] theorem isRankFunction_iff {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ} :
    IsRankFunction r n ↔
      (∀ x, r x ≤ n) ∧ (∀ x y, x < y → r x < r y) ∧ (∀ x y, x ⋖ y → r y = r x + 1) := Iff.rfl
theorem IsRankFunction.le_top {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) (x : α) : r x ≤ n := hr.1 x
theorem IsRankFunction.lt_of_lt {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {x y : α} (hxy : x < y) : r x < r y := hr.2.1 x y hxy
theorem IsRankFunction.le_of_le {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {x y : α} (hxy : x ≤ y) : r x ≤ r y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; exacts [le_rfl, (hr.lt_of_lt hlt).le]
theorem IsRankFunction.covBy_iff {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {x y : α} : x ⋖ y ↔ x < y ∧ r y = r x + 1 := by
  refine ⟨fun h ↦ ⟨h.lt, hr.2.2 x y h⟩, fun ⟨hlt, hreq⟩ ↦ ⟨hlt, fun c hxc hcy ↦ ?_⟩⟩
  have h1 := hr.lt_of_lt hxc; have h2 := hr.lt_of_lt hcy; omega

/-- A finite subset `Q : Finset α` is *symmetric Boolean* with respect to `(r, n)` if it has a
minimum `z` and maximum `z'` with `r z' + r z = n` and
`(Q : Set α) ≃o Finset (Fin (r z' - r z))`. -/
def IsSymmetricBooleanSubset {α : Type*} [PartialOrder α] (r : α → ℕ) (n : ℕ)
    (Q : Finset α) : Prop :=
  ∃ z ∈ Q, ∃ z' ∈ Q, (∀ x ∈ Q, z ≤ x) ∧ (∀ x ∈ Q, x ≤ z') ∧ r z' + r z = n ∧
    Nonempty ((Q : Set α) ≃o Finset (Fin (r z' - r z)))

theorem isSymmetricBooleanSubset_def {α : Type*} [PartialOrder α] (r : α → ℕ) (n : ℕ)
    (Q : Finset α) : IsSymmetricBooleanSubset r n Q = (∃ z ∈ Q, ∃ z' ∈ Q, (∀ x ∈ Q, z ≤ x) ∧
      (∀ x ∈ Q, x ≤ z') ∧ r z' + r z = n ∧ Nonempty ((Q : Set α) ≃o Finset (Fin (r z' - r z)))) :=
  rfl
@[simp, grind =] theorem isSymmetricBooleanSubset_iff {α : Type*} [PartialOrder α]
    {r : α → ℕ} {n : ℕ} {Q : Finset α} : IsSymmetricBooleanSubset r n Q ↔ ∃ z ∈ Q, ∃ z' ∈ Q,
      (∀ x ∈ Q, z ≤ x) ∧ (∀ x ∈ Q, x ≤ z') ∧ r z' + r z = n ∧
        Nonempty ((Q : Set α) ≃o Finset (Fin (r z' - r z))) := Iff.rfl
theorem IsSymmetricBooleanSubset.nonempty {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    {Q : Finset α} (hQ : IsSymmetricBooleanSubset r n Q) : Q.Nonempty := by
  rcases hQ with ⟨z, hz, _⟩; exact ⟨z, hz⟩

private lemma rank_diff_eq_of_sbs {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    {Q : Finset α} {z z' : α} (hz : z ∈ Q) (hz' : z' ∈ Q)
    (hsum : r z' + r z = n) (e : (Q : Set α) ≃o Finset (Fin (r z' - r z))) :
    r z ≤ r z' ∧ r z' - r z = n - 2 * r z ∧ #Q = 2 ^ (n - 2 * r z) := by
  have hcard : #Q = 2 ^ (r z' - r z) := by
    let eQ : ↥Q ≃ ↥(Q : Set α) := ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have he := Fintype.card_congr (eQ.trans e.toEquiv)
    rwa [Fintype.card_coe Q, Fintype.card_finset, Fintype.card_fin] at he
  rcases eq_or_ne z z' with rfl | hne
  · refine ⟨le_rfl, by omega, ?_⟩
    simpa [show n - 2 * r z = 0 by omega, show r z - r z = 0 by omega] using hcard
  · have h2le : 2 ≤ #Q := Finset.one_lt_card.mpr ⟨z, hz, z', hz', hne⟩
    have hpos : r z' - r z ≠ 0 := by intro h0; rw [h0, pow_zero] at hcard; omega
    have hle : r z ≤ r z' := by omega
    refine ⟨hle, by omega, ?_⟩; rwa [show r z' - r z = n - 2 * r z by omega] at hcard

/-- Exact cardinality `#Q = 2 ^ (n - 2 * r z)` of a symmetric Boolean subset with minimum `z`. -/
theorem isSymmetricBooleanSubset_card {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    {Q : Finset α} (hQ : IsSymmetricBooleanSubset r n Q) {z : α} (hz : z ∈ Q)
    (hmin : ∀ x ∈ Q, z ≤ x) : #Q = 2 ^ (n - 2 * r z) := by
  rcases hQ with ⟨w, hw, z', hz', hwmin, _, hsum, ⟨e⟩⟩
  have hwz : w = z := le_antisymm (hwmin z hz) (hmin w hw); subst hwz
  exact (rank_diff_eq_of_sbs hz hz' hsum e).2.2

private lemma card_le_rank_sub_of_orderIso {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {Q : Finset α} {z z' : α}
    (hmin : ∀ x ∈ Q, z ≤ x) (e : (Q : Set α) ≃o Finset (Fin (r z' - r z)))
    (S : Finset (Fin (r z' - r z))) : #S ≤ r (e.symm S).1 - r z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have hrlt := hr.lt_of_lt (e.symm.strictMono (Finset.ssubset_insert ha))
    have hle_z := hr.le_of_le (hmin _ (e.symm S').2)
    rw [Finset.card_insert_of_notMem ha]; omega

private lemma card_compl_le_top_sub_rank {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {Q : Finset α} {z z' : α}
    (hmax : ∀ x ∈ Q, x ≤ z') (e : (Q : Set α) ≃o Finset (Fin (r z' - r z)))
    (T : Finset (Fin (r z' - r z))) : #T ≤ r z' - r (e.symm Tᶜ).1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T' ha ih =>
    have hsub : (insert a T')ᶜ < T'ᶜ := ⟨fun x hx ↦ by
      rw [Finset.mem_compl] at hx ⊢; exact fun h ↦ hx (Finset.mem_insert_of_mem h),
      fun hle ↦ (Finset.mem_compl.mp (hle (Finset.mem_compl.mpr ha))) (Finset.mem_insert_self a T')⟩
    have hrlt := hr.lt_of_lt (e.symm.strictMono hsub)
    have hle_z' := hr.le_of_le (hmax _ (e.symm T'ᶜ).2)
    rw [Finset.card_insert_of_notMem ha]; omega

private lemma rank_eq_add_card_orderIso {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {Q : Finset α} {z z' : α}
    (hmin : ∀ x ∈ Q, z ≤ x) (hmax : ∀ x ∈ Q, x ≤ z')
    (e : (Q : Set α) ≃o Finset (Fin (r z' - r z))) (x : ↥(Q : Set α)) :
    r x.1 = r z + #(e x) := by
  have h1 := card_le_rank_sub_of_orderIso hr hmin e (e x)
  have h2 := card_compl_le_top_sub_rank hr hmax e (e x)ᶜ
  rw [e.symm_apply_apply] at h1; rw [compl_compl, e.symm_apply_apply] at h2
  have hcompl : #(e x)ᶜ = (r z' - r z) - #(e x) := by rw [Finset.card_compl, Fintype.card_fin]
  have hcard_le : #(e x) ≤ r z' - r z := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (e x)
  have hzx := hr.le_of_le (hmin x.1 x.2); have hxz' := hr.le_of_le (hmax x.1 x.2); omega

/-- Number of elements of rank `k` in a symmetric Boolean subset `Q` with minimum `z`:
`if r z ≤ k then (n - 2 * r z).choose (k - r z) else 0`. -/
theorem isSymmetricBooleanSubset_rank_card {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {Q : Finset α} (hQ : IsSymmetricBooleanSubset r n Q)
    {z : α} (hz : z ∈ Q) (hmin : ∀ x ∈ Q, z ≤ x) (k : ℕ) :
    #(Q.filter fun x ↦ r x = k) =
      if r z ≤ k then (n - 2 * r z).choose (k - r z) else 0 := by
  classical
  rcases hQ with ⟨w, hw, z', hz', hwmin, hmax, hsum, ⟨e⟩⟩
  have hwz : w = z := le_antisymm (hwmin z hz) (hmin w hw); subst hwz
  obtain ⟨_, hl, _⟩ := rank_diff_eq_of_sbs hz hz' hsum e
  split_ifs with hk
  · rw [← hl, ← Fintype.card_fin (r z' - r w), ← Finset.card_univ,
      ← Finset.card_powersetCard (k - r w) (Finset.univ : Finset (Fin (r z' - r w)))]
    refine Finset.card_bij (fun x hx ↦ e ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_powersetCard]
      have hrx := rank_eq_add_card_orderIso hr hmin hmax e ⟨x, hx.1⟩
      dsimp only at hrx; exact ⟨Finset.subset_univ _, by omega⟩
    · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val (e.injective heq)
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      refine ⟨(e.symm S).1, Finset.mem_filter.mpr ⟨(e.symm S).2, ?_⟩, e.apply_symm_apply S⟩
      have hrx := rank_eq_add_card_orderIso hr hmin hmax e (e.symm S)
      rw [e.apply_symm_apply] at hrx; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hrx; have := hr.le_of_le (hmin x hx); omega

/-- A *symmetric Boolean decomposition* (SBD) of a poset `α` (not necessarily finite) with
respect to `(r, n)` is an indexed family `Q : ι → Finset α` of pairwise disjoint symmetric
Boolean subsets covering `α`. -/
def IsSymmetricBooleanDecomp {α : Type*} [PartialOrder α] {ι : Type*} (r : α → ℕ) (n : ℕ)
    (Q : ι → Finset α) : Prop :=
  (∀ i, IsSymmetricBooleanSubset r n (Q i)) ∧
    Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) ∧ (∀ x : α, ∃ i : ι, x ∈ Q i)

theorem isSymmetricBooleanDecomp_def {α : Type*} [PartialOrder α] {ι : Type*}
    (r : α → ℕ) (n : ℕ) (Q : ι → Finset α) : IsSymmetricBooleanDecomp r n Q =
      ((∀ i, IsSymmetricBooleanSubset r n (Q i)) ∧ Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) ∧
        (∀ x : α, ∃ i : ι, x ∈ Q i)) := rfl
@[simp, grind =] theorem isSymmetricBooleanDecomp_iff {α : Type*} [PartialOrder α] {ι : Type*}
    {r : α → ℕ} {n : ℕ} {Q : ι → Finset α} : IsSymmetricBooleanDecomp r n Q ↔
      (∀ i, IsSymmetricBooleanSubset r n (Q i)) ∧ Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) ∧
        (∀ x : α, ∃ i : ι, x ∈ Q i) := Iff.rfl
theorem IsSymmetricBooleanDecomp.existsUnique_mem {α ι : Type*} [PartialOrder α]
    {r : α → ℕ} {n : ℕ} {Q : ι → Finset α} (hQ : IsSymmetricBooleanDecomp r n Q) (x : α) :
    ∃! i : ι, x ∈ Q i := by
  obtain ⟨i, hi⟩ := hQ.2.2 x; refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp (hQ.2.1 hne) hj hi
theorem IsSymmetricBooleanDecomp.biUnion_eq_univ {α ι : Type*} [PartialOrder α]
    [Fintype α] [DecidableEq α] [Fintype ι] {r : α → ℕ} {n : ℕ} {Q : ι → Finset α}
    (hQ : IsSymmetricBooleanDecomp r n Q) : (Finset.univ : Finset ι).biUnion Q = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hQ.2.2 x

/-- Symmetric binomial expansion of the rank-layer cardinality `N_k` from any SBD. -/
theorem card_rankLayer_eq_sum_sbd {α ι : Type*} [PartialOrder α] [Fintype α] [Fintype ι]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {Q : ι → Finset α}
    (hQ : IsSymmetricBooleanDecomp r n Q) (z : ι → α)
    (hz : ∀ i, z i ∈ Q i ∧ ∀ x ∈ Q i, z i ≤ x) (k : ℕ) :
    #(Order.rankLayer r k) =
      ∑ i : ι, if r (z i) ≤ k then (n - 2 * r (z i)).choose (k - r (z i)) else 0 := by
  classical
  have hpart : Order.rankLayer r k =
      (Finset.univ : Finset ι).biUnion fun i ↦ (Q i).filter fun x ↦ r x = k := by
    ext x; simp only [Order.mem_rankLayer_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact ⟨fun hx ↦ by obtain ⟨i, hi⟩ := hQ.2.2 x; exact ⟨i, hi, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [hpart, Finset.card_biUnion fun i _ j _ hij ↦
    (hQ.2.1 hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  exact Finset.sum_congr rfl fun i _ ↦
    isSymmetricBooleanSubset_rank_card hr (hQ.1 i) (hz i).1 (hz i).2 k

/-- Total cardinality expansion `|P| = ∑ i, 2 ^ (n - 2 * r (z i))` from any SBD. -/
theorem card_eq_sum_pow_sbd {α ι : Type*} [PartialOrder α] [Fintype α] [Fintype ι]
    {r : α → ℕ} {n : ℕ} {Q : ι → Finset α} (hQ : IsSymmetricBooleanDecomp r n Q)
    (z : ι → α) (hz : ∀ i, z i ∈ Q i ∧ ∀ x ∈ Q i, z i ≤ x) :
    Fintype.card α = ∑ i : ι, 2 ^ (n - 2 * r (z i)) := by
  classical
  rw [← Finset.card_univ, ← hQ.biUnion_eq_univ, Finset.card_biUnion fun i _ j _ hij ↦ hQ.2.1 hij]
  exact Finset.sum_congr rfl fun i _ ↦ isSymmetricBooleanSubset_card (hQ.1 i) (hz i).1 (hz i).2

/-- Canonical order isomorphism `(Fin l → Fin 2) ≃o Finset (Fin l)`. -/
def piFinTwoOrderIsoFinset (l : ℕ) : (Fin l → Fin 2) ≃o Finset (Fin l) where
  toFun u := Finset.univ.filter fun j ↦ u j = 1
  invFun S j := if j ∈ S then 1 else 0
  left_inv u := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have hlt := (u j).isLt
    split_ifs with h
    · simp [h]
    · have hne : (u j).val ≠ 1 := fun h1 ↦ h (Fin.ext h1); exact (show (u j).val = 0 by omega).symm
  right_inv S := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h <;> simp [h]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
    · have huj := (u j).isLt; have hvj := (v j).isLt; by_cases hu1 : u j = 1
      · rw [hu1, h hu1]
      · have hne : (u j).val ≠ 1 := fun h1 ↦ hu1 (Fin.ext h1)
        change (u j).val ≤ (v j).val; omega
    · have hle := h j; rw [hj] at hle; have hvj := (v j).isLt
      have h1le : (1 : Fin 2).val ≤ (v j).val := hle; exact Fin.ext (by omega)

theorem card_piFinTwoOrderIsoFinset (l : ℕ) (u : Fin l → Fin 2) :
    #(piFinTwoOrderIsoFinset l u) = Order.chainProdRank (fun _ : Fin l ↦ 1) u := by
  rw [Order.chainProdRank_def]
  change #(Finset.univ.filter fun j ↦ u j = 1) = ∑ j : Fin l, (u j : ℕ)
  rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; have huj := (u j).isLt
  split_ifs with h
  · rw [h]; rfl
  · have hne : (u j).val ≠ 1 := fun h1 ↦ h (Fin.ext h1); omega

private lemma exists_scd_on_sbs {α : Type*} [PartialOrder α] [DecidableEq α]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {Q : Finset α}
    (hQ : IsSymmetricBooleanSubset r n Q) :
    ∃ 𝒟 : Finset (Finset α), (∀ C ∈ 𝒟, Order.IsSymmetricChain r n C) ∧
      (𝒟 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒟.biUnion id = Q := by
  classical
  rcases hQ with ⟨z, hz, z', hz', hmin, hmax, hsum, ⟨e⟩⟩
  set l := r z' - r z; obtain ⟨hle, hl_eq, _⟩ := rank_diff_eq_of_sbs hz hz' hsum e
  obtain ⟨𝒞₀, h𝒞₀⟩ := Order.exists_isSymmetricChainDecomp_chainProd (fun _ : Fin l ↦ 1)
  let _ : Fintype ↥(Q : Set α) := Fintype.ofFinset Q fun _ ↦ Iff.rfl
  let f : (Fin l → Fin 2) ≃o ↥(Q : Set α) := (piFinTwoOrderIsoFinset l).trans e.symm
  let rQ : ↥(Q : Set α) → ℕ := fun x ↦ r x.1 - r z
  have hrank : ∀ u : Fin l → Fin 2, rQ (f u) = Order.chainProdRank (fun _ : Fin l ↦ 1) u := by
    intro u
    change r (e.symm (piFinTwoOrderIsoFinset l u)).1 - r z =
      Order.chainProdRank (fun _ : Fin l ↦ 1) u
    have hrx := rank_eq_add_card_orderIso hr hmin hmax e (e.symm (piFinTwoOrderIsoFinset l u))
    rw [e.apply_symm_apply, card_piFinTwoOrderIsoFinset] at hrx; omega
  rw [show ∑ _ : Fin l, (1 : ℕ) = l by simp] at h𝒞₀
  let 𝒞Q := 𝒞₀.map (Finset.mapEmbedding f.toEquiv.toEmbedding).toEmbedding
  have h𝒞Q : Order.IsSymmetricChainDecomp rQ l 𝒞Q :=
    Order.OrderIso.isSymmetricChainDecomp_map f hrank h𝒞₀
  let emb : ↥(Q : Set α) ↪ α := Function.Embedding.subtype _
  refine ⟨𝒞Q.map (Finset.mapEmbedding emb).toEmbedding, ?_, ?_, ?_⟩
  · intro C hC; rw [Finset.mem_map] at hC; rcases hC with ⟨CQ, hCQ, rfl⟩
    have hsym := h𝒞Q.isSymmetricChain hCQ; rcases hsym.2.2 with ⟨lo₀, h2lo₀, himg₀⟩
    have himg : (CQ.map emb).image r = Finset.Icc (lo₀ + r z) (n - (lo₀ + r z)) := by
      ext k; simp only [Finset.mem_image, Finset.mem_map, Finset.mem_Icc]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hmem := himg₀ ▸ Finset.mem_image_of_mem rQ hx; rw [Finset.mem_Icc] at hmem
        have hzx := hr.le_of_le (hmin x.1 x.2)
        simp only [rQ, emb, Function.Embedding.coe_subtype] at hmem ⊢; omega
      · rintro ⟨hk₁, hk₂⟩
        have hmem : k - r z ∈ Finset.Icc lo₀ (l - lo₀) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← himg₀, Finset.mem_image] at hmem; rcases hmem with ⟨x, hx, hxk⟩
        have hzx := hr.le_of_le (hmin x.1 x.2)
        simp only [rQ, emb, Function.Embedding.coe_subtype] at hxk ⊢
        exact ⟨x.1, ⟨x, hx, rfl⟩, by omega⟩
    refine ⟨hsym.nonempty.map (f := emb), ⟨?_, fun a _ b _ hab ↦ hr.lt_of_lt hab,
      lo₀ + r z, n - (lo₀ + r z), himg⟩, lo₀ + r z, by omega, himg⟩
    intro a ha b hb hne; rw [Finset.mem_coe, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
    exact hsym.isChain hx hy fun h ↦ hne (congrArg emb h)
  · intro C₁ hC₁ C₂ hC₂ hne; rw [Finset.mem_coe, Finset.mem_map] at hC₁ hC₂
    rcases hC₁ with ⟨CQ₁, hCQ₁, rfl⟩; rcases hC₂ with ⟨CQ₂, hCQ₂, rfl⟩
    exact (Finset.disjoint_map emb).mpr (h𝒞Q.pairwiseDisjoint hCQ₁ hCQ₂ fun h ↦ hne (congrArg _ h))
  · ext a; simp only [Finset.mem_biUnion, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, id_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨CQ, _, rfl⟩, ha⟩; rw [Finset.mem_map] at ha; rcases ha with ⟨x, _, rfl⟩; exact x.2
    · intro ha; obtain ⟨CQ, ⟨hCQ, hxCQ⟩, _⟩ := h𝒞Q.existsUnique_mem ⟨a, ha⟩
      exact ⟨CQ.map emb, ⟨CQ, hCQ, rfl⟩, Finset.mem_map.mpr ⟨⟨a, ha⟩, hxCQ, rfl⟩⟩

/-- Any symmetric Boolean decomposition of a finite graded poset induces a symmetric chain
decomposition `Order.IsSymmetricChainDecomp r n 𝒞`. -/
theorem exists_isSymmetricChainDecomp_of_isSymmetricBooleanDecomp {α ι : Type*}
    [PartialOrder α] [Fintype α] {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n)
    {Q : ι → Finset α} (hQ : IsSymmetricBooleanDecomp r n Q) :
    ∃ 𝒞 : Finset (Finset α), Order.IsSymmetricChainDecomp r n 𝒞 := by
  classical
  choose z hz using fun i : ι ↦ (hQ.1 i).nonempty
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    by_contra hne_ij; exact Finset.disjoint_left.mp (hQ.2.1 hne_ij) (hz i) (hij ▸ hz j)
  let _ : Finite ι := Finite.of_injective z hz_inj; let _ : Fintype ι := Fintype.ofFinite ι
  choose 𝒟 h𝒟_sym h𝒟_disj h𝒟_union using fun i ↦ exists_scd_on_sbs hr (hQ.1 i)
  refine ⟨(Finset.univ : Finset ι).biUnion 𝒟, ?_⟩
  rw [Order.isSymmetricChainDecomp_iff]; refine ⟨?_, ?_, ?_⟩
  · intro C hC; rw [Finset.mem_biUnion] at hC; rcases hC with ⟨i, _, hCi⟩; exact h𝒟_sym i C hCi
  · intro C₁ hC₁ C₂ hC₂ hne; rw [Finset.mem_coe, Finset.mem_biUnion] at hC₁ hC₂
    rcases hC₁ with ⟨i, _, hC₁⟩; rcases hC₂ with ⟨j, _, hC₂⟩
    rcases eq_or_ne i j with rfl | hij
    · exact h𝒟_disj i hC₁ hC₂ hne
    · exact (hQ.2.1 hij).mono (by rw [← h𝒟_union i]; exact Finset.subset_biUnion_of_mem id hC₁)
        (by rw [← h𝒟_union j]; exact Finset.subset_biUnion_of_mem id hC₂)
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq, iff_true]
    obtain ⟨i, hxi⟩ := hQ.2.2 x; rw [← h𝒟_union i, Finset.mem_biUnion] at hxi
    rcases hxi with ⟨C, hCi, hxC⟩; exact ⟨C, ⟨i, hCi⟩, hxC⟩

private lemma rank_seq_eq {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {h : ℕ} (hh : 0 < h) (x : Fin h → α)
    (hcov : ∀ i : Fin h, ∀ hi : i.val + 1 < h, x i ⋖ x ⟨i.val + 1, hi⟩)
    (j : ℕ) (hj : j < h) : r (x ⟨j, hj⟩) = r (x ⟨0, hh⟩) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [(hr.covBy_iff.mp (hcov ⟨j, Nat.lt_of_succ_lt hj⟩ hj)).2, ih (Nat.lt_of_succ_lt hj),
      add_assoc]

/-- Equivalence between `Order.IsSymmetricChain r n C` and the covering-sequence definition. -/
theorem isSymmetricChain_iff_exists_covBy {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {C : Finset α} :
    Order.IsSymmetricChain r n C ↔ ∃ (h : ℕ) (hh : 0 < h) (x : Fin h → α),
      (∀ i : Fin h, ∀ hi : i.val + 1 < h, x i ⋖ x ⟨i.val + 1, hi⟩) ∧
      r (x ⟨0, hh⟩) + r (x ⟨h - 1, Nat.sub_lt hh Nat.one_pos⟩) = n ∧ (C : Set α) = Set.range x := by
  classical
  refine ⟨?_, ?_⟩
  · intro hC; set lo := Order.chainMinRank r C; have h2 : 2 * lo ≤ n := hC.two_mul_chainMinRank_le
    set h := n - 2 * lo + 1; have hh : 0 < h := Nat.succ_pos _
    have hex : ∀ i : Fin h, ∃ x ∈ C, r x = lo + i.val := fun i ↦ by
      have hi := i.isLt
      exact Finset.mem_image.mp (hC.mem_image_rank_iff.mpr ⟨Nat.le_add_right _ _, by omega⟩)
    choose x hxC hxr using hex; refine ⟨h, hh, x, ?_, ?_, ?_⟩
    · intro i hi
      have hr_lt : r (x i) < r (x ⟨i.val + 1, hi⟩) := by
        rw [hxr i, hxr ⟨i.val + 1, hi⟩]; dsimp only; omega
      have hlt : x i < x ⟨i.val + 1, hi⟩ := by
        rcases eq_or_ne (x i) (x ⟨i.val + 1, hi⟩) with heq | hne
        · exact False.elim (hr_lt.ne (congrArg r heq))
        · rcases hC.isChain (hxC i) (hxC ⟨i.val + 1, hi⟩) hne with hle | hle
          exacts [lt_of_le_of_ne hle hne, by have := hr.le_of_le hle; omega]
      refine hr.covBy_iff.mpr ⟨hlt, ?_⟩; rw [hxr i, hxr ⟨i.val + 1, hi⟩]; dsimp only; omega
    · rw [hxr ⟨0, hh⟩, hxr ⟨h - 1, Nat.sub_lt hh Nat.one_pos⟩]; dsimp only; omega
    · ext y; simp only [Finset.mem_coe, Set.mem_range]
      refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hxC i⟩
      have hymem := hC.image_rank_eq ▸ Finset.mem_image_of_mem r hy; rw [Finset.mem_Icc] at hymem
      refine ⟨⟨r y - lo, by omega⟩, hC.injOn (hxC ⟨r y - lo, by omega⟩) hy ?_⟩
      rw [hxr ⟨r y - lo, by omega⟩]; dsimp only; omega
  · rintro ⟨h, hh, x, hcov, hsum, hCeq⟩
    have hmemC : ∀ i : Fin h, x i ∈ C := fun i ↦ Finset.mem_coe.mp (hCeq ▸ Set.mem_range_self i)
    have hCmem : ∀ y ∈ C, ∃ i : Fin h, x i = y := fun y hy ↦
      Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hy)
    have hstrict : StrictMono x := by
      cases h with
      | zero => exact absurd hh (lt_irrefl 0)
      | succ h' => exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hcov i.castSucc (by simp)).lt
    have hchain : IsChain (· ≤ ·) (C : Set α) := by
      intro a ha b hb _; obtain ⟨i, rfl⟩ := hCmem a ha; obtain ⟨j, rfl⟩ := hCmem b hb
      rcases le_total i j with hij | hji
      exacts [Or.inl (hstrict.monotone hij), Or.inr (hstrict.monotone hji)]
    have hlast := rank_seq_eq hr hh x hcov (h - 1) (Nat.sub_lt hh Nat.one_pos)
    have himg : C.image r = Finset.Icc (r (x ⟨0, hh⟩)) (n - r (x ⟨0, hh⟩)) := by
      ext k; simp only [Finset.mem_image, Finset.mem_Icc]; refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩; obtain ⟨i, rfl⟩ := hCmem y hy
        rw [rank_seq_eq hr hh x hcov i.1 i.2]; omega
      · rintro ⟨hk₁, hk₂⟩; refine ⟨x ⟨k - r (x ⟨0, hh⟩), by omega⟩, hmemC _, ?_⟩
        rw [rank_seq_eq hr hh x hcov (k - r (x ⟨0, hh⟩)) (by omega)]; omega
    refine ⟨⟨x ⟨0, hh⟩, hmemC ⟨0, hh⟩⟩, ⟨hchain, fun a _ b _ hab ↦ hr.lt_of_lt hab,
      r (x ⟨0, hh⟩), n - r (x ⟨0, hh⟩), himg⟩, r (x ⟨0, hh⟩), by omega, himg⟩

/-- Forward extraction of a covering sequence `(x₀, ..., x_{h-1})` from an
`Order.IsSymmetricChain r n C`. -/
theorem IsSymmetricChain.exists_covBy_seq {α : Type*} [PartialOrder α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {C : Finset α} (hC : Order.IsSymmetricChain r n C) :
    ∃ (h : ℕ) (hh : 0 < h) (x : Fin h → α),
      (∀ i : Fin h, ∀ hi : i.val + 1 < h, x i ⋖ x ⟨i.val + 1, hi⟩) ∧
      (∀ i : Fin h, r (x i) = Order.chainMinRank r C + i.val) ∧
      r (x ⟨0, hh⟩) + r (x ⟨h - 1, Nat.sub_lt hh Nat.one_pos⟩) = n ∧ (C : Set α) = Set.range x := by
  obtain ⟨h, hh, x, hcov, hsum, hCeq⟩ := (isSymmetricChain_iff_exists_covBy hr).mp hC
  have hmemC : ∀ i : Fin h, x i ∈ C := fun i ↦ Finset.mem_coe.mp (hCeq ▸ Set.mem_range_self i)
  have hCmem : ∀ y ∈ C, ∃ i : Fin h, x i = y := fun y hy ↦
    Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hy)
  have hmin : Order.chainMinRank r C = r (x ⟨0, hh⟩) := by
    rcases hC.2.2 with ⟨lo, h2lo, himg⟩
    have hx0 := himg ▸ Finset.mem_image_of_mem r (hmemC ⟨0, hh⟩)
    have hlo : lo ∈ C.image r := himg.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    obtain ⟨y, hy, hlo_eq⟩ := Finset.mem_image.mp hlo; obtain ⟨i, rfl⟩ := hCmem y hy
    rw [rank_seq_eq hr hh x hcov i.1 i.2] at hlo_eq; rw [Finset.mem_Icc] at hx0
    have hlo_eq' : lo = r (x ⟨0, hh⟩) := by omega
    subst hlo_eq'
    exact Order.chainMinRank_eq_of_image_eq (by omega) himg
  refine ⟨h, hh, x, hcov, fun i ↦ ?_, hsum, hCeq⟩; rw [hmin]; exact rank_seq_eq hr hh x hcov i.1 i.2

end SymmetricBoolean

/-! ### Section 4: Up operator, symmetric Jordan bases, and support questions -/

section LinearAnalog

/-- The up operator `𝒰 : ℂ[P] → ℂ[P]` mapping `e_x` to `∑ x ⋖ y, e_y`. -/
noncomputable def upOp {α : Type*} [PartialOrder α] [Fintype α] : (α →₀ ℂ) →ₗ[ℂ] (α →₀ ℂ) := by
  classical
  exact Finsupp.linearCombination ℂ fun x : α ↦
    ∑ y ∈ Finset.univ.filter (fun y : α ↦ x ⋖ y), Finsupp.single y (1 : ℂ)

@[simp]
theorem upOp_single {α : Type*} [PartialOrder α] [Fintype α]
    (x : α) [DecidablePred (fun y : α ↦ x ⋖ y)] :
    upOp (Finsupp.single x (1 : ℂ)) =
      ∑ y ∈ Finset.univ.filter (fun y : α ↦ x ⋖ y), Finsupp.single y (1 : ℂ) := by
  classical
  rw [upOp, Finsupp.linearCombination_single, one_smul]
  congr 1; apply Finset.filter_congr_decidable

theorem upOp_single_smul {α : Type*} [PartialOrder α] [Fintype α]
    (x : α) (c : ℂ) [DecidablePred (fun y : α ↦ x ⋖ y)] :
    upOp (Finsupp.single x c) =
      c • ∑ y ∈ Finset.univ.filter (fun y : α ↦ x ⋖ y), Finsupp.single y (1 : ℂ) := by
  have h : Finsupp.single x c = c • Finsupp.single x (1 : ℂ) := by ext y; simp
  rw [h, LinearMap.map_smul, upOp_single]

theorem upOp_apply {α : Type*} [PartialOrder α] [Fintype α] (v : α →₀ ℂ) (y : α)
    [DecidablePred (fun x : α ↦ x ⋖ y)] :
    upOp v y = ∑ x ∈ v.support.filter (fun x : α ↦ x ⋖ y), v x := by
  classical
  rw [upOp, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply']
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only
  split_ifs with hxy
  · have hmem : y ∈ Finset.univ.filter (fun z : α ↦ x ⋖ z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [Finsupp.single_eq_of_ne hzy.symm]
    · intro hnot; exact absurd hmem hnot
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz ↦ ?_)
    rw [Finset.mem_filter] at hz; simp [show z ≠ y from fun h ↦ hxy (h ▸ hz.2)]

/-- `v : α →₀ ℂ` lies in the `k`-th rank-homogeneous summand `ℂ[P_k]`. -/
def IsHomogeneousOfRank {α : Type*} (r : α → ℕ) (k : ℕ) (v : α →₀ ℂ) : Prop :=
  ∀ x ∈ v.support, r x = k
theorem isHomogeneousOfRank_def {α : Type*} (r : α → ℕ) (k : ℕ) (v : α →₀ ℂ) :
    IsHomogeneousOfRank r k v = (∀ x ∈ v.support, r x = k) := rfl
@[simp, grind =] theorem isHomogeneousOfRank_iff {α : Type*} {r : α → ℕ} {k : ℕ}
    {v : α →₀ ℂ} : IsHomogeneousOfRank r k v ↔ ∀ x ∈ v.support, r x = k := Iff.rfl

/-- An element `v : α →₀ ℂ` is *homogeneous* if `v ∈ ℂ[P_k]` for some `k : ℕ`. -/
def IsHomogeneous {α : Type*} (r : α → ℕ) (v : α →₀ ℂ) : Prop := ∃ k : ℕ, IsHomogeneousOfRank r k v
theorem isHomogeneous_def {α : Type*} (r : α → ℕ) (v : α →₀ ℂ) :
    IsHomogeneous r v = (∃ k : ℕ, IsHomogeneousOfRank r k v) := rfl
@[simp, grind =] theorem isHomogeneous_iff {α : Type*} {r : α → ℕ} {v : α →₀ ℂ} :
    IsHomogeneous r v ↔ ∃ k : ℕ, ∀ x ∈ v.support, r x = k := Iff.rfl

/-- Rank of a homogeneous element `v : α →₀ ℂ`, defined as `v.support.sup r`. -/
def homRank {α : Type*} (r : α → ℕ) (v : α →₀ ℂ) : ℕ := v.support.sup r
theorem homRank_def {α : Type*} (r : α → ℕ) (v : α →₀ ℂ) : homRank r v = v.support.sup r := rfl
theorem homRank_eq_of_isHomogeneousOfRank {α : Type*} {r : α → ℕ} {k : ℕ} {v : α →₀ ℂ}
    (hv : v ≠ 0) (hk : IsHomogeneousOfRank r k v) : homRank r v = k := by
  rw [homRank_def]; apply le_antisymm (Finset.sup_le fun x hx ↦ (hk x hx).le)
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hv
  calc k = r x := (hk x hx).symm
    _ ≤ v.support.sup r := Finset.le_sup hx
theorem isHomogeneousOfRank_homRank {α : Type*} {r : α → ℕ} {v : α →₀ ℂ}
    (hv : IsHomogeneous r v) : IsHomogeneousOfRank r (homRank r v) v := by
  rcases hv with ⟨k, hk⟩; by_cases h0 : v = 0
  · subst h0; simp
  · rwa [homRank_eq_of_isHomogeneousOfRank h0 hk]
theorem eq_homRank_of_mem_support {α : Type*} {r : α → ℕ} {v : α →₀ ℂ}
    (hv : IsHomogeneous r v) {x : α} (hx : x ∈ v.support) : r x = homRank r v :=
  isHomogeneousOfRank_homRank hv x hx
theorem isHomogeneousOfRank_upOp {α : Type*} [PartialOrder α] [Fintype α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {k : ℕ} {v : α →₀ ℂ} (hv : IsHomogeneousOfRank r k v) :
    IsHomogeneousOfRank r (k + 1) (upOp v) := by
  classical
  intro y hy; rw [Finsupp.mem_support_iff, upOp_apply] at hy
  have hne : (v.support.filter fun x : α ↦ x ⋖ y).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hy
    exact hy rfl
  obtain ⟨x, hx⟩ := hne; rw [Finset.mem_filter] at hx; rw [hr.2.2 x y hx.2, hv x hx.1]
theorem IsHomogeneous.upOp {α : Type*} [PartialOrder α] [Fintype α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {v : α →₀ ℂ} (hv : IsHomogeneous r v) : IsHomogeneous r (upOp v) := by
  rcases hv with ⟨k, hk⟩; exact ⟨k + 1, isHomogeneousOfRank_upOp hr hk⟩
theorem homRank_upOp {α : Type*} [PartialOrder α] [Fintype α] {r : α → ℕ} {n : ℕ}
    (hr : IsRankFunction r n) {v : α →₀ ℂ} (hv : IsHomogeneous r v) (hup : upOp v ≠ 0) :
    homRank r (upOp v) = homRank r v + 1 :=
  homRank_eq_of_isHomogeneousOfRank hup
    (isHomogeneousOfRank_upOp hr (isHomogeneousOfRank_homRank hv))

/-- A *symmetric Jordan chain* in `ℂ[P]`: a nonempty list `J = [v₀, ..., v_{h-1}]` of nonzero
homogeneous elements with `upOp J[i] = J[i + 1]`, `upOp J[h-1] = 0`, and
`homRank r J[0] + homRank r J[h-1] = n` (`2 * homRank r J[0] = n` when `h = 1`). -/
def IsSymmetricJordanChain {α : Type*} [PartialOrder α] [Fintype α]
    (r : α → ℕ) (n : ℕ) (J : List (α →₀ ℂ)) : Prop :=
  ∃ hne : J ≠ [], (∀ v ∈ J, v ≠ 0 ∧ IsHomogeneous r v) ∧
    (∀ (i : ℕ) (hi : i + 1 < J.length), upOp J[i] = J[i + 1]) ∧
    upOp (J.getLast hne) = 0 ∧ homRank r (J.head hne) + homRank r (J.getLast hne) = n

theorem isSymmetricJordanChain_def {α : Type*} [PartialOrder α] [Fintype α]
    (r : α → ℕ) (n : ℕ) (J : List (α →₀ ℂ)) : IsSymmetricJordanChain r n J =
      (∃ hne : J ≠ [], (∀ v ∈ J, v ≠ 0 ∧ IsHomogeneous r v) ∧
        (∀ (i : ℕ) (hi : i + 1 < J.length), upOp J[i] = J[i + 1]) ∧
        upOp (J.getLast hne) = 0 ∧ homRank r (J.head hne) + homRank r (J.getLast hne) = n) := rfl

@[simp, grind =] theorem isSymmetricJordanChain_iff {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} {J : List (α →₀ ℂ)} : IsSymmetricJordanChain r n J ↔
      ∃ hne : J ≠ [], (∀ v ∈ J, v ≠ 0 ∧ IsHomogeneous r v) ∧
        (∀ (i : ℕ) (hi : i + 1 < J.length), upOp J[i] = J[i + 1]) ∧
        upOp (J.getLast hne) = 0 ∧ homRank r (J.head hne) + homRank r (J.getLast hne) = n := Iff.rfl

theorem IsSymmetricJordanChain.nonempty {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} {J : List (α →₀ ℂ)} (hJ : IsSymmetricJordanChain r n J) : J ≠ [] :=
  hJ.choose

theorem IsSymmetricJordanChain.homRank_getElem {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {J : List (α →₀ ℂ)}
    (hJ : IsSymmetricJordanChain r n J) (i : ℕ) (hi : i < J.length) :
    homRank r J[i] = homRank r (J.head hJ.nonempty) + i := by
  rcases hJ with ⟨hne, hmem, hstep, _, _⟩
  induction i with
  | zero => rw [add_zero, List.head_eq_getElem_zero]
  | succ i ih =>
    have hi' : i < J.length := Nat.lt_of_succ_lt hi
    have hup : upOp J[i] = J[i + 1] := hstep i hi
    have hup_ne : upOp J[i] ≠ 0 := hup ▸ (hmem J[i + 1] (List.getElem_mem hi)).1
    rw [← hup, homRank_upOp hr (hmem J[i] (List.getElem_mem hi')).2 hup_ne, ih hi', add_assoc]

theorem IsSymmetricJordanChain.nodup {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {J : List (α →₀ ℂ)}
    (hJ : IsSymmetricJordanChain r n J) : J.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro i j heq; apply Fin.ext
  have h1 := hJ.homRank_getElem hr i.1 i.2; have h2 := hJ.homRank_getElem hr j.1 j.2
  have hrk : homRank r J[i.1] = homRank r J[j.1] := congrArg (homRank r) heq; omega

/-- Elements of any symmetric Jordan chain are nonzero and of pairwise distinct ranks, hence
linearly independent over `ℂ`. -/
theorem IsSymmetricJordanChain.linearIndependent {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {J : List (α →₀ ℂ)}
    (hJ : IsSymmetricJordanChain r n J) :
    Function.Injective (Finsupp.linearCombination ℂ fun i : Fin J.length ↦ J[i.1]) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro c hc; ext i
  by_cases hi : i ∈ c.support
  · rcases hJ with ⟨hne, hmem, hstep, htop, hsum⟩
    obtain ⟨hne0, hhom⟩ := hmem J[i.1] (List.getElem_mem i.2)
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hne0
    have hrx : r x = homRank r J[i.1] := eq_homRank_of_mem_support hhom hx
    have hev := congrArg (fun f : α →₀ ℂ ↦ f x) hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply', Finsupp.coe_zero,
      Pi.zero_apply] at hev
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hev
    rw [Finset.sum_eq_single i] at hev
    · simpa using (mul_eq_zero.mp hev).resolve_right (Finsupp.mem_support_iff.mp hx)
    · intro j _ hji
      have hhomj := (hmem J[j.1] (List.getElem_mem j.2)).2
      have hxj : J[j.1] x = 0 := by
        by_contra hxne
        have hrj := eq_homRank_of_mem_support hhomj (Finsupp.mem_support_iff.mpr hxne)
        have hJ' : IsSymmetricJordanChain r n J := ⟨hne, hmem, hstep, htop, hsum⟩
        rw [hJ'.homRank_getElem hr i.1 i.2] at hrx
        rw [hJ'.homRank_getElem hr j.1 j.2] at hrj; exact hji (Fin.ext (by omega))
      rw [hxj, mul_zero]
    · intro hi_not; exact absurd hi hi_not
  · simpa using Finsupp.notMem_support_iff.mp hi

/-- A *symmetric Jordan basis* (SJB) of `ℂ[P]` is a finite collection `𝒥` of pairwise disjoint
symmetric Jordan chains whose union forms a `ℂ`-basis of `α →₀ ℂ`. -/
def IsSymmetricJordanBasis {α : Type*} [PartialOrder α] [Fintype α]
    (r : α → ℕ) (n : ℕ) (𝒥 : Finset (List (α →₀ ℂ))) : Prop :=
  (∀ J ∈ 𝒥, IsSymmetricJordanChain r n J) ∧
    (∀ J₁ ∈ 𝒥, ∀ J₂ ∈ 𝒥, J₁ ≠ J₂ → ∀ v ∈ J₁, v ∉ J₂) ∧ Function.Bijective
      (Finsupp.linearCombination ℂ (Subtype.val : {v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} → (α →₀ ℂ)))

theorem isSymmetricJordanBasis_def {α : Type*} [PartialOrder α] [Fintype α]
    (r : α → ℕ) (n : ℕ) (𝒥 : Finset (List (α →₀ ℂ))) : IsSymmetricJordanBasis r n 𝒥 =
      ((∀ J ∈ 𝒥, IsSymmetricJordanChain r n J) ∧
        (∀ J₁ ∈ 𝒥, ∀ J₂ ∈ 𝒥, J₁ ≠ J₂ → ∀ v ∈ J₁, v ∉ J₂) ∧ Function.Bijective
          (Finsupp.linearCombination ℂ
            (Subtype.val : {v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} → (α →₀ ℂ)))) := rfl

theorem isSymmetricJordanBasis_iff {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} {𝒥 : Finset (List (α →₀ ℂ))} : IsSymmetricJordanBasis r n 𝒥 ↔
      (∀ J ∈ 𝒥, IsSymmetricJordanChain r n J) ∧
        (∀ J₁ ∈ 𝒥, ∀ J₂ ∈ 𝒥, J₁ ≠ J₂ → ∀ v ∈ J₁, v ∉ J₂) ∧
        Function.Injective (Finsupp.linearCombination ℂ
          (Subtype.val : {v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} → (α →₀ ℂ))) ∧
        Submodule.span ℂ {v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} = ⊤ := by
  have hspan : Function.Surjective (Finsupp.linearCombination ℂ
        (Subtype.val : {v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} → (α →₀ ℂ))) ↔
      Submodule.span ℂ {v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} = ⊤ := by
    rw [← span_range_eq_top_iff_surjective_finsuppLinearCombination, Subtype.range_coe_subtype]; rfl
  rw [isSymmetricJordanBasis_def, Function.Bijective, hspan]

/-- Standard Hermitian inner product on `ℂ[P]` making `{e_x | x ∈ P}` orthonormal. -/
def stdInner {α : Type*} [Fintype α] (u v : α →₀ ℂ) : ℂ := ∑ x : α, star (u x) * v x

theorem stdInner_def {α : Type*} [Fintype α] (u v : α →₀ ℂ) :
    stdInner u v = ∑ x : α, star (u x) * v x := rfl

private lemma stdInner_add_left {α : Type*} [Fintype α] (u₁ u₂ v : α →₀ ℂ) :
    stdInner (u₁ + u₂) v = stdInner u₁ v + stdInner u₂ v := by
  simp [stdInner_def, add_mul, Finset.sum_add_distrib]
private lemma stdInner_sub_left {α : Type*} [Fintype α] (u₁ u₂ v : α →₀ ℂ) :
    stdInner (u₁ - u₂) v = stdInner u₁ v - stdInner u₂ v := by
  simp [stdInner_def, sub_mul, Finset.sum_sub_distrib]
private lemma stdInner_smul_left {α : Type*} [Fintype α] (c : ℂ) (u v : α →₀ ℂ) :
    stdInner (c • u) v = star c * stdInner u v := by simp [stdInner_def, Finset.mul_sum, mul_assoc]
private lemma stdInner_add_right {α : Type*} [Fintype α] (u v₁ v₂ : α →₀ ℂ) :
    stdInner u (v₁ + v₂) = stdInner u v₁ + stdInner u v₂ := by
  simp [stdInner_def, mul_add, Finset.sum_add_distrib]
private lemma stdInner_sub_right {α : Type*} [Fintype α] (u v₁ v₂ : α →₀ ℂ) :
    stdInner u (v₁ - v₂) = stdInner u v₁ - stdInner u v₂ := by
  simp [stdInner_def, mul_sub, Finset.sum_sub_distrib]
private lemma stdInner_smul_right {α : Type*} [Fintype α] (c : ℂ) (u v : α →₀ ℂ) :
    stdInner u (c • v) = c * stdInner u v := by
  simp only [stdInner_def, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring
private lemma stdInner_single_same {α : Type*} [Fintype α] (x : α) :
    stdInner (Finsupp.single x (1 : ℂ)) (Finsupp.single x 1) = 1 := by
  classical
  rw [stdInner_def, Finset.sum_eq_single x]
  exacts [by simp, fun z _ hzx ↦ by simp [Finsupp.single_eq_of_ne hzx], by simp]
private lemma stdInner_single_of_ne {α : Type*} [Fintype α] {x y : α} (h : x ≠ y) :
    stdInner (Finsupp.single x (1 : ℂ)) (Finsupp.single y 1) = 0 := by
  classical
  rw [stdInner_def, Finset.sum_eq_single x]
  exacts [by simp [Finsupp.single_eq_of_ne h], fun z _ hzx ↦ by simp [Finsupp.single_eq_of_ne hzx],
    by simp]
private lemma stdInner_conj {α : Type*} [Fintype α] (u v : α →₀ ℂ) :
    stdInner u v = star (stdInner v u) := by
  rw [stdInner_def, stdInner_def, ← starRingEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [starRingEnd_apply, star_mul', star_star, mul_comm]

theorem IsSymmetricJordanChain.stdInner_eq_zero_of_ne {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {J : List (α →₀ ℂ)}
    (hJ : IsSymmetricJordanChain r n J) {i j : Fin J.length} (hij : i ≠ j) :
    stdInner J[i.1] J[j.1] = 0 := by
  rw [stdInner_def]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases hJ with ⟨hne, hmem, hstep, htop, hsum⟩
  have hJ' : IsSymmetricJordanChain r n J := ⟨hne, hmem, hstep, htop, hsum⟩
  by_cases hxi : J[i.1] x = 0
  · simp [hxi]
  · have hxj : J[j.1] x = 0 := by
      by_contra hxj
      have h1 := eq_homRank_of_mem_support (hmem J[i.1] (List.getElem_mem i.2)).2
        (Finsupp.mem_support_iff.mpr hxi)
      have h2 := eq_homRank_of_mem_support (hmem J[j.1] (List.getElem_mem j.2)).2
        (Finsupp.mem_support_iff.mpr hxj)
      rw [hJ'.homRank_getElem hr i.1 i.2] at h1
      rw [hJ'.homRank_getElem hr j.1 j.2] at h2; exact hij (Fin.ext (by omega))
    simp [hxj]

/-- Pairwise orthogonality of a collection of Jordan chains under `stdInner`. -/
def IsOrthogonalJordanBasis {α : Type*} [Fintype α] (𝒥 : Finset (List (α →₀ ℂ))) : Prop :=
  ∀ u ∈ ({v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} : Set (α →₀ ℂ)),
    ∀ v ∈ ({v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} : Set (α →₀ ℂ)), u ≠ v → stdInner u v = 0

theorem isOrthogonalJordanBasis_def {α : Type*} [Fintype α] (𝒥 : Finset (List (α →₀ ℂ))) :
    IsOrthogonalJordanBasis 𝒥 =
      (∀ u ∈ ({v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} : Set (α →₀ ℂ)),
        ∀ v ∈ ({v : α →₀ ℂ | ∃ J ∈ 𝒥, v ∈ J} : Set (α →₀ ℂ)), u ≠ v → stdInner u v = 0) := rfl

/-- A symmetric chain `C : Finset α` is *supported by* a symmetric Jordan chain `J`. -/
def ChainSupportedBy {α : Type*} (r : α → ℕ) (C : Finset α) (J : List (α →₀ ℂ)) : Prop :=
  #C = J.length ∧ ∀ (i : ℕ) (hi : i < J.length),
    ∃ x ∈ C, r x = homRank r J[i] ∧ x ∈ J[i].support

theorem chainSupportedBy_def {α : Type*} (r : α → ℕ) (C : Finset α) (J : List (α →₀ ℂ)) :
    ChainSupportedBy r C J = (#C = J.length ∧ ∀ (i : ℕ) (hi : i < J.length),
      ∃ x ∈ C, r x = homRank r J[i] ∧ x ∈ J[i].support) := rfl
@[simp, grind =] theorem chainSupportedBy_iff {α : Type*} {r : α → ℕ} {C : Finset α}
    {J : List (α →₀ ℂ)} : ChainSupportedBy r C J ↔ #C = J.length ∧
      ∀ (i : ℕ) (hi : i < J.length), ∃ x ∈ C, r x = homRank r J[i] ∧ x ∈ J[i].support := Iff.rfl

/-- Characterization of `ChainSupportedBy` via an explicit covering sequence of `C`. -/
theorem chainSupportedBy_iff_exists_covBy {α : Type*} [PartialOrder α] [Fintype α]
    {r : α → ℕ} {n : ℕ} (hr : IsRankFunction r n) {C : Finset α}
    (hC : Order.IsSymmetricChain r n C) {J : List (α →₀ ℂ)} (hJ : IsSymmetricJordanChain r n J) :
    ChainSupportedBy r C J ↔ ∃ x : Fin J.length → α,
      (∀ i : Fin J.length, x i ∈ C ∧ r (x i) = homRank r J[i.1] ∧ x i ∈ J[i.1].support) ∧
      (∀ i : Fin J.length, ∀ hi : i.val + 1 < J.length, x i ⋖ x ⟨i.val + 1, hi⟩) ∧
      (C : Set α) = Set.range x := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨hcard, hmem⟩
    obtain ⟨h, hh, x, hcov, hxr, _, hCeq⟩ := IsSymmetricChain.exists_covBy_seq hr hC
    have hlen_pos : 0 < J.length := List.length_pos_of_ne_nil hJ.nonempty
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      have := congrArg r hij; rw [hxr i, hxr j] at this; exact Fin.ext (by omega)
    have hCimg : C = Finset.univ.image x := by ext y; rw [← Finset.mem_coe, hCeq]; simp
    have hch : h = J.length := by
      rw [hCimg, Finset.card_image_of_injective _ hx_inj, Finset.card_univ,
        Fintype.card_fin] at hcard; exact hcard
    subst hch
    have hlo : Order.chainMinRank r C = homRank r (J.head hJ.nonempty) := by
      obtain ⟨y, hy, hyr, _⟩ := hmem 0 hlen_pos
      obtain ⟨j, rfl⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hy)
      rw [hxr j, ← List.head_eq_getElem_zero (hl := hJ.nonempty)] at hyr
      obtain ⟨y', hy', hy'r, _⟩ := hmem (J.length - 1) (Nat.sub_lt hh Nat.one_pos)
      obtain ⟨j', rfl⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hy')
      rw [hxr j', hJ.homRank_getElem hr (J.length - 1) (Nat.sub_lt hh Nat.one_pos)] at hy'r
      have hj_le : j'.val < J.length := j'.isLt; omega
    refine ⟨x, fun i ↦ ?_, hcov, hCeq⟩
    obtain ⟨y, hy, hyr, hysupp⟩ := hmem i.1 i.2
    obtain ⟨j, rfl⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hy)
    rw [hxr j, hJ.homRank_getElem hr i.1 i.2, ← hlo] at hyr
    obtain rfl : j = i := Fin.ext (by omega)
    exact ⟨Finset.mem_coe.mp (hCeq ▸ Set.mem_range_self j),
      by rw [hxr j, hlo, hJ.homRank_getElem hr j.1 j.2], hysupp⟩
  · rintro ⟨x, hx, _, hCeq⟩
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      have := congrArg r hij; rw [(hx i).2.1, (hx j).2.1, hJ.homRank_getElem hr i.1 i.2,
        hJ.homRank_getElem hr j.1 j.2] at this; exact Fin.ext (by omega)
    have hCimg : C = Finset.univ.image x := by ext y; rw [← Finset.mem_coe, hCeq]; simp
    exact ⟨by rw [hCimg, Finset.card_image_of_injective _ hx_inj,
        Finset.card_univ, Fintype.card_fin],
      fun i hi ↦ ⟨x ⟨i, hi⟩, (hx ⟨i, hi⟩).1, (hx ⟨i, hi⟩).2.1, (hx ⟨i, hi⟩).2.2⟩⟩

/-- A symmetric Jordan basis `𝒥` *supports* a symmetric chain decomposition `𝒞`. -/
def SjbSupportsScd {α : Type*} (r : α → ℕ) (𝒥 : Finset (List (α →₀ ℂ)))
    (𝒞 : Finset (Finset α)) : Prop := ∃ π : 𝒞 ≃ 𝒥, ∀ C : 𝒞, ChainSupportedBy r C.1 (π C).1
theorem sjbSupportsScd_def {α : Type*} (r : α → ℕ) (𝒥 : Finset (List (α →₀ ℂ)))
    (𝒞 : Finset (Finset α)) :
    SjbSupportsScd r 𝒥 𝒞 = (∃ π : 𝒞 ≃ 𝒥, ∀ C : 𝒞, ChainSupportedBy r C.1 (π C).1) := rfl

/-- Canonical order isomorphism appending one coordinate to a finite chain product. -/
def snocChainProdOrderIso {k : ℕ} (s : Fin (k + 1) → ℕ) :
    (((i : Fin k) → Fin (s i.castSucc + 1)) × Fin (s (Fin.last k) + 1)) ≃o
      ((i : Fin (k + 1)) → Fin (s i + 1)) where
  toFun p := Fin.snoc p.1 p.2; invFun z := (Fin.init z, z (Fin.last k))
  left_inv p := by ext i <;> simp
  right_inv z := by ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
  map_rel_iff' {p q} :=
    ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last k)⟩,
      fun h i ↦ Fin.lastCases (by simpa using h.2) (fun j ↦ by simpa using h.1 j) i⟩

theorem chainProdRank_snoc {k : ℕ} (s : Fin (k + 1) → ℕ)
    (p : ((i : Fin k) → Fin (s i.castSucc + 1)) × Fin (s (Fin.last k) + 1)) :
    Order.chainProdRank s (snocChainProdOrderIso s p) =
      Order.chainProdRank (fun i : Fin k ↦ s i.castSucc) p.1 + p.2.val := by
  rw [Order.chainProdRank_def, Order.chainProdRank_def, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [snocChainProdOrderIso])
    (by simp [snocChainProdOrderIso])

/-- The inductive de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk symmetric chain decomposition
of `(i : Fin k) → Fin (s i + 1)`. -/
noncomputable def btkChainDecomp : (k : ℕ) → (s : Fin k → ℕ) →
    Finset (Finset ((i : Fin k) → Fin (s i + 1)))
  | 0, _ => {Finset.univ}
  | k + 1, s =>
    let sInit : Fin k → ℕ := fun i ↦ s i.castSucc
    let lifted := Order.nestedHookProd (Order.chainProdRank sInit) (∑ i, sInit i)
      (btkChainDecomp k sInit) (s (Fin.last k))
    lifted.map (Finset.mapEmbedding (snocChainProdOrderIso s).toEquiv.toEmbedding).toEmbedding

/-- Verification that `btkChainDecomp k s` is a symmetric chain decomposition of
`(i : Fin k) → Fin (s i + 1)` with respect to `Order.chainProdRank s`. -/
theorem isSymmetricChainDecomp_btkChainDecomp (k : ℕ) (s : Fin k → ℕ) :
    Order.IsSymmetricChainDecomp (Order.chainProdRank s) (∑ i, s i) (btkChainDecomp k s) := by
  induction k with
  | zero =>
    rw [btkChainDecomp, Order.isSymmetricChainDecomp_iff]; refine ⟨?_, by simp, by simp⟩
    intro C hC; rw [Finset.mem_singleton] at hC; subst hC
    have himg : Finset.univ.image (Order.chainProdRank fun i : Fin 0 ↦ s i) = Finset.Icc 0 0 := by
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.Icc_self,
        Finset.mem_singleton, Order.chainProdRank_def, Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩
    refine ⟨Finset.univ_nonempty, ⟨fun x _ y _ _ ↦ Or.inl (Subsingleton.elim x y).le,
      fun x _ y _ hxy ↦ absurd (Subsingleton.elim x y) hxy.ne, 0, 0, himg⟩, 0, by simp, ?_⟩
    simpa using himg
  | succ k ih =>
    rw [btkChainDecomp]
    have hprod := (ih (fun i : Fin k ↦ s i.castSucc)).prod_fin (s (Fin.last k))
    rw [show (∑ i : Fin k, s i.castSucc) + s (Fin.last k) = ∑ i : Fin (k + 1), s i from
      (Fin.sum_univ_castSucc s).symm] at hprod
    exact Order.OrderIso.isSymmetricChainDecomp_map (snocChainProdOrderIso s)
      (chainProdRank_snoc s) hprod

/-- Whether every finite chain product admits a symmetric Jordan basis supporting
`btkChainDecomp k s`; existentially quantifies over the SJB (whereas `[S2]` constructs a
specific explicit SJB). -/
def ChainProdSjbSupportsScdQuestion : Prop :=
  ∀ (k : ℕ) (s : Fin k → ℕ),
    ∃ 𝒥 : Finset (List (((i : Fin k) → Fin (s i + 1)) →₀ ℂ)),
      IsSymmetricJordanBasis (Order.chainProdRank s) (∑ i, s i) 𝒥 ∧
      SjbSupportsScd (Order.chainProdRank s) 𝒥 (btkChainDecomp k s)

/-- Whether the subspace lattice of `K^n` over any finite field `K` (with rank `r`) admits an
orthogonal symmetric Jordan basis supporting a symmetric chain decomposition; existentially
quantifies over the orthogonal SJB (whereas `[S3]` constructs a canonical orthogonal SJB). -/
def SubspaceSjbSupportsScdQuestion : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ) (r : Submodule K (Fin n → K) → ℕ),
    IsRankFunction r n →
      let _ : Finite (Submodule K (Fin n → K)) :=
        Finite.of_injective (fun W : Submodule K (Fin n → K) ↦ (W : Set (Fin n → K)))
          SetLike.coe_injective
      let _ : Fintype (Submodule K (Fin n → K)) := Fintype.ofFinite _
      ∃ (𝒥 : Finset (List ((Submodule K (Fin n → K)) →₀ ℂ)))
        (𝒞 : Finset (Finset (Submodule K (Fin n → K)))),
        IsSymmetricJordanBasis r n 𝒥 ∧ IsOrthogonalJordanBasis 𝒥 ∧
        Order.IsSymmetricChainDecomp r n 𝒞 ∧ SjbSupportsScd r 𝒥 𝒞

end LinearAnalog

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma isRankFunction_finset_card (l : ℕ) :
    IsRankFunction (Finset.card : Finset (Fin l) → ℕ) l := by
  refine ⟨fun s ↦ by simpa [Fintype.card_fin] using Finset.card_le_univ s,
    fun s t hst ↦ Finset.card_lt_card hst, fun s t hst ↦ ?_⟩
  rcases Finset.covBy_iff_exists_insert.mp hst with ⟨a, ha, rfl⟩
  rw [Finset.card_insert_of_notMem ha]

/-- Non-vacuous rank-`2` SBD and induced SCD witness on `Finset (Fin 2)`. -/
theorem exists_sbd_and_scd_finset_two :
    ∃ (Q : Unit → Finset (Finset (Fin 2))) (𝒞 : Finset (Finset (Finset (Fin 2)))),
      IsSymmetricBooleanDecomp Finset.card 2 Q ∧ Order.IsSymmetricChainDecomp Finset.card 2 𝒞 := by
  let Q : Unit → Finset (Finset (Fin 2)) := fun _ ↦ Finset.univ
  have hdiff : #(Finset.univ : Finset (Fin 2)) - #(∅ : Finset (Fin 2)) = 2 := by decide
  let eqv := finCongr hdiff
  have hQ : IsSymmetricBooleanDecomp Finset.card 2 Q := by
    refine ⟨fun _ ↦ ⟨∅, Finset.mem_univ _, Finset.univ, Finset.mem_univ _,
      fun x _ ↦ Finset.empty_subset x, fun x _ ↦ Finset.subset_univ x, by simp, ⟨?_⟩⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun x ↦ ⟨(), Finset.mem_univ x⟩⟩
    exact
      { toFun := fun s ↦ s.1.map eqv.symm.toEmbedding
        invFun := fun s ↦ ⟨s.map eqv.toEmbedding, Finset.mem_univ _⟩
        left_inv := fun s ↦ Subtype.ext (by
          ext i; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨j, ⟨k, hk, hkj⟩, hji⟩ ↦ (eqv.apply_symm_apply k ▸ hkj ▸ hji) ▸ hk,
            fun hi ↦ ⟨eqv.symm i, ⟨i, hi, rfl⟩, eqv.apply_symm_apply i⟩⟩)
        right_inv := fun s ↦ by
          ext i; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨j, ⟨k, hk, hkj⟩, hji⟩ ↦ (eqv.symm_apply_apply k ▸ hkj ▸ hji) ▸ hk,
            fun hi ↦ ⟨eqv i, ⟨i, hi, rfl⟩, eqv.symm_apply_apply i⟩⟩
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk, Finset.subset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          refine ⟨fun h i hi ↦ ?_, fun h i ⟨j, hj, hj_eq⟩ ↦ ⟨j, h hj, hj_eq⟩⟩
          obtain ⟨j, hj, hj_eq⟩ := h ⟨i, hi, rfl⟩; exact (eqv.symm.injective hj_eq) ▸ hj }
  obtain ⟨𝒞, h𝒞⟩ :=
    exists_isSymmetricChainDecomp_of_isSymmetricBooleanDecomp (isRankFunction_finset_card 2) hQ
  exact ⟨Q, 𝒞, hQ, h𝒞⟩

/-- Negative witness: `Fin 3` of rank `2` admits no symmetric Boolean decomposition. -/
theorem not_exists_sbd_fin_three :
    ¬ ∃ (ι : Type*) (Q : ι → Finset (Fin 3)),
      IsSymmetricBooleanDecomp (fun x : Fin 3 ↦ x.val) 2 Q := by
  rintro ⟨ι, Q, hQ⟩; obtain ⟨i, hi0⟩ := hQ.2.2 0
  rcases hQ.1 i with ⟨z, hz, _, _, hmin, _, _, _⟩
  have hz0 : z = 0 := le_antisymm (hmin 0 hi0) (Fin.zero_le z); subst hz0
  have hcard : #(Q i) = 2 ^ (2 - 2 * (0 : Fin 3).val) :=
    isSymmetricBooleanSubset_card (hQ.1 i) hz hmin
  have hle : #(Q i) ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ (Q i)
  norm_num at hcard; omega

private lemma fin2_mem_cases (a : Fin 2 → Fin 2) :
    a = ![0, 0] ∨ a = ![1, 0] ∨ a = ![0, 1] ∨ a = ![1, 1] := by
  have ha0 := (a 0).isLt; have ha1 := (a 1).isLt
  rcases (show (a 0).val = 0 ∨ (a 0).val = 1 by omega) with h0 | h0 <;>
    rcases (show (a 1).val = 0 ∨ (a 1).val = 1 by omega) with h1 | h1
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))

private lemma fin2_lt_iff (x y : Fin 2 → Fin 2) :
    x < y ↔ (x 0 ≤ y 0 ∧ x 1 ≤ y 1) ∧ (x 0 < y 0 ∨ x 1 < y 1) := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨⟨hle 0, hle 1⟩, ?_⟩, fun ⟨⟨h0, h1⟩, hlt⟩ ↦ ⟨fun i ↦ by
    fin_cases i <;> assumption, fun heq ↦ by
      subst heq; rcases hlt with h | h <;> exact lt_irrefl _ h⟩⟩
  by_contra hnot; apply hne; ext i; have := hle 0; have := hle 1
  fin_cases i <;> exact le_antisymm (by assumption) (not_lt.mp (by tauto))

private lemma chainProdRank_two_one_covBy_iff (x y : Fin 2 → Fin 2) :
    x ⋖ y ↔ (x = ![0, 0] ∧ (y = ![1, 0] ∨ y = ![0, 1])) ∨
      (x = ![1, 0] ∧ y = ![1, 1]) ∨ (x = ![0, 1] ∧ y = ![1, 1]) := by
  have hcov_rk : ∀ a b : Fin 2 → Fin 2,
      a ⋖ b ↔ (a 0 ≤ b 0 ∧ a 1 ≤ b 1) ∧ (b 0).val + (b 1).val = (a 0).val + (a 1).val + 1 := by
    intro a b
    refine ⟨fun h ↦ ?_, fun ⟨⟨h0, h1⟩, hs⟩ ↦
      ⟨(fin2_lt_iff a b).mpr ⟨⟨h0, h1⟩, by omega⟩, fun c hc1 hc2 ↦ ?_⟩⟩
    · obtain ⟨⟨h0, h1⟩, hlt⟩ := (fin2_lt_iff a b).mp h.lt
      have ha0 := (a 0).isLt; have ha1 := (a 1).isLt
      have hb0 := (b 0).isLt; have hb1 := (b 1).isLt
      refine ⟨⟨h0, h1⟩, ?_⟩; by_contra hne
      have ha0' : a 0 = 0 := Fin.ext (by omega); have ha1' : a 1 = 0 := Fin.ext (by omega)
      have hb0' : b 0 = 1 := Fin.ext (by omega); have hb1' : b 1 = 1 := Fin.ext (by omega)
      have h10 : a < (![1, 0] : Fin 2 → Fin 2) := (fin2_lt_iff _ _).mpr ⟨⟨by simp [ha0'],
        by simp [ha1']⟩, Or.inl (by simp [ha0'])⟩
      have h01 : (![1, 0] : Fin 2 → Fin 2) < b := (fin2_lt_iff _ _).mpr ⟨⟨by simp [hb0'],
        by simp [hb1']⟩, Or.inr (by simp [hb1'])⟩
      exact h.2 h10 h01
    · obtain ⟨⟨hc0a, hc1a⟩, _⟩ := (fin2_lt_iff a c).mp hc1
      obtain ⟨⟨hc0b, hc1b⟩, _⟩ := (fin2_lt_iff c b).mp hc2; omega
  rw [hcov_rk]
  rcases fin2_mem_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin2_mem_cases y with rfl | rfl | rfl | rfl <;> decide

/-- Explicit symmetric chain decomposition of `Fin 2 → Fin 2` (`B(2)`). -/
theorem btkChainDecomp_two_one :
    btkChainDecomp 2 (fun _ : Fin 2 ↦ 1) = {{![0, 0], ![1, 0], ![1, 1]}, {![0, 1]}} := by
  have hr0 : Order.chainProdRank (fun _ : Fin 1 ↦ 1) ![0] = 0 := by decide
  have hr1 : Order.chainProdRank (fun _ : Fin 1 ↦ 1) ![1] = 1 := by decide
  have hc1_eq : (Order.nestedHookChain (Order.chainProdRank fun i : Fin 0 ↦ 1) 0 Finset.univ
      1 0).map (snocChainProdOrderIso (fun i : Fin 1 ↦
        (fun _ : Fin 2 ↦ 1) i.castSucc)).toEquiv.toEmbedding = {![0], ![1]} := by
    ext p; simp only [Finset.mem_map, Order.mem_nestedHookChain_iff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨x, y⟩, _, rfl⟩; have hy := y.isLt
      rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
      · obtain rfl : y = 0 := Fin.ext hy0; left; ext i; fin_cases i; rfl
      · obtain rfl : y = 1 := Fin.ext hy1; right; ext i; fin_cases i; rfl
    · rintro (rfl | rfl)
      · exact ⟨(fun i ↦ i.elim0, 0),
          by simp [Order.chainProdRank_def, Order.chainMinRank_def], by ext i; fin_cases i; rfl⟩
      · exact ⟨(fun i ↦ i.elim0, 1),
          by simp [Order.chainProdRank_def, Order.chainMinRank_def], by ext i; fin_cases i; rfl⟩
  have hmem1 : ∀ D : Finset (Fin 1 → Fin 2),
      D ∈ btkChainDecomp 1 (fun i : Fin 1 ↦ (fun _ : Fin 2 ↦ 1) i.castSucc) ↔
        D = {![0], ![1]} := fun D ↦ by
    rw [btkChainDecomp, Finset.mem_map]
    simp only [Order.nestedHookProd_def, Order.nestedHookStep_def, Finset.mem_biUnion,
      Finset.mem_image, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    rw [show btkChainDecomp 0 (fun i : Fin 0 ↦ (1 : ℕ)) = {Finset.univ} from rfl]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨C, hC, j, hj, rfl⟩, rfl⟩
      rw [Finset.mem_singleton] at hC; subst hC
      have hmin : min #(Finset.univ : Finset (Fin 0 → Fin 2)) 2 = 1 := by simp
      rw [Finset.mem_range, hmin] at hj; obtain rfl : j = 0 := by omega
      convert hc1_eq; simp
    · rintro rfl; refine ⟨_, ⟨Finset.univ, Finset.mem_singleton_self _,
        ⟨0, Finset.mem_range.mpr (by simp), rfl⟩⟩, ?_⟩
      convert hc1_eq; simp
  have hlo_img : ({![0], ![1]} : Finset (Fin 1 → Fin 2)).image
      (Order.chainProdRank fun i : Fin 1 ↦ 1) = Finset.Icc 0 (1 - 0) := by
    ext k; simp only [Finset.mem_image, Finset.mem_Icc]; refine ⟨?_, fun ⟨hk0, hk1⟩ ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; rcases Finset.mem_insert.mp hx with rfl | hx'
      · decide
      · obtain rfl := Finset.mem_singleton.mp hx'; decide
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact ⟨![0], Finset.mem_insert_self _ _, by decide⟩
      · exact ⟨![1], Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
  have hlo : Order.chainMinRank (Order.chainProdRank fun i : Fin 1 ↦ 1) {![0], ![1]} = 0 :=
    Order.chainMinRank_eq_of_image_eq (by simp) hlo_img
  have hc2_0 : (Order.nestedHookChain (Order.chainProdRank fun i : Fin 1 ↦ 1) (∑ _ : Fin 1, 1)
      {![0], ![1]} 1 0).map (snocChainProdOrderIso (fun _ : Fin 2 ↦ 1)).toEquiv.toEmbedding =
      {![0, 0], ![1, 0], ![1, 1]} := by
    ext p; simp only [Finset.mem_map, Order.mem_nestedHookChain_iff, Finset.mem_insert,
      Finset.mem_singleton, Equiv.coe_toEmbedding]
    rw [show (∑ _ : Fin 1, (1 : ℕ)) = 1 by decide, hlo]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, ⟨hx | hx, hm⟩, rfl⟩
      · subst hx; have hylt := y.isLt; rw [hr0] at hm
        rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
        · obtain rfl : y = 0 := Fin.ext hy0; left; ext i; fin_cases i <;> rfl
        · simp [hy1] at hm
      · subst hx; have hylt := y.isLt; rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
        · obtain rfl : y = 0 := Fin.ext hy0; right; left; ext i; fin_cases i <;> rfl
        · obtain rfl : y = 1 := Fin.ext hy1; right; right; ext i; fin_cases i <;> rfl
    · rintro (rfl | rfl | rfl); exacts [
        ⟨(![0], 0), ⟨Or.inl rfl, by rw [hr0]; decide⟩, by ext i; fin_cases i <;> rfl⟩,
        ⟨(![1], 0), ⟨Or.inr rfl, by rw [hr1]; decide⟩, by ext i; fin_cases i <;> rfl⟩,
        ⟨(![1], 1), ⟨Or.inr rfl, by rw [hr1]; decide⟩, by ext i; fin_cases i <;> rfl⟩]
  have hc2_1 : (Order.nestedHookChain (Order.chainProdRank fun i : Fin 1 ↦ 1) (∑ _ : Fin 1, 1)
      {![0], ![1]} 1 1).map (snocChainProdOrderIso (fun _ : Fin 2 ↦ 1)).toEquiv.toEmbedding =
      {![0, 1]} := by
    ext p; simp only [Finset.mem_map, Order.mem_nestedHookChain_iff, Finset.mem_insert,
      Finset.mem_singleton, Equiv.coe_toEmbedding]
    rw [show (∑ _ : Fin 1, (1 : ℕ)) = 1 by decide, hlo]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, ⟨hx | hx, hm⟩, rfl⟩
      · subst hx; have hylt := y.isLt; rw [hr0] at hm
        rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
        · simp [hy0] at hm
        · obtain rfl : y = 1 := Fin.ext hy1; ext i; fin_cases i <;> rfl
      · subst hx; rw [hr1] at hm; omega
    · rintro rfl; exact ⟨(![0], 1), ⟨Or.inl rfl, by rw [hr0]; decide⟩,
        by ext i; fin_cases i <;> rfl⟩
  have hcard : #({![0], ![1]} : Finset (Fin 1 → Fin 2)) = 2 :=
    Finset.card_pair (fun h ↦ by have := congrFun h 0; revert this; decide)
  ext D; rw [btkChainDecomp, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  simp only [Order.nestedHookProd_def, Order.nestedHookStep_def, Finset.mem_biUnion,
    Finset.mem_image, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨C, hC, j, hj, rfl⟩, rfl⟩
    rw [hmem1] at hC; subst hC; rw [Finset.mem_range, hcard] at hj
    have hjlt : j < 2 := by simpa using hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl; exacts [Or.inl hc2_0, Or.inr hc2_1]
  · rintro (rfl | rfl); exacts [
      ⟨_, ⟨{![0], ![1]}, (hmem1 _).mpr rfl, 0, Finset.mem_range.mpr (by rw [hcard]; decide), rfl⟩,
        hc2_0⟩,
      ⟨_, ⟨{![0], ![1]}, (hmem1 _).mpr rfl, 1, Finset.mem_range.mpr (by rw [hcard]; decide), rfl⟩,
        hc2_1⟩]

/-- Concrete non-vacuous orthogonal SJB supporting the BTK SCD on `Fin 2 → Fin 2` (`B(2)`). -/
theorem exists_sjb_supporting_btk_fin_two_two :
    ∃ 𝒥 : Finset (List ((Fin 2 → Fin 2) →₀ ℂ)),
      IsSymmetricJordanBasis (Order.chainProdRank (fun _ : Fin 2 ↦ 1)) 2 𝒥 ∧
      IsOrthogonalJordanBasis 𝒥 ∧
      SjbSupportsScd (Order.chainProdRank (fun _ : Fin 2 ↦ 1)) 𝒥
        (btkChainDecomp 2 (fun _ : Fin 2 ↦ 1)) := by
  classical
  let v0 : (Fin 2 → Fin 2) →₀ ℂ := Finsupp.single ![0, 0] 1
  let v1 : (Fin 2 → Fin 2) →₀ ℂ := Finsupp.single ![1, 0] 1 + Finsupp.single ![0, 1] 1
  let v2 : (Fin 2 → Fin 2) →₀ ℂ := (2 : ℂ) • Finsupp.single ![1, 1] 1
  let w0 : (Fin 2 → Fin 2) →₀ ℂ := Finsupp.single ![1, 0] 1 - Finsupp.single ![0, 1] 1
  let J1 : List ((Fin 2 → Fin 2) →₀ ℂ) := [v0, v1, v2]; let J2 : List ((Fin 2 → Fin 2) →₀ ℂ) := [w0]
  let r := Order.chainProdRank (fun _ : Fin 2 ↦ 1)
  have h01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] := by decide
  have h02 : (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
  have h03 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
  have h12 : (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
  have h13 : (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
  have h23 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
  have hcov0 : Finset.univ.filter (fun y : Fin 2 → Fin 2 ↦ ![0, 0] ⋖ y) = {![1, 0], ![0, 1]} := by
    ext y; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      chainProdRank_two_one_covBy_iff]
    rcases fin2_mem_cases y with rfl | rfl | rfl | rfl <;> decide
  have hcov10 : Finset.univ.filter (fun y : Fin 2 → Fin 2 ↦ ![1, 0] ⋖ y) = {![1, 1]} := by
    ext y; rw [Finset.mem_filter, Finset.mem_singleton, chainProdRank_two_one_covBy_iff]
    rcases fin2_mem_cases y with rfl | rfl | rfl | rfl <;> decide
  have hcov01 : Finset.univ.filter (fun y : Fin 2 → Fin 2 ↦ ![0, 1] ⋖ y) = {![1, 1]} := by
    ext y; rw [Finset.mem_filter, Finset.mem_singleton, chainProdRank_two_one_covBy_iff]
    rcases fin2_mem_cases y with rfl | rfl | rfl | rfl <;> decide
  have hcov11 : Finset.univ.filter (fun y : Fin 2 → Fin 2 ↦ ![1, 1] ⋖ y) = ∅ := by
    ext y; rw [Finset.mem_filter, chainProdRank_two_one_covBy_iff]
    rcases fin2_mem_cases y with rfl | rfl | rfl | rfl <;> decide
  have hup_v0 : upOp v0 = v1 := by
    rw [show v0 = Finsupp.single ![0, 0] 1 from rfl, upOp_single, hcov0,
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  have hup_v1 : upOp v1 = v2 := by
    rw [show v1 = Finsupp.single ![1, 0] 1 + Finsupp.single ![0, 1] 1 from rfl, map_add,
      upOp_single, upOp_single, hcov10, hcov01]; simp [v2, two_smul]
  have hup_v2 : upOp v2 = 0 := by
    rw [show v2 = (2 : ℂ) • Finsupp.single ![1, 1] 1 from rfl, LinearMap.map_smul, upOp_single,
      hcov11, Finset.sum_empty, smul_zero]
  have hup_w0 : upOp w0 = 0 := by
    rw [show w0 = Finsupp.single ![1, 0] 1 - Finsupp.single ![0, 1] 1 from rfl, map_sub,
      upOp_single, upOp_single, hcov10, hcov01]; simp
  have hhom_pt : ∀ (p : Fin 2 → Fin 2) k, r p = k →
      IsHomogeneousOfRank r k (Finsupp.single p (1 : ℂ)) := fun p k hk x hx ↦ by
    rw [Finsupp.mem_support_iff] at hx
    by_cases hxp : x = p
    · exact hxp ▸ hk
    · rw [Finsupp.single_eq_of_ne hxp] at hx; exact absurd rfl hx
  have hhom_two : ∀ (a b : ℂ) (x : Fin 2 → Fin 2),
      ((a • Finsupp.single ![1, 0] 1 + b • Finsupp.single ![0, 1] 1 :
        (Fin 2 → Fin 2) →₀ ℂ)) x ≠ 0 → r x = 1 :=
    fun a b x hx ↦ if hx10 : x = ![1, 0] then hx10 ▸ (by decide) else
      if hx01 : x = ![0, 1] then hx01 ▸ (by decide) else False.elim <| hx <| by
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_eq_of_ne hx10, Finsupp.single_eq_of_ne hx01, mul_zero, add_zero]
  have hhom_v0 : IsHomogeneousOfRank r 0 v0 := hhom_pt ![0, 0] 0 (by decide)
  have hhom_v1 : IsHomogeneousOfRank r 1 v1 := fun x hx ↦
    hhom_two 1 1 x (by simpa [v1] using Finsupp.mem_support_iff.mp hx)
  have hhom_v2 : IsHomogeneousOfRank r 2 v2 := fun x hx ↦
    hhom_pt ![1, 1] 2 (by decide) x (by simpa [v2] using hx)
  have hhom_w0 : IsHomogeneousOfRank r 1 w0 := fun x hx ↦
    hhom_two 1 (-1) x (by simpa [w0, sub_eq_add_neg] using Finsupp.mem_support_iff.mp hx)
  let ev (p : Fin 2 → Fin 2) (f : (Fin 2 → Fin 2) →₀ ℂ) : ℂ := f p
  have hv0_ne : v0 ≠ 0 := fun h ↦ by simpa [ev, v0] using congrArg (ev ![0, 0]) h
  have hv1_ne : v1 ≠ 0 := fun h ↦ by simpa [ev, v1, h12] using congrArg (ev ![1, 0]) h
  have hv2_ne : v2 ≠ 0 := fun h ↦ by simpa [ev, v2] using congrArg (ev ![1, 1]) h
  have hw0_ne : w0 ≠ 0 := fun h ↦ by simpa [ev, w0, h12] using congrArg (ev ![1, 0]) h
  have hrk_v0 := homRank_eq_of_isHomogeneousOfRank hv0_ne hhom_v0
  have hrk_v1 := homRank_eq_of_isHomogeneousOfRank hv1_ne hhom_v1
  have hrk_v2 := homRank_eq_of_isHomogeneousOfRank hv2_ne hhom_v2
  have hrk_w0 := homRank_eq_of_isHomogeneousOfRank hw0_ne hhom_w0
  have hJ1 : IsSymmetricJordanChain r 2 J1 := by
    refine ⟨by simp [J1], fun v hv ↦ ?_, fun i hi ↦ ?_, by simpa [J1] using hup_v2,
      by change homRank r v0 + homRank r v2 = 2; rw [hrk_v0, hrk_v2]⟩
    · simp only [J1, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      exacts [⟨hv0_ne, 0, hhom_v0⟩, ⟨hv1_ne, 1, hhom_v1⟩, ⟨hv2_ne, 2, hhom_v2⟩]
    · rcases i with _ | _ | i'; exacts [hup_v0, hup_v1,
        by simp only [J1, List.length_cons, List.length_nil] at hi; omega]
  have hJ2 : IsSymmetricJordanChain r 2 J2 := by
    refine ⟨by simp [J2], fun v hv ↦ ?_, fun i hi ↦ absurd hi (by simp [J2]),
      by simpa [J2] using hup_w0, by change homRank r w0 + homRank r w0 = 2; rw [hrk_w0]⟩
    simp only [J2, List.mem_singleton] at hv; subst hv; exact ⟨hw0_ne, 1, hhom_w0⟩
  have hJ12 : J1 ≠ J2 := fun h ↦ by have := congrArg List.length h; simp [J1, J2] at this
  have hv1_w0 : v1 ≠ w0 := fun h ↦ by
    have h' := congrArg (ev ![0, 1]) h
    simp only [ev, v1, w0, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12.symm] at h'; norm_num at h'
  have hv0_w0 : v0 ≠ w0 := fun h ↦ by simpa [ev, v0, w0, h01, h02] using congrArg (ev ![0, 0]) h
  have hv2_w0 : v2 ≠ w0 := fun h ↦ by
    simpa [ev, v2, w0, h13.symm, h23.symm] using congrArg (ev ![1, 1]) h
  have hv01 : v0 ≠ v1 := fun h ↦ by simpa [ev, v0, v1, h01, h02] using congrArg (ev ![0, 0]) h
  have hv02 : v0 ≠ v2 := fun h ↦ by simpa [ev, v0, v2, h03] using congrArg (ev ![0, 0]) h
  have hv12 : v1 ≠ v2 := fun h ↦ by
    simpa [ev, v1, v2, h13.symm, h23.symm] using congrArg (ev ![1, 1]) h
  have hdisj12 : ∀ v ∈ J1, v ∉ J2 := fun v hv1 hv2 ↦ by
    simp only [J2, List.mem_singleton] at hv2; subst hv2
    simp only [J1, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rcases hv1 with h | h | h; exacts [hv0_w0 h.symm, hv1_w0 h.symm, hv2_w0 h.symm]
  let 𝒥 : Finset (List ((Fin 2 → Fin 2) →₀ ℂ)) := {J1, J2}
  let V : Set ((Fin 2 → Fin 2) →₀ ℂ) := {v | ∃ J ∈ 𝒥, v ∈ J}
  have hvecs : V = {v0, v1, v2, w0} := by
    ext v; simp only [V, Set.mem_ofPred_eq, 𝒥, Finset.mem_insert, Finset.mem_singleton, J1, J2,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨J, rfl | rfl, hvJ⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvJ; tauto
      · simp only [List.mem_singleton] at hvJ; exact Or.inr (Or.inr (Or.inr hvJ))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨[v0, v1, v2], Or.inl rfl, by simp⟩, ⟨[v0, v1, v2], Or.inl rfl, by simp⟩,
        ⟨[v0, v1, v2], Or.inl rfl, by simp⟩, ⟨[w0], Or.inr rfl, by simp⟩]
  refine ⟨𝒥, ?_, ?_, ?_⟩
  · rw [isSymmetricJordanBasis_iff]
    refine ⟨fun J hJ ↦ ?_, fun A hA B hB hAB v hvA hvB ↦ ?_, ?_, ?_⟩
    · simp only [𝒥, Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl <;> assumption
    · simp only [𝒥, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
        first | exact hAB rfl | exact hdisj12 v hvA hvB | exact hdisj12 v hvB hvA
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro c hc
      let S : Finset ((Fin 2 → Fin 2) →₀ ℂ) := {v0, v1, v2, w0}
      let _ : Fintype V := Fintype.ofFinset S fun v ↦ by
        rw [Set.mem_ofPred_eq]; change v ∈ S ↔ v ∈ V; rw [hvecs]; simp [S]
      have hsum : (∑ u : V, c u • u.1) = 0 := by
        rw [Finsupp.linearCombination_apply] at hc; rw [← hc]
        exact (Finsupp.sum_fintype c (fun u a ↦ a • u.1) (fun _ ↦ zero_smul _ _)).symm
      let u0 : V := ⟨v0, by rw [hvecs]; simp⟩; let u1 : V := ⟨v1, by rw [hvecs]; simp⟩
      let u2 : V := ⟨v2, by rw [hvecs]; simp⟩; let uw : V := ⟨w0, by rw [hvecs]; simp⟩
      have huniv : (Finset.univ : Finset V) = {u0, u1, u2, uw} := by
        ext ⟨v, hv⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        change v ∈ V at hv; rw [hvecs] at hv; rcases hv with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr rfl))]
      rw [huniv, Finset.sum_insert (by simp [u0, u1, u2, uw, hv01, hv02, hv0_w0]),
        Finset.sum_insert (by simp [u1, u2, uw, hv12, hv1_w0]),
        Finset.sum_insert (by simp [u2, uw, hv2_w0]), Finset.sum_singleton] at hsum
      have hpt : c u0 • v0 + (c u1 • v1 + (c u2 • v2 + c uw • w0)) = 0 := hsum
      have he00 := congrArg (ev ![0, 0]) hpt; have he11 := congrArg (ev ![1, 1]) hpt
      have he10 := congrArg (ev ![1, 0]) hpt; have he01 := congrArg (ev ![0, 1]) hpt
      dsimp only [ev, v0, v1, v2, w0] at he00 he11 he10 he01
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03,
        Finsupp.single_eq_of_ne h01.symm, Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13,
        Finsupp.single_eq_of_ne h02.symm, Finsupp.single_eq_of_ne h12.symm,
        Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h03.symm,
        Finsupp.single_eq_of_ne h13.symm, Finsupp.single_eq_of_ne h23.symm] at he00 he11 he10 he01
      have hc0 : c u0 = 0 := by linear_combination he00
      have hc2 : c u2 = 0 := by linear_combination he11 / 2
      have hc1 : c u1 = 0 := by linear_combination (he10 + he01) / 2
      have hcw : c uw = 0 := by linear_combination (he10 - he01) / 2
      ext ⟨v, hv⟩; change v ∈ V at hv; rw [hvecs] at hv
      rcases hv with rfl | rfl | rfl | rfl; exacts [hc0, hc1, hc2, hcw]
    · change Submodule.span ℂ V = ⊤; rw [hvecs, Submodule.eq_top_iff']; intro f
      have hdecomp : f = f ![0, 0] • v0 + ((f ![1, 0] + f ![0, 1]) / 2) • v1 +
          ((f ![1, 0] - f ![0, 1]) / 2) • w0 + (f ![1, 1] / 2) • v2 := by
        ext x; simp only [v0, v1, w0, v2, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases fin2_mem_cases x with rfl | rfl | rfl | rfl
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02,
            Finsupp.single_eq_of_ne h03]; ring
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, Finsupp.single_eq_of_ne h12,
            Finsupp.single_eq_of_ne h13]; ring
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h02.symm,
            Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h23]; ring
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h03.symm,
            Finsupp.single_eq_of_ne h13.symm, Finsupp.single_eq_of_ne h23.symm]; ring
      rw [hdecomp]; refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
        ?_ <;> exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro u hu v hv huv; change u ∈ V at hu; change v ∈ V at hv; rw [hvecs] at hu hv
    have ho01 : stdInner v0 v1 = 0 := by simp only [v0, v1, stdInner_add_right,
      stdInner_single_of_ne h01, stdInner_single_of_ne h02]; norm_num
    have ho02 : stdInner v0 v2 = 0 := by
      simp only [v0, v2, stdInner_smul_right, stdInner_single_of_ne h03]; norm_num
    have ho0w : stdInner v0 w0 = 0 := by simp only [v0, w0, stdInner_sub_right,
      stdInner_single_of_ne h01, stdInner_single_of_ne h02]; norm_num
    have ho12 : stdInner v1 v2 = 0 := by simp only [v1, v2, stdInner_add_left, stdInner_smul_right,
      stdInner_single_of_ne h13, stdInner_single_of_ne h23]; norm_num
    have ho1w : stdInner v1 w0 = 0 := by simp only [v1, w0, stdInner_add_left, stdInner_sub_right,
      stdInner_single_same, stdInner_single_of_ne h12, stdInner_single_of_ne h12.symm]; norm_num
    have ho2w : stdInner v2 w0 = 0 := by simp only [v2, w0, stdInner_smul_left, stdInner_sub_right,
      stdInner_single_of_ne h13.symm, stdInner_single_of_ne h23.symm]; norm_num
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact ho01 | exact ho02 | exact ho0w | exact ho12 |
        exact ho1w | exact ho2w | (rw [stdInner_conj, ho01, star_zero]) |
        (rw [stdInner_conj, ho02, star_zero]) | (rw [stdInner_conj, ho0w, star_zero]) |
        (rw [stdInner_conj, ho12, star_zero]) | (rw [stdInner_conj, ho1w, star_zero]) |
        (rw [stdInner_conj, ho2w, star_zero])
  · rw [btkChainDecomp_two_one]
    let C1 : Finset (Fin 2 → Fin 2) := {![0, 0], ![1, 0], ![1, 1]}
    let C2 : Finset (Fin 2 → Fin 2) := {![0, 1]}
    have hC12 : C1 ≠ C2 := fun h ↦ by
      have : (![0, 0] : Fin 2 → Fin 2) ∈ C2 := h ▸ by simp [C1]
      simp [C2, h02] at this
    let f : ↥({C1, C2} : Finset (Finset (Fin 2 → Fin 2))) → ↥𝒥 :=
      fun C ↦ if C.1 = C1 then ⟨J1, by simp [𝒥]⟩ else ⟨J2, by simp [𝒥]⟩
    have hf1 : ∀ C (h : C = C1) hmem, f ⟨C, hmem⟩ = ⟨J1, by simp [𝒥]⟩ :=
      fun C h _ ↦ ite_eq_left_iff.mpr fun hne ↦ absurd h hne
    have hf2 : ∀ C (h : C ≠ C1) hmem, f ⟨C, hmem⟩ = ⟨J2, by simp [𝒥]⟩ :=
      fun C h _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq h
    have hbij : Function.Bijective f := by
      refine ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ hAB ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
      · rcases Finset.mem_insert.mp hA with rfl | hA2 <;>
          rcases Finset.mem_insert.mp hB with rfl | hB2
        · rfl
        · obtain rfl := Finset.mem_singleton.mp hB2
          rw [hf1 _ rfl, hf2 _ hC12.symm] at hAB; exact absurd (congrArg Subtype.val hAB) hJ12
        · obtain rfl := Finset.mem_singleton.mp hA2
          rw [hf2 _ hC12.symm, hf1 _ rfl] at hAB; exact absurd (congrArg Subtype.val hAB).symm hJ12
        · obtain rfl := Finset.mem_singleton.mp hA2; obtain rfl := Finset.mem_singleton.mp hB2; rfl
      · rcases Finset.mem_insert.mp hJ with rfl | hJ2'
        · exact ⟨⟨C1, by simp⟩, hf1 _ rfl _⟩
        · obtain rfl := Finset.mem_singleton.mp hJ2'; exact ⟨⟨C2, by simp⟩, hf2 _ hC12.symm _⟩
    refine ⟨Equiv.ofBijective f hbij, ?_⟩
    rintro ⟨C, hC⟩; rcases Finset.mem_insert.mp hC with rfl | hC2
    · change ChainSupportedBy (Order.chainProdRank fun _ ↦ 1) C1
        (Equiv.ofBijective f hbij ⟨C1, hC⟩).1
      rw [Equiv.ofBijective_apply, hf1 _ rfl]
      refine ⟨by rw [Finset.card_insert_of_notMem (by simp [h01, h03]),
        Finset.card_pair h13]; rfl, fun i hi ↦ ?_⟩
      rcases i with _ | _ | _ | i'
      · refine ⟨![0, 0], by simp [C1], by
          change r ![0, 0] = homRank r v0; rw [hrk_v0]; decide, ?_⟩
        rw [Finsupp.mem_support_iff]; change v0 ![0, 0] ≠ 0; simp [v0]
      · refine ⟨![1, 0], by simp [C1], by
          change r ![1, 0] = homRank r v1; rw [hrk_v1]; decide, ?_⟩
        rw [Finsupp.mem_support_iff]; change v1 ![1, 0] ≠ 0; simp [v1, h12]
      · refine ⟨![1, 1], by simp [C1], by
          change r ![1, 1] = homRank r v2; rw [hrk_v2]; decide, ?_⟩
        rw [Finsupp.mem_support_iff]; change v2 ![1, 1] ≠ 0; simp [v2]
      · simp only [J1, List.length_cons, List.length_nil] at hi; omega
    · obtain rfl := Finset.mem_singleton.mp hC2
      change ChainSupportedBy (Order.chainProdRank fun _ ↦ 1) C2
        (Equiv.ofBijective f hbij ⟨C2, hC⟩).1
      rw [Equiv.ofBijective_apply, hf2 _ hC12.symm]; refine ⟨by simp [C2, J2], fun i hi ↦ ?_⟩
      rcases i with _ | i'
      · refine ⟨![0, 1], by simp [C2], by
          change r ![0, 1] = homRank r w0; rw [hrk_w0]; decide, ?_⟩
        rw [Finsupp.mem_support_iff]; change w0 ![0, 1] ≠ 0; simp [w0, h12.symm]
      · simp only [J2, List.length_cons, List.length_nil] at hi; omega

end Witnesses

end Papers.arxiv_2407_06559
