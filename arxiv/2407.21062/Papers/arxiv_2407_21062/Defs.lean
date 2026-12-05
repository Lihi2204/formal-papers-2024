module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahram Alidaee, Haibo Wang, Lutfu S. Sua,
   Wade W. Liu, "Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models",
   arXiv:2407.21062, https://arxiv.org/abs/2407.21062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO Definitions, Flip Operators, Derivatives, and Candidate Sets (`arXiv:2407.21062`)

Core definitions and semantic API for Quadratic Unconstrained Binary Optimization (QUBO)
from Sections 1–3 of Bahram Alidaee, Haibo Wang, Lutfu S. Sua, and Wade W. Liu,
*Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models* (`arXiv:2407.21062`).

## Main definitions

- `bitVal`, `bitVec`: `{0, 1}` real indicator encoding of binary vectors `x : Fin n → Bool`.
- `quboObj`: the QUBO objective function `f(x)` (Section 1, Eq. 1).
- `flipOne`, `flipSet`, `flipDelta`: 1-flip and `r`-flip operators and coordinate differences
  `x'_i - x_i = 1 - 2 x_i` (Section 2).
- `quboDeriv`: first-order discrete derivative `E(x_i)` (Section 2, Eq. 3).
- `pairReducedDeriv`, `setReducedDeriv`: reduced derivative `E'(x_i)` (Section 2, Eq. 9).
- `orderedPairs`, `rFlipQuadTerm`: strictly ordered index pairs `i < j` inside `S` and the
  quadratic `r`-flip interaction sum (Sections 2–3, Eqs. 7, 12, 13).
- `IsOneFlipLocalOpt`, `IsRFlipLocalOpt`, `IsGlobalOpt`, `IsImprovingRFlip`: 1-flip, `r`-flip,
  and global local-optimality predicates and strictly improving `r`-flip moves.
- `maxAbsCoeff`, `rFlipThreshold`: coefficient bound `φ = max_{i,j} |q_{i,j}|` and
  `r`-flip threshold `M = φ * C(r, 2)` (Section 3).
- `derivSortPerm`, `prefixAbsDerivSum`, `strategy1Cutoff`, `strategy1Set`, `strategy2Set`:
  sorted absolute-derivative ordering and candidate sets `D(n)` and `D(1)`
  (Section 3, Eqs. 18–22).
-/

public section

namespace Papers.arxiv_2407_21062

open scoped NNReal

/-! ### Binary Encoding and Flip Operators -/

/-- Real `{0, 1}` indicator value of a Boolean coordinate (`0` for `false`, `1` for `true`). -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Embed a binary vector `x : Fin n → Bool` into `Fin n → ℝ` with entries in `{0, 1}`. -/
def bitVec {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ bitVal (x i)

/-- Coordinate change `x'_i - x_i` when flipping a single Boolean coordinate `b`. -/
def flipDelta (b : Bool) : ℝ :=
  bitVal (!b) - bitVal b

/-- Flip the `i`-th coordinate of a binary vector `x` (Section 2, `paper.tex`). -/
def flipOne {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flip every coordinate belonging to `S ⊆ Fin n` (Section 2, `paper.tex`). -/
def flipSet {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ if i ∈ S then !x i else x i

@[simp]
theorem bitVal_false : bitVal false = 0 := by rfl

@[simp]
theorem bitVal_true : bitVal true = 1 := by rfl

@[simp]
theorem bitVec_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitVec x i = bitVal (x i) := by rfl

/-- `bitVal b` is always `0` or `1`. -/
theorem bitVal_eq_zero_or_one (b : Bool) : bitVal b = 0 ∨ bitVal b = 1 := by
  cases b <;> simp

/-- `bitVal b` is idempotent (`x_i^2 = x_i` for binary variables). -/
@[simp]
theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by
  cases b <;> norm_num

/-- Flipping a bit negates its indicator relative to `1`: `x'_i = 1 - x_i`. -/
@[simp]
theorem bitVal_not (b : Bool) : bitVal (!b) = 1 - bitVal b := by
  cases b <;> norm_num

@[simp]
theorem flipDelta_false : flipDelta false = 1 := by
  simp [flipDelta]

@[simp]
theorem flipDelta_true : flipDelta true = -1 := by
  simp [flipDelta]

/-- `flipDelta` is the difference `bitVal (!b) - bitVal b`. -/
theorem flipDelta_eq_sub (b : Bool) : flipDelta b = bitVal (!b) - bitVal b := by rfl

/-- The coordinate difference `x'_i - x_i` equals `1 - 2 x_i` (Section 2, `paper.tex`). -/
theorem flipDelta_eq_one_sub_two_mul (b : Bool) : flipDelta b = 1 - 2 * bitVal b := by
  cases b <;> norm_num [flipDelta]

/-- Adding `flipDelta b` to `bitVal b` recovers `bitVal (!b)`. -/
theorem bitVal_add_flipDelta (b : Bool) : bitVal b + flipDelta b = bitVal (!b) := by
  cases b <;> norm_num [flipDelta]

/-- Every coordinate flip has unit magnitude `|x'_i - x_i| = 1`. -/
@[simp]
theorem abs_flipDelta (b : Bool) : |flipDelta b| = 1 := by
  cases b <;> norm_num [flipDelta]

/-- Every coordinate flip satisfies `(x'_i - x_i)^2 = 1`. -/
@[simp]
theorem flipDelta_mul_self (b : Bool) : flipDelta b * flipDelta b = 1 := by
  cases b <;> norm_num [flipDelta]

/-- For any two coordinates, `(x'_i - x_i)(x'_j - x_j)` equals `+1` or `-1`
(Section 3, Lemma 2). -/
theorem flipDelta_mul_eq_one_or_neg_one (a b : Bool) :
    flipDelta a * flipDelta b = 1 ∨ flipDelta a * flipDelta b = -1 := by
  cases a <;> cases b <;> norm_num [flipDelta]

/-- Every product of two flip deltas has unit magnitude. -/
theorem abs_flipDelta_mul (a b : Bool) : |flipDelta a * flipDelta b| = 1 := by
  rw [abs_mul, abs_flipDelta, abs_flipDelta, mul_one]

@[simp]
theorem flipOne_apply_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipOne x i i = !x i := by
  simp [flipOne]

@[simp]
theorem flipOne_apply_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hji : j ≠ i) :
    flipOne x i j = x j := by
  simp [flipOne, hji]

@[simp]
theorem flipSet_apply {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n) :
    flipSet x S i = if i ∈ S then !x i else x i := by rfl

/-- Evaluating `flipSet x S` at a member `i ∈ S` flips `x i`. -/
theorem flipSet_apply_mem {n : ℕ} (x : Fin n → Bool) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : flipSet x S i = !x i := by
  simp [flipSet, hi]

/-- Evaluating `flipSet x S` at a non-member `i ∉ S` leaves `x i` unchanged. -/
theorem flipSet_apply_not_mem {n : ℕ} (x : Fin n → Bool) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) : flipSet x S i = x i := by
  simp [flipSet, hi]

/-- A 1-flip on coordinate `i` is the `r`-flip on the singleton `{i}`. -/
@[simp]
theorem flipSet_singleton {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipSet x {i} = flipOne x i := by
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Flipping the empty subset leaves `x` unchanged. -/
@[simp]
theorem flipSet_empty {n : ℕ} (x : Fin n → Bool) : flipSet x ∅ = x := by
  funext j
  simp

/-- Flipping the same subset twice recovers the original vector. -/
@[simp]
theorem flipSet_flipSet {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    flipSet (flipSet x S) S = x := by
  funext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Coordinate difference under a `flipSet` equals `flipDelta (x i)` on `S` and `0` off `S`. -/
theorem bitVal_flipSet_sub {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n) :
    bitVal (flipSet x S i) - bitVal (x i) = if i ∈ S then flipDelta (x i) else 0 := by
  by_cases hi : i ∈ S
  · simp [hi, flipDelta]
  · simp [hi]

/-- Every binary vector `y` is obtained from `x` by flipping the disagreement set. -/
theorem exists_flipSet_eq {n : ℕ} (x y : Fin n → Bool) :
    ∃ S : Finset (Fin n), flipSet x S = y := by
  refine ⟨Finset.univ.filter (fun i ↦ y i ≠ x i), ?_⟩
  funext i
  by_cases h : y i = x i
  · simp [h]
  · have hmem : i ∈ Finset.univ.filter (fun j ↦ y j ≠ x j) := by simp [h]
    rw [flipSet_apply_mem _ hmem]
    cases hx : x i <;> cases hy : y i <;> simp_all

/-! ### QUBO Objective, Derivatives, and Quadratic-Form Identities -/

/-- The QUBO objective function from Equation (1) (Section 1, `paper.tex`):
`f(x) = ∑ i, q_i x_i + (1/2) * ∑ i, ∑ j ≠ i, q_{i,j} x_i x_j`,
where linear weights sit on the diagonal `Q i i` and quadratic weights on `Q i j` (`i ≠ j`). -/
noncomputable def quboObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  (∑ i : Fin n, Q i i * bitVal (x i)) +
    (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Q i j * bitVal (x i) * bitVal (x j)

/-- Strictly ordered index pairs `(i, j)` with `i, j ∈ S` and `i < j`. -/
def orderedPairs {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter (fun p ↦ p.1 < p.2)

/-- First-order discrete derivative `E(x_i)` from Equation (3) (Section 2, `paper.tex`):
`E(x_i) = q_i + ∑_{j < i} q_{j,i} x_j + ∑_{j > i} q_{i,j} x_j`. -/
def quboDeriv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  Q i i + (∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j)) +
    (∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j))

/-- Quadratic interaction sum `∑_{i,j ∈ S, i < j} (x'_i - x_i)(x'_j - x_j) q_{i,j}`
appearing in Equation (7), Lemma 2, and Theorem 1 (Sections 2–3, `paper.tex`). -/
def rFlipQuadTerm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (S : Finset (Fin n)) : ℝ :=
  ∑ p ∈ orderedPairs S, flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2

/-- Pairwise reduced derivative `E'(x_i)` from Equation (9) (Section 2, `paper.tex`):
`E'(x_i) = E(x_i) - q_i - q_{i,j} x_j`. -/
def pairReducedDeriv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (i j : Fin n) : ℝ :=
  quboDeriv Q x i - Q i i - Q i j * bitVal (x j)

/-- General subset reduced derivative `E'_S(x_i) = E(x_i) - q_i - ∑_{j ∈ S \ {i}} q_{i,j} x_j`,
generalizing Equation (9) to arbitrary flip subsets `S`. -/
def setReducedDeriv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  quboDeriv Q x i - Q i i - ∑ j ∈ S.erase i, Q i j * bitVal (x j)

/-- Membership characterization for `orderedPairs S`. -/
theorem mem_orderedPairs_iff {n : ℕ} {S : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ orderedPairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
  simp [orderedPairs, and_assoc]

/-- `orderedPairs ∅` is empty. -/
@[simp]
theorem orderedPairs_empty {n : ℕ} : orderedPairs (∅ : Finset (Fin n)) = ∅ := by
  simp [orderedPairs]

/-- `orderedPairs {i}` is empty. -/
@[simp]
theorem orderedPairs_singleton {n : ℕ} (i : Fin n) : orderedPairs ({i} : Finset (Fin n)) = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_orderedPairs_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, rfl, h⟩
  exact lt_irrefl _ h

/-- The number of strictly ordered pairs `(i, j)` in `S` equals `C(|S|, 2)`
(Section 3, Lemma 2). -/
theorem card_orderedPairs {n : ℕ} (S : Finset (Fin n)) :
    (orderedPairs S).card = Nat.choose S.card 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpart :
        orderedPairs (insert a s) =
          orderedPairs s ∪
            (s.filter (a < ·)).image (fun b ↦ (a, b)) ∪
            (s.filter (· < a)).image (fun b ↦ (b, a)) := by
      ext ⟨u, v⟩
      simp only [mem_orderedPairs_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨hu | hu, hv | hv, huv⟩
        · subst hu; subst hv; exact (lt_irrefl _ huv).elim
        · subst hu; left; right; exact ⟨v, ⟨hv, huv⟩, rfl, rfl⟩
        · subst hv; right; exact ⟨u, ⟨hu, huv⟩, rfl, rfl⟩
        · left; left; exact ⟨hu, hv, huv⟩
      · rintro ((⟨hu, hv, huv⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩) | ⟨b, ⟨hb, hba⟩, rfl, rfl⟩)
        · exact ⟨Or.inr hu, Or.inr hv, huv⟩
        · exact ⟨Or.inl rfl, Or.inr hb, hab⟩
        · exact ⟨Or.inr hb, Or.inl rfl, hba⟩
    have hd1 : Disjoint (orderedPairs s) ((s.filter (a < ·)).image (fun b ↦ (a, b))) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ huv hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨b, _, hEq⟩
      cases hEq
      exact ha (mem_orderedPairs_iff.mp huv).1
    have hd2 :
        Disjoint (orderedPairs s ∪ (s.filter (a < ·)).image (fun b ↦ (a, b)))
          ((s.filter (· < a)).image (fun b ↦ (b, a))) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ huv hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨b, hb_mem, hEq⟩
      have hba : b < a := (Finset.mem_filter.mp hb_mem).2
      cases hEq
      rcases Finset.mem_union.mp huv with h1 | h2
      · exact ha (mem_orderedPairs_iff.mp h1).2.1
      · rw [Finset.mem_image] at h2
        rcases h2 with ⟨c, _, hcEq⟩
        cases hcEq
        exact lt_irrefl a hba
    have hcard_lt_gt : (s.filter (a < ·)).card + (s.filter (· < a)).card = s.card := by
      have hdisj : Disjoint (s.filter (a < ·)) (s.filter (· < a)) := by
        rw [Finset.disjoint_left]
        intro b h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : s.filter (a < ·) ∪ s.filter (· < a) = s := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hb
          rcases hb with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
        · intro hb
          have hne : b ≠ a := fun hba ↦ ha (hba ▸ hb)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨hb, hlt⟩
          · exact Or.inl ⟨hb, hgt⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ih,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      add_assoc, hcard_lt_gt, Finset.card_insert_of_notMem ha, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- Summing over `orderedPairs S` as an iterated sum `∑ i ∈ S, ∑ j ∈ S, i < j`. -/
theorem sum_orderedPairs_eq_sum_filter_gt {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    (∑ p ∈ orderedPairs S, g p.1 p.2) = ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), g i j := by
  rw [orderedPairs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

/-- Summing over `orderedPairs S` as an iterated sum `∑ j ∈ S, ∑ i ∈ S, i < j`. -/
theorem sum_orderedPairs_eq_sum_filter_lt {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    (∑ p ∈ orderedPairs S, g p.1 p.2) = ∑ j ∈ S, ∑ i ∈ S.filter (· < j), g i j := by
  rw [orderedPairs, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_filter]

/-- Summing any `g : Fin n → Fin n → ℝ` over distinct ordered pairs in `S` equals summing
`g i j + g j i` over strictly ordered pairs `i < j`. -/
theorem sum_erase_eq_sum_orderedPairs_add_swap {n : ℕ} (S : Finset (Fin n))
    (g : Fin n → Fin n → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, g i j) = ∑ p ∈ orderedPairs S, (g p.1 p.2 + g p.2 p.1) := by
  have hprod :
      (∑ i ∈ S, ∑ j ∈ S.erase i, g i j) =
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2), g p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨hji, hj⟩ ↦ ⟨hj, hji.symm⟩, fun ⟨hj, hij⟩ ↦ ⟨hij.symm, hj⟩⟩
  have hsplit :
      (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) =
        orderedPairs S ∪ (S ×ˢ S).filter (fun p ↦ p.2 < p.1) := by
    ext ⟨u, v⟩
    simp only [orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hu, hv⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hgt⟩)
      · exact ⟨⟨hu, hv⟩, ne_of_lt hlt⟩
      · exact ⟨⟨hu, hv⟩, ne_of_gt hgt⟩
  have hdisj : Disjoint (orderedPairs S) ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap :
      (∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), g p.1 p.2) =
        ∑ p ∈ orderedPairs S, g p.2 p.1 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, orderedPairs, Finset.mem_filter, Finset.mem_product,
        Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _
      rfl
  rw [hprod, hsplit, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib]

/-- For any symmetric function `g : Fin n → Fin n → ℝ`, summing `g` over distinct ordered pairs
equals twice the sum over strictly ordered pairs `i < j`. -/
theorem sum_erase_eq_two_mul_sum_orderedPairs {n : ℕ} (S : Finset (Fin n))
    (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g j i = g i j) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, g i j) = 2 * ∑ p ∈ orderedPairs S, g p.1 p.2 := by
  rw [sum_erase_eq_sum_orderedPairs_add_swap]
  calc
    (∑ p ∈ orderedPairs S, (g p.1 p.2 + g p.2 p.1))
        = ∑ p ∈ orderedPairs S, (2 * g p.1 p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hg p.1 p.2, two_mul]
    _ = 2 * ∑ p ∈ orderedPairs S, g p.1 p.2 := (Finset.mul_sum ..).symm

/-- Explicit expansion of `quboObj` in terms of Equation (1). -/
theorem quboObj_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj Q x =
      (∑ i : Fin n, Q i i * bitVal (x i)) +
        (1 / 2 : ℝ) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Q i j * bitVal (x i) * bitVal (x j) := by rfl

/-- For symmetric `Q`, the QUBO objective equals the linear sum plus the strictly upper-triangular
quadratic sum `∑_{i < j} q_{i,j} x_i x_j`. -/
theorem quboObj_eq_sum_orderedPairs {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) :
    quboObj Q x =
      (∑ i : Fin n, Q i i * bitVal (x i)) +
        ∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
          Q p.1 p.2 * bitVal (x p.1) * bitVal (x p.2) := by
  rw [quboObj_eq]
  have hsym : ∀ i j : Fin n,
      Q j i * bitVal (x j) * bitVal (x i) = Q i j * bitVal (x i) * bitVal (x j) := by
    intro i j
    rw [hQ.apply i j]
    ring
  rw [sum_erase_eq_two_mul_sum_orderedPairs Finset.univ _ hsym]
  ring

/-- The QUBO objective equals the matrix quadratic form `xᵀ Q_half x` where `Q_half` halves
off-diagonal entries (Section 1, Eq. 1). -/
theorem quboObj_eq_halfOffDiag_quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    quboObj Q x =
      dotProduct (bitVec x)
        ((Matrix.of fun i j ↦ if i = j then Q i j else (1 / 2 : ℝ) * Q i j).mulVec (bitVec x)) := by
  rw [quboObj_eq, dotProduct]
  have hmul :
      ∀ i : Fin n,
        bitVec x i *
            ((Matrix.of fun a b ↦ if a = b then Q a b else (1 / 2 : ℝ) * Q a b).mulVec
              (bitVec x) i) =
          Q i i * bitVal (x i) +
            (1 / 2 : ℝ) *
              ∑ j ∈ Finset.univ.erase i, Q i j * bitVal (x i) * bitVal (x j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, bitVec_apply, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have hdiag : bitVal (x i) * (Q i i * bitVal (x i)) = Q i i * bitVal (x i) := by
      calc bitVal (x i) * (Q i i * bitVal (x i))
          = Q i i * (bitVal (x i) * bitVal (x i)) := by ring
        _ = Q i i * bitVal (x i) := by rw [bitVal_mul_self]
    rw [hdiag]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [hij, ite_false]
    ring
  simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For symmetric `Q`, the QUBO objective equals the upper-triangular matrix quadratic form
`xᵀ Q_upper x` (Section 1, Eq. 1). -/
theorem quboObj_eq_upperTriangular_quadForm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) :
    quboObj Q x =
      dotProduct (bitVec x)
        ((Matrix.of fun i j ↦ if i ≤ j then Q i j else 0).mulVec (bitVec x)) := by
  rw [quboObj_eq_sum_orderedPairs hQ, dotProduct]
  have hmul :
      ∀ i : Fin n,
        bitVec x i *
            ((Matrix.of fun a b ↦ if a ≤ b then Q a b else 0).mulVec (bitVec x) i) =
          Q i i * bitVal (x i) +
            ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, bitVec_apply, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [le_refl, ite_true]
    have hdiag : bitVal (x i) * (Q i i * bitVal (x i)) = Q i i * bitVal (x i) := by
      calc bitVal (x i) * (Q i i * bitVal (x i))
          = Q i i * (bitVal (x i) * bitVal (x i)) := by ring
        _ = Q i i * bitVal (x i) := by rw [bitVal_mul_self]
    rw [hdiag]
    congr 1
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ i ≤ j)]
    · refine Finset.sum_congr ?_ fun j hj ↦ ?_
      · ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun ⟨hji, hij⟩ ↦ lt_of_le_of_ne hij hji.symm,
          fun hij ↦ ⟨ne_of_gt hij, le_of_lt hij⟩⟩
      · have hij : i ≤ j := le_of_lt (Finset.mem_filter.mp hj).2
        simp only [hij, ite_true]
        ring
    · intro j _ hnz
      by_contra hle
      exact hnz (by simp [hle])
  simp_rw [hmul, Finset.sum_add_distrib]
  congr 1
  rw [orderedPairs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

/-- Explicit expansion of `quboDeriv` from Equation (3). -/
theorem quboDeriv_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) (i : Fin n) :
    quboDeriv Q x i =
      Q i i + (∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j)) +
        (∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j)) := by rfl

/-- For symmetric `Q`, the discrete derivative `E(x_i)` simplifies to
`q_i + ∑_{j ≠ i} q_{i,j} x_j`. -/
theorem quboDeriv_eq_sum_erase {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (i : Fin n) :
    quboDeriv Q x i = Q i i + ∑ j ∈ Finset.univ.erase i, Q i j * bitVal (x j) := by
  rw [quboDeriv_eq, add_assoc]
  congr 1
  have hlt :
      (∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j)) =
        ∑ j ∈ Finset.univ.filter (· < i), Q i j * bitVal (x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ.apply i j]
  rw [hlt]
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion :
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
  rw [← Finset.sum_union hdisj, hunion]

/-- Explicit expansion of `rFlipQuadTerm`. -/
theorem rFlipQuadTerm_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (S : Finset (Fin n)) :
    rFlipQuadTerm Q x S =
      ∑ p ∈ orderedPairs S, flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2 := by rfl

/-- Explicit expansion of `pairReducedDeriv` from Equation (9). -/
theorem pairReducedDeriv_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (i j : Fin n) :
    pairReducedDeriv Q x i j = quboDeriv Q x i - Q i i - Q i j * bitVal (x j) := by rfl

/-- Explicit expansion of `setReducedDeriv`. -/
theorem setReducedDeriv_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (S : Finset (Fin n)) (i : Fin n) :
    setReducedDeriv Q x S i =
      quboDeriv Q x i - Q i i - ∑ j ∈ S.erase i, Q i j * bitVal (x j) := by rfl

/-- On a 2-element subset `{i, j}` (`i ≠ j`), `setReducedDeriv` reduces to Equation (9)'s
`pairReducedDeriv`. -/
theorem setReducedDeriv_pair_left {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) :
    setReducedDeriv Q x {i, j} i = pairReducedDeriv Q x i j := by
  have herase : ({i, j} : Finset (Fin n)).erase i = {j} := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hki, rfl | rfl⟩
      · exact (hki rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hij.symm, Or.inr rfl⟩
  rw [setReducedDeriv_eq, herase, Finset.sum_singleton, pairReducedDeriv_eq]

/-- Symmetric partner of `setReducedDeriv_pair_left` for the second element `j`. -/
theorem setReducedDeriv_pair_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) :
    setReducedDeriv Q x {i, j} j = pairReducedDeriv Q x j i := by
  rw [Finset.pair_comm]
  exact setReducedDeriv_pair_left Q x hij.symm

/-! ### Local Optimality, Improving Flips, and Threshold Parameters -/

/-- A binary vector `x` is 1-flip locally optimal if no single-coordinate flip increases `f(x)`
(Section 2, Eq. 5). -/
def IsOneFlipLocalOpt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, quboObj Q (flipOne x i) ≤ quboObj Q x

/-- A binary vector `x` is `r`-flip locally optimal if no `r`-element flip increases `f(x)`
(Section 3, `paper.tex`). -/
def IsRFlipLocalOpt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (x : Fin n → Bool) : Prop :=
  ∀ S : Finset (Fin n), S.card = r → quboObj Q (flipSet x S) ≤ quboObj Q x

/-- A binary vector `x` is globally optimal for `quboObj Q` over all `{0, 1}^n`. -/
def IsGlobalOpt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, quboObj Q y ≤ quboObj Q x

/-- A subset `S` is a strictly improving `r`-flip move from `x` if `|S| = r` and
`f(x') - f(x) > 0` (Section 3, Theorem 1 & Proposition 1). -/
def IsImprovingRFlip {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (x : Fin n → Bool)
    (S : Finset (Fin n)) : Prop :=
  S.card = r ∧ quboObj Q x < quboObj Q (flipSet x S)

/-- Characterization of `IsOneFlipLocalOpt`. -/
theorem isOneFlipLocalOpt_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    IsOneFlipLocalOpt Q x ↔ ∀ i : Fin n, quboObj Q (flipOne x i) ≤ quboObj Q x := Iff.rfl

/-- Characterization of `IsRFlipLocalOpt`. -/
theorem isRFlipLocalOpt_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (x : Fin n → Bool) :
    IsRFlipLocalOpt Q r x ↔
      ∀ S : Finset (Fin n), S.card = r → quboObj Q (flipSet x S) ≤ quboObj Q x := Iff.rfl

/-- Characterization of `IsGlobalOpt`. -/
theorem isGlobalOpt_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    IsGlobalOpt Q x ↔ ∀ y : Fin n → Bool, quboObj Q y ≤ quboObj Q x := Iff.rfl

/-- Characterization of `IsImprovingRFlip`. -/
theorem isImprovingRFlip_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (x : Fin n → Bool)
    (S : Finset (Fin n)) :
    IsImprovingRFlip Q r x S ↔ S.card = r ∧ quboObj Q x < quboObj Q (flipSet x S) := Iff.rfl

/-- 1-flip local optimality is equivalent to `r`-flip local optimality with `r = 1`. -/
theorem isOneFlipLocalOpt_iff_isRFlipLocalOpt_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) : IsOneFlipLocalOpt Q x ↔ IsRFlipLocalOpt Q 1 x := by
  constructor
  · intro hx S hS
    rcases Finset.card_eq_one.mp hS with ⟨i, rfl⟩
    rw [flipSet_singleton]
    exact hx i
  · intro hx i
    rw [← flipSet_singleton]
    exact hx {i} (Finset.card_singleton i)

/-- A solution is `r`-flip locally optimal iff no subset `S` is a strictly improving `r`-flip. -/
theorem isRFlipLocalOpt_iff_not_exists_improving {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (x : Fin n → Bool) :
    IsRFlipLocalOpt Q r x ↔ ∀ S : Finset (Fin n), ¬ IsImprovingRFlip Q r x S := by
  constructor
  · intro hx S ⟨hS, hlt⟩
    exact not_lt_of_ge (hx S hS) hlt
  · intro hno S hS
    by_contra hlt
    exact hno S ⟨hS, lt_of_not_ge hlt⟩

/-- A solution is globally optimal iff it is `r`-flip locally optimal for all `r ≤ n`. -/
theorem isGlobalOpt_iff_forall_rFlipLocalOpt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    IsGlobalOpt Q x ↔ ∀ r ≤ n, IsRFlipLocalOpt Q r x := by
  constructor
  · intro hx r _ S _
    exact hx (flipSet x S)
  · intro hx y
    rcases exists_flipSet_eq x y with ⟨S, rfl⟩
    have hcard : S.card ≤ n := by
      simpa using Finset.card_le_univ S
    exact hx S.card hcard S rfl

/-- Maximum absolute matrix entry `φ = max_{i,j ∈ N} |q_{i,j}|` (Section 3, `paper.tex`),
equal to `0` when `n = 0`. -/
noncomputable def maxAbsCoeff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup (fun p : Fin n × Fin n ↦ ‖Q p.1 p.2‖₊) : ℝ≥0) : ℝ)

/-- The `r`-flip threshold `M = φ * C(r, 2)` (Section 3, `paper.tex`). -/
noncomputable def rFlipThreshold {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  maxAbsCoeff Q * (Nat.choose r 2 : ℝ)

/-- Nonnegativity of `maxAbsCoeff Q`. -/
theorem maxAbsCoeff_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ maxAbsCoeff Q :=
  NNReal.coe_nonneg _

/-- Every entry satisfies `|Q i j| ≤ maxAbsCoeff Q`. -/
theorem abs_entry_le_maxAbsCoeff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |Q i j| ≤ maxAbsCoeff Q := by
  have hle : ‖Q i j‖₊ ≤ Finset.univ.sup (fun p : Fin n × Fin n ↦ ‖Q p.1 p.2‖₊) :=
    Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖Q p.1 p.2‖₊) (Finset.mem_univ (i, j))
  have hcoe : (‖Q i j‖₊ : ℝ) ≤ maxAbsCoeff Q := by
    exact_mod_cast hle
  simpa [Real.norm_eq_abs] using hcoe

/-- Upper bound criterion for `maxAbsCoeff Q`. -/
theorem maxAbsCoeff_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i j : Fin n, |Q i j| ≤ c) : maxAbsCoeff Q ≤ c := by
  have hsup :
      Finset.univ.sup (fun p : Fin n × Fin n ↦ ‖Q p.1 p.2‖₊) ≤ ⟨c, hc⟩ := by
    refine Finset.sup_le fun p _ ↦ ?_
    change (‖Q p.1 p.2‖₊ : ℝ) ≤ c
    simpa [Real.norm_eq_abs] using hbound p.1 p.2
  exact_mod_cast hsup

/-- When `0 < n`, `maxAbsCoeff Q` is attained by some entry `(i, j)`. -/
theorem exists_abs_entry_eq_maxAbsCoeff {n : ℕ} (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i j : Fin n, |Q i j| = maxAbsCoeff Q := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _, hmax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun p : Fin n × Fin n ↦ ‖Q p.1 p.2‖₊)
  refine ⟨i, j, ?_⟩
  have hcoe : (‖Q i j‖₊ : ℝ) = maxAbsCoeff Q := by
    simpa [maxAbsCoeff] using congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hmax.symm
  simpa [Real.norm_eq_abs] using hcoe

/-- Explicit formula for `rFlipThreshold`. -/
theorem rFlipThreshold_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rFlipThreshold Q r = maxAbsCoeff Q * (Nat.choose r 2 : ℝ) := by rfl

/-- Nonnegativity of `rFlipThreshold Q r`. -/
theorem rFlipThreshold_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    0 ≤ rFlipThreshold Q r :=
  mul_nonneg (maxAbsCoeff_nonneg Q) (Nat.cast_nonneg _)

/-- For `r ≤ 1`, the threshold `M = φ * C(r, 2)` vanishes. -/
theorem rFlipThreshold_eq_zero_of_le_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {r : ℕ}
    (hr : r ≤ 1) : rFlipThreshold Q r = 0 := by
  have hchoose : Nat.choose r 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [rFlipThreshold_eq, hchoose]

/-! ### Strategy 1 and Strategy 2 Candidate Sets -/

/-- Canonical sorting permutation `π` ordering `|E(x_{π(0)})| ≤ … ≤ |E(x_{π(n-1)})|`
(Section 3, Eq. 18). -/
noncomputable def derivSortPerm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    Equiv.Perm (Fin n) :=
  Tuple.sort (fun i ↦ |quboDeriv Q x i|)

/-- The canonical permutation `derivSortPerm` orders `|E(x_i)|` in non-decreasing order
(Section 3, Eq. 18). -/
theorem monotone_abs_deriv_comp_derivSortPerm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    Monotone (fun i ↦ |quboDeriv Q x (derivSortPerm Q x i)|) :=
  Tuple.monotone_sort (fun i ↦ |quboDeriv Q x i|)

/-- Prefix sum `∑_{i < k} |E(x_{π(i)})|` used in Strategy 1 (Section 3, Eq. 19). -/
def prefixAbsDerivSum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), |quboDeriv Q x (π i)|

/-- Largest prefix length `K ≤ n` satisfying `∑_{i < K} |E(x_{π(i)})| < M`
(Section 3, Eq. 19), defaulting to `0` when no positive prefix satisfies `< M`. -/
noncomputable def strategy1Cutoff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (r : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
    (fun k ↦ prefixAbsDerivSum Q x π k < rFlipThreshold Q r)).sup id

/-- Prefix candidate set `{π(0), …, π(m - 1)}` of size `min m n` (Section 3, Eq. 21). -/
def prefixCandidateSet {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).image π

/-- Strategy 1 candidate set `D(n) = {π(0), …, π(K - 1)}` (Section 3, Eq. 20). -/
noncomputable def strategy1Set {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  prefixCandidateSet π (strategy1Cutoff Q x π r)

/-- Strategy 2 candidate set `D(1) = {i : |E(x_i)| < M}` (Section 3, Eq. 22). -/
noncomputable def strategy2Set {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ |quboDeriv Q x i| < rFlipThreshold Q r)

/-- Explicit formula for `prefixAbsDerivSum`. -/
theorem prefixAbsDerivSum_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : ℕ) :
    prefixAbsDerivSum Q x π k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), |quboDeriv Q x (π i)| := by rfl

@[simp]
theorem prefixAbsDerivSum_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) : prefixAbsDerivSum Q x π 0 = 0 := by
  simp [prefixAbsDerivSum]

/-- `prefixAbsDerivSum` is monotone in the prefix length `k`. -/
theorem prefixAbsDerivSum_mono {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixAbsDerivSum Q x π k₁ ≤ prefixAbsDerivSum Q x π k₂ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi hk

/-- `strategy1Cutoff` is always at most `n`. -/
theorem strategy1Cutoff_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (r : ℕ) : strategy1Cutoff Q x π r ≤ n := by
  refine Finset.sup_le fun k hk ↦ ?_
  have hmem := (Finset.mem_filter.mp hk).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)

/-- Every `k ≤ n` satisfying Equation (19) is bounded above by `strategy1Cutoff`. -/
theorem le_strategy1Cutoff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (r : ℕ) {k : ℕ} (hkn : k ≤ n)
    (hk : prefixAbsDerivSum Q x π k < rFlipThreshold Q r) :
    k ≤ strategy1Cutoff Q x π r := by
  have hmem :
      k ∈ (Finset.range (n + 1)).filter
        (fun m ↦ prefixAbsDerivSum Q x π m < rFlipThreshold Q r) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hkn, hk⟩
  exact Finset.le_sup (f := id) hmem

/-- When `0 < M`, the cutoff `K = strategy1Cutoff Q x π r` itself satisfies Equation (19). -/
theorem prefixAbsDerivSum_strategy1Cutoff_lt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : ℕ) (hM : 0 < rFlipThreshold Q r) :
    prefixAbsDerivSum Q x π (strategy1Cutoff Q x π r) < rFlipThreshold Q r := by
  let s :=
    (Finset.range (n + 1)).filter (fun m ↦ prefixAbsDerivSum Q x π m < rFlipThreshold Q r)
  have hne : s.Nonempty := by
    refine ⟨0, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos n, by simpa using hM⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup s hne id
  have hEq : strategy1Cutoff Q x π r = k := hmax
  rw [hEq]
  exact (Finset.mem_filter.mp hk).2

/-- When `strategy1Cutoff Q x π r > 0`, the cutoff satisfies Equation (19) (no extra `0 < M`
assumption required). -/
theorem prefixAbsDerivSum_strategy1Cutoff_lt_of_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : ℕ)
    (hK : 0 < strategy1Cutoff Q x π r) :
    prefixAbsDerivSum Q x π (strategy1Cutoff Q x π r) < rFlipThreshold Q r := by
  let s :=
    (Finset.range (n + 1)).filter (fun m ↦ prefixAbsDerivSum Q x π m < rFlipThreshold Q r)
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : strategy1Cutoff Q x π r = 0 := by
      change s.sup id = 0
      simp [hemp]
    omega
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup s hne id
  have hEq : strategy1Cutoff Q x π r = k := hmax
  rw [hEq]
  exact (Finset.mem_filter.mp hk).2

/-- Membership characterization of `prefixCandidateSet`. -/
theorem mem_prefixCandidateSet_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) (j : Fin n) :
    j ∈ prefixCandidateSet π m ↔ ((π.symm j : Fin n) : ℕ) < m := by
  rw [prefixCandidateSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simpa using hi
  · intro hlt
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp [hlt]

/-- The sum of `|E(x_i)|` over `strategy1Set` equals `prefixAbsDerivSum` at `strategy1Cutoff`. -/
theorem sum_abs_deriv_strategy1Set {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (r : ℕ) :
    (∑ i ∈ strategy1Set Q x π r, |quboDeriv Q x i|) =
      prefixAbsDerivSum Q x π (strategy1Cutoff Q x π r) := by
  rw [strategy1Set, prefixCandidateSet, Finset.sum_image (fun _ _ _ _ h ↦ π.injective h),
    prefixAbsDerivSum]

/-- Membership characterization of `strategy1Set`. -/
theorem mem_strategy1Set_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (r : ℕ) (j : Fin n) :
    j ∈ strategy1Set Q x π r ↔ ((π.symm j : Fin n) : ℕ) < strategy1Cutoff Q x π r :=
  mem_prefixCandidateSet_iff π (strategy1Cutoff Q x π r) j

/-- Membership characterization of `strategy2Set` (`D(1) = {i : |E(x_i)| < M}`, Eq. 22). -/
theorem mem_strategy2Set_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (r : ℕ) (i : Fin n) :
    i ∈ strategy2Set Q x r ↔ |quboDeriv Q x i| < rFlipThreshold Q r := by
  simp [strategy2Set]

end Papers.arxiv_2407_21062

end
