module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2408_13834.OccupationGame

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import TauCeti.Data.Nat.BitIndices

/-!
# Multi-Pile Subtraction and Nim as Occupation Games

This module formalizes Examples 1.3, 1.4, 1.5, and 1.6 of Chunlei Liu, *"An NP-hard generalization
of Nim"* (`arXiv:2408.13834v1`):

1. **Iterated bitwise XOR sums and binary product identities**:
   - `Papers.arxiv_2408_13834.finXorSum`: the Nim-sum $\bigoplus_{i=1}^n f(i)$ of a finite
     family $f : \mathrm{Fin}\, n \to \mathbb{N}$, with single-component update law
     `finXorSum_update`, strict decrease existence `exists_xor_finXorSum_lt`, and binary
     bit-expansion product identity `prod_one_xor_finXorSum_eq`.
2. **Multi-pile Subtraction (Examples 1.3 and 1.5)**:
   - `Papers.arxiv_2408_13834.subtractionGame`: the $n$-pile Subtraction occupation game where
     $S$ is the set of all subsets of $X$ and $O = \bigcup_{i=1}^n S_i$ consists of all
     $1$-subsets and $2$-subsets of pairwise disjoint piles $X_i$ (Example 1.3).
   - `Papers.arxiv_2408_13834.truth_subtractionGame_eq_zero_iff_finXorSum` and
     `Papers.arxiv_2408_13834.truth_subtractionGame_xor_one_eq_prod`: for $A_i \subseteq X_i$
     with $a_i = |A_i| \bmod 3 = a_{i0} + 2 a_{i1}$ ($a_{i0}, a_{i1} \in \{0, 1\}$),
     $$\mathrm{Truth}\!\left(\bigcup_{i=1}^n A_i\right) \oplus 1
       = \prod_{j=0}^1 \left(1 \oplus \bigoplus_{i=1}^n a_{ij}\right)$$
     (Example 1.5).
3. **Multi-pile Nim (Examples 1.4 and 1.6)**:
   - `Papers.arxiv_2408_13834.nimGame`: the $n$-pile Nim occupation game where $S$ is the set of
     all subsets of $X$ and $O = \bigcup_{i=1}^n S_i$ consists of all nonempty subsets of pairwise
     disjoint piles $X_i$ (Example 1.4).
   - `Papers.arxiv_2408_13834.truth_nimGame_eq_zero_iff_finXorSum` and
     `Papers.arxiv_2408_13834.truth_nimGame_xor_one_eq_prod`: Bouton's theorem and binary product
     formula for $A_i \subseteq X_i$ with $|A_i| = \sum_{j=0}^k a_{ij} 2^j$ ($a_{ij} \in \{0, 1\}$):
     $$\mathrm{Truth}\!\left(\bigcup_{i=1}^n A_i\right) \oplus 1
       = \prod_{j=0}^k \left(1 \oplus \bigoplus_{i=1}^n a_{ij}\right)$$
     (Example 1.6).

## Main declarations

- `Papers.arxiv_2408_13834.finXorSum`
- `Papers.arxiv_2408_13834.prod_one_xor_finXorSum_eq`
- `Papers.arxiv_2408_13834.subtractionPileMoves`
- `Papers.arxiv_2408_13834.subtractionMoves`
- `Papers.arxiv_2408_13834.subtractionGame`
- `Papers.arxiv_2408_13834.truth_subtractionGame_eq_zero_iff_finXorSum`
- `Papers.arxiv_2408_13834.truth_subtractionGame_xor_one_eq_prod`
- `Papers.arxiv_2408_13834.nimPileMoves`
- `Papers.arxiv_2408_13834.nimMoves`
- `Papers.arxiv_2408_13834.nimGame`
- `Papers.arxiv_2408_13834.truth_nimGame_eq_zero_iff_finXorSum`
- `Papers.arxiv_2408_13834.truth_nimGame_xor_one_eq_prod`

## Source correspondence

- `main.tex` (`arXiv:2408.13834v1`):
  - Lines 57–60 (Example 1.3): `subtractionPileMoves`, `subtractionMoves`, `subtractionGame`.
  - Lines 61–65 (Example 1.4): `nimPileMoves`, `nimMoves`, `nimGame`.
  - Lines 77–82 (Example 1.5): `truth_subtractionGame_eq_zero_iff_finXorSum`,
    `truth_subtractionGame_xor_one_eq_prod`.
  - Lines 83–86 (Example 1.6): `truth_nimGame_eq_zero_iff_finXorSum`,
    `truth_nimGame_xor_one_eq_prod`.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2408_13834

open Function Set

/-! ### 1. Iterated XOR sums and bit-expansion product formulas -/

section XorProductFormula

/-- The Nim-sum (iterated bitwise XOR) $\bigoplus_{i=1}^n f(i)$ of a family
$f : \mathrm{Fin}\, n \to \mathbb{N}$. -/
@[expose]
def finXorSum {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  ((List.finRange n).map f).foldr (· ^^^ ·) 0

/-- Definitional unfolding of `finXorSum`. -/
lemma finXorSum_def {n : ℕ} (f : Fin n → ℕ) :
    finXorSum f = ((List.finRange n).map f).foldr (· ^^^ ·) 0 := rfl

/-- `finXorSum` on the empty domain `Fin 0` is `0`. -/
@[simp, grind =]
theorem finXorSum_zero (f : Fin 0 → ℕ) : finXorSum f = 0 := rfl

private lemma list_foldr_xor_update {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (f : α → ℕ) {a : α} (ha : a ∈ l) (v : ℕ) :
    (l.map (Function.update f a v)).foldr (· ^^^ ·) 0 =
      (l.map f).foldr (· ^^^ ·) 0 ^^^ f a ^^^ v := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd_xs⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hmap : xs.map (Function.update f a v) = xs.map f :=
        List.map_congr_left fun y hy ↦
          Function.update_of_ne (fun (h : y = a) ↦ hx (h ▸ hy)) v f
      rw [List.map_cons, Function.update_self, hmap, List.foldr_cons, List.map_cons,
        List.foldr_cons]
      set R := (xs.map f).foldr (· ^^^ ·) 0
      calc
        v ^^^ R = R ^^^ v := Nat.xor_comm v R
        _ = (R ^^^ f a ^^^ f a) ^^^ v := by rw [Nat.xor_xor_cancel_right]
        _ = (f a ^^^ R) ^^^ f a ^^^ v := by rw [Nat.xor_comm R (f a)]
    · have hne : x ≠ a := fun (h : x = a) ↦ hx (h ▸ hmem)
      simp only [List.map_cons, Function.update_of_ne hne, List.foldr_cons, ih hnd_xs hmem]
      rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_assoc]

/-- Updating a single component $i_0$ of $f : \mathrm{Fin}\, n \to \mathbb{N}$ to $v$ transforms
`finXorSum f` to `finXorSum f ^^^ f i₀ ^^^ v`. -/
theorem finXorSum_update {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (v : ℕ) :
    finXorSum (Function.update f i₀ v) = finXorSum f ^^^ f i₀ ^^^ v :=
  list_foldr_xor_update (List.finRange n) (List.nodup_finRange n) f (List.mem_finRange i₀) v

private lemma exists_mem_xor_lt_of_lt_foldr_xor {α : Type*} (l : List α) (f : α → ℕ) :
    ∀ {s : ℕ}, s < (l.map f).foldr (· ^^^ ·) 0 →
      ∃ a ∈ l, f a ^^^ (s ^^^ (l.map f).foldr (· ^^^ ·) 0) < f a := by
  induction l with
  | nil =>
    intro s hs
    exact (Nat.not_lt_zero s hs).elim
  | cons x xs ih =>
    intro s hs
    simp only [List.map_cons, List.foldr_cons] at hs ⊢
    let R := (xs.map f).foldr (· ^^^ ·) 0
    rcases Nat.lt_xor_cases hs with hhead | htail
    · refine ⟨x, List.mem_cons_self, ?_⟩
      have h1 : f x ^^^ (s ^^^ (f x ^^^ R)) = s ^^^ R := by
        rw [← Nat.xor_assoc (f x) s (f x ^^^ R), Nat.xor_comm (f x) s,
          Nat.xor_assoc s (f x) (f x ^^^ R), Nat.xor_xor_cancel_left]
      rwa [h1]
    · obtain ⟨a, ha, hlt⟩ := ih htail
      refine ⟨a, List.mem_cons_of_mem x ha, ?_⟩
      have h2 : (s ^^^ f x) ^^^ R = s ^^^ (f x ^^^ R) := Nat.xor_assoc s (f x) R
      rwa [h2] at hlt

/-- If `finXorSum f ≠ 0`, then there exists an index $i_0 : \mathrm{Fin}\, n$ such that
`f i₀ ^^^ finXorSum f < f i₀`. -/
theorem exists_xor_finXorSum_lt {n : ℕ} {f : Fin n → ℕ} (hne : finXorSum f ≠ 0) :
    ∃ i₀ : Fin n, f i₀ ^^^ finXorSum f < f i₀ := by
  obtain ⟨i₀, _, hlt⟩ := exists_mem_xor_lt_of_lt_foldr_xor (List.finRange n) f
    (Nat.pos_of_ne_zero hne)
  rw [Nat.zero_xor] at hlt
  exact ⟨i₀, hlt⟩

private lemma testBit_foldr_xor_of_zero_or_one {α : Type*} (l : List α) (g : α → ℕ)
    (hg : ∀ a ∈ l, g a = 0 ∨ g a = 1) :
    ((l.map g).foldr (· ^^^ ·) 0 = 0 ∨ (l.map g).foldr (· ^^^ ·) 0 = 1) ∧
      (((l.map g).foldr (· ^^^ ·) 0).testBit 0 = true ↔ (l.map g).foldr (· ^^^ ·) 0 = 1) := by
  induction l with
  | nil =>
    simp
  | cons x xs ih =>
    have hx := hg x List.mem_cons_self
    have hxs := ih fun a ha ↦ hg a (List.mem_cons_of_mem x ha)
    simp only [List.map_cons, List.foldr_cons]
    rcases hx with hx | hx <;> rcases hxs.1 with hr | hr <;> rw [hx, hr] <;> decide

private lemma testBit_finXorSum {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (finXorSum f).testBit j =
      (((List.finRange n).map (fun i ↦ if (f i).testBit j then 1 else 0)).foldr
        (· ^^^ ·) 0).testBit 0 := by
  rw [finXorSum_def]
  induction (List.finRange n) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, Nat.testBit_xor, ih]
    cases (f x).testBit j <;> simp

private lemma sum_range_pow_two_eq_filter {k : ℕ} {b : ℕ → ℕ}
    (hb : ∀ j ≤ k, b j = 0 ∨ b j = 1) :
    (∑ m ∈ Finset.range (k + 1), b m * 2 ^ m) =
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m ↦ b m = 1), 2 ^ m := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rcases hb m (by omega) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma testBit_sum_range_pow_two {k : ℕ} {b : ℕ → ℕ}
    (hb : ∀ j ≤ k, b j = 0 ∨ b j = 1) :
    (∀ j ≤ k, ((∑ m ∈ Finset.range (k + 1), b m * 2 ^ m).testBit j = true ↔ b j = 1)) ∧
      (∑ m ∈ Finset.range (k + 1), b m * 2 ^ m) < 2 ^ (k + 1) := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [sum_range_pow_two_eq_filter hb, Nat.testBit_sum_two_pow]
    simp [Finset.mem_range, Nat.lt_succ_of_le hj]
  · induction k with
    | zero =>
      rcases hb 0 le_rfl with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      have ih' := ih fun j hj ↦ hb j (by omega)
      rw [Finset.sum_range_succ, pow_succ]
      rcases hb (k + 1) le_rfl with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega

/-- Given natural numbers $v_1, \dots, v_n$ with binary expansions
$v_i = \sum_{j=0}^k a_{ij} 2^j$ where $a_{ij} \in \{0, 1\}$, we have:
- `1 ^^^ finXorSum (fun i ↦ a i j) ∈ {0, 1}` for each $j \le k$, and
- the product $\prod_{j=0}^k \left(1 \oplus \bigoplus_{i=1}^n a_{ij}\right)$ equals `1` if
  $\bigoplus_{i=1}^n v_i = 0$ and `0` otherwise. -/
theorem prod_one_xor_finXorSum_eq {n k : ℕ} {v : Fin n → ℕ} {a : Fin n → ℕ → ℕ}
    (ha : ∀ i : Fin n, ∀ j ≤ k, a i j = 0 ∨ a i j = 1)
    (hv : ∀ i : Fin n, v i = ∑ j ∈ Finset.range (k + 1), a i j * 2 ^ j) :
    (∏ j ∈ Finset.range (k + 1), (1 ^^^ finXorSum (fun i ↦ a i j))) =
      if finXorSum v = 0 then 1 else 0 := by
  have hbit_a : ∀ (i : Fin n) {j : ℕ}, j ≤ k →
      (if (v i).testBit j then 1 else 0) = a i j := by
    intro i j hj
    have htb := (testBit_sum_range_pow_two (ha i)).1 j hj
    rw [← hv i] at htb
    rcases ha i j hj with h0 | h1
    · have hfalse : (v i).testBit j = false :=
        Bool.eq_false_iff.mpr fun ht ↦ by have := htb.mp ht; omega
      rw [hfalse, h0]
      rfl
    · have htrue : (v i).testBit j = true := htb.mpr h1
      rw [htrue, h1]
      rfl
  have hlt_v : ∀ i : Fin n, v i < 2 ^ (k + 1) := fun i ↦ by
    rw [hv i]
    exact (testBit_sum_range_pow_two (ha i)).2
  have hlt_xor : finXorSum v < 2 ^ (k + 1) := by
    rw [finXorSum_def]
    have hlist : ∀ l : List (Fin n),
        (l.map v).foldr (· ^^^ ·) 0 < 2 ^ (k + 1) := by
      intro l
      induction l with
      | nil => exact Nat.two_pow_pos (k + 1)
      | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact Nat.xor_lt_two_pow (hlt_v x) ih
    exact hlist (List.finRange n)
  have hfactor : ∀ j ≤ k,
      (1 ^^^ finXorSum (fun i ↦ a i j) = 1 ↔ (finXorSum v).testBit j = false) ∧
        (1 ^^^ finXorSum (fun i ↦ a i j) = 0 ∨ 1 ^^^ finXorSum (fun i ↦ a i j) = 1) := by
    intro j hj
    have hfold := testBit_foldr_xor_of_zero_or_one (List.finRange n) (fun i ↦ a i j)
      (fun i _ ↦ ha i j hj)
    have htb := testBit_finXorSum v j
    have hmap : (List.finRange n).map (fun i ↦ if (v i).testBit j then 1 else 0) =
        (List.finRange n).map (fun i ↦ a i j) :=
      List.map_congr_left fun i _ ↦ hbit_a i hj
    rw [hmap] at htb
    rw [← finXorSum_def (fun i ↦ a i j)] at hfold htb
    rcases hfold.1 with h0 | h1
    · rw [h0] at htb ⊢
      simp [htb]
    · rw [h1] at htb ⊢
      simp [htb]
  split_ifs with hzero
  · apply Finset.prod_eq_one
    intro j hj
    rw [Finset.mem_range] at hj
    refine (hfactor j (by omega)).1.mpr ?_
    rw [hzero, Nat.zero_testBit]
  · have hex : ∃ j ∈ Finset.range (k + 1), (finXorSum v).testBit j = true := by
      by_contra hall
      push Not at hall
      apply hzero
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases hjk : j < k + 1
      · exact Bool.eq_false_iff.mpr (hall j (Finset.mem_range.mpr hjk))
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_xor (Nat.pow_le_pow_right (by decide)
          (by omega)))
    obtain ⟨j₀, hj₀, htb₀⟩ := hex
    rw [Finset.mem_range] at hj₀
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hj₀) ?_
    rcases (hfactor j₀ (by omega)).2 with h0 | h1
    · exact h0
    · have hf := (hfactor j₀ (by omega)).1.mp h1
      rw [htb₀] at hf
      cases hf

end XorProductFormula

/-! ### 2. Multi-pile Subtraction and Nim (Examples 1.3–1.6) -/

section SubtractionAndNim

variable {X : Type*}

/-- Single-pile move family $S_i$ for Subtraction (Example 1.3): the set of $1$-subsets and
$2$-subsets of $X_i$. -/
@[expose]
def subtractionPileMoves (Xi : Finset X) : Set (Finset X) :=
  {σ : Finset X | σ ⊆ Xi ∧ (σ.card = 1 ∨ σ.card = 2)}

/-- Definitional unfolding of `subtractionPileMoves`. -/
lemma subtractionPileMoves_def (Xi : Finset X) :
    subtractionPileMoves Xi = {σ : Finset X | σ ⊆ Xi ∧ (σ.card = 1 ∨ σ.card = 2)} := rfl

/-- Membership characterization for `subtractionPileMoves`. -/
@[simp, grind =]
theorem mem_subtractionPileMoves_iff {Xi σ : Finset X} :
    σ ∈ subtractionPileMoves Xi ↔ σ ⊆ Xi ∧ (σ.card = 1 ∨ σ.card = 2) := .rfl

/-- Total move family $O = \bigcup_{i=1}^n S_i$ for $n$-pile Subtraction (Example 1.3). -/
@[expose]
def subtractionMoves {n : ℕ} (piles : Fin n → Finset X) : Set (Finset X) :=
  ⋃ i : Fin n, subtractionPileMoves (piles i)

/-- Definitional unfolding of `subtractionMoves`. -/
lemma subtractionMoves_def {n : ℕ} (piles : Fin n → Finset X) :
    subtractionMoves piles = ⋃ i : Fin n, subtractionPileMoves (piles i) := rfl

/-- Membership characterization for `subtractionMoves`. -/
@[simp, grind =]
theorem mem_subtractionMoves_iff {n : ℕ} {piles : Fin n → Finset X} {σ : Finset X} :
    σ ∈ subtractionMoves piles ↔
      ∃ i : Fin n, σ ⊆ piles i ∧ (σ.card = 1 ∨ σ.card = 2) := by
  simp [subtractionMoves_def]

/-- **Example 1.3**: The $n$-pile *Subtraction* occupation game $(X, S, O)$ on a family of piles
`piles : Fin n → Finset X`, where $S$ is the set of all subsets of $X$ and $O = \bigcup_{i=1}^n S_i$
consists of all $1$-subsets and $2$-subsets of each $X_i$. -/
def subtractionGame {n : ℕ} (piles : Fin n → Finset X) : OccupationGame X where
  states := Set.univ
  moves := subtractionMoves piles
  nonempty_of_mem_moves := by
    intro σ hσ
    rcases mem_subtractionMoves_iff.mp hσ with ⟨_, _, h1 | h2⟩
    · exact Finset.card_pos.mp (by omega)
    · exact Finset.card_pos.mp (by omega)

/-- Single-pile move family $S_i$ for Nim (Example 1.4): the set of all nonempty subsets of
$X_i$. -/
@[expose]
def nimPileMoves (Xi : Finset X) : Set (Finset X) :=
  {σ : Finset X | σ ⊆ Xi ∧ σ.Nonempty}

/-- Definitional unfolding of `nimPileMoves`. -/
lemma nimPileMoves_def (Xi : Finset X) :
    nimPileMoves Xi = {σ : Finset X | σ ⊆ Xi ∧ σ.Nonempty} := rfl

/-- Membership characterization for `nimPileMoves`. -/
@[simp, grind =]
theorem mem_nimPileMoves_iff {Xi σ : Finset X} :
    σ ∈ nimPileMoves Xi ↔ σ ⊆ Xi ∧ σ.Nonempty := .rfl

/-- Total move family $O = \bigcup_{i=1}^n S_i$ for $n$-pile Nim (Example 1.4). -/
@[expose]
def nimMoves {n : ℕ} (piles : Fin n → Finset X) : Set (Finset X) :=
  ⋃ i : Fin n, nimPileMoves (piles i)

/-- Definitional unfolding of `nimMoves`. -/
lemma nimMoves_def {n : ℕ} (piles : Fin n → Finset X) :
    nimMoves piles = ⋃ i : Fin n, nimPileMoves (piles i) := rfl

/-- Membership characterization for `nimMoves`. -/
@[simp, grind =]
theorem mem_nimMoves_iff {n : ℕ} {piles : Fin n → Finset X} {σ : Finset X} :
    σ ∈ nimMoves piles ↔ ∃ i : Fin n, σ ⊆ piles i ∧ σ.Nonempty := by
  simp [nimMoves_def]

/-- **Example 1.4**: The $n$-pile *Nim* occupation game $(X, S, O)$ on a family of piles
`piles : Fin n → Finset X`, where $S$ is the set of all subsets of $X$ and $O = \bigcup_{i=1}^n S_i$
consists of all nonempty subsets of each $X_i$. -/
def nimGame {n : ℕ} (piles : Fin n → Finset X) : OccupationGame X where
  states := Set.univ
  moves := nimMoves piles
  nonempty_of_mem_moves := by
    intro σ hσ
    rcases mem_nimMoves_iff.mp hσ with ⟨_, _, hne⟩
    exact hne

variable [DecidableEq X]

private lemma biUnion_inter_eq_of_pairwiseDisjoint {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    {A : Fin n → Finset X} (hA : ∀ i, A i ⊆ piles i) (i : Fin n) :
    (Finset.univ.biUnion A) ∩ piles i = A i := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hxj⟩, hxi⟩
    by_cases hji : j = i
    · exact hji ▸ hxj
    · have hd : Disjoint (piles j) (piles i) := hDisj (Set.mem_univ j) (Set.mem_univ i) hji
      exact (Finset.disjoint_left.mp hd (hA j hxj) hxi).elim
  · intro hx
    exact ⟨⟨i, hx⟩, hA i hx⟩

private lemma sdiff_inter_pile_eq {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    (B : Finset X) {i₀ : Fin n} {σ : Finset X} (hσB : σ ⊆ B) (hσP : σ ⊆ piles i₀) :
    (fun i ↦ ((B \ σ) ∩ piles i).card) =
      Function.update (fun i ↦ (B ∩ piles i).card) i₀ ((B ∩ piles i₀).card - σ.card) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self]
    have hsub : σ ⊆ B ∩ piles i := Finset.subset_inter hσB hσP
    have heq : (B \ σ) ∩ piles i = (B ∩ piles i) \ σ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset hsub]
  · rw [Function.update_of_ne hi]
    have hd : Disjoint (piles i₀) (piles i) :=
      hDisj (Set.mem_univ i₀) (Set.mem_univ i) (Ne.symm hi)
    have heq : (B \ σ) ∩ piles i = B ∩ piles i := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      refine ⟨fun ⟨⟨hxB, _⟩, hxP⟩ ↦ ⟨hxB, hxP⟩, fun ⟨hxB, hxP⟩ ↦ ⟨⟨hxB, fun hxσ ↦ ?_⟩, hxP⟩⟩
      exact Finset.disjoint_left.mp hd (hσP hxσ) hxP
    rw [heq]

/-- In $n$-pile Subtraction on pairwise disjoint piles $X_1, \dots, X_n$, a position $B$ satisfies
$\mathrm{Truth}(B) = 0$ if and only if the Nim-sum of the pile cardinalities modulo $3$ vanishes:
$\bigoplus_{i=1}^n (|B \cap X_i| \bmod 3) = 0$. -/
theorem truth_subtractionGame_eq_zero_iff_finXorSum_inter {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    (B : Finset X) :
    (subtractionGame piles).truth B = 0 ↔
      finXorSum (fun i ↦ (B ∩ piles i).card % 3) = 0 := by
  rw [OccupationGame.truth_eq_zero_iff_isPPosition]
  refine Digraph.isPPosition_iff_of_kernel (subtractionGame piles).wellFounded_flip
    (K := fun B ↦ finXorSum (fun i ↦ (B ∩ piles i).card % 3) = 0) ?_ ?_ B
  · rintro B C hK ⟨σ, hσ, rfl⟩
    rcases mem_subtractionMoves_iff.mp hσ.1 with ⟨i₀, hσP, hcard⟩
    have hsub : σ ⊆ B ∩ piles i₀ := Finset.subset_inter hσ.2.1 hσP
    have hle : σ.card ≤ (B ∩ piles i₀).card := Finset.card_le_card hsub
    have hupd : (fun i ↦ ((B \ σ) ∩ piles i).card % 3) =
        Function.update (fun i ↦ (B ∩ piles i).card % 3) i₀
          (((B ∩ piles i₀).card - σ.card) % 3) := by
      funext i
      have hfun := congrFun (sdiff_inter_pile_eq hDisj B hσ.2.1 hσP) i
      rw [hfun]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    rw [hupd, finXorSum_update, hK, Nat.zero_xor]
    intro hxor
    have hmod_eq : (B ∩ piles i₀).card % 3 = ((B ∩ piles i₀).card - σ.card) % 3 := by
      simpa using congrArg (· ^^^ ((B ∩ piles i₀).card - σ.card) % 3) hxor
    rcases hcard with h1 | h2 <;> omega
  · intro B hK
    obtain ⟨i₀, hlt⟩ := exists_xor_finXorSum_lt hK
    set r := (B ∩ piles i₀).card % 3
    set r' := r ^^^ finXorSum (fun i ↦ (B ∩ piles i).card % 3)
    have hr_le : r ≤ 2 := by omega
    have hu_bounds : r - r' = 1 ∨ r - r' = 2 := by omega
    have hu_le : r - r' ≤ (B ∩ piles i₀).card := by omega
    obtain ⟨σ, hσSub, hσCard⟩ := Finset.exists_subset_card_eq hu_le
    have hσB : σ ⊆ B := hσSub.trans Finset.inter_subset_left
    have hσP : σ ⊆ piles i₀ := hσSub.trans Finset.inter_subset_right
    have hσAdm : σ ∈ (subtractionGame piles).admissible B :=
      ⟨mem_subtractionMoves_iff.mpr ⟨i₀, hσP, hσCard ▸ hu_bounds⟩, hσB, Set.mem_univ _⟩
    refine ⟨B \ σ, ⟨σ, hσAdm, rfl⟩, ?_⟩
    have hupd : (fun i ↦ ((B \ σ) ∩ piles i).card % 3) =
        Function.update (fun i ↦ (B ∩ piles i).card % 3) i₀
          (((B ∩ piles i₀).card - σ.card) % 3) := by
      funext i
      have hfun := congrFun (sdiff_inter_pile_eq hDisj B hσB hσP) i
      rw [hfun]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hmod : ((B ∩ piles i₀).card - σ.card) % 3 = r' := by
      rw [hσCard]
      omega
    rw [hupd, hmod, finXorSum_update]
    change finXorSum (fun i ↦ (B ∩ piles i).card % 3) ^^^ r ^^^ r' = 0
    dsimp only [r']
    rw [Nat.xor_comm r (finXorSum _), Nat.xor_self]

/-- In $n$-pile Subtraction on pairwise disjoint piles $X_1, \dots, X_n$, for any sub-piles
$A_i \subseteq X_i$, $\mathrm{Truth}(\bigcup_{i=1}^n A_i) = 0$ if and only if
$\bigoplus_{i=1}^n (|A_i| \bmod 3) = 0$. -/
theorem truth_subtractionGame_eq_zero_iff_finXorSum {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    {A : Fin n → Finset X} (hA : ∀ i, A i ⊆ piles i) :
    (subtractionGame piles).truth (Finset.univ.biUnion A) = 0 ↔
      finXorSum (fun i ↦ (A i).card % 3) = 0 := by
  rw [truth_subtractionGame_eq_zero_iff_finXorSum_inter hDisj]
  simp_rw [biUnion_inter_eq_of_pairwiseDisjoint hDisj hA]

/-- **Example 1.5**: Let $(X, S, O)$ be $n$-pile Subtraction on pairwise disjoint piles
$X_1, \dots, X_n$. For each $i$, let $A_i \subseteq X_i$, let $a_i = |A_i| \bmod 3 \in \{0, 1, 2\}$,
and write $a_i = a_{i0} + 2 a_{i1}$ with $a_{i0}, a_{i1} \in \{0, 1\}$. Then
$$\mathrm{Truth}\!\left(\bigcup_{i=1}^n A_i\right) \oplus 1
  = \prod_{j=0}^1 \left(1 \oplus \bigoplus_{i=1}^n a_{ij}\right).$$ -/
theorem truth_subtractionGame_xor_one_eq_prod {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    {A : Fin n → Finset X} (hA : ∀ i, A i ⊆ piles i)
    {a : Fin n → ℕ → ℕ} (ha : ∀ i : Fin n, ∀ j ≤ 1, a i j = 0 ∨ a i j = 1)
    (hmod : ∀ i : Fin n, (A i).card % 3 = a i 0 + a i 1 * 2) :
    ((subtractionGame piles).truth (Finset.univ.biUnion A) ^^^ 1) =
      ∏ j ∈ Finset.range 2, (1 ^^^ finXorSum (fun i ↦ a i j)) := by
  have hv : ∀ i : Fin n, (A i).card % 3 = ∑ j ∈ Finset.range (1 + 1), a i j * 2 ^ j := by
    intro i
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hmod i]
  rw [prod_one_xor_finXorSum_eq ha hv]
  have hiff := truth_subtractionGame_eq_zero_iff_finXorSum hDisj hA
  rcases (subtractionGame piles).truth_eq_zero_or_one (Finset.univ.biUnion A) with h0 | h1
  · rw [ite_eq_left (hiff.mp h0), h0]
    rfl
  · have hne : finXorSum (fun i ↦ (A i).card % 3) ≠ 0 := fun hz ↦ by
      have := hiff.mpr hz; omega
    rw [ite_eq_right hne, h1]
    rfl

/-- **Bouton's Criterion for $n$-Pile Nim**: On pairwise disjoint piles $X_1, \dots, X_n$, a
position $B$ in `nimGame piles` satisfies $\mathrm{Truth}(B) = 0$ if and only if
$\bigoplus_{i=1}^n |B \cap X_i| = 0$. -/
theorem truth_nimGame_eq_zero_iff_finXorSum_inter {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    (B : Finset X) :
    (nimGame piles).truth B = 0 ↔ finXorSum (fun i ↦ (B ∩ piles i).card) = 0 := by
  rw [OccupationGame.truth_eq_zero_iff_isPPosition]
  refine Digraph.isPPosition_iff_of_kernel (nimGame piles).wellFounded_flip
    (K := fun B ↦ finXorSum (fun i ↦ (B ∩ piles i).card) = 0) ?_ ?_ B
  · rintro B C hK ⟨σ, hσ, rfl⟩
    rcases mem_nimMoves_iff.mp hσ.1 with ⟨i₀, hσP, hne⟩
    have hsub : σ ⊆ B ∩ piles i₀ := Finset.subset_inter hσ.2.1 hσP
    have hle : σ.card ≤ (B ∩ piles i₀).card := Finset.card_le_card hsub
    have hpos : 0 < σ.card := Finset.Nonempty.card_pos hne
    rw [sdiff_inter_pile_eq hDisj B hσ.2.1 hσP, finXorSum_update, hK, Nat.zero_xor]
    intro hxor
    have heq : (B ∩ piles i₀).card = (B ∩ piles i₀).card - σ.card := by
      simpa using congrArg (· ^^^ ((B ∩ piles i₀).card - σ.card)) hxor
    omega
  · intro B hK
    obtain ⟨i₀, hlt⟩ := exists_xor_finXorSum_lt hK
    set m := (B ∩ piles i₀).card
    set m' := m ^^^ finXorSum (fun i ↦ (B ∩ piles i).card)
    have hu_le : m - m' ≤ m := Nat.sub_le m m'
    have hu_pos : 0 < m - m' := Nat.sub_pos_of_lt hlt
    obtain ⟨σ, hσSub, hσCard⟩ := Finset.exists_subset_card_eq hu_le
    have hσB : σ ⊆ B := hσSub.trans Finset.inter_subset_left
    have hσP : σ ⊆ piles i₀ := hσSub.trans Finset.inter_subset_right
    have hσNe : σ.Nonempty := Finset.card_pos.mp (hσCard ▸ hu_pos)
    have hσAdm : σ ∈ (nimGame piles).admissible B :=
      ⟨mem_nimMoves_iff.mpr ⟨i₀, hσP, hσNe⟩, hσB, Set.mem_univ _⟩
    refine ⟨B \ σ, ⟨σ, hσAdm, rfl⟩, ?_⟩
    rw [sdiff_inter_pile_eq hDisj B hσB hσP, hσCard,
      show m - (m - m') = m' by omega, finXorSum_update]
    change finXorSum (fun i ↦ (B ∩ piles i).card) ^^^ m ^^^ m' = 0
    dsimp only [m']
    rw [Nat.xor_comm m (finXorSum _), Nat.xor_self]

/-- In $n$-pile Nim on pairwise disjoint piles $X_1, \dots, X_n$, for any sub-piles
$A_i \subseteq X_i$, $\mathrm{Truth}(\bigcup_{i=1}^n A_i) = 0$ if and only if
$\bigoplus_{i=1}^n |A_i| = 0$. -/
theorem truth_nimGame_eq_zero_iff_finXorSum {n : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    {A : Fin n → Finset X} (hA : ∀ i, A i ⊆ piles i) :
    (nimGame piles).truth (Finset.univ.biUnion A) = 0 ↔
      finXorSum (fun i ↦ (A i).card) = 0 := by
  rw [truth_nimGame_eq_zero_iff_finXorSum_inter hDisj]
  simp_rw [biUnion_inter_eq_of_pairwiseDisjoint hDisj hA]

/-- **Example 1.6 (Bouton's Formula for $n$-Pile Nim)**: Let $(X, S, O)$ be $n$-pile Nim on pairwise
disjoint piles $X_1, \dots, X_n$. For each $i$, let $A_i \subseteq X_i$ with binary expansion
$|A_i| = \sum_{j=0}^k a_{ij} 2^j$ where $a_{ij} \in \{0, 1\}$. Then
$$\mathrm{Truth}\!\left(\bigcup_{i=1}^n A_i\right) \oplus 1
  = \prod_{j=0}^k \left(1 \oplus \bigoplus_{i=1}^n a_{ij}\right).$$ -/
theorem truth_nimGame_xor_one_eq_prod {n k : ℕ} {piles : Fin n → Finset X}
    (hDisj : (Set.univ : Set (Fin n)).PairwiseDisjoint piles)
    {A : Fin n → Finset X} (hA : ∀ i, A i ⊆ piles i)
    {a : Fin n → ℕ → ℕ} (ha : ∀ i : Fin n, ∀ j ≤ k, a i j = 0 ∨ a i j = 1)
    (hcard : ∀ i : Fin n, (A i).card = ∑ j ∈ Finset.range (k + 1), a i j * 2 ^ j) :
    ((nimGame piles).truth (Finset.univ.biUnion A) ^^^ 1) =
      ∏ j ∈ Finset.range (k + 1), (1 ^^^ finXorSum (fun i ↦ a i j)) := by
  rw [prod_one_xor_finXorSum_eq ha hcard]
  have hiff := truth_nimGame_eq_zero_iff_finXorSum hDisj hA
  rcases (nimGame piles).truth_eq_zero_or_one (Finset.univ.biUnion A) with h0 | h1
  · rw [ite_eq_left (hiff.mp h0), h0]
    rfl
  · have hne : finXorSum (fun i ↦ (A i).card) ≠ 0 := fun hz ↦ by
      have := hiff.mpr hz; omega
    rw [ite_eq_right hne, h1]
    rfl

end SubtractionAndNim

end Papers.arxiv_2408_13834
