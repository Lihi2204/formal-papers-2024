module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Jonathan Jedwab, Laura
   Johnson, "Additive triples in groups of odd prime order", arXiv:2405.04638,
   https://arxiv.org/abs/2405.04638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive Triples and Extremal Bounds: Core Definitions

Core definitions and algebraic properties for Sophie Huczynska, Jonathan Jedwab, and Laura Johnson,
*Additive triples in groups of odd prime order* (`arXiv:2405.04638`).

## Main declarations

- `Papers.arxiv_2405_04638.addTriples`, `Papers.arxiv_2405_04638.addTripleCount`,
  `Papers.arxiv_2405_04638.schurTripleCount`: finite sets and counts of additive triples
  `(a, b, a + b) ∈ A × B × C` and Schur triples `(a, b, a + b) ∈ A^3`.
- `Papers.arxiv_2405_04638.zmodInterval`: modular intervals `{k, k + 1, ..., k + s - 1}` in
  `ZMod p`.
- `Papers.arxiv_2405_04638.hmyLower`, `Papers.arxiv_2405_04638.hmyUpper`: the Huczynska–Mullen–
  Yucas bounds `f_s` and `g_s` for Schur triples.
- `Papers.arxiv_2405_04638.tripleLower`, `Papers.arxiv_2405_04638.tripleUpper`: the piecewise
  extremal bounds `f(s, t)` and `g(s, t)` for `r(A, B, B)`.
- `Papers.arxiv_2405_04638.tripleLower_diag`, `Papers.arxiv_2405_04638.tripleUpper_diag`: the
  identities `f(s, s) = f_s` and `g(s, s) = g_s`.

## Source correspondence

Corresponds to `HucyznskaJedwabJohnson.tex`:
- Section 1 (`r(A)`, `r(A, B, B)`): `addTriples`, `addTripleCount`, `schurTripleCount`
- Section 1 (`thm:hmy` bounds `f_s`, `g_s`): `hmyLower`, `hmyUpper`
- Section 1 (`eqn:f`, `eqn:g`): `tripleLower`, `tripleUpper`, `tripleLower_cast_eq_floor`,
  `tripleUpper_cast_eq_ceil`
- Section 1 (diagonal identities, lines 186–206): `tripleLower_diag`, `tripleUpper_diag`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04638

open Finset
open scoped Pointwise

section AdditiveTriples

variable {G : Type*} [Add G] [DecidableEq G]

/-- The finite set of additive triples `(a, b, a + b)` belonging to `A × B × C` in an additive
type `G`. -/
def addTriples (A B C : Finset G) : Finset (G × G × G) :=
  (A ×ˢ B ×ˢ C).filter fun t ↦ t.1 + t.2.1 = t.2.2

lemma addTriples_def (A B C : Finset G) :
    addTriples A B C = (A ×ˢ B ×ˢ C).filter fun t ↦ t.1 + t.2.1 = t.2.2 := by
  rfl

@[simp]
lemma mem_addTriples_iff {A B C : Finset G} {t : G × G × G} :
    t ∈ addTriples A B C ↔ t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C ∧ t.1 + t.2.1 = t.2.2 := by
  simp [addTriples, and_assoc]

/-- The number `r(A, B, C)` of additive triples `(a, b, a + b) ∈ A × B × C`. -/
def addTripleCount (A B C : Finset G) : ℕ :=
  #(addTriples A B C)

lemma addTripleCount_def (A B C : Finset G) :
    addTripleCount A B C = #(addTriples A B C) := by
  rfl

/-- `r(A, B, C)` equals the number of pairs `(a, b) ∈ A × B` whose sum `a + b` lies in `C`. -/
lemma addTripleCount_eq_card_filter (A B C : Finset G) :
    addTripleCount A B C = #((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 ∈ C) := by
  rw [addTripleCount_def]
  refine Finset.card_nbij' (fun t ↦ (t.1, t.2.1)) (fun ab ↦ (ab.1, ab.2, ab.1 + ab.2)) ?_ ?_
    ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, mem_addTriples_iff] at ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2.2 ▸ ht.2.2.1⟩
  · intro ab hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_coe, mem_addTriples_iff]
    exact ⟨hab.1.1, hab.1.2, hab.2, rfl⟩
  · intro t ht
    rw [Finset.mem_coe, mem_addTriples_iff] at ht
    ext <;> simp [ht.2.2.2]
  · intro _ _
    rfl

/-- The number `r(A) = r(A, A, A)` of Schur triples `(a, b, a + b) ∈ A^3`. -/
def schurTripleCount (A : Finset G) : ℕ :=
  addTripleCount A A A

lemma schurTripleCount_def (A : Finset G) :
    schurTripleCount A = addTripleCount A A A := by
  rfl

@[simp]
lemma addTripleCount_empty_left (B C : Finset G) : addTripleCount ∅ B C = 0 := by
  simp [addTripleCount_eq_card_filter]

@[simp]
lemma addTripleCount_empty_mid (A C : Finset G) : addTripleCount A ∅ C = 0 := by
  simp [addTripleCount_eq_card_filter]

@[simp]
lemma addTripleCount_empty_right (A B : Finset G) : addTripleCount A B ∅ = 0 := by
  simp [addTripleCount_eq_card_filter]

lemma addTripleCount_union_right {A B C₁ C₂ : Finset G} (h : Disjoint C₁ C₂) :
    addTripleCount A B (C₁ ∪ C₂) = addTripleCount A B C₁ + addTripleCount A B C₂ := by
  simp only [addTripleCount_eq_card_filter]
  have hdisj : Disjoint ((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 ∈ C₁)
      ((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 ∈ C₂) := by
    rw [Finset.disjoint_left]
    intro ab h₁ h₂
    exact (Finset.disjoint_left.mp h) (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext ab
  simp only [Finset.mem_filter, Finset.mem_union, and_or_left]

lemma addTripleCount_union_mid {A B₁ B₂ C : Finset G} (h : Disjoint B₁ B₂) :
    addTripleCount A (B₁ ∪ B₂) C = addTripleCount A B₁ C + addTripleCount A B₂ C := by
  simp only [addTripleCount_eq_card_filter, Finset.product_union, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inr h)))

lemma addTripleCount_union_left {A₁ A₂ B C : Finset G} (h : Disjoint A₁ A₂) :
    addTripleCount (A₁ ∪ A₂) B C = addTripleCount A₁ B C + addTripleCount A₂ B C := by
  simp only [addTripleCount_eq_card_filter, Finset.union_product, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl h)))

lemma addTripleCount_univ_right [Fintype G] (A B : Finset G) :
    addTripleCount A B Finset.univ = #A * #B := by
  simp [addTripleCount_eq_card_filter]

end AdditiveTriples

section AdditiveTriplesGroup

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- In an additive group `G`, `r(A, B, C)` is the sum of `A.addConvolution B c` over `c ∈ C`. -/
lemma addTripleCount_eq_sum_addConvolution (A B C : Finset G) :
    addTripleCount A B C = ∑ c ∈ C, A.addConvolution B c := by
  rw [addTripleCount_eq_card_filter,
    ← Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) C (fun ab ↦ ab.1 + ab.2)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Finset.card_add_eq A B c

lemma addTripleCount_eq_card_right_of_univ_mid [Fintype G] (A C : Finset G) :
    addTripleCount A Finset.univ C = #A * #C := by
  rw [addTripleCount_eq_sum_addConvolution]
  simp [Finset.addConvolution_univ, mul_comm]

lemma addTripleCount_eq_card_left_of_univ_left [Fintype G] (B C : Finset G) :
    addTripleCount Finset.univ B C = #B * #C := by
  rw [addTripleCount_eq_sum_addConvolution]
  simp [Finset.univ_addConvolution, mul_comm]

end AdditiveTriplesGroup

section ZModIntervals

/-- The modular interval `{k, k + 1, ..., k + s - 1}` of `s` consecutive elements in `ZMod p`. -/
def zmodInterval (p k s : ℕ) : Finset (ZMod p) :=
  (Finset.range s).image fun i ↦ ((k + i : ℕ) : ZMod p)

lemma zmodInterval_def (p k s : ℕ) :
    zmodInterval p k s = (Finset.range s).image fun i ↦ ((k + i : ℕ) : ZMod p) := by
  rfl

@[simp]
lemma mem_zmodInterval_iff {p k s : ℕ} {x : ZMod p} :
    x ∈ zmodInterval p k s ↔ ∃ i < s, ((k + i : ℕ) : ZMod p) = x := by
  simp [zmodInterval]

lemma zmodInterval_eq_vadd (p k s : ℕ) :
    zmodInterval p k s = (k : ZMod p) +ᵥ zmodInterval p 0 s := by
  ext x
  simp only [mem_zmodInterval_iff, Finset.mem_vadd_finset, vadd_eq_add, zero_add]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(i : ZMod p), ⟨i, hi, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by push_cast; rfl⟩

lemma card_zmodInterval_of_le {p k s : ℕ} (hs : s ≤ p) :
    #(zmodInterval p k s) = s := by
  rw [zmodInterval_def, Finset.card_image_of_injOn]
  · exact Finset.card_range s
  · intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have hme : k + i ≡ k + j [MOD p] := (ZMod.natCast_eq_natCast_iff (k + i) (k + j) p).mp hij
    have hme' : i ≡ j [MOD p] := hme.add_left_cancel' k
    change i % p = j % p at hme'
    rwa [Nat.mod_eq_of_lt (hi.trans_le hs), Nat.mod_eq_of_lt (hj.trans_le hs)] at hme'

end ZModIntervals

section ExtremalBounds

/-- The lower bound `f_s` of Huczynska–Mullen–Yucas for the Schur triple count `r(A)` of a subset
`A ⊆ ZMod p` of cardinality `s`. -/
def hmyLower (p s : ℕ) : ℕ :=
  if 3 * s ≤ p + 1 then 0 else (3 * s - p) ^ 2 / 4

lemma hmyLower_def (p s : ℕ) :
    hmyLower p s = if 3 * s ≤ p + 1 then 0 else (3 * s - p) ^ 2 / 4 := by
  rfl

lemma hmyLower_of_le {p s : ℕ} (h : 3 * s ≤ p + 1) : hmyLower p s = 0 := by
  simp [hmyLower, h]

lemma hmyLower_of_gt {p s : ℕ} (h : p + 2 ≤ 3 * s) :
    hmyLower p s = (3 * s - p) ^ 2 / 4 := by
  have hnot : ¬ (3 * s ≤ p + 1) := by omega
  simp [hmyLower, hnot]

/-- The upper bound `g_s` of Huczynska–Mullen–Yucas for the Schur triple count `r(A)` of a subset
`A ⊆ ZMod p` of cardinality `s`. -/
def hmyUpper (p s : ℕ) : ℕ :=
  if 3 * s ≤ 2 * p + 1 then (3 * s ^ 2 + 3) / 4 else s * (2 * s - p) + (p - s) ^ 2

lemma hmyUpper_def (p s : ℕ) :
    hmyUpper p s =
      if 3 * s ≤ 2 * p + 1 then (3 * s ^ 2 + 3) / 4 else s * (2 * s - p) + (p - s) ^ 2 := by
  rfl

lemma hmyUpper_of_le {p s : ℕ} (h : 3 * s ≤ 2 * p + 1) :
    hmyUpper p s = (3 * s ^ 2 + 3) / 4 := by
  simp [hmyUpper, h]

lemma hmyUpper_of_gt {p s : ℕ} (h : 2 * p + 2 ≤ 3 * s) :
    hmyUpper p s = s * (2 * s - p) + (p - s) ^ 2 := by
  have hnot : ¬ (3 * s ≤ 2 * p + 1) := by omega
  simp [hmyUpper, hnot]

/-- The lower bound `f(s, t)` for `r(A, B, B)` over subsets `A, B ⊆ ZMod p` of cardinalities `s, t`.
Matches `0` for `2t ≤ p - s + 1`, `⌊(s + 2t - p)^2 / 4⌋` for `p - s + 2 ≤ 2t ≤ p + s - 2`, and
`s(2t - p)` for `p + s - 1 ≤ 2t`. -/
def tripleLower (p s t : ℕ) : ℕ :=
  if 2 * t + s ≤ p + 1 then 0
  else if 2 * t + 2 ≤ p + s then (s + 2 * t - p) ^ 2 / 4
  else s * (2 * t - p)

lemma tripleLower_def (p s t : ℕ) :
    tripleLower p s t =
      if 2 * t + s ≤ p + 1 then 0
      else if 2 * t + 2 ≤ p + s then (s + 2 * t - p) ^ 2 / 4
      else s * (2 * t - p) := by
  rfl

lemma tripleLower_of_le {p s t : ℕ} (h : 2 * t + s ≤ p + 1) :
    tripleLower p s t = 0 := by
  simp [tripleLower, h]

lemma tripleLower_of_mid {p s t : ℕ} (h₁ : p + 2 ≤ 2 * t + s) (h₂ : 2 * t + 2 ≤ p + s) :
    tripleLower p s t = (s + 2 * t - p) ^ 2 / 4 := by
  have hnot : ¬ (2 * t + s ≤ p + 1) := by omega
  simp [tripleLower, hnot, h₂]

lemma tripleLower_of_ge {p s t : ℕ} (hp : Odd p) (hs1 : 1 ≤ s) (h : p + s ≤ 2 * t + 1) :
    tripleLower p s t = s * (2 * t - p) := by
  have h₁ : ¬ (2 * t + s ≤ p + 1) := by
    obtain ⟨k, rfl⟩ := hp
    omega
  have h₂ : ¬ (2 * t + 2 ≤ p + s) := by omega
  simp [tripleLower, h₁, h₂]

/-- The upper bound `g(s, t)` for `r(A, B, B)` over subsets `A, B ⊆ ZMod p` of cardinalities `s, t`.
Matches `t^2` for `2t ≤ s`, `⌈s(4t - s) / 4⌉` for `s + 1 ≤ 2t ≤ 2p - s - 1`, and
`s(2t - p) + (p - t)^2` for `2p - s ≤ 2t`. -/
def tripleUpper (p s t : ℕ) : ℕ :=
  if 2 * t ≤ s then t ^ 2
  else if 2 * t + s + 1 ≤ 2 * p then (s * (4 * t - s) + 3) / 4
  else s * (2 * t - p) + (p - t) ^ 2

lemma tripleUpper_def (p s t : ℕ) :
    tripleUpper p s t =
      if 2 * t ≤ s then t ^ 2
      else if 2 * t + s + 1 ≤ 2 * p then (s * (4 * t - s) + 3) / 4
      else s * (2 * t - p) + (p - t) ^ 2 := by
  rfl

lemma tripleUpper_of_le {p s t : ℕ} (h : 2 * t ≤ s) :
    tripleUpper p s t = t ^ 2 := by
  simp [tripleUpper, h]

lemma tripleUpper_of_mid {p s t : ℕ} (h₁ : s + 1 ≤ 2 * t) (h₂ : 2 * t + s + 1 ≤ 2 * p) :
    tripleUpper p s t = (s * (4 * t - s) + 3) / 4 := by
  have hnot : ¬ (2 * t ≤ s) := by omega
  simp [tripleUpper, hnot, h₂]

lemma tripleUpper_of_ge {p s t : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (h : 2 * p ≤ 2 * t + s) :
    tripleUpper p s t = s * (2 * t - p) + (p - t) ^ 2 := by
  have h₁ : ¬ (2 * t ≤ s) := by omega
  have h₂ : ¬ (2 * t + s + 1 ≤ 2 * p) := by omega
  simp [tripleUpper, h₁, h₂]

private lemma nat_div_four_eq_floor (n : ℕ) :
    ((n / 4 : ℕ) : ℤ) = ⌊(n : ℝ) / 4⌋ := by
  symm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hq : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 4).symm
  have hmod : ((n % 4 : ℕ) : ℝ) < 4 := by
    exact_mod_cast Nat.mod_lt n (by omega)
  have hmod0 : (0 : ℝ) ≤ ((n % 4 : ℕ) : ℝ) := by positivity
  constructor <;> linarith

private lemma nat_add_three_div_four_eq_ceil (n : ℕ) :
    (((n + 3) / 4 : ℕ) : ℤ) = ⌈(n : ℝ) / 4⌉ := by
  symm
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have hq : (n : ℝ) + 3 = 4 * (((n + 3) / 4 : ℕ) : ℝ) + (((n + 3) % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (n + 3) 4).symm
  have hmod : (((n + 3) % 4 : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt (n + 3) (by omega))
  have hmod0 : (0 : ℝ) ≤ (((n + 3) % 4 : ℕ) : ℝ) := by positivity
  constructor <;> linarith

/-- Real floor expression for `tripleLower p s t` on the intended domain `1 ≤ s, t ≤ p - 1`. -/
lemma tripleLower_cast_eq_floor {p s t : ℕ} (hp : Odd p) (hs1 : 1 ≤ s) :
    ((tripleLower p s t : ℕ) : ℤ) =
      if 2 * t + s ≤ p + 1 then 0
      else if 2 * t + 2 ≤ p + s then ⌊(((s : ℝ) + 2 * t - p) ^ 2) / 4⌋
      else (s : ℤ) * (2 * (t : ℤ) - p) := by
  by_cases h₁ : 2 * t + s ≤ p + 1
  · simp [tripleLower_of_le h₁, h₁]
  · by_cases h₂ : 2 * t + 2 ≤ p + s
    · have hge : p ≤ s + 2 * t := by omega
      have hcast : (((s + 2 * t - p) ^ 2 : ℕ) : ℝ) = ((s : ℝ) + 2 * t - p) ^ 2 := by
        have : ((s + 2 * t - p : ℕ) : ℝ) = (s : ℝ) + 2 * t - p := by
          rw [Nat.cast_sub hge]; push_cast; ring
        rw [Nat.cast_pow, this]
      rw [tripleLower_of_mid (by omega) h₂]
      simp only [h₁, ↓reduceIte, h₂]
      rw [nat_div_four_eq_floor, hcast]
    · have h2tp : p ≤ 2 * t := by
        obtain ⟨k, rfl⟩ := hp
        omega
      rw [tripleLower_of_ge hp hs1 (by omega)]
      simp only [h₁, ↓reduceIte, h₂]
      rw [Nat.cast_mul, Nat.cast_sub h2tp]
      push_cast; ring

/-- Real ceiling expression for `tripleUpper p s t` on the intended domain `1 ≤ s, t ≤ p - 1`. -/
lemma tripleUpper_cast_eq_ceil {p s t : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (htp : t ≤ p - 1) :
    ((tripleUpper p s t : ℕ) : ℤ) =
      if 2 * t ≤ s then (t : ℤ) ^ 2
      else if 2 * t + s + 1 ≤ 2 * p then ⌈((s : ℝ) * (4 * t - s)) / 4⌉
      else (s : ℤ) * (2 * (t : ℤ) - p) + ((p : ℤ) - t) ^ 2 := by
  by_cases h₁ : 2 * t ≤ s
  · simp [tripleUpper_of_le h₁, h₁]
  · by_cases h₂ : 2 * t + s + 1 ≤ 2 * p
    · have h4ts : s ≤ 4 * t := by omega
      have hcast : ((s * (4 * t - s) : ℕ) : ℝ) = (s : ℝ) * (4 * t - s) := by
        rw [Nat.cast_mul, Nat.cast_sub h4ts]; push_cast; ring
      rw [tripleUpper_of_mid (by omega) h₂]
      simp only [h₁, ↓reduceIte, h₂]
      rw [nat_add_three_div_four_eq_ceil, hcast]
    · have h2tp : p ≤ 2 * t := by omega
      have htp' : t ≤ p := by omega
      rw [tripleUpper_of_ge hs1 hsp (by omega)]
      simp only [h₁, ↓reduceIte, h₂]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h2tp, Nat.cast_sub htp']
      push_cast; ring

/-- Diagonal identity `f(s, s) = f_s` for `1 ≤ s ≤ p - 1` (`p` odd). -/
theorem tripleLower_diag {p s : ℕ} (hp : Odd p) (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    tripleLower p s s = hmyLower p s := by
  by_cases h₁ : 3 * s ≤ p + 1
  · rw [tripleLower_of_le (by omega), hmyLower_of_le h₁]
  · rw [hmyLower_of_gt (by omega)]
    by_cases h₂ : s ≤ p - 2
    · rw [tripleLower_of_mid (by omega) (by omega)]
      have : s + 2 * s - p = 3 * s - p := by omega
      rw [this]
    · have hs_eq : s = p - 1 := by omega
      subst hs_eq
      rw [tripleLower_of_ge hp hs1 (by omega)]
      have h3p : 3 * (p - 1) - p = 2 * p - 3 := by omega
      have h2p : 2 * (p - 1) - p = p - 2 := by omega
      rw [h3p, h2p]
      have hp3 : 3 ≤ p := by
        obtain ⟨k, rfl⟩ := hp
        omega
      have hsq : (2 * p - 3) ^ 2 = 4 * ((p - 1) * (p - 2)) + 1 := by
        zify [show 3 ≤ 2 * p by omega, show 1 ≤ p by omega, show 2 ≤ p by omega]
        ring
      rw [hsq]
      omega

/-- Diagonal identity `g(s, s) = g_s` for `1 ≤ s ≤ p - 1`. -/
theorem tripleUpper_diag {p s : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    tripleUpper p s s = hmyUpper p s := by
  by_cases h₁ : 3 * s ≤ 2 * p - 1
  · rw [tripleUpper_of_mid (by omega) (by omega), hmyUpper_of_le (by omega)]
    have h4s : 4 * s - s = 3 * s := by omega
    rw [h4s]
    ring_nf
  · rw [tripleUpper_of_ge hs1 hsp (by omega)]
    by_cases h₂ : 3 * s ≤ 2 * p + 1
    · rw [hmyUpper_of_le h₂]
      have hcase : 3 * s = 2 * p ∨ 3 * s = 2 * p + 1 := by omega
      rcases hcase with h3s | h3s
      · have hmod : s % 2 = 0 := by omega
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hk : p = 3 * k := by omega
        subst hk
        have hlhs : 2 * k * (2 * (2 * k) - 3 * k) + (3 * k - 2 * k) ^ 2 = 3 * k ^ 2 := by
          have : 2 * (2 * k) - 3 * k = k := by omega
          have : 3 * k - 2 * k = k := by omega
          nlinarith
        have hrhs : (3 * (2 * k) ^ 2 + 3) / 4 = (12 * k ^ 2 + 3) / 4 := by ring_nf
        rw [hlhs, hrhs]
        omega
      · have h2s_ge : p ≤ 2 * s := by omega
        have hsp_le : s ≤ p := by omega
        have hrel : 4 * (s * (2 * s - p) + (p - s) ^ 2) = 3 * s ^ 2 + 1 := by
          zify [h2s_ge, hsp_le]
          have h3s' : (3 : ℤ) * s = 2 * p + 1 := by exact_mod_cast h3s
          nlinarith
        omega
    · rw [hmyUpper_of_gt (by omega)]

end ExtremalBounds

end Papers.arxiv_2405_04638
