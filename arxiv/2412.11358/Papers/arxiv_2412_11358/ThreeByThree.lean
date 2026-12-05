module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.Multiplicity
public import Papers.arxiv_2412_11358.TwoByTwo
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Enumeration of $3 \times 3$ Diagonalizable Matrices over $\mathbb{Z}_{p^k}$

Formalization of Section 6 (`3 × 3` diagonalizable matrices, Theorem 6.1) of Falvey, Hah,
Sheppard, Sittinger, and Vicente, *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$*
(`arXiv:2412.11358v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 6 (`3 × 3` diagonalizable matrices)**:
  `threeScalarType`, `threeScalarType_def`, `threeTwoOneType`, `threeTwoOneType_def`,
  `threeEquiType`, `threeEquiType_def`, `threeIsoType`, `threeIsoType_def`,
  `typeClassCount_threeScalarType`, `typeCentralizerCard_threeScalarType`,
  `typeClassCount_threeTwoOneType`, `typeCentralizerCard_threeTwoOneType`,
  `not_equilateral_zmod_two_pow`, `six_mul_typeClassCount_threeEquiType`,
  `typeClassCount_threeEquiType_rat`, `typeCentralizerCard_threeEquiType`,
  `two_mul_typeClassCount_threeIsoType`, `typeClassCount_threeIsoType_rat`,
  `typeCentralizerCard_threeIsoType`, `matrixType_three_eq_union_odd`,
  `matrixType_three_eq_union_two`, `matrixType_three_eq_union`,
  `threeEquiType_two_eq_threeIsoType`, `card_matrixType_three`, `card_diagMatFinset_three_eq`.

## Source correspondence

* Section 6 (`arXiv:2412.11358v1`, lines 715–776):
  * Matrix types `T_1`, `T_2^{(i)}`, `T_{3a}^{(i)}`, `T_{3b}^{(i, j)}`:
    `threeScalarType`, `threeTwoOneType`, `threeEquiType`, `threeIsoType`,
    `matrixType_three_eq_union_odd`, `matrixType_three_eq_union_two`, `matrixType_three_eq_union`,
    `threeEquiType_two_eq_threeIsoType`, `card_matrixType_three`.
  * Theorem 6.1: `card_diagMatFinset_three_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Valuation, `GL`, and Diagonal-Type Helpers -/

section Helpers

private theorem ne_zero_of_pVal_lt {p k : ℕ} {x : ZMod (p ^ k)} (h : pVal p k x < k) :
    x ≠ 0 := by
  rintro rfl; rw [pVal_zero] at h; omega

private theorem pVal_mul_pow_cast {p k i r : ℕ} [Fact p.Prime] (hi : i < k) (hnd : ¬ p ∣ r) :
    pVal p k ((r : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i) = i := by
  have hp : p.Prime := Fact.out
  have hu : IsUnit (r : ZMod (p ^ (k - i))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right _)
  refine (pVal_eq_iff_unit_mul_pow hi.le _).mpr ⟨hu.unit, ?_⟩
  change (r : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i =
    ((r : ZMod (p ^ (k - i))).val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i
  rw [ZMod.val_natCast, show (r : ZMod (p ^ k)) = ((p ^ (k - i) * (r / p ^ (k - i)) +
      r % p ^ (k - i) : ℕ) : ZMod (p ^ k)) from by rw [Nat.div_add_mod], Nat.cast_add, add_mul,
    show ((p ^ (k - i) * (r / p ^ (k - i)) : ℕ) : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ i = 0 from by
      push_cast; rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi.le, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul], zero_add]

private theorem pow_cast_ne_zero {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    ((p ^ i : ℕ) : ZMod (p ^ k)) ≠ 0 := fun h ↦
  (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h) |>.not_gt hi

private theorem pVal_pow_cast {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    pVal p k ((p ^ i : ℕ) : ZMod (p ^ k)) = i := by
  simpa using pVal_mul_pow_cast (p := p) (k := k) (i := i) (r := 1) hi
    (Fact.out : p.Prime).not_dvd_one

private theorem pVal_two_mul_pow_cast {p k i : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k) :
    pVal p k ((2 * p ^ i : ℕ) : ZMod (p ^ k)) = i := by
  have hnd : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  simpa [Nat.cast_mul] using pVal_mul_pow_cast (p := p) (k := k) (i := i) (r := 2) hi hnd

private theorem two_mul_pow_cast_ne_zero {p k i : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k) :
    ((2 * p ^ i : ℕ) : ZMod (p ^ k)) ≠ 0 :=
  ne_zero_of_pVal_lt (by rw [pVal_two_mul_pow_cast hp2 hi]; exact hi)

private theorem pow_cast_ne_pow_cast {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    ((p ^ i : ℕ) : ZMod (p ^ k)) ≠ ((p ^ j : ℕ) : ZMod (p ^ k)) := fun h ↦ by
  have h0 := congrArg (pVal p k) h
  rw [pVal_pow_cast (hij.trans hj), pVal_pow_cast hj] at h0; omega

private theorem pVal_pow_sub_pow_cast {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    pVal p k (((p ^ j : ℕ) : ZMod (p ^ k)) - ((p ^ i : ℕ) : ZMod (p ^ k))) = i := by
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ p ^ (j - i) - 1 := fun hd ↦ hp.not_dvd_one
    ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.pos) (dvd_pow_self p (by omega))).mp hd)
  have hmul := pVal_mul_pow_cast (p := p) (k := k) (i := i) (r := p ^ (j - i) - 1)
    (hij.trans hj) hnd
  rwa [show ((p ^ (j - i) - 1 : ℕ) : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ i) =
      ((p ^ j : ℕ) : ZMod (p ^ k)) - ((p ^ i : ℕ) : ZMod (p ^ k)) from by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), sub_mul, Nat.cast_one, one_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hij.le]] at hmul

private theorem natCard_GL_one_eq_totient (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (GL (Fin 1) (ZMod (p ^ k))) = Nat.totient (p ^ k) := by
  rw [card_GL_fin_zmod_prime_pow 1 p k hk]; simp [Nat.totient_prime_pow Fact.out hk, mul_comm]

private theorem geom_sum_rat_mul (x : ℚ) (m : ℕ) :
    (∑ t ∈ Finset.range m, x ^ t) * (x - 1) = x ^ m - 1 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private theorem sum_range_pow_sub_mul_rat (x : ℚ) (hx : x ≠ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, x ^ (k - 1 - i) = (x ^ k - 1) / (x - 1) := by
  rw [Finset.sum_range_reflect (fun i ↦ x ^ i) k, eq_div_iff (sub_ne_zero.mpr hx)]
  exact geom_sum_rat_mul x k

private theorem sum_Ico_pow_sub_mul_rat (x : ℚ) (hx : x ≠ 1) (i k : ℕ) (hik : i < k) :
    ∑ j ∈ Finset.Ico (i + 1) k, x ^ (k - 1 - j) = (x ^ (k - 1 - i) - 1) / (x - 1) := by
  rw [show ∑ j ∈ Finset.Ico (i + 1) k, x ^ (k - 1 - j) =
      ∑ t ∈ Finset.range (k - 1 - i), x ^ t from Finset.sum_bij (fun j _ ↦ k - 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun t ht ↦ let _ := Finset.mem_range.mp ht
        ⟨k - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl),
    eq_div_iff (sub_ne_zero.mpr hx)]
  exact geom_sum_rat_mul x (k - 1 - i)

private theorem rat_cast_totient_prime_pow {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (Nat.totient (p ^ m) : ℚ) = (p : ℚ) ^ (m - 1) * ((p : ℚ) - 1) := by
  rw [Nat.totient_prime_pow Fact.out hm, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]

private theorem rat_cast_GL_two (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (Nat.card (GL (Fin 2) (ZMod (p ^ k))) : ℚ) =
      (p : ℚ) ^ (4 * (k - 1)) * ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - p) := by
  have hp : p.Prime := Fact.out
  rw [card_GL_fin_zmod_prime_pow 2 p k hk, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.prod_pair (by decide), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)),
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)), pow_zero, pow_one]
  push_cast; ring

private theorem rat_cast_GL_three (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (Nat.card (GL (Fin 3) (ZMod (p ^ k))) : ℚ) =
      (p : ℚ) ^ (9 * (k - 1)) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) ^ 3 - p) *
        ((p : ℚ) ^ 3 - (p : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  rw [card_GL_fin_zmod_prime_pow 3 p k hk,
    show Finset.Icc 1 3 = insert 1 {2, 3} from by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)),
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)),
    Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by decide)), pow_zero, pow_one]
  push_cast; ring

private theorem rat_prime_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem rat_prime_pow_sub_one_ne_zero (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    (p : ℚ) ^ m - 1 ≠ 0 := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith [one_lt_pow₀ hp (by omega : m ≠ 0)]

private theorem rat_prime_sub_one_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ) - 1 ≠ 0 := by
  simpa using rat_prime_pow_sub_one_ne_zero p 1 le_rfl

private theorem hasSameType_of_bij {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (f g : ZMod (p ^ k) → ZMod (p ^ k))
    (hf : ∀ x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset, f x ∈ (s₂ : Multiset _).toFinset ∧
      g (f x) = x ∧ (s₂ : Multiset _).count (f x) = (s₁ : Multiset _).count x)
    (hg : ∀ y ∈ (s₂ : Multiset (ZMod (p ^ k))).toFinset, g y ∈ (s₁ : Multiset _).toFinset ∧
      f (g y) = y)
    (hval : ∀ x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset,
      ∀ y ∈ (s₁ : Multiset _).toFinset, x ≠ y → pVal p k (f x - f y) = pVal p k (x - y)) :
    HasSameType n p k s₁ s₂ := by
  classical
  exact hasSameType_iff.mpr ⟨⟨fun x ↦ ⟨f x.1, (hf x.1 x.2).1⟩, fun y ↦ ⟨g y.1, (hg y.1 y.2).1⟩,
    fun x ↦ Subtype.ext (hf x.1 x.2).2.1, fun y ↦ Subtype.ext (hg y.1 y.2).2⟩,
    fun x ↦ (hf x.1 x.2).2.2, fun x y hxy ↦ hval x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))⟩

private theorem hasSameType_bij_two {n p k : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ZMod (p ^ k)}
    {s₁ s₂ : Sym (ZMod (p ^ k)) n} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hf₁ : (s₁ : Multiset (ZMod (p ^ k))).toFinset = {a₁, b₁})
    (hf₂ : (s₂ : Multiset (ZMod (p ^ k))).toFinset = {a₂, b₂})
    (hc₁ : (s₂ : Multiset (ZMod (p ^ k))).count a₂ = (s₁ : Multiset _).count a₁)
    (hc₂ : (s₂ : Multiset (ZMod (p ^ k))).count b₂ = (s₁ : Multiset _).count b₁)
    (hpv : pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂)) : HasSameType n p k s₁ s₂ := by
  let f : ZMod (p ^ k) → ZMod (p ^ k) := fun x ↦ if x = a₁ then a₂ else b₂
  let g : ZMod (p ^ k) → ZMod (p ^ k) := fun y ↦ if y = a₂ then a₁ else b₁
  have hfa : f a₁ = a₂ := by simp [f]
  have hfb : f b₁ = b₂ := by simp [f, h₁.symm]
  have hga : g a₂ = a₁ := by simp [g]
  have hgb : g b₂ = b₁ := by simp [g, h₂.symm]
  refine hasSameType_of_bij f g ?_ ?_ ?_
  · intro x hx; rw [hf₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hf₂, Finset.mem_insert, Finset.mem_singleton]; rcases hx with rfl | rfl
    exacts [by rw [hfa, hga]; exact ⟨Or.inl rfl, rfl, hc₁⟩,
      by rw [hfb, hgb]; exact ⟨Or.inr rfl, rfl, hc₂⟩]
  · intro y hy; rw [hf₂, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [hf₁, Finset.mem_insert, Finset.mem_singleton]
    rcases hy with rfl | rfl <;> [rw [hga, hfa]; rw [hgb, hfb]] <;> simp
  · intro x hx y hy hxy; rw [hf₁, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hxy ⊢
    exacts [absurd rfl hxy, by rw [hfa, hfb, hpv],
      by rw [hfb, hfa, ← neg_sub a₂ b₂, pVal_neg, ← neg_sub a₁ b₁, pVal_neg, hpv],
      absurd rfl hxy]

private theorem pairVal_mem_of_hasSameType {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (hs : HasSameType n p k s₁ s₂) {x y : ZMod (p ^ k)}
    (hx : x ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset)
    (hy : y ∈ (s₁ : Multiset (ZMod (p ^ k))).toFinset) (hxy : x ≠ y) :
    ∃ u ∈ (s₂ : Multiset (ZMod (p ^ k))).toFinset, ∃ v ∈ (s₂ : Multiset _).toFinset,
      u ≠ v ∧ pVal p k (u - v) = pVal p k (x - y) := by
  classical
  obtain ⟨e, _, hval⟩ := hasSameType_iff.mp hs
  have hne : (⟨x, hx⟩ : (s₁ : Multiset (ZMod (p ^ k))).toFinset) ≠ ⟨y, hy⟩ :=
    fun h ↦ hxy (congrArg Subtype.val h)
  exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, (e ⟨y, hy⟩).1, (e ⟨y, hy⟩).2,
    fun h ↦ hne (e.injective (Subtype.ext h)), hval ⟨x, hx⟩ ⟨y, hy⟩ hne⟩

private theorem toFinset_card_of_typeOfSym_eq {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (h : typeOfSym s₁ = typeOfSym s₂) :
    (s₁ : Multiset (ZMod (p ^ k))).toFinset.card =
      (s₂ : Multiset (ZMod (p ^ k))).toFinset.card := by
  classical
  obtain ⟨e, _, _⟩ := hasSameType_iff.mp (typeOfSym_eq_iff.mp h)
  simpa [Fintype.card_coe] using Fintype.card_congr e

private theorem diagSym_const_count {n p k : ℕ} (a x : ZMod (p ^ k)) :
    (diagSym (fun _ : Fin n ↦ a) : Multiset (ZMod (p ^ k))).count x = if x = a then n else 0 := by
  classical
  rw [diagSym_coe, Multiset.count_map]; by_cases hx : x = a; { subst hx; simp [Finset.card_val] }
  · simp [hx]

private theorem diagSym_const_toFinset {n p k : ℕ} (hn : 1 ≤ n) (a : ZMod (p ^ k)) :
    (diagSym (fun _ : Fin n ↦ a) : Multiset (ZMod (p ^ k))).toFinset = {a} := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_singleton, ← Multiset.count_pos,
    diagSym_const_count]; by_cases h : x = a <;> simp [h]; omega

private theorem hasSameType_const_zero {n p k : ℕ} (hn : 1 ≤ n) (a : ZMod (p ^ k)) :
    HasSameType n p k (diagSym (fun _ : Fin n ↦ a)) (diagSym (fun _ : Fin n ↦ 0)) := by
  classical
  refine hasSameType_of_bij (fun _ ↦ 0) (fun _ ↦ a) ?_ ?_ ?_
  · intro x hx; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hx; subst hx
    rw [diagSym_const_toFinset hn, Finset.mem_singleton]
    exact ⟨rfl, rfl, by rw [diagSym_const_count, diagSym_const_count]; simp⟩
  · intro y hy; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hy; subst hy
    rw [diagSym_const_toFinset hn, Finset.mem_singleton]; exact ⟨rfl, rfl⟩
  · intro x hx y hy hxy; rw [diagSym_const_toFinset hn, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy

private theorem scalar_eq_const_of_hasSameType {n p k : ℕ} (hn : 1 ≤ n)
    {s : Sym (ZMod (p ^ k)) n} (hs : HasSameType n p k s (diagSym (fun _ : Fin n ↦ 0))) :
    ∃ a : ZMod (p ^ k), s = diagSym (fun _ : Fin n ↦ a) := by
  classical
  obtain ⟨e, hcnt, _⟩ := hasSameType_iff.mp hs
  have h0 : ∀ y : ZMod (p ^ k),
      y ∈ (diagSym (fun _ : Fin n ↦ (0 : ZMod (p ^ k))) : Multiset (ZMod (p ^ k))).toFinset ↔
      y = 0 := fun y ↦ by rw [diagSym_const_toFinset hn, Finset.mem_singleton]
  let a : ZMod (p ^ k) := (e.symm ⟨0, (h0 0).mpr rfl⟩).1
  refine ⟨a, Sym.ext ?_⟩; ext x; rw [diagSym_const_count]; by_cases hx : x = a
  · have ha := (e.symm ⟨0, (h0 0).mpr rfl⟩).2; have hca := hcnt ⟨a, ha⟩
    rw [(h0 _).mp (e ⟨a, ha⟩).2, diagSym_const_count, ite_eq_left rfl] at hca
    rw [hx, ite_eq_left rfl, ← hca]
  · rw [ite_eq_right hx]
    exact Multiset.count_eq_zero.mpr fun hm ↦ hx (by
      have hy : (⟨x, Multiset.mem_toFinset.mpr hm⟩ :
          (s : Multiset (ZMod (p ^ k))).toFinset).1 = a := by
        have heq : e ⟨x, Multiset.mem_toFinset.mpr hm⟩ = ⟨0, (h0 0).mpr rfl⟩ :=
          Subtype.ext ((h0 _).mp (e ⟨x, Multiset.mem_toFinset.mpr hm⟩).2)
        exact congrArg Subtype.val
          (e.symm_apply_apply ⟨x, Multiset.mem_toFinset.mpr hm⟩ ▸ congrArg e.symm heq)
      exact hy)

private theorem scalar_typeClassCount_eq (n p k : ℕ) [NeZero (p ^ k)] (hn : 1 ≤ n) :
    typeClassCount n p k (typeOfSym (diagSym (fun _ : Fin n ↦ 0))) = p ^ k := by
  classical
  rw [typeClassCount_def, show (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) n ↦
      typeOfSym s = typeOfSym (diagSym (fun _ : Fin n ↦ (0 : ZMod (p ^ k))))) =
      (Finset.univ : Finset (ZMod (p ^ k))).image (fun a ↦ diagSym (fun _ : Fin n ↦ a)) from by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      typeOfSym_eq_iff]
    exact ⟨fun hs ↦ let ⟨a, ha⟩ := scalar_eq_const_of_hasSameType hn hs; ⟨a, ha.symm⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ hasSameType_const_zero hn a⟩,
    Finset.card_image_of_injective _ fun a b hab ↦ by
      have hc := congrArg (fun s : Sym (ZMod (p ^ k)) n ↦ (s : Multiset _).count a) hab
      rw [diagSym_const_count, diagSym_const_count, ite_eq_left rfl] at hc
      by_contra hne; rw [ite_eq_right hne] at hc; omega]; simp [ZMod.card]

private theorem scalar_typeCentralizerCard_eq (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hn : 1 ≤ n) :
    typeCentralizerCard n p k hk (typeOfSym (diagSym (fun _ : Fin n ↦ 0))) =
      Nat.card (GL (Fin n) (ZMod (p ^ k))) := by
  classical
  rw [typeCentralizerCard_typeOfSym, card_centralizerGL_diagonal_sym n p k hk,
    diagSym_const_toFinset hn, show ({0} : Finset (ZMod (p ^ k))).offDiag = ∅ from by
      ext ⟨u, v⟩; simp, Finset.prod_empty, mul_one, Finset.prod_singleton, diagSym_const_count,
    ite_eq_left rfl]

private theorem weightedAut_finTwo_eq_top {p k : ℕ} [Fact p.Prime]
    {lam : Fin 2 → ZMod (p ^ k)} (hlam : Function.Injective lam) :
    WeightedAut (diagonalValuationGraph lam hlam) = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_weightedAut_iff]; intro u v
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  by_cases huv : u = v; { subst huv; simp }
  · have hσ := σ.injective.ne huv
    rw [diagonalValuationGraph_weight_of_ne hlam huv, diagonalValuationGraph_weight_of_ne hlam hσ]
    rcases hfin2 u with rfl | rfl <;> rcases hfin2 v with rfl | rfl <;>
      rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1 <;> try rw [h0, h1]
    all_goals first | exact absurd rfl huv | exact absurd (h0.trans h1.symm) hσ |
      exact absurd (h1.trans h0.symm) hσ | rw [← neg_sub (lam 0) (lam 1), pVal_neg]

private theorem dTwo_inj {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    Function.Injective (![0, ((p ^ i : ℕ) : ZMod (p ^ k))] : Fin 2 → ZMod (p ^ k)) := by
  have hne : ((p ^ i : ℕ) : ZMod (p ^ k)) ≠ 0 := pow_cast_ne_zero hi
  intro a b h; fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h hne | exact absurd h.symm hne

private theorem diagSym_three_coe {α : Type*} (a b c : α) :
    (diagSym ![a, b, c] : Multiset α) = {a, b, c} := by
  rw [diagSym_coe, show (Finset.univ.val : Multiset (Fin 3)) = {0, 1, 2} from by decide]; simp

private theorem inj3 {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := fun a b h ↦ by
  fin_cases a <;> fin_cases b
  all_goals first | rfl | exact absurd h hxy | exact absurd h.symm hxy |
    exact absurd h hxz | exact absurd h.symm hxz | exact absurd h hyz | exact absurd h.symm hyz

private theorem typeClassCount_eq_of_coe_eq {n₁ n₂ p k : ℕ} [NeZero (p ^ k)] (hn : n₁ = n₂)
    (s₁ : Sym (ZMod (p ^ k)) n₁) (s₂ : Sym (ZMod (p ^ k)) n₂)
    (h : (s₁ : Multiset (ZMod (p ^ k))) = (s₂ : Multiset (ZMod (p ^ k)))) :
    typeClassCount n₁ p k (typeOfSym s₁) = typeClassCount n₂ p k (typeOfSym s₂) := by
  subst hn; congr 2; exact Sym.ext h

private theorem totient_prime_pow_sub {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    p ^ (k - i) - p ^ (k - i - 1) = Nat.totient (p ^ (k - i)) := by
  rw [Nat.totient_prime_pow Fact.out (by omega : 1 ≤ k - i), Nat.mul_sub_left_distrib,
    mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k - i)]

private theorem cast_type_orbit_card (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) :
    ((typeClassCount n p k T * (Nat.card (GL (Fin n) (ZMod (p ^ k))) /
      typeCentralizerCard n p k hk T) : ℕ) : ℚ) =
      (typeClassCount n p k T : ℚ) * (Nat.card (GL (Fin n) (ZMod (p ^ k))) : ℚ) /
        (typeCentralizerCard n p k hk T : ℚ) := by
  rw [Nat.cast_mul, Nat.cast_div (typeCentralizerCard_dvd_GL n p k hk T)
    (Nat.cast_ne_zero.mpr (typeCentralizerCard_pos n p k hk T).ne'), mul_div_assoc]

private theorem card_filter_symWeight_const {n : ℕ} (G : ValuationGraph (Fin n))
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (w : ℕ) :
    ((Finset.univ.filter fun e : Sym2 (Fin n) ↦ e ∈ T.edgeFinset ∧ G.symWeight e = w).filter
      fun e ↦ ∀ v ∈ e, (0 : Fin 1) = 0).card =
      (T.edgeFinset.filter fun e ↦ G.symWeight e = w).card := by
  congr 1; ext e; simp

end Helpers

/-! ### 2. Section 6: Enumerating $3 \times 3$ Diagonalizable Matrices -/

section SectionSix

/-- Scalar diagonal matrix type `T_1` in `M_3(ZMod (p ^ k))`. -/
noncomputable def threeScalarType (p k : ℕ) : MatrixType 3 p k :=
  typeOfSym (diagSym ![0, 0, 0])

/-- Definitional unfolding of `threeScalarType`. -/
theorem threeScalarType_def (p k : ℕ) :
    threeScalarType p k = typeOfSym (diagSym ![0, 0, 0]) := rfl

/-- Partition `(2, 1)` diagonal matrix type `T_2^{(i)}` in `M_3(ZMod (p ^ k))` (`i < k`),
represented by `diag(0, 0, p ^ i)`. -/
noncomputable def threeTwoOneType (p k i : ℕ) : MatrixType 3 p k :=
  typeOfSym (diagSym ![0, 0, ((p ^ i : ℕ) : ZMod (p ^ k))])

/-- Definitional unfolding of `threeTwoOneType`. -/
theorem threeTwoOneType_def (p k i : ℕ) :
    threeTwoOneType p k i =
      typeOfSym (diagSym ![0, 0, ((p ^ i : ℕ) : ZMod (p ^ k))]) := rfl

/-- Partition `(1, 1, 1)` equilateral type `T_{3a}^{(i)}` in `M_3(ZMod (p ^ k))`
(`2 < p`, `i < k`), represented by `diag(0, p ^ i, 2 * p ^ i)`. -/
noncomputable def threeEquiType (p k i : ℕ) : MatrixType 3 p k :=
  typeOfSym (diagSym ![0, ((p ^ i : ℕ) : ZMod (p ^ k)), ((2 * p ^ i : ℕ) : ZMod (p ^ k))])

/-- Definitional unfolding of `threeEquiType`. -/
theorem threeEquiType_def (p k i : ℕ) :
    threeEquiType p k i =
      typeOfSym (diagSym ![0, ((p ^ i : ℕ) : ZMod (p ^ k)),
        ((2 * p ^ i : ℕ) : ZMod (p ^ k))]) := rfl

/-- Partition `(1, 1, 1)` isosceles type `T_{3b}^{(i, j)}` in `M_3(ZMod (p ^ k))`
(`i < j < k`), represented by `diag(0, p ^ j, p ^ i)`. -/
noncomputable def threeIsoType (p k i j : ℕ) : MatrixType 3 p k :=
  typeOfSym (diagSym ![0, ((p ^ j : ℕ) : ZMod (p ^ k)), ((p ^ i : ℕ) : ZMod (p ^ k))])

/-- Definitional unfolding of `threeIsoType`. -/
theorem threeIsoType_def (p k i j : ℕ) :
    threeIsoType p k i j =
      typeOfSym (diagSym ![0, ((p ^ j : ℕ) : ZMod (p ^ k)),
        ((p ^ i : ℕ) : ZMod (p ^ k))]) := rfl

private theorem three_scalar_vec_eq (p k : ℕ) :
    (![0, 0, 0] : Fin 3 → ZMod (p ^ k)) = fun _ ↦ 0 := by ext i; fin_cases i <;> rfl

/-- `typeClassCount` of `threeScalarType p k` is `p ^ k`. -/
theorem typeClassCount_threeScalarType (p k : ℕ) [NeZero (p ^ k)] :
    typeClassCount 3 p k (threeScalarType p k) = p ^ k := by
  rw [threeScalarType_def, three_scalar_vec_eq]; exact scalar_typeClassCount_eq 3 p k (by decide)

/-- `typeCentralizerCard` of `threeScalarType p k` is `|GL_3(ZMod (p ^ k))|`. -/
theorem typeCentralizerCard_threeScalarType (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    typeCentralizerCard 3 p k hk (threeScalarType p k) =
      Nat.card (GL (Fin 3) (ZMod (p ^ k))) := by
  rw [threeScalarType_def, three_scalar_vec_eq]
  exact scalar_typeCentralizerCard_eq 3 p k hk (by decide)

private theorem diagSym_twoOne_count {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (x : α) :
    (diagSym ![a, a, b] : Multiset α).count x =
      if x = a then 2 else if x = b then 1 else 0 := by
  rw [diagSym_three_coe]
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp [hab, ha, hb, eq_comm]

private theorem diagSym_twoOne_toFinset {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (diagSym ![a, a, b] : Multiset α).toFinset = {a, b} := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
    ← Multiset.count_pos, diagSym_twoOne_count hab]
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp [ha, hb, hab.symm]

private theorem hasSameType_twoOne_iff {p k : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ZMod (p ^ k)}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    HasSameType 3 p k (diagSym ![a₁, a₁, b₁]) (diagSym ![a₂, a₂, b₂]) ↔
      pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂) := by
  classical
  constructor
  · intro h; obtain ⟨e, hcnt, hval⟩ := hasSameType_iff.mp h
    let x1 : (diagSym ![a₁, a₁, b₁] : Multiset (ZMod (p ^ k))).toFinset :=
      ⟨a₁, (diagSym_twoOne_toFinset h₁).symm ▸ Finset.mem_insert_self a₁ _⟩
    let y1 : (diagSym ![a₁, a₁, b₁] : Multiset (ZMod (p ^ k))).toFinset :=
      ⟨b₁, (diagSym_twoOne_toFinset h₁).symm ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)⟩
    have hcx := hcnt x1; have hcy := hcnt y1
    rw [show x1.1 = a₁ from rfl, diagSym_twoOne_count h₁, ite_eq_left rfl] at hcx
    rw [show y1.1 = b₁ from rfl, diagSym_twoOne_count h₁, ite_eq_right h₁.symm,
      ite_eq_left rfl] at hcy
    have hx2 : (e x1).1 = a₂ := by
      rcases Finset.mem_insert.mp (show (e x1).1 ∈ ({a₂, b₂} : Finset (ZMod (p ^ k))) from by
          simpa only [diagSym_twoOne_toFinset h₂] using (e x1).2) with h' | h'
      exacts [h', by rw [Finset.mem_singleton.mp h', diagSym_twoOne_count h₂,
        ite_eq_right h₂.symm, ite_eq_left rfl] at hcx; omega]
    have hy2 : (e y1).1 = b₂ := by
      rcases Finset.mem_insert.mp (show (e y1).1 ∈ ({a₂, b₂} : Finset (ZMod (p ^ k))) from by
          simpa only [diagSym_twoOne_toFinset h₂] using (e y1).2) with h' | h'
      exacts [by rw [h', diagSym_twoOne_count h₂, ite_eq_left rfl] at hcy; omega,
        Finset.mem_singleton.mp h']
    have hv := hval x1 y1 (fun heq ↦ h₁ (congrArg Subtype.val heq))
    rw [hx2, hy2] at hv; exact hv.symm
  · intro hpv
    refine hasSameType_bij_two h₁ h₂ (diagSym_twoOne_toFinset h₁) (diagSym_twoOne_toFinset h₂)
      (by rw [diagSym_twoOne_count h₁, diagSym_twoOne_count h₂]; simp)
      (by rw [diagSym_twoOne_count h₁, diagSym_twoOne_count h₂]; simp [h₁.symm, h₂.symm]) hpv

private theorem multSym_twoOne_coe {p k : ℕ} (a b : ZMod (p ^ k)) :
    (multSym ![2, 1] ![a, b] : Multiset (ZMod (p ^ k))) =
      (diagSym ![a, a, b] : Multiset (ZMod (p ^ k))) := by
  classical
  ext x; rw [multSym_count, Fin.sum_univ_two, diagSym_three_coe]
  by_cases hab : a = b <;> by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hab, hxa, hxb, eq_comm]

/-- `typeClassCount` of `threeTwoOneType p k i` (`i < k`) is
`p ^ k * Nat.totient (p ^ (k - i))`. -/
theorem typeClassCount_threeTwoOneType (p k i : ℕ) [Fact p.Prime] (hi : i < k) :
    typeClassCount 3 p k (threeTwoOneType p k i) = p ^ k * Nat.totient (p ^ (k - i)) := by
  let lam : Fin 2 → ZMod (p ^ k) := ![0, ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hlam : Function.Injective lam := dTwo_inj hi; let m : Fin 2 → ℕ := ![2, 1]
  have hbot : MultiplicityAut m = ⊥ := by
    rw [eq_bot_iff]; intro σ hσ; rw [mem_multiplicityAut_iff] at hσ; have h0 := hσ 0
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    rcases hfin2 (σ 0) with hσ0 | hσ0 <;> rcases hfin2 (σ 1) with hσ1 | hσ1
    · exact absurd (σ.injective (hσ1.trans hσ0.symm)) (by decide)
    · ext a; fin_cases a <;> simp [hσ0, hσ1]
    all_goals (rw [hσ0] at h0; simp [m] at h0)
  have hcnt := card_typeClassCount_eq_index_mul_of_weightedAut_eq_top (m := m) hlam
    (fun a ↦ by fin_cases a <;> decide) (weightedAut_finTwo_eq_top hlam)
  rw [typeClassCount_eq_of_coe_eq (show (∑ a : Fin 2, m a) = 3 from by decide) (multSym m lam)
      (diagSym ![0, 0, ((p ^ i : ℕ) : ZMod (p ^ k))]) (multSym_twoOne_coe _ _),
    show (MultiplicityAut m).index = 2 from by
      rw [hbot, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide, isoClassCount_eq_typeClassCount hlam] at hcnt
  change typeClassCount 3 p k (threeTwoOneType p k i) =
    2 * typeClassCount 2 p k (twoDistinctType p k i) at hcnt
  rw [hcnt, two_mul_typeClassCount_twoDistinctType p k i hi]

/-- `typeCentralizerCard` of `threeTwoOneType p k i` (`i < k`) is
`Nat.totient (p ^ k) * Nat.card (GL (Fin 2) (ZMod (p ^ k))) * p ^ (4 * i)`. -/
theorem typeCentralizerCard_threeTwoOneType (p k i : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    typeCentralizerCard 3 p k hk (threeTwoOneType p k i) =
      Nat.totient (p ^ k) * Nat.card (GL (Fin 2) (ZMod (p ^ k))) * p ^ (4 * i) := by
  let lam : Fin 2 → ZMod (p ^ k) := ![0, ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hlam : Function.Injective lam := dTwo_inj hi; let m : Fin 2 → ℕ := ![2, 1]
  let d : Fin 3 → ZMod (p ^ k) := ![0, 0, ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) =
      ∑ a : Fin 2, Multiset.replicate (m a) (lam a) := by
    rw [← diagSym_coe d, diagSym_three_coe, Fin.sum_univ_two]; ext x
    by_cases h0 : x = 0 <;> by_cases h1 : x = ((p ^ i : ℕ) : ZMod (p ^ k)) <;>
      simp [m, lam, Multiset.count_cons, Multiset.count_singleton, h0, h1, eq_comm]
  rw [threeTwoOneType_def, typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq (d := d) rfl,
    card_centralizerGL_diagonal_block hk hlam m hd, Fin.prod_univ_two, Fin.prod_univ_two,
    show Finset.Iio (0 : Fin 2) = ∅ from by decide,
    show Finset.Iio (1 : Fin 2) = {0} from by decide, Finset.prod_empty, Finset.prod_singleton,
    one_mul]
  change (Nat.card (GL (Fin 2) (ZMod (p ^ k))) * Nat.card (GL (Fin 1) (ZMod (p ^ k)))) *
    p ^ (2 * 2 * 1 * pVal p k (0 - ((p ^ i : ℕ) : ZMod (p ^ k)))) = _
  rw [natCard_GL_one_eq_totient p k hk, zero_sub, pVal_neg, pVal_pow_cast hi]; ring

private def starThree : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private instance : DecidableRel starThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

private theorem starThree_isTree : starThree.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ by
    have h0 : ∀ x : Fin 3, starThree.Reachable 0 x := fun x ↦ by
      fin_cases x; exacts [.refl 0, SimpleGraph.Adj.reachable (by decide),
        SimpleGraph.Adj.reachable (by decide)]
    exact (h0 u).symm.trans (h0 v)⟩, by
    rw [Nat.card_eq_fintype_card, ← starThree.edgeFinset_card,
      show starThree.edgeFinset = {s(0, 1), s(0, 2)} from by decide,
      Finset.card_pair (by decide), Nat.card_eq_fintype_card, Fintype.card_fin]⟩

private theorem starThree_isPermissibleSpanningTree (G : ValuationGraph (Fin 3))
    {i j : ℕ} (hij : i ≤ j) (h01 : G.weight 0 1 = j) (h02 : G.weight 0 2 = i)
    (h12 : G.weight 1 2 = i) : IsPermissibleSpanningTree G starThree := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  refine ⟨starThree_isTree, fun a u v ↦ ⟨fun hr ↦ ?_, fun hr ↦ hr.mono inf_le_right⟩⟩
  by_cases ha_i : a ≤ i
  · exact (starThree_isTree.connected.mono (G' := starThree ⊓ G.thresholdGraph a)
      fun x y hxy ↦ ⟨hxy, ⟨hxy.ne, by
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;> first
          | exact absurd rfl hxy.ne | exact ha_i.trans (hij.trans h01.ge)
          | exact ha_i.trans h02.ge | exact ha_i.trans h12.ge
          | exact ha_i.trans (hij.trans ((G.weight_comm 1 0).trans h01).ge)
          | exact ha_i.trans ((G.weight_comm 2 0).trans h02).ge
          | exact ha_i.trans ((G.weight_comm 2 1).trans h12).ge⟩⟩).preconnected u v
  · by_cases ha_j : a ≤ j
    · exact hr.mono fun x y hxy ↦ ⟨by
        have hw := hxy.2
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl
        exacts [absurd rfl hxy.1, Or.inl ⟨rfl, by decide⟩, absurd (h02 ▸ hw) ha_i,
          Or.inr ⟨rfl, by decide⟩, absurd rfl hxy.1, absurd (h12 ▸ hw) ha_i,
          absurd ((G.weight_comm 2 0).trans h02 ▸ hw) ha_i,
          absurd ((G.weight_comm 2 1).trans h12 ▸ hw) ha_i, absurd rfl hxy.1], hxy⟩
    · rw [show G.thresholdGraph a = ⊥ from by
        ext x y; simp only [ValuationGraph.thresholdGraph_adj, SimpleGraph.bot_adj, iff_false,
          not_and, not_le]; intro hxy
        rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | (rw [h01]; omega) | (rw [h02]; omega) |
            (rw [h12]; omega) | (rw [G.weight_comm, h01]; omega) |
            (rw [G.weight_comm, h02]; omega) | (rw [G.weight_comm, h12]; omega)] at hr
      obtain rfl : u = v := by simpa using hr
      exact .refl u

private theorem diagSym_triple_count {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : α) :
    (diagSym ![a, b, c] : Multiset α).count x = if x = a ∨ x = b ∨ x = c then 1 else 0 := by
  rw [diagSym_three_coe]; by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;>
    simp [hab, hac, hbc, ha, hb, hc, eq_comm]

private theorem diagSym_triple_toFinset {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (diagSym ![a, b, c] : Multiset α).toFinset = {a, b, c} := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
    ← Multiset.count_pos, diagSym_triple_count hab hac hbc]
  by_cases h : x = a ∨ x = b ∨ x = c <;> simp [h]

private theorem diagSym_triple_toFinset_card {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (diagSym ![a, b, c] : Multiset α).toFinset.card = 3 := by
  rw [diagSym_triple_toFinset hab hac hbc,
    Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private theorem hasSameType_triple_of_weights {p k : ℕ} [Fact p.Prime]
    {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod (p ^ k)} (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (hbc₁ : b₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hac₂ : a₂ ≠ c₂) (hbc₂ : b₂ ≠ c₂)
    (w12 : pVal p k (a₁ - b₁) = pVal p k (a₂ - b₂))
    (w13 : pVal p k (a₁ - c₁) = pVal p k (a₂ - c₂))
    (w23 : pVal p k (b₁ - c₁) = pVal p k (b₂ - c₂)) :
    HasSameType 3 p k (diagSym ![a₁, b₁, c₁]) (diagSym ![a₂, b₂, c₂]) := by
  classical
  let f : ZMod (p ^ k) → ZMod (p ^ k) := fun x ↦ if x = a₁ then a₂ else if x = b₁ then b₂ else c₂
  let g : ZMod (p ^ k) → ZMod (p ^ k) := fun y ↦ if y = a₂ then a₁ else if y = b₂ then b₁ else c₁
  have hfa : f a₁ = a₂ := by simp [f]
  have hfb : f b₁ = b₂ := by simp [f, hab₁.symm]
  have hfc : f c₁ = c₂ := by simp [f, hac₁.symm, hbc₁.symm]
  have hga : g a₂ = a₁ := by simp [g]
  have hgb : g b₂ = b₁ := by simp [g, hab₂.symm]
  have hgc : g c₂ = c₁ := by simp [g, hac₂.symm, hbc₂.symm]
  have hs1 := diagSym_triple_toFinset hab₁ hac₁ hbc₁
  have hs2 := diagSym_triple_toFinset hab₂ hac₂ hbc₂
  refine hasSameType_of_bij f g ?_ ?_ ?_
  · intro x hx
    rw [hs1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hs2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl
    · rw [hfa, hga, diagSym_triple_count hab₁ hac₁ hbc₁, diagSym_triple_count hab₂ hac₂ hbc₂]; simp
    · rw [hfb, hgb, diagSym_triple_count hab₁ hac₁ hbc₁, diagSym_triple_count hab₂ hac₂ hbc₂]; simp
    · rw [hfc, hgc, diagSym_triple_count hab₁ hac₁ hbc₁, diagSym_triple_count hab₂ hac₂ hbc₂]; simp
  · intro y hy
    rw [hs2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [hs1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases hy with rfl | rfl | rfl <;> [rw [hga, hfa]; rw [hgb, hfb]; rw [hgc, hfc]] <;> simp
  · intro x hx y hy hxy
    rw [hs1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
    exacts [absurd rfl hxy, by rw [hfa, hfb, w12], by rw [hfa, hfc, w13],
      by rw [hfb, hfa, ← neg_sub a₂ b₂, pVal_neg, ← neg_sub a₁ b₁, pVal_neg, w12],
      absurd rfl hxy, by rw [hfb, hfc, w23],
      by rw [hfc, hfa, ← neg_sub a₂ c₂, pVal_neg, ← neg_sub a₁ c₁, pVal_neg, w13],
      by rw [hfc, hfb, ← neg_sub b₂ c₂, pVal_neg, ← neg_sub b₁ c₁, pVal_neg, w23],
      absurd rfl hxy]

/-- Over `ZMod (2 ^ k)`, no triple of distinct elements has all three pairwise
`2`-adic valuations equal; consequently the equilateral class `T_{3a}` is empty for `p = 2`. -/
theorem not_equilateral_zmod_two_pow {k : ℕ} {a b c : ZMod (2 ^ k)} (hab : a ≠ b) (hac : a ≠ c) :
    ¬ (pVal 2 k (a - b) = pVal 2 k (a - c) ∧ pVal 2 k (a - b) = pVal 2 k (b - c)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; rintro ⟨h1, h2⟩; set l := pVal 2 k (a - b)
  have hl : l < k := pVal_lt_of_ne_zero (sub_ne_zero.mpr hab)
  obtain ⟨r₁, hr₁⟩ := pVal_spec (sub_ne_zero.mpr hab)
  obtain ⟨r₂, hr₂⟩ := pVal_spec (sub_ne_zero.mpr hac)
  change (a - b) = (r₁.1.val : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l at hr₁
  rw [show ((2 : ℕ) : ZMod (2 ^ k)) ^ pVal 2 k (a - c) = (2 : ZMod (2 ^ k)) ^ l from by
    rw [← h1]; norm_num] at hr₂
  have hodd : ∀ {m : ℕ} (hm : m < k) {u : (ZMod (2 ^ (k - m)))ˣ}, u.1.val % 2 = 1 :=
    fun {m} hm {u} ↦ by
      have : NeZero (2 ^ (k - m)) := ⟨(pow_pos (by decide : 0 < 2) _).ne'⟩
      have hcop : Nat.Coprime u.1.val (2 ^ (k - m)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
      have hnd : ¬ 2 ∣ u.1.val := fun hd ↦
        Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd hd (dvd_pow_self 2 (by omega)))
      omega
  have hdvd : ∀ {m n : ℕ}, m % 2 = 1 → n % 2 = 1 → n ≤ m →
      2 ^ (l + 1) ∣ (((m : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l -
        (n : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l).val) := fun {m n} hm hn hnm ↦ by
    obtain ⟨q, hq⟩ : 2 ∣ (m - n) := by omega
    rw [show (m : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l -
        (n : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l = ((q * 2 ^ (l + 1) : ℕ) : ZMod (2 ^ k)) from by
      rw [← sub_mul, ← Nat.cast_sub hnm, hq]; push_cast; ring, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega))).mpr (dvd_mul_left _ _)
  have hge : l + 1 ≤ pVal 2 k (b - c) := by
    rw [pVal_le_iff_pow_dvd_val (by omega)]; rcases le_total r₁.1.val r₂.1.val with hle | hle
    · rw [show b - c = (r₂.1.val : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l -
          (r₁.1.val : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l from by rw [← hr₁, ← hr₂]; ring]
      exact hdvd (hodd (h1 ▸ hl) (u := r₂)) (hodd hl (u := r₁)) hle
    · rw [← pVal_le_iff_pow_dvd_val (by omega), ← pVal_neg (b - c),
        show -(b - c) = (r₁.1.val : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l -
          (r₂.1.val : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ l from by rw [← hr₁, ← hr₂]; ring,
        pVal_le_iff_pow_dvd_val (by omega)]
      exact hdvd (hodd hl (u := r₁)) (hodd (h1 ▸ hl) (u := r₂)) hle
  omega

private theorem dEqui_inj {p k i : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k) :
    Function.Injective (![0, ((p ^ i : ℕ) : ZMod (p ^ k)),
      ((2 * p ^ i : ℕ) : ZMod (p ^ k))] : Fin 3 → ZMod (p ^ k)) :=
  inj3 (pow_cast_ne_zero hi).symm (two_mul_pow_cast_ne_zero hp2 hi).symm fun h ↦ by
    have hs : ((2 * p ^ i : ℕ) : ZMod (p ^ k)) - ((p ^ i : ℕ) : ZMod (p ^ k)) =
        ((p ^ i : ℕ) : ZMod (p ^ k)) := by push_cast; ring
    rw [← h, sub_self] at hs; exact pow_cast_ne_zero hi hs.symm

private theorem dEqui_weight {p k i : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k)
    (hd : Function.Injective (![0, ((p ^ i : ℕ) : ZMod (p ^ k)),
      ((2 * p ^ i : ℕ) : ZMod (p ^ k))] : Fin 3 → ZMod (p ^ k))) {u v : Fin 3} (huv : u ≠ v) :
    (diagonalValuationGraph (![0, ((p ^ i : ℕ) : ZMod (p ^ k)),
      ((2 * p ^ i : ℕ) : ZMod (p ^ k))] : Fin 3 → ZMod (p ^ k)) hd).weight u v = i := by
  rw [diagonalValuationGraph_weight_of_ne hd huv]; fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · change pVal p k (0 - _) = i; rw [zero_sub, pVal_neg]; exact pVal_pow_cast hi
  · change pVal p k (0 - _) = i; rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow_cast hp2 hi
  · change pVal p k (_ - 0) = i; rw [sub_zero]; exact pVal_pow_cast hi
  · exact absurd rfl huv
  · change pVal p k (((p ^ i : ℕ) : ZMod (p ^ k)) - ((2 * p ^ i : ℕ) : ZMod (p ^ k))) = i
    rw [show ((p ^ i : ℕ) : ZMod (p ^ k)) - ((2 * p ^ i : ℕ) : ZMod (p ^ k)) =
      -((p ^ i : ℕ) : ZMod (p ^ k)) from by push_cast; ring, pVal_neg]; exact pVal_pow_cast hi
  · change pVal p k (_ - 0) = i; rw [sub_zero]; exact pVal_two_mul_pow_cast hp2 hi
  · change pVal p k (((2 * p ^ i : ℕ) : ZMod (p ^ k)) - ((p ^ i : ℕ) : ZMod (p ^ k))) = i
    rw [show ((2 * p ^ i : ℕ) : ZMod (p ^ k)) - ((p ^ i : ℕ) : ZMod (p ^ k)) =
      ((p ^ i : ℕ) : ZMod (p ^ k)) by push_cast; ring]; exact pVal_pow_cast hi
  · exact absurd rfl huv

/-- `6 * typeClassCount 3 p k (threeEquiType p k i) =
p ^ k * Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i)` for `2 < p` and `i < k`. -/
theorem six_mul_typeClassCount_threeEquiType (p k i : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hi : i < k) :
    6 * typeClassCount 3 p k (threeEquiType p k i) =
      p ^ k * Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i) := by
  classical
  let d : Fin 3 → ZMod (p ^ k) :=
    ![0, ((p ^ i : ℕ) : ZMod (p ^ k)), ((2 * p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : Function.Injective d := dEqui_inj hp2 hi; let G := diagonalValuationGraph d hd
  have hwt : ∀ u v : Fin 3, u ≠ v → G.weight u v = i := fun u v huv ↦ dEqui_weight hp2 hi hd huv
  have hTconn : (starThree ⊓ G.thresholdGraph i).Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin 3, (starThree ⊓ G.thresholdGraph i).Reachable 0 x := fun x ↦ by
      fin_cases x; exacts [.refl 0,
        SimpleGraph.Adj.reachable ⟨by decide, by decide, (hwt 0 1 (by decide)).ge⟩,
        SimpleGraph.Adj.reachable ⟨by decide, by decide, (hwt 0 2 (by decide)).ge⟩]
    exact (h0 u).symm.trans (h0 v)⟩
  have hprod := card_isoClassCount_eq_linked_prod G p k (by omega)
    (fun u v huv ↦ diagonalValuationGraph_weight_lt hd huv)
    (starThree_isPermissibleSpanningTree G le_rfl (hwt 0 1 (by decide)) (hwt 0 2 (by decide))
      (hwt 1 2 (by decide)))
  rw [isoClassCount_eq_typeClassCount hd, show Nat.card (WeightedAut G) = 6 from by
      rw [show WeightedAut G = ⊤ from by
        rw [eq_top_iff]; intro σ _; rw [mem_weightedAut_iff]; intro u v
        by_cases huv : u = v
        · subst huv; simp
        · rw [hwt _ _ (σ.injective.ne huv), hwt _ _ huv],
        Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide,
    show distinctWeights G = {i} from by
      ext w; rw [mem_distinctWeights_iff, Finset.mem_singleton]
      exact ⟨fun ⟨u, v, huv, hw⟩ ↦ hw ▸ hwt u v huv,
        fun hw ↦ ⟨0, 1, by decide, hw ▸ hwt 0 1 (by decide)⟩⟩,
    Finset.prod_singleton, prod_linkedCells_eq_prod_of_map i (G := G) (T := starThree)
      (fun L ↦ ∏ l ∈ Finset.Icc 1 L.card, (p ^ (k - i) - l * p ^ (k - i - 1))) (by simp)
      (fun _ ↦ (0 : Fin 1)) (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
      (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ hTconn.preconnected u v⟩),
    Fin.prod_univ_one, card_filter_symWeight_const,
    show starThree.edgeFinset = {s(0, 1), s(0, 2)} from by decide,
    show ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))).filter (fun e ↦ G.symWeight e = i) =
        {s(0, 1), s(0, 2)} from Finset.filter_true_of_mem fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he
      · rw [ValuationGraph.symWeight_mk]; exact hwt _ _ (by decide)
      · rw [Finset.mem_singleton.mp he, ValuationGraph.symWeight_mk]; exact hwt _ _ (by decide),
    Finset.card_pair (by decide), show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.prod_pair (by decide), one_mul, totient_prime_pow_sub hi, ← phiFactor_def 2 p (k - i),
    ← mul_assoc] at hprod
  exact hprod

/-- Rational form of `typeClassCount 3 p k (threeEquiType p k i)` for `2 < p` and `i < k`. -/
theorem typeClassCount_threeEquiType_rat (p k i : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (hi : i < k) :
    (typeClassCount 3 p k (threeEquiType p k i) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (phiFactor 2 p (k - i) : ℚ) / 6 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (six_mul_typeClassCount_threeEquiType p k i hp2 hi)
  push_cast at h; linarith

/-- `typeCentralizerCard` of `threeEquiType p k i` (`2 < p`, `i < k`) is
`Nat.totient (p ^ k) ^ 3 * p ^ (6 * i)`. -/
theorem typeCentralizerCard_threeEquiType (p k i : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hp2 : 2 < p) (hi : i < k) :
    typeCentralizerCard 3 p k hk (threeEquiType p k i) =
      Nat.totient (p ^ k) ^ 3 * p ^ (6 * i) := by
  let d : Fin 3 → ZMod (p ^ k) :=
    ![0, ((p ^ i : ℕ) : ZMod (p ^ k)), ((2 * p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : Function.Injective d := dEqui_inj hp2 hi
  rw [threeEquiType_def, typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq (d := d) rfl,
    card_centralizerGL_diagonal_distinct hk hd, Fin.prod_univ_three,
    show Finset.Iio (0 : Fin 3) = ∅ from by decide,
    show Finset.Iio (1 : Fin 3) = {0} from by decide,
    show Finset.Iio (2 : Fin 3) = {0, 1} from by decide, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_pair (by decide), one_mul,
    ← diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 1),
    ← diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 2),
    ← diagonalValuationGraph_weight_of_ne hd (by decide : (1 : Fin 3) ≠ 2),
    dEqui_weight hp2 hi hd (by decide), dEqui_weight hp2 hi hd (by decide),
    dEqui_weight hp2 hi hd (by decide), ← pow_add, ← pow_add]
  congr 2; ring

private theorem dIso_inj {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    Function.Injective (![0, ((p ^ j : ℕ) : ZMod (p ^ k)),
      ((p ^ i : ℕ) : ZMod (p ^ k))] : Fin 3 → ZMod (p ^ k)) :=
  inj3 (pow_cast_ne_zero hj).symm (pow_cast_ne_zero (hij.trans hj)).symm
    (pow_cast_ne_pow_cast hij hj).symm

private theorem dIso_weights {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k)
    (hd : Function.Injective (![0, ((p ^ j : ℕ) : ZMod (p ^ k)),
      ((p ^ i : ℕ) : ZMod (p ^ k))] : Fin 3 → ZMod (p ^ k))) :
    (diagonalValuationGraph _ hd).weight 0 1 = j ∧
      (diagonalValuationGraph _ hd).weight 0 2 = i ∧
      (diagonalValuationGraph _ hd).weight 1 2 = i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diagonalValuationGraph_weight_of_ne hd (by decide)]
    change pVal p k (0 - ((p ^ j : ℕ) : ZMod (p ^ k))) = j; rw [zero_sub, pVal_neg]
    exact pVal_pow_cast hj
  · rw [diagonalValuationGraph_weight_of_ne hd (by decide)]
    change pVal p k (0 - ((p ^ i : ℕ) : ZMod (p ^ k))) = i; rw [zero_sub, pVal_neg]
    exact pVal_pow_cast (hij.trans hj)
  · rw [diagonalValuationGraph_weight_of_ne hd (by decide)]; exact pVal_pow_sub_pow_cast hij hj

/-- `2 * typeClassCount 3 p k (threeIsoType p k i j) =
p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j))` for `i < j < k`. -/
theorem two_mul_typeClassCount_threeIsoType (p k i j : ℕ) [Fact p.Prime] (hij : i < j)
    (hj : j < k) :
    2 * typeClassCount 3 p k (threeIsoType p k i j) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) := by
  classical
  let d : Fin 3 → ZMod (p ^ k) :=
    ![0, ((p ^ j : ℕ) : ZMod (p ^ k)), ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : Function.Injective d := dIso_inj hij hj; let G := diagonalValuationGraph d hd
  have h01 : G.weight 0 1 = j := (dIso_weights hij hj hd).1
  have h02 : G.weight 0 2 = i := (dIso_weights hij hj hd).2.1
  have h12 : G.weight 1 2 = i := (dIso_weights hij hj hd).2.2
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hedge : starThree.edgeFinset = {s(0, 1), s(0, 2)} := by decide
  have hAut : Nat.card (WeightedAut G) = 2 := by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hperm6 : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = sw ∨ σ 0 = 2 ∨ σ 1 = 2 := by decide
    have hiff : ∀ σ : Equiv.Perm (Fin 3),
        σ ∈ WeightedAut G ↔ σ ∈ ({1, sw} : Finset (Equiv.Perm (Fin 3))) := fun σ ↦ by
      rw [mem_weightedAut_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
      · intro hσ; have hσ01 := hσ 0 1; rw [h01] at hσ01
        have hw2 : ∀ x y : Fin 3, x ≠ y → (x = 2 ∨ y = 2) → G.weight x y = i := fun x y hxy h2 ↦ by
          rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl <;>
            simp [G.weight_comm, h02, h12] at hxy h2 ⊢
        rcases hperm6 σ with rfl | rfl | h0 | h1
        exacts [Or.inl rfl, Or.inr rfl,
          absurd (hw2 (σ 0) (σ 1) (σ.injective.ne (by decide)) (Or.inl h0) ▸ hσ01) hij.ne,
          absurd (hw2 (σ 0) (σ 1) (σ.injective.ne (by decide)) (Or.inr h1) ▸ hσ01) hij.ne]
      · rintro (rfl | rfl) u v
        · rfl
        · rcases hfin3 u with rfl | rfl | rfl <;> rcases hfin3 v with rfl | rfl | rfl <;>
            simp [sw, Equiv.swap_apply_def, G.weight_comm, h01, h02, h12]
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeEquivRight hiff),
      Fintype.card_coe, Finset.card_pair (by
        intro h; have := Equiv.Perm.ext_iff.mp h 0; revert this; decide)]
  have hTi_conn : (starThree ⊓ G.thresholdGraph i).Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin 3, (starThree ⊓ G.thresholdGraph i).Reachable 0 x := fun x ↦ by
      fin_cases x; exacts [.refl 0, SimpleGraph.Adj.reachable ⟨by decide, by decide, h01 ▸ hij.le⟩,
        SimpleGraph.Adj.reachable ⟨by decide, by decide, h02.ge⟩]
    exact (h0 u).symm.trans (h0 v)⟩
  let compJ : Fin 3 → Fin 2 := ![0, 0, 1]
  have hpj := prod_linkedCells_eq_prod_of_map j (G := G) (T := starThree)
    (fun L ↦ ∏ l ∈ Finset.Icc 1 L.card, (p ^ (k - j) - l * p ^ (k - j - 1))) (by simp)
    compJ (fun c ↦ ⟨if c = 0 then 0 else 2, by fin_cases c <;> simp [compJ]⟩)
    (fun u v ↦ by
      have hadj01 : (starThree ⊓ G.thresholdGraph j).Adj 0 1 := ⟨by decide, by decide, h01.ge⟩
      have hadj : ∀ a b : Fin 3, (starThree ⊓ G.thresholdGraph j).Adj a b → compJ a = compJ b :=
        fun a b hab ↦ by
          have hw := hab.2.2; rcases hfin3 a with rfl | rfl | rfl <;>
            rcases hfin3 b with rfl | rfl | rfl <;>
            first | rfl | (rw [h02] at hw; omega) | (rw [h12] at hw; omega) |
              (rw [G.weight_comm, h02] at hw; omega) | (rw [G.weight_comm, h12] at hw; omega)
      refine ⟨fun hr ↦ walk_comp_eq_of_adj compJ hadj hr, fun hc ↦ by
        rcases hfin3 u with rfl | rfl | rfl <;> rcases hfin3 v with rfl | rfl | rfl
        exacts [.refl 0, hadj01.reachable, by simp [compJ] at hc, hadj01.symm.reachable,
          .refl 1, by simp [compJ] at hc, by simp [compJ] at hc, by simp [compJ] at hc, .refl 2]⟩)
  have hprod := card_isoClassCount_eq_linked_prod G p k (by omega)
    (fun u v huv ↦ diagonalValuationGraph_weight_lt hd huv)
    (starThree_isPermissibleSpanningTree G hij.le h01 h02 h12)
  rw [isoClassCount_eq_typeClassCount hd, hAut, show distinctWeights G = {i, j} from by
      ext w; rw [mem_distinctWeights_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨u, v, huv, hw⟩ ↦ hw ▸ by
        rcases hfin3 u with rfl | rfl | rfl <;> rcases hfin3 v with rfl | rfl | rfl <;>
          simp [G.weight_comm, h01, h02, h12] at huv ⊢,
        by rintro (rfl | rfl); exacts [⟨0, 2, by decide, h02⟩, ⟨0, 1, by decide, h01⟩]⟩,
    Finset.prod_pair hij.ne, prod_linkedCells_eq_prod_of_map i (G := G) (T := starThree)
      (fun L ↦ ∏ l ∈ Finset.Icc 1 L.card, (p ^ (k - i) - l * p ^ (k - i - 1))) (by simp)
      (fun _ ↦ (0 : Fin 1)) (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
      (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ hTi_conn.preconnected u v⟩),
    hpj, Fin.prod_univ_one, Fin.prod_univ_two, card_filter_symWeight_const, hedge,
    show ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))).filter (fun e ↦ G.symWeight e = i) =
        {s(0, 2)} from by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by
          rintro ⟨rfl | rfl, hw⟩
          exacts [by rw [ValuationGraph.symWeight_mk, h01] at hw; omega, rfl],
        by rintro rfl; exact ⟨Or.inr rfl, by rw [ValuationGraph.symWeight_mk, h02]⟩⟩,
    Finset.card_singleton,
    show ((Finset.univ.filter fun e : Sym2 (Fin 3) ↦
        e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) ∧ G.symWeight e = j).filter
        fun e ↦ ∀ v ∈ e, compJ v = 0) = {s(0, 1)} from by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and]
      exact ⟨by
          rintro ⟨⟨rfl | rfl, hw⟩, _⟩
          exacts [rfl, by rw [ValuationGraph.symWeight_mk, h02] at hw; omega],
        by rintro rfl; exact ⟨⟨Or.inl rfl, by rw [ValuationGraph.symWeight_mk]; exact h01⟩,
          fun v hv ↦ by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> rfl⟩⟩,
    Finset.card_singleton,
    show ((Finset.univ.filter fun e : Sym2 (Fin 3) ↦
        e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) ∧ G.symWeight e = j).filter
        fun e ↦ ∀ v ∈ e, compJ v = 1).card = 0 from by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he h2
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and] at he
      have := h2 0 (by rcases he.1 with rfl | rfl <;> simp); revert this; decide,
    show Finset.Icc 1 0 = ∅ from by decide, Finset.prod_empty, mul_one] at hprod
  simp only [Finset.Icc_self, Finset.prod_singleton, one_mul,
    totient_prime_pow_sub (hij.trans hj), totient_prime_pow_sub hj] at hprod
  rw [← mul_assoc] at hprod; exact hprod

/-- Rational form of `typeClassCount 3 p k (threeIsoType p k i j)` for `i < j < k`. -/
theorem typeClassCount_threeIsoType_rat (p k i j : ℕ) [Fact p.Prime] (hij : i < j) (hj : j < k) :
    (typeClassCount 3 p k (threeIsoType p k i j) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (two_mul_typeClassCount_threeIsoType p k i j hij hj)
  push_cast at h; linarith

/-- `typeCentralizerCard` of `threeIsoType p k i j` (`i < j < k`) is
`Nat.totient (p ^ k) ^ 3 * p ^ (4 * i + 2 * j)`. -/
theorem typeCentralizerCard_threeIsoType (p k i j : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hij : i < j) (hj : j < k) :
    typeCentralizerCard 3 p k hk (threeIsoType p k i j) =
      Nat.totient (p ^ k) ^ 3 * p ^ (4 * i + 2 * j) := by
  let d : Fin 3 → ZMod (p ^ k) := ![0, ((p ^ j : ℕ) : ZMod (p ^ k)), ((p ^ i : ℕ) : ZMod (p ^ k))]
  have hd : Function.Injective d := dIso_inj hij hj
  obtain ⟨h01, h02, h12⟩ := dIso_weights hij hj hd
  rw [threeIsoType_def, typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq (d := d) rfl,
    card_centralizerGL_diagonal_distinct hk hd, Fin.prod_univ_three,
    show Finset.Iio (0 : Fin 3) = ∅ from by decide,
    show Finset.Iio (1 : Fin 3) = {0} from by decide,
    show Finset.Iio (2 : Fin 3) = {0, 1} from by decide, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_pair (by decide), one_mul,
    ← diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 1),
    ← diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 2),
    ← diagonalValuationGraph_weight_of_ne hd (by decide : (1 : Fin 3) ≠ 2),
    h01, h02, h12, ← pow_add, ← pow_add]; congr 2; ring

private theorem threeType_ne_of_card {p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) 3}
    (hc : (s₁ : Multiset (ZMod (p ^ k))).toFinset.card ≠
      (s₂ : Multiset (ZMod (p ^ k))).toFinset.card) :
    typeOfSym s₁ ≠ typeOfSym s₂ := fun h ↦ hc (toFinset_card_of_typeOfSym_eq h)

private theorem three_card_twoOne {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    (diagSym ![0, 0, ((p ^ i : ℕ) : ZMod (p ^ k))] : Multiset (ZMod (p ^ k))).toFinset.card =
      2 := by
  rw [diagSym_twoOne_toFinset (pow_cast_ne_zero hi).symm,
    Finset.card_pair (pow_cast_ne_zero hi).symm]

private theorem three_card_triple {p k : ℕ} (d : Fin 3 → ZMod (p ^ k)) (hd : Function.Injective d) :
    (diagSym d : Multiset (ZMod (p ^ k))).toFinset.card = 3 := by
  classical
  rw [show d = ![d 0, d 1, d 2] from by ext t; fin_cases t <;> rfl]
  exact diagSym_triple_toFinset_card (hd.ne (by decide : (0 : Fin 3) ≠ 1))
    (hd.ne (by decide : (0 : Fin 3) ≠ 2)) (hd.ne (by decide : (1 : Fin 3) ≠ 2))

private theorem threeTwoOneType_inj {p k i j : ℕ} [Fact p.Prime] (hi : i < k) (hj : j < k)
    (heq : threeTwoOneType p k i = threeTwoOneType p k j) : i = j := by
  rw [threeTwoOneType_def, threeTwoOneType_def, typeOfSym_eq_iff,
    hasSameType_twoOne_iff (pow_cast_ne_zero hi).symm (pow_cast_ne_zero hj).symm] at heq
  rwa [zero_sub, zero_sub, pVal_neg, pVal_neg, pVal_pow_cast hi, pVal_pow_cast hj] at heq

private theorem pairVal_of_typeOfSym_eq {p k : ℕ} {d₁ d₂ : Fin 3 → ZMod (p ^ k)}
    (hd₁ : Function.Injective d₁) (hd₂ : Function.Injective d₂)
    (h : typeOfSym (diagSym d₁) = typeOfSym (diagSym d₂)) {a b : Fin 3} (hab : a ≠ b) :
    ∃ x y : Fin 3, x ≠ y ∧ pVal p k (d₁ a - d₁ b) = pVal p k (d₂ x - d₂ y) := by
  classical
  have hf1 := diagSym_triple_toFinset (hd₁.ne (by decide : (0 : Fin 3) ≠ 1))
    (hd₁.ne (by decide : (0 : Fin 3) ≠ 2)) (hd₁.ne (by decide : (1 : Fin 3) ≠ 2))
  have hf2 := diagSym_triple_toFinset (hd₂.ne (by decide : (0 : Fin 3) ≠ 1))
    (hd₂.ne (by decide : (0 : Fin 3) ≠ 2)) (hd₂.ne (by decide : (1 : Fin 3) ≠ 2))
  have hv1 : d₁ = ![d₁ 0, d₁ 1, d₁ 2] := by ext t; fin_cases t <;> rfl
  have hv2 : d₂ = ![d₂ 0, d₂ 1, d₂ 2] := by ext t; fin_cases t <;> rfl
  have hmem : ∀ z : Fin 3, d₁ z ∈ (diagSym d₁ : Multiset (ZMod (p ^ k))).toFinset := fun z ↦ by
    rw [hv1, hf1]; fin_cases z <;> simp
  obtain ⟨u, hu, v, hv, huv, hpv⟩ :=
    pairVal_mem_of_hasSameType (typeOfSym_eq_iff.mp h) (hmem a) (hmem b) (hd₁.ne hab)
  rw [hv2, hf2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hex : ∀ {w : ZMod (p ^ k)}, w = d₂ 0 ∨ w = d₂ 1 ∨ w = d₂ 2 → ∃ x : Fin 3, w = d₂ x := by
    rintro _ (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨x, rfl⟩ := hex hu; obtain ⟨y, rfl⟩ := hex hv
  exact ⟨x, y, fun hxy ↦ huv (congrArg d₂ hxy), hpv.symm⟩

private theorem dIso_weight_mem {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k)
    (hd : Function.Injective (![0, ((p ^ j : ℕ) : ZMod (p ^ k)), ((p ^ i : ℕ) : ZMod (p ^ k))] :
      Fin 3 → ZMod (p ^ k))) {x y : Fin 3} (hxy : x ≠ y) :
    (diagonalValuationGraph _ hd).weight x y = i ∨
      (diagonalValuationGraph _ hd).weight x y = j := by
  obtain ⟨h01, h02, h12⟩ := dIso_weights hij hj hd; fin_cases x <;> fin_cases y
  exacts [absurd rfl hxy, Or.inr h01, Or.inl h02,
    Or.inr ((diagonalValuationGraph _ hd).weight_comm 1 0 ▸ h01), absurd rfl hxy, Or.inl h12,
    Or.inl ((diagonalValuationGraph _ hd).weight_comm 2 0 ▸ h02),
    Or.inl ((diagonalValuationGraph _ hd).weight_comm 2 1 ▸ h12), absurd rfl hxy]

private theorem threeEquiType_ne_iso {p k i i' j' : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hi : i < k) (hij : i' < j') (hj : j' < k) : threeEquiType p k i ≠ threeIsoType p k i' j' := by
  intro h; have hd1 := dEqui_inj hp2 hi; have hd2 := dIso_inj (p := p) hij hj
  obtain ⟨h01, h02, _⟩ := dIso_weights hij hj hd2
  obtain ⟨x, y, hxy, hpv1⟩ := pairVal_of_typeOfSym_eq hd2 hd1 h.symm (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨x', y', hxy', hpv2⟩ :=
    pairVal_of_typeOfSym_eq hd2 hd1 h.symm (by decide : (0 : Fin 3) ≠ 2)
  rw [← diagonalValuationGraph_weight_of_ne hd2 (by decide : (0 : Fin 3) ≠ 1), h01,
    ← diagonalValuationGraph_weight_of_ne hd1 hxy, dEqui_weight hp2 hi hd1 hxy] at hpv1
  rw [← diagonalValuationGraph_weight_of_ne hd2 (by decide : (0 : Fin 3) ≠ 2), h02,
    ← diagonalValuationGraph_weight_of_ne hd1 hxy', dEqui_weight hp2 hi hd1 hxy'] at hpv2; omega

private theorem threeEquiType_inj {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k)
    (hj : j < k) (heq : threeEquiType p k i = threeEquiType p k j) : i = j := by
  have hd1 := dEqui_inj hp2 hi; have hd2 := dEqui_inj hp2 hj
  obtain ⟨x, y, hxy, hpv⟩ := pairVal_of_typeOfSym_eq hd1 hd2 heq (by decide : (0 : Fin 3) ≠ 1)
  rwa [← diagonalValuationGraph_weight_of_ne hd1 (by decide : (0 : Fin 3) ≠ 1),
    dEqui_weight hp2 hi hd1 (by decide : (0 : Fin 3) ≠ 1),
    ← diagonalValuationGraph_weight_of_ne hd2 hxy, dEqui_weight hp2 hj hd2 hxy] at hpv

private theorem threeIsoType_inj {p k i j i' j' : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k)
    (hij' : i' < j') (hj' : j' < k)
    (heq : threeIsoType p k i j = threeIsoType p k i' j') : i = i' ∧ j = j' := by
  have hd1 := dIso_inj (p := p) hij hj; have hd2 := dIso_inj (p := p) hij' hj'
  obtain ⟨h01, h02, _⟩ := dIso_weights hij hj hd1; obtain ⟨h01', _, _⟩ := dIso_weights hij' hj' hd2
  obtain ⟨x1, y1, hxy1, hpv1⟩ := pairVal_of_typeOfSym_eq hd1 hd2 heq (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨x2, y2, hxy2, hpv2⟩ := pairVal_of_typeOfSym_eq hd1 hd2 heq (by decide : (0 : Fin 3) ≠ 2)
  obtain ⟨x3, y3, hxy3, hpv3⟩ :=
    pairVal_of_typeOfSym_eq hd2 hd1 heq.symm (by decide : (0 : Fin 3) ≠ 1)
  have h1 := dIso_weight_mem hij' hj' hd2 hxy1; have h2 := dIso_weight_mem hij' hj' hd2 hxy2
  have h3 := dIso_weight_mem hij hj hd1 hxy3
  rw [diagonalValuationGraph_weight_of_ne hd2 hxy1, ← hpv1,
    ← diagonalValuationGraph_weight_of_ne hd1 (by decide : (0 : Fin 3) ≠ 1), h01] at h1
  rw [diagonalValuationGraph_weight_of_ne hd2 hxy2, ← hpv2,
    ← diagonalValuationGraph_weight_of_ne hd1 (by decide : (0 : Fin 3) ≠ 2), h02] at h2
  rw [diagonalValuationGraph_weight_of_ne hd1 hxy3, ← hpv3,
    ← diagonalValuationGraph_weight_of_ne hd2 (by decide : (0 : Fin 3) ≠ 1), h01'] at h3; omega

private theorem diagSym_perm3_eq {α : Type*} (a b c : α) :
    diagSym ![a, b, c] = diagSym ![b, a, c] ∧ diagSym ![a, b, c] = diagSym ![a, c, b] ∧
      diagSym ![a, b, c] = diagSym ![b, c, a] := by
  refine ⟨Sym.ext ?_, Sym.ext ?_, Sym.ext ?_⟩ <;>
    simp only [diagSym_three_coe, Multiset.insert_eq_cons]
  · exact Multiset.cons_swap a b {c}
  · change a ::ₘ b ::ₘ c ::ₘ 0 = a ::ₘ c ::ₘ b ::ₘ 0
    exact congrArg (a ::ₘ ·) (Multiset.cons_swap b c 0)
  · change a ::ₘ b ::ₘ c ::ₘ 0 = b ::ₘ c ::ₘ a ::ₘ 0
    rw [Multiset.cons_swap a b]; exact congrArg (b ::ₘ ·) (Multiset.cons_swap a c 0)

private theorem three_exists_twoOne {p k : ℕ} [Fact p.Prime] {a b : ZMod (p ^ k)} (hab : a ≠ b) :
    typeOfSym (diagSym ![a, a, b]) = threeTwoOneType p k (pVal p k (a - b)) := by
  have hi := pVal_lt_of_ne_zero (sub_ne_zero.mpr hab)
  rw [threeTwoOneType_def, typeOfSym_eq_iff, hasSameType_twoOne_iff hab (pow_cast_ne_zero hi).symm,
    zero_sub, pVal_neg, pVal_pow_cast hi]

private theorem three_exists_triple {p k : ℕ} [Fact p.Prime] {a b c : ZMod (p ^ k)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : pVal p k (a - c) ≤ pVal p k (a - b))
    (h2 : pVal p k (a - c) = pVal p k (b - c)) :
    (2 < p ∧ typeOfSym (diagSym ![a, b, c]) = threeEquiType p k (pVal p k (a - c))) ∨
      (pVal p k (a - c) < pVal p k (a - b) ∧
        typeOfSym (diagSym ![a, b, c]) =
          threeIsoType p k (pVal p k (a - c)) (pVal p k (a - b))) := by
  set i := pVal p k (a - c); set j := pVal p k (a - b)
  have hi := pVal_lt_of_ne_zero (sub_ne_zero.mpr hac)
  have hj := pVal_lt_of_ne_zero (sub_ne_zero.mpr hab)
  rcases eq_or_lt_of_le h1 with hij | hij
  · have hp2 : 2 < p := by
      rcases (Fact.out : p.Prime).two_le.eq_or_lt with rfl | hgt
      exacts [False.elim (not_equilateral_zmod_two_pow hab hac ⟨hij.symm, hij.symm.trans h2⟩), hgt]
    have hd := dEqui_inj hp2 hi; refine Or.inl ⟨hp2, ?_⟩; rw [threeEquiType_def, typeOfSym_eq_iff]
    exact hasSameType_triple_of_weights hab hac hbc (hd.ne (by decide : (0 : Fin 3) ≠ 1))
      (hd.ne (by decide : (0 : Fin 3) ≠ 2)) (hd.ne (by decide : (1 : Fin 3) ≠ 2))
      (hij.symm.trans
        ((diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 1)).symm.trans
          (dEqui_weight hp2 hi hd (by decide))).symm)
      ((diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 2)).symm.trans
        (dEqui_weight hp2 hi hd (by decide))).symm
      (h2 ▸ ((diagonalValuationGraph_weight_of_ne hd (by decide : (1 : Fin 3) ≠ 2)).symm.trans
        (dEqui_weight hp2 hi hd (by decide))).symm)
  · have hd := dIso_inj (p := p) hij hj; obtain ⟨h01, h02, h12⟩ := dIso_weights hij hj hd
    refine Or.inr ⟨hij, ?_⟩; rw [threeIsoType_def, typeOfSym_eq_iff]
    exact hasSameType_triple_of_weights hab hac hbc (hd.ne (by decide : (0 : Fin 3) ≠ 1))
      (hd.ne (by decide : (0 : Fin 3) ≠ 2)) (hd.ne (by decide : (1 : Fin 3) ≠ 2))
      ((diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 1)).symm.trans h01).symm
      ((diagonalValuationGraph_weight_of_ne hd (by decide : (0 : Fin 3) ≠ 2)).symm.trans h02).symm
      (h2 ▸ ((diagonalValuationGraph_weight_of_ne hd (by decide : (1 : Fin 3) ≠ 2)).symm.trans
        h12).symm)

private theorem matrixType_three_cases {p k : ℕ} [Fact p.Prime] (T : MatrixType 3 p k) :
    T = threeScalarType p k ∨ (∃ i < k, T = threeTwoOneType p k i) ∨
      (2 < p ∧ ∃ i < k, T = threeEquiType p k i) ∨
      (∃ i j, i < j ∧ j < k ∧ T = threeIsoType p k i j) := by
  obtain ⟨s, rfl⟩ := exists_sym_of_matrixType T; obtain ⟨d, rfl⟩ := exists_fun_of_sym s
  rw [show d = ![d 0, d 1, d 2] from by ext a; fin_cases a <;> rfl]
  have hperm := diagSym_perm3_eq (d 0) (d 1) (d 2)
  by_cases h01 : d 0 = d 1
  · by_cases h02 : d 0 = d 2
    · left; rw [threeScalarType_def, three_scalar_vec_eq,
        show (![d 0, d 1, d 2] : Fin 3 → ZMod (p ^ k)) = fun _ ↦ d 0 from by
          ext a; fin_cases a <;> simp [← h01, ← h02], typeOfSym_eq_iff]
      exact hasSameType_const_zero (by decide) (d 0)
    · right; left; exact ⟨_, pVal_lt_of_ne_zero (sub_ne_zero.mpr h02), by
        rw [show ![d 0, d 1, d 2] = ![d 0, d 0, d 2] from by simp [h01], three_exists_twoOne h02]⟩
  · by_cases h02 : d 0 = d 2
    · right; left; exact ⟨_, pVal_lt_of_ne_zero (sub_ne_zero.mpr h01), by
        rw [hperm.2.1, show ![d 0, d 2, d 1] = ![d 0, d 0, d 1] from by simp [h02],
          three_exists_twoOne h01]⟩
    · by_cases h12 : d 1 = d 2
      · right; left; exact ⟨_, pVal_lt_of_ne_zero (sub_ne_zero.mpr (Ne.symm h01)), by
          rw [hperm.2.2, show ![d 1, d 2, d 0] = ![d 1, d 1, d 0] from by simp [h12],
            three_exists_twoOne (Ne.symm h01)]⟩
      · have hwrap : ∀ {a b c : ZMod (p ^ k)}, a ≠ b → a ≠ c → b ≠ c →
            pVal p k (a - c) ≤ pVal p k (a - b) → pVal p k (a - c) = pVal p k (b - c) →
            (2 < p ∧ ∃ i < k, typeOfSym (diagSym ![a, b, c]) = threeEquiType p k i) ∨
              (∃ i j, i < j ∧ j < k ∧ typeOfSym (diagSym ![a, b, c]) = threeIsoType p k i j) :=
          fun hab hac hbc hle heq ↦ by
            rcases three_exists_triple hab hac hbc hle heq with ⟨hp2, ht⟩ | ⟨hlt, ht⟩
            exacts [Or.inl ⟨hp2, _, pVal_lt_of_ne_zero (sub_ne_zero.mpr hac), ht⟩,
              Or.inr ⟨_, _, hlt, pVal_lt_of_ne_zero (sub_ne_zero.mpr hab), ht⟩]
        right; right
        rcases eq_or_ne (pVal p k (d 0 - d 1)) (pVal p k (d 0 - d 2)) with heq12 | hne12
        · by_cases heq02 : pVal p k (d 1 - d 0) = pVal p k (d 1 - d 2)
          · exact hwrap h01 h02 h12 heq12.ge
              (by rw [← heq12, ← pVal_neg (d 0 - d 1), neg_sub, heq02])
          · have hm := pVal_sub_eq_min_of_ne heq02
            have hd01 : pVal p k (d 1 - d 0) = pVal p k (d 0 - d 1) := by
              rw [← pVal_neg (d 0 - d 1), neg_sub]
            rw [hd01] at hm
            rcases le_total (pVal p k (d 0 - d 1)) (pVal p k (d 1 - d 2)) with hle | hle
            · rw [hperm.2.2]; exact hwrap h12 (Ne.symm h01) (Ne.symm h02) (by omega)
                (by rw [hd01, heq12, ← pVal_neg (d 0 - d 2), neg_sub])
            · exact hwrap h01 h02 h12 (by omega) (hm.trans (min_eq_right hle))
        · have hm := pVal_sub_eq_min_of_ne hne12
          rcases lt_or_gt_of_ne hne12 with hlt | hlt
          · have heq' : pVal p k (d 1 - d 2) = pVal p k (d 0 - d 1) := hm.trans (min_eq_left hlt.le)
            rw [← pVal_neg (d 1 - d 2), neg_sub] at heq'
            rw [hperm.2.1]; exact hwrap h02 h01 (Ne.symm h12) hlt.le heq'.symm
          · exact hwrap h01 h02 h12 hlt.le (hm.trans (min_eq_right hlt.le)).symm

private theorem three_scalar_toFinset_card (p k : ℕ) :
    (diagSym (![0, 0, 0] : Fin 3 → ZMod (p ^ k)) :
      Multiset (ZMod (p ^ k))).toFinset.card = 1 := by
  rw [three_scalar_vec_eq, diagSym_const_toFinset (by decide), Finset.card_singleton]

private theorem threeScalarType_not_mem_twoOne (p k : ℕ) [Fact p.Prime] :
    threeScalarType p k ∉ (Finset.range k).image (threeTwoOneType p k) := by
  intro h; rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
  exact threeType_ne_of_card (by
    rw [three_scalar_toFinset_card, three_card_twoOne (Finset.mem_range.mp hi)]; omega) heq.symm

private theorem threeScalarType_not_mem_iso (p k : ℕ) [Fact p.Prime] :
    threeScalarType p k ∉
      ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
        fun x ↦ threeIsoType p k x.1 x.2 := by
  intro h; rcases Finset.mem_image.mp h with ⟨⟨i, j⟩, hij, heq⟩
  rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hij
  exact threeType_ne_of_card (by
    rw [three_scalar_toFinset_card,
      three_card_triple _ (dIso_inj (p := p) hij.2.1 hij.2.2)]; omega) heq.symm

private theorem twoOne_disjoint_iso (p k : ℕ) [Fact p.Prime] :
    Disjoint ((Finset.range k).image (threeTwoOneType p k))
      (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
        fun x ↦ threeIsoType p k x.1 x.2) := by
  refine Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_
  rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨⟨i', j'⟩, hij', heq⟩
  rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hij'
  exact threeType_ne_of_card (by
    rw [three_card_twoOne (Finset.mem_range.mp hi),
      three_card_triple _ (dIso_inj (p := p) hij'.2.1 hij'.2.2)]; omega) heq.symm

private theorem threeTwoOneType_injOn (p k : ℕ) [Fact p.Prime] :
    Set.InjOn (threeTwoOneType p k) (Finset.range k) := fun _ hi _ hj heq ↦
  threeTwoOneType_inj (Finset.mem_coe.mp hi |> Finset.mem_range.mp)
    (Finset.mem_coe.mp hj |> Finset.mem_range.mp) heq

private theorem threeIsoType_injOn (p k : ℕ) [Fact p.Prime] :
    Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ threeIsoType p k x.1 x.2)
      ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) := by
  rintro ⟨i₁, j₁⟩ ha ⟨i₂, j₂⟩ hb heq
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at ha hb
  obtain ⟨rfl, rfl⟩ := threeIsoType_inj ha.2.1 ha.2.2 hb.2.1 hb.2.2 heq; rfl

/-- Complete disjoint classification and parameter injectivity of `MatrixType 3 p k` for odd
prime `p` (`2 < p`). -/
theorem matrixType_three_eq_union_odd (p k : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    (Finset.univ : Finset (MatrixType 3 p k)) = insert (threeScalarType p k)
      ((Finset.range k).image (threeTwoOneType p k) ∪ ((Finset.range k).image (threeEquiType p k) ∪
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          fun x ↦ threeIsoType p k x.1 x.2)) ∧
      threeScalarType p k ∉ (Finset.range k).image (threeTwoOneType p k) ∪
        ((Finset.range k).image (threeEquiType p k) ∪
          ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
            fun x ↦ threeIsoType p k x.1 x.2) ∧
      Disjoint ((Finset.range k).image (threeTwoOneType p k))
        ((Finset.range k).image (threeEquiType p k) ∪
          ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
            fun x ↦ threeIsoType p k x.1 x.2) ∧
      Disjoint ((Finset.range k).image (threeEquiType p k))
        (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          fun x ↦ threeIsoType p k x.1 x.2) ∧
      Set.InjOn (threeTwoOneType p k) (Finset.range k) ∧
      Set.InjOn (threeEquiType p k) (Finset.range k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ threeIsoType p k x.1 x.2)
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) := by
  refine ⟨?_, ?_, ?_, ?_, threeTwoOneType_injOn p k, ?_, threeIsoType_injOn p k⟩
  · ext T; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico, true_iff]
    rcases matrixType_three_cases T with rfl | ⟨i, hi, rfl⟩ | ⟨_, i, hi, rfl⟩ | ⟨i, j, hij, hj, rfl⟩
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨i, hi, rfl⟩), Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)),
      Or.inr (Or.inr (Or.inr ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))]
  · simp only [Finset.mem_union, not_or]
    refine ⟨threeScalarType_not_mem_twoOne p k, fun h ↦ ?_, threeScalarType_not_mem_iso p k⟩
    rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
    exact threeType_ne_of_card (by
      rw [three_scalar_toFinset_card,
        three_card_triple _ (dEqui_inj hp2 (Finset.mem_range.mp hi))]; omega) heq.symm
  · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_,
      twoOne_disjoint_iso p k⟩
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i', hi', heq⟩
    exact threeType_ne_of_card (by
      rw [three_card_twoOne (Finset.mem_range.mp hi),
        three_card_triple _ (dEqui_inj hp2 (Finset.mem_range.mp hi'))]; omega) heq.symm
  · refine Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨i', j'⟩, hij', heq⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hij'
    exact threeEquiType_ne_iso hp2 (Finset.mem_range.mp hi) hij'.2.1 hij'.2.2 heq.symm
  · intro _ hi _ hj heq
    exact threeEquiType_inj hp2 (Finset.mem_coe.mp hi |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hj |> Finset.mem_range.mp) heq

/-- Complete disjoint classification and parameter injectivity of `MatrixType 3 2 k`
(where `T_{3a}` is absent). -/
theorem matrixType_three_eq_union_two (k : ℕ) :
    (Finset.univ : Finset (MatrixType 3 2 k)) = insert (threeScalarType 2 k)
      ((Finset.range k).image (threeTwoOneType 2 k) ∪
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          fun x ↦ threeIsoType 2 k x.1 x.2) ∧
      threeScalarType 2 k ∉ ((Finset.range k).image (threeTwoOneType 2 k) ∪
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          fun x ↦ threeIsoType 2 k x.1 x.2) ∧
      Disjoint ((Finset.range k).image (threeTwoOneType 2 k))
        (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          fun x ↦ threeIsoType 2 k x.1 x.2) ∧
      Set.InjOn (threeTwoOneType 2 k) (Finset.range k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ threeIsoType 2 k x.1 x.2)
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, twoOne_disjoint_iso 2 k, threeTwoOneType_injOn 2 k, threeIsoType_injOn 2 k⟩
  · ext T; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico, true_iff]
    rcases matrixType_three_cases T with rfl | ⟨i, hi, rfl⟩ | ⟨h2, _⟩ | ⟨i, j, hij, hj, rfl⟩
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨i, hi, rfl⟩), by omega,
      Or.inr (Or.inr ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)]
  · simp only [Finset.mem_union, not_or]
    exact ⟨threeScalarType_not_mem_twoOne 2 k, threeScalarType_not_mem_iso 2 k⟩

/-- Unified classification of `MatrixType 3 p k` for every prime `p` and `k`. -/
theorem matrixType_three_eq_union (p k : ℕ) [Fact p.Prime] :
    (Finset.univ : Finset (MatrixType 3 p k)) = if 2 < p then
      insert (threeScalarType p k) ((Finset.range k).image (threeTwoOneType p k) ∪
        ((Finset.range k).image (threeEquiType p k) ∪
          ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
            fun x ↦ threeIsoType p k x.1 x.2))
    else insert (threeScalarType p k) ((Finset.range k).image (threeTwoOneType p k) ∪
      ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
        fun x ↦ threeIsoType p k x.1 x.2) := by
  split_ifs with hp2
  · exact (matrixType_three_eq_union_odd p k hp2).1
  · have hp_eq2 : p = 2 := by have := (Fact.out : p.Prime).two_le; omega
    subst hp_eq2; exact (matrixType_three_eq_union_two k).1

/-- Concrete witness at `p = 2`, `k = 2` showing why `2 < p` is sharp for disjointness of
`threeEquiType` and `threeIsoType`: over `ZMod 4`, `diag(0, 1, 2)` equals `diag(0, 2, 1)`. -/
theorem threeEquiType_two_eq_threeIsoType :
    threeEquiType 2 2 0 = threeIsoType 2 2 0 1 := by
  rw [threeEquiType_def, threeIsoType_def]
  simp only [pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat]
  exact congrArg typeOfSym (diagSym_perm3_eq (0 : ZMod (2 ^ 2)) 1 2).2.1

/-- Exact number of diagonal matrix types in `M_3(ZMod (p ^ k))` for every prime `p` and `k`:
`1 + 2 * k + k * (k - 1) / 2` for `2 < p`, and `1 + k + k * (k - 1) / 2` for `p = 2`. -/
theorem card_matrixType_three (p k : ℕ) [Fact p.Prime] :
    Fintype.card (MatrixType 3 p k) =
      if 2 < p then 1 + 2 * k + k * (k - 1) / 2 else 1 + k + k * (k - 1) / 2 := by
  have hPcard : ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).card = k * (k - 1) / 2 := by
    rw [Finset.card_sigma]
    simp only [Nat.card_Ico]
    rw [show (∑ i ∈ Finset.range k, (k - (i + 1))) = ∑ i ∈ Finset.range k, (k - 1 - i) from
        Finset.sum_congr rfl fun i _ ↦ by omega,
      Finset.sum_range_reflect (fun i ↦ i) k, Finset.sum_range_id]
  split_ifs with hp2
  · obtain ⟨huniv, h1_not, h2_disj, h3ab_disj, h2_inj, h3a_inj, h3b_inj⟩ :=
      matrixType_three_eq_union_odd p k hp2
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem h1_not, Finset.card_union_of_disjoint h2_disj,
      Finset.card_union_of_disjoint h3ab_disj, Finset.card_image_of_injOn h2_inj,
      Finset.card_image_of_injOn h3a_inj, Finset.card_image_of_injOn h3b_inj,
      Finset.card_range, hPcard]
    omega
  · have hp_eq2 : p = 2 := by have := (Fact.out : p.Prime).two_le; omega
    subst hp_eq2
    obtain ⟨huniv, h1_not, h2_disj, h2_inj, h3b_inj⟩ := matrixType_three_eq_union_two k
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem h1_not, Finset.card_union_of_disjoint h2_disj,
      Finset.card_image_of_injOn h2_inj, Finset.card_image_of_injOn h3b_inj,
      Finset.card_range, hPcard]
    omega

/-- **Theorem 6.1** (`arXiv:2412.11358v1`, Section 6): exact count of diagonalizable
`3 × 3` matrices over `ZMod (p ^ k)` for every prime `p` and `1 ≤ k`. -/
theorem card_diagMatFinset_three_eq (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((diagMatFinset 3 (ZMod (p ^ k))).card : ℚ) =
      (p : ℚ) ^ k +
        (p : ℚ) ^ (k + 2) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) ^ (5 * k) - 1) /
          ((p : ℚ) ^ 5 - 1) +
        (p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) - 2) * ((p : ℚ) + 1) *
          ((p : ℚ) ^ (8 * k) - 1) / (6 * ((p : ℚ) ^ 8 - 1)) +
        (p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 2 - 1) / 2 *
          (((p : ℚ) ^ (8 * k) - (p : ℚ) ^ 8) / ((p : ℚ) ^ 8 - 1) -
            ((p : ℚ) ^ (5 * k) - (p : ℚ) ^ 5) / ((p : ℚ) ^ 5 - 1)) := by
  have hp_ne := rat_prime_ne_zero p; have hp1_ne := rat_prime_sub_one_ne_zero p
  have hp2_ne := rat_prime_pow_sub_one_ne_zero p 2 (by decide)
  have hp3_ne := rat_prime_pow_sub_one_ne_zero p 3 (by decide)
  have hp5_ne := rat_prime_pow_sub_one_ne_zero p 5 (by decide)
  have hp8_ne := rat_prime_pow_sub_one_ne_zero p 8 (by decide)
  let orbitQ : MatrixType 3 p k → ℚ := fun T ↦ ((typeClassCount 3 p k T *
    (Nat.card (GL (Fin 3) (ZMod (p ^ k))) / typeCentralizerCard 3 p k hk T) : ℕ) : ℚ)
  have hsum := congrArg (Nat.cast : ℕ → ℚ) (card_diagMatFinset_eq_sum_matrixType_div 3 p k hk)
  rw [Nat.cast_sum] at hsum
  change ((diagMatFinset 3 (ZMod (p ^ k))).card : ℚ) = ∑ T, orbitQ T at hsum
  have hT1 : orbitQ (threeScalarType p k) = (p : ℚ) ^ k := by
    dsimp only [orbitQ]; rw [typeClassCount_threeScalarType, typeCentralizerCard_threeScalarType,
      Nat.div_self (natCard_GL_fin_zmod_prime_pow_pos 3 p k hk), mul_one, Nat.cast_pow]
  have hT2_sum (h2_inj : Set.InjOn (threeTwoOneType p k) (Finset.range k)) :
      ∑ T ∈ (Finset.range k).image (threeTwoOneType p k), orbitQ T =
        (p : ℚ) ^ (k + 2) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) ^ (5 * k) - 1) /
          ((p : ℚ) ^ 5 - 1) := by
    rw [Finset.sum_image h2_inj,
      Finset.sum_congr rfl (show ∀ i ∈ Finset.range k, orbitQ (threeTwoOneType p k i) =
          ((p : ℚ) ^ (k + 2) * ((p : ℚ) ^ 3 - 1)) * ((p : ℚ) ^ 5) ^ (k - 1 - i) from
        fun i hi ↦ by
          rw [Finset.mem_range] at hi; dsimp only [orbitQ]
          rw [cast_type_orbit_card, typeClassCount_threeTwoOneType p k i hi,
            typeCentralizerCard_threeTwoOneType p k i hk hi]
          push_cast; rw [rat_cast_GL_three p k hk, rat_cast_GL_two p k hk,
            rat_cast_totient_prime_pow (by omega : 1 ≤ k - i), rat_cast_totient_prime_pow hk,
            show 9 * (k - 1) = 4 * (k - 1) + (k - 1) + 4 * i + 4 * (k - 1 - i) from by omega,
            show k - i - 1 = k - 1 - i from by omega, pow_add, pow_add, pow_add, pow_mul, pow_mul]
          field_simp; ring),
      ← Finset.mul_sum, sum_range_pow_sub_mul_rat ((p : ℚ) ^ 5)
        (by intro h; apply hp5_ne; rw [h, sub_self]) k, ← pow_mul]; field_simp
  have hT3b_sum (h3b_inj : Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ threeIsoType p k x.1 x.2)
      ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k)) :
      ∑ T ∈ ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ threeIsoType p k x.1 x.2), orbitQ T =
        (p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 2 - 1) / 2 *
          (((p : ℚ) ^ (8 * k) - (p : ℚ) ^ 8) / ((p : ℚ) ^ 8 - 1) -
            ((p : ℚ) ^ (5 * k) - (p : ℚ) ^ 5) / ((p : ℚ) ^ 5 - 1)) := by
    rw [Finset.sum_image h3b_inj, Finset.sum_sigma, Finset.sum_congr rfl (show ∀ i ∈ Finset.range k,
          ∑ j ∈ Finset.Ico (i + 1) k, orbitQ (threeIsoType p k i j) =
            ((p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 2 - 1) / 2) *
              (((p : ℚ) ^ 8) ^ (k - 1 - i) - ((p : ℚ) ^ 5) ^ (k - 1 - i)) from fun i hi ↦ by
        have hpow8 : ((p : ℚ) ^ 5) ^ (k - 1 - i) * ((p : ℚ) ^ 3) ^ (k - 1 - i) =
            ((p : ℚ) ^ 8) ^ (k - 1 - i) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.Ico (i + 1) k, orbitQ (threeIsoType p k i j) =
              ((p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) ^ 2 - 1) / 2) *
                ((p : ℚ) ^ 5) ^ (k - 1 - i) * ((p : ℚ) ^ 3) ^ (k - 1 - j) from fun j hj ↦ by
            rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj; dsimp only [orbitQ]
            rw [cast_type_orbit_card, typeClassCount_threeIsoType_rat p k i j hj.1 hj.2,
              typeCentralizerCard_threeIsoType p k i j hk hj.1 hj.2]
            push_cast; rw [rat_cast_GL_three p k hk,
              rat_cast_totient_prime_pow (by omega : 1 ≤ k - i),
              rat_cast_totient_prime_pow (by omega : 1 ≤ k - j), rat_cast_totient_prime_pow hk,
              show 9 * (k - 1) = 3 * (k - 1) + (4 * i + 2 * j) + 4 * (k - 1 - i) +
                2 * (k - 1 - j) from by omega, show k - i - 1 = k - 1 - i from by omega,
              show k - j - 1 = k - 1 - j from by omega, pow_add, pow_add, pow_add,
              pow_mul, pow_mul, pow_mul]; field_simp; ring),
          ← Finset.mul_sum, sum_Ico_pow_sub_mul_rat ((p : ℚ) ^ 3)
            (by intro h; apply hp3_ne; rw [h, sub_self]) i k (Finset.mem_range.mp hi)]
        field_simp; linear_combination
          (p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 3 - 1) * hpow8),
      ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_range_pow_sub_mul_rat ((p : ℚ) ^ 8) (by intro h; apply hp8_ne; rw [h, sub_self]) k,
      sum_range_pow_sub_mul_rat ((p : ℚ) ^ 5) (by intro h; apply hp5_ne; rw [h, sub_self]) k,
      ← pow_mul, ← pow_mul]; field_simp; ring
  by_cases hp2 : 2 < p
  · obtain ⟨huniv, h1_not, h2_disj, h3ab_disj, h2_inj, h3a_inj, h3b_inj⟩ :=
      matrixType_three_eq_union_odd p k hp2
    have hT3a_sum : ∑ T ∈ (Finset.range k).image (threeEquiType p k), orbitQ T =
        (p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) - 2) * ((p : ℚ) + 1) *
          ((p : ℚ) ^ (8 * k) - 1) / (6 * ((p : ℚ) ^ 8 - 1)) := by
      rw [Finset.sum_image h3a_inj,
        Finset.sum_congr rfl (show ∀ i ∈ Finset.range k, orbitQ (threeEquiType p k i) =
            ((p : ℚ) ^ (k + 3) * ((p : ℚ) ^ 3 - 1) * ((p : ℚ) - 2) * ((p : ℚ) + 1) / 6) *
              ((p : ℚ) ^ 8) ^ (k - 1 - i) from fun i hi ↦ by
          rw [Finset.mem_range] at hi; dsimp only [orbitQ]
          have hphi2 : (phiFactor 2 p (k - i) : ℚ) = (p : ℚ) ^ (k - 1 - i) * ((p : ℚ) - 2) := by
            rw [phiFactor_def, Nat.cast_sub (by
              calc 2 * p ^ (k - i - 1) ≤ p * p ^ (k - i - 1) := Nat.mul_le_mul_right _ hp2.le
                _ = p ^ (k - i) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)])]
            push_cast; rw [show (p : ℚ) ^ (k - i) = (p : ℚ) ^ (k - i - 1) * p from by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)],
              show k - i - 1 = k - 1 - i from by omega]; ring
          rw [cast_type_orbit_card, typeClassCount_threeEquiType_rat p k i hp2 hi,
            typeCentralizerCard_threeEquiType p k i hk hp2 hi]
          push_cast; rw [rat_cast_GL_three p k hk,
            rat_cast_totient_prime_pow (by omega : 1 ≤ k - i), rat_cast_totient_prime_pow hk,
            hphi2, show 9 * (k - 1) = 3 * (k - 1) + 6 * i + 6 * (k - 1 - i) from by omega,
            show k - i - 1 = k - 1 - i from by omega, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
          field_simp; ring),
        ← Finset.mul_sum, sum_range_pow_sub_mul_rat ((p : ℚ) ^ 8)
          (by intro h; apply hp8_ne; rw [h, sub_self]) k, ← pow_mul]; field_simp
    rw [huniv, Finset.sum_insert h1_not, Finset.sum_union h2_disj, Finset.sum_union h3ab_disj,
      hT1, hT2_sum h2_inj, hT3a_sum, hT3b_sum h3b_inj] at hsum; rw [hsum]; ring
  · have hp_eq2 : p = 2 := by have := (Fact.out : p.Prime).two_le; omega
    subst hp_eq2
    obtain ⟨huniv, h1_not, h2_disj, h2_inj, h3b_inj⟩ := matrixType_three_eq_union_two k
    rw [huniv, Finset.sum_insert h1_not, Finset.sum_union h2_disj,
      hT1, hT2_sum h2_inj, hT3b_sum h3b_inj] at hsum; rw [hsum]; norm_num; ring

end SectionSix

end Papers.arxiv_2412_11358
