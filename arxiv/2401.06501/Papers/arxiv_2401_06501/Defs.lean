module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.DiscreteEuler
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Discrete Analogues of the Appell Function $F_2$: Series Definitions and Special Values

Canonical hypergeometric series definitions, Pochhammer polynomial identities, and special-value
reductions for the discrete analogues of the second Appell function $F_2$ introduced by
Ravi Dwivedi and Vivek Sahai (`arXiv:2401.06501v1`), formalized under standard Lean axioms.

## Main declarations

- **Pochhammer helpers**:
  `ascPochhammer_eval_add_nat`, `ascPochhammer_eval_succ_left`, `ascPochhammer_eval_ne_zero`,
  `ascPochhammer_eval_ne_zero_of_re`, `neg_one_pow_mul_ascPochhammer_neg`,
  `ascPochhammer_neg_natCast_mul_eq_zero`, `pochhammerSplitParams`,
  `neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams`,
  `neg_natCast_div_mem_pochhammerSplitParams`, `ascPochhammer_eval_one_sub_sub_nat`.
- **Canonical hypergeometric series on `ℕ × ℕ`** (with `_def` and `_zero_zero_xy` APIs):
  `kampeDeFerietTerm`, `kampeDeFeriet`,
  `discreteAppellF2₁Term`, `discreteAppellF2₁Term_def`, `discreteAppellF2₁`,
  `discreteAppellF2₁_def`, `discreteAppellF2₂Term`, `discreteAppellF2₂Term_def`,
  `discreteAppellF2₂`, `discreteAppellF2₂_def`, `discreteAppellF2₃`, `discreteAppellF2₃_def`,
  `discreteHumbertPsi1₁Term`, `discreteHumbertPsi1₁Term_def`, `discreteHumbertPsi1₁`,
  `discreteHumbertPsi1₁_def`, `discreteHumbertPsi2₁Term`, `discreteHumbertPsi2₁Term_def`,
  `discreteHumbertPsi2₁`, `discreteHumbertPsi2₁_def`, `discreteHumbertPsi1₂Term`,
  `discreteHumbertPsi1₂Term_def`, `discreteHumbertPsi1₂`, `discreteHumbertPsi1₂_def`,
  `discreteHumbertPsi2₂Term`, `discreteHumbertPsi2₂Term_def`, `discreteHumbertPsi2₂`,
  `discreteHumbertPsi2₂_def`.
- **Special values**:
  `discreteAppellF2₁_zero_zero`, `discreteAppellF2₁_zero_one`, `discreteAppellF2₁_one_zero`,
  `discreteAppellF2₁_one_one`, `discreteAppellF2₂_zero`, `discreteAppellF2₂_one`,
  `discreteAppellF2₁_self_eq_discreteAppellF2₃`.

## Source correspondence

- Section 1, `main.tex` lines 45–64 (`\label{3.1}`, `\label{3.2}`): `discreteAppellF2₁`,
  `discreteAppellF2₂`, `neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams` (reusing
  `Hypergeometric.appellF2` and `Hypergeometric.ascPochhammer_eval_mul_nat`).
- Section 2, `main.tex` lines 69–113 (`\label{c1eq71}`): `kampeDeFeriet`,
  `discreteAppellF2₁_zero_zero`, `discreteAppellF2₁_zero_one`, `discreteAppellF2₁_one_zero`,
  `discreteAppellF2₁_one_one`.
- Section 2, `main.tex` lines 286–292: `discreteHumbertPsi1₁`, `discreteHumbertPsi2₁`.
- Section 6, `main.tex` lines 619–638: `discreteAppellF2₂_zero`, `discreteAppellF2₂_one`,
  `discreteHumbertPsi1₂`, `discreteHumbertPsi2₂`.
- Section 7, `main.tex` lines 872–875: `discreteAppellF2₃`,
  `discreteAppellF2₁_self_eq_discreteAppellF2₃`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Pochhammer Polynomial Helpers -/

/-- Additive index law for the ascending Pochhammer symbol: `(a)_{m + n} = (a)_m (a + m)_n`. -/
theorem ascPochhammer_eval_add_nat (a : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast] using
    (congrArg (Polynomial.eval a) (ascPochhammer_mul ℂ m n)).symm

/-- Left step identity for the ascending Pochhammer symbol: `(a)_{n + 1} = a (a + 1)_n`. -/
theorem ascPochhammer_eval_succ_left (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] using
    congrArg (Polynomial.eval a) (ascPochhammer_succ_left ℂ n)

/-- If `c + k ≠ 0` for all `k : ℕ`, then `(c)_n ≠ 0` for all `n : ℕ`. -/
theorem ascPochhammer_eval_ne_zero {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hc n)

/-- If `c.re ≠ -n` for all `n : ℕ`, then `(c)_n ≠ 0` for all `n : ℕ`. -/
theorem ascPochhammer_eval_ne_zero_of_re {c : ℂ} (hc : ∀ n : ℕ, c.re ≠ -(n : ℝ)) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  refine ascPochhammer_eval_ne_zero (fun k hk ↦ ?_) n
  have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  exact hc k (eq_neg_of_add_eq_zero_left hre)

/-- Sign-reflection identity: `(-1)^n (-t)_n = (t)_n^{falling}`. -/
theorem neg_one_pow_mul_ascPochhammer_neg (t : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (-t) = (descPochhammer ℂ n).eval t := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, ← mul_assoc, ← mul_pow]; norm_num

/-- For `t : ℕ` and positive step `k ≥ 1`, `(-t)_{m k} = 0` whenever `t < m * k`. -/
theorem ascPochhammer_neg_natCast_mul_eq_zero {t m k : ℕ} (hk : 1 ≤ k) (hm : t < m * k) :
    (ascPochhammer ℂ (m * k)).eval (-(t : ℂ)) = 0 := by
  have hmk : m * k ≠ 0 := Nat.mul_ne_zero
    (Nat.ne_zero_of_lt (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le t) hm)))
    (Nat.ne_zero_of_lt hk)
  rcases Nat.exists_eq_succ_of_ne_zero hmk with ⟨r, hr⟩
  rw [hr]; exact ascPochhammer_eval_neg_natCast_of_lt (hr ▸ hm)

/-- The length-`k` parameter list `[(-t)/k, (-t + 1)/k, ..., (-t + k - 1)/k]` appearing in the
Gauss-Pochhammer multiplication formula and Kampé de Fériet integral representations. -/
def pochhammerSplitParams (t : ℂ) (k : ℕ) : List ℂ :=
  (List.range k).map fun i : ℕ ↦ (-t + (i : ℂ)) / (k : ℂ)

/-- Unfolding identity for `pochhammerSplitParams`. -/
theorem pochhammerSplitParams_def (t : ℂ) (k : ℕ) :
    pochhammerSplitParams t k = (List.range k).map fun i : ℕ ↦ (-t + (i : ℂ)) / (k : ℂ) := by
  rfl

@[simp, grind =]
theorem length_pochhammerSplitParams (t : ℂ) (k : ℕ) :
    (pochhammerSplitParams t k).length = k := by
  simp [pochhammerSplitParams]

/-- List-product form of the signed Pochhammer multiplication identity:
`(-1)^{m k} (-t)_{m k} = ((-k)^k)^m ∏_{α ∈ pochhammerSplitParams t k} (α)_m`. -/
theorem neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams (t : ℂ) (m k : ℕ) :
    (-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-t) =
      ((-(k : ℂ)) ^ k) ^ m *
        ((pochhammerSplitParams t k).map fun α ↦ (ascPochhammer ℂ m).eval α).prod := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [pochhammerSplitParams_def]
  · rw [Hypergeometric.ascPochhammer_eval_mul_nat hk m (-t), pochhammerSplitParams_def,
      List.map_map]
    have hprod : ∀ n : ℕ,
        (∏ i : Fin n, (ascPochhammer ℂ m).eval ((-t + (i : ℂ)) / (k : ℂ))) =
          ((List.range n).map
            ((fun α ↦ (ascPochhammer ℂ m).eval α) ∘
              fun i : ℕ ↦ (-t + (i : ℂ)) / (k : ℂ))).prod := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.prod_univ_castSucc, List.range_succ, List.map_append, List.prod_append]
        simp [ih]
    have hpow : (-1 : ℂ) ^ (m * k) * (k : ℂ) ^ (m * k) = ((-(k : ℂ)) ^ k) ^ m := by
      rw [← mul_pow, mul_comm m k, pow_mul]
      ring
    rw [hprod k, ← mul_assoc, hpow]

/-- When `t : ℕ` and `1 ≤ k`, the non-positive integer `-((t / k : ℕ) : ℂ)` lies in
`pochhammerSplitParams (t : ℂ) k`. -/
theorem neg_natCast_div_mem_pochhammerSplitParams {t k : ℕ} (hk : 1 ≤ k) :
    -((t / k : ℕ) : ℂ) ∈ pochhammerSplitParams (t : ℂ) k := by
  rw [pochhammerSplitParams_def, List.mem_map]
  refine ⟨t % k, List.mem_range.mpr (Nat.mod_lt t hk), ?_⟩
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  have hdiv : (t : ℂ) = (k : ℂ) * ((t / k : ℕ) : ℂ) + ((t % k : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod t k).symm
  rw [hdiv]
  field_simp [hkC]
  ring

/-- Reflection identity for the ascending Pochhammer symbol: `(1 - c - n)_n = (-1)^n (c)_n`. -/
theorem ascPochhammer_eval_one_sub_sub_nat (c : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 - c - n) = (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval c := by
  have h : 1 - c - (n : ℂ) = (-c) - n + 1 := by ring
  rw [h, ← descPochhammer_eval_eq_ascPochhammer, ← neg_one_pow_mul_ascPochhammer_neg]; simp

/-! ### Section 2: Canonical Series Definitions on `ℕ × ℕ` -/

private lemma tsum_prod_mul_pow_zero_zero (c : ℕ × ℕ → ℂ) (hc0 : c (0, 0) = 1) :
    (∑' p : ℕ × ℕ, c p * (0 : ℂ) ^ p.1 * (0 : ℂ) ^ p.2) = 1 := by
  rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
  · simp [hc0]
  · rintro ⟨m, n⟩ hmn
    rcases eq_or_ne m 0 with rfl | hm
    · exact by have hn : n ≠ 0 := fun h ↦ hmn (Prod.ext rfl h); simp [zero_pow hn]
    · simp [zero_pow hm]

private lemma prod_fin_getElem (L : List ℂ) (g : ℂ → ℂ) :
    (∏ i : Fin L.length, g L[i]) = (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Fin.prod_univ_succ]

/-- The `(m, n)`-th term of the Kampé de Fériet hypergeometric function with upper parameter lists
`A, B, C` and lower parameter lists `D, E, F`. -/
def kampeDeFerietTerm (A B C D E F : List ℂ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  Hypergeometric.kampeDeFerietCoeff (fun i : Fin A.length ↦ A[i])
      (fun i : Fin B.length ↦ B[i]) (fun i : Fin C.length ↦ C[i])
      (fun i : Fin D.length ↦ D[i]) (fun i : Fin E.length ↦ E[i])
      (fun i : Fin F.length ↦ F[i]) p.1 p.2 *
    x ^ p.1 * y ^ p.2

/-- Unfolding identity for `kampeDeFerietTerm`. -/
theorem kampeDeFerietTerm_def (A B C D E F : List ℂ) (x y : ℂ) (p : ℕ × ℕ) :
    kampeDeFerietTerm A B C D E F x y p =
      ((A.map fun α ↦ (ascPochhammer ℂ (p.1 + p.2)).eval α).prod *
          (B.map fun β ↦ (ascPochhammer ℂ p.1).eval β).prod *
          (C.map fun γ ↦ (ascPochhammer ℂ p.2).eval γ).prod) /
        ((D.map fun δ ↦ (ascPochhammer ℂ (p.1 + p.2)).eval δ).prod *
          (E.map fun ε ↦ (ascPochhammer ℂ p.1).eval ε).prod *
          (F.map fun ζ ↦ (ascPochhammer ℂ p.2).eval ζ).prod *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by
  rw [kampeDeFerietTerm, Hypergeometric.kampeDeFerietCoeff_def,
    prod_fin_getElem A (fun α ↦ (ascPochhammer ℂ (p.1 + p.2)).eval α),
    prod_fin_getElem B (fun β ↦ (ascPochhammer ℂ p.1).eval β),
    prod_fin_getElem C (fun γ ↦ (ascPochhammer ℂ p.2).eval γ),
    prod_fin_getElem D (fun δ ↦ (ascPochhammer ℂ (p.1 + p.2)).eval δ),
    prod_fin_getElem E (fun ε ↦ (ascPochhammer ℂ p.1).eval ε),
    prod_fin_getElem F (fun ζ ↦ (ascPochhammer ℂ p.2).eval ζ)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

@[simp, grind =]
theorem kampeDeFerietTerm_zero (A B C D E F : List ℂ) (x y : ℂ) :
    kampeDeFerietTerm A B C D E F x y (0, 0) = 1 := by
  simp [kampeDeFerietTerm]

/-- The Kampé de Fériet hypergeometric function with parameter lists `A, B, C` and `D, E, F`
summed over `ℕ × ℕ`. -/
def kampeDeFeriet (A B C D E F : List ℂ) (x y : ℂ) : ℂ :=
  Hypergeometric.kampeDeFeriet (fun i : Fin A.length ↦ A[i])
    (fun i : Fin B.length ↦ B[i]) (fun i : Fin C.length ↦ C[i])
    (fun i : Fin D.length ↦ D[i]) (fun i : Fin E.length ↦ E[i])
    (fun i : Fin F.length ↦ F[i]) x y

/-- Unfolding identity for `kampeDeFeriet`. -/
theorem kampeDeFeriet_def (A B C D E F : List ℂ) (x y : ℂ) :
    kampeDeFeriet A B C D E F x y = ∑' p : ℕ × ℕ, kampeDeFerietTerm A B C D E F x y p := by
  rw [kampeDeFeriet, Hypergeometric.kampeDeFeriet_def]; rfl

@[simp, grind =]
theorem kampeDeFeriet_zero_zero_xy (A B C D E F : List ℂ) :
    kampeDeFeriet A B C D E F 0 0 = 1 :=
  Hypergeometric.kampeDeFeriet_zero_zero _ _ _ _ _ _

/-- The `(m, n)`-th term of the first discrete Appell function `ℱ₂⁽¹⁾`. -/
def discreteAppellF2₁Term (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
      (ascPochhammer ℂ p.2).eval b₂ *
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
      (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteAppellF2₁Term`. -/
theorem discreteAppellF2₁Term_def (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
          (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

@[simp, grind =]
theorem discreteAppellF2₁Term_zero (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (0, 0) = 1 := by
  simp [discreteAppellF2₁Term]

/-- The first discrete Appell function `ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, y)`. -/
def discreteAppellF2₁ (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p

/-- Unfolding identity for `discreteAppellF2₁`. -/
theorem discreteAppellF2₁_def (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p := by rfl

@[simp, grind =]
theorem discreteAppellF2₁_zero_zero_xy (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1 := by
  simpa only [discreteAppellF2₁_def, discreteAppellF2₁Term_def] using
    tsum_prod_mul_pow_zero_zero _ (by simp)

/-- The `(m, n)`-th term of the second discrete Appell function `ℱ₂⁽²⁾`. -/
def discreteAppellF2₂Term (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
      (ascPochhammer ℂ p.2).eval b₂ *
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
    ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
      (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteAppellF2₂Term`. -/
theorem discreteAppellF2₂Term_def (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p =
      ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
          (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

@[simp, grind =]
theorem discreteAppellF2₂Term_zero (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y (0, 0) = 1 := by simp [discreteAppellF2₂Term]

/-- The second discrete Appell function `ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x, y)`. -/
def discreteAppellF2₂ (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p

/-- Unfolding identity for `discreteAppellF2₂`. -/
theorem discreteAppellF2₂_def (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      ∑' p : ℕ × ℕ, discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p := by rfl

@[simp, grind =]
theorem discreteAppellF2₂_zero_zero_xy (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k 0 0 = 1 := by
  simpa only [discreteAppellF2₂_def, discreteAppellF2₂Term_def] using
    tsum_prod_mul_pow_zero_zero _ (by simp)

/-- The third discrete Appell function `ℱ₂⁽³⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k, x, y)` defined
directly by its double series with shared step `k`. -/
def discreteAppellF2₃ (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
        (ascPochhammer ℂ p.2).eval b₂ *
        ((-1 : ℂ) ^ ((p.1 + p.2) * k) *
          (ascPochhammer ℂ (p.1 * k)).eval (-t₁) * (ascPochhammer ℂ (p.2 * k)).eval (-t₂))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteAppellF2₃`. -/
theorem discreteAppellF2₃_def (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₃ a b₁ b₂ c₁ c₂ t₁ t₂ k x y =
      ∑' p : ℕ × ℕ,
        ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
            (ascPochhammer ℂ p.2).eval b₂ *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) *
              (ascPochhammer ℂ (p.1 * k)).eval (-t₁) * (ascPochhammer ℂ (p.2 * k)).eval (-t₂))) /
          ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

/-- The `(m, n)`-th term of the first discrete Humbert function `ψ₁⁽¹⁾`. -/
def discreteHumbertPsi1₁Term (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
      (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteHumbertPsi1₁Term`. -/
theorem discreteHumbertPsi1₁Term_def (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
    discreteHumbertPsi1₁Term a b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

@[simp, grind =]
theorem discreteHumbertPsi1₁Term_zero (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbertPsi1₁Term a b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y (0, 0) = 1 := by
  simp [discreteHumbertPsi1₁Term]

/-- The first discrete analogue of Humbert's function `ψ₁`. -/
def discreteHumbertPsi1₁ (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteHumbertPsi1₁Term a b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y p

/-- Unfolding identity for `discreteHumbertPsi1₁`. -/
theorem discreteHumbertPsi1₁_def (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbertPsi1₁ a b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteHumbertPsi1₁Term a b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y p := by rfl

@[simp, grind =]
theorem discreteHumbertPsi1₁_zero_zero_xy (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteHumbertPsi1₁ a b₁ c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1 := by
  simpa only [discreteHumbertPsi1₁_def, discreteHumbertPsi1₁Term_def] using
    tsum_prod_mul_pow_zero_zero _ (by simp)

/-- The `(m, n)`-th term of the first discrete Humbert function `ψ₂⁽¹⁾`. -/
def discreteHumbertPsi2₁Term (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((ascPochhammer ℂ (p.1 + p.2)).eval a *
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
      (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteHumbertPsi2₁Term`. -/
theorem discreteHumbertPsi2₁Term_def (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteHumbertPsi2₁Term a c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      ((ascPochhammer ℂ (p.1 + p.2)).eval a *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

@[simp, grind =]
theorem discreteHumbertPsi2₁Term_zero (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbertPsi2₁Term a c₁ c₂ t₁ t₂ k₁ k₂ x y (0, 0) = 1 := by
  simp [discreteHumbertPsi2₁Term]

/-- The first discrete analogue of Humbert's function `ψ₂`. -/
def discreteHumbertPsi2₁ (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteHumbertPsi2₁Term a c₁ c₂ t₁ t₂ k₁ k₂ x y p

/-- Unfolding identity for `discreteHumbertPsi2₁`. -/
theorem discreteHumbertPsi2₁_def (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbertPsi2₁ a c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteHumbertPsi2₁Term a c₁ c₂ t₁ t₂ k₁ k₂ x y p := by rfl

@[simp, grind =]
theorem discreteHumbertPsi2₁_zero_zero_xy (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteHumbertPsi2₁ a c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1 := by
  simpa only [discreteHumbertPsi2₁_def, discreteHumbertPsi2₁Term_def] using
    tsum_prod_mul_pow_zero_zero _ (by simp)

/-- The `(m, n)`-th term of the second discrete Humbert function `ψ₁⁽²⁾`. -/
def discreteHumbertPsi1₂Term (a b₁ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
    ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
      (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteHumbertPsi1₂Term`. -/
theorem discreteHumbertPsi1₂Term_def (a b₁ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteHumbertPsi1₂Term a b₁ c₁ c₂ t k x y p =
      ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

@[simp, grind =]
theorem discreteHumbertPsi1₂Term_zero (a b₁ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbertPsi1₂Term a b₁ c₁ c₂ t k x y (0, 0) = 1 := by simp [discreteHumbertPsi1₂Term]

/-- The second discrete analogue of Humbert's function `ψ₁`. -/
def discreteHumbertPsi1₂ (a b₁ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteHumbertPsi1₂Term a b₁ c₁ c₂ t k x y p

/-- Unfolding identity for `discreteHumbertPsi1₂`. -/
theorem discreteHumbertPsi1₂_def (a b₁ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbertPsi1₂ a b₁ c₁ c₂ t k x y =
      ∑' p : ℕ × ℕ, discreteHumbertPsi1₂Term a b₁ c₁ c₂ t k x y p := by rfl

@[simp, grind =]
theorem discreteHumbertPsi1₂_zero_zero_xy (a b₁ c₁ c₂ t : ℂ) (k : ℕ) :
    discreteHumbertPsi1₂ a b₁ c₁ c₂ t k 0 0 = 1 := by
  simpa only [discreteHumbertPsi1₂_def, discreteHumbertPsi1₂Term_def] using
    tsum_prod_mul_pow_zero_zero _ (by simp)

/-- The `(m, n)`-th term of the second discrete Humbert function `ψ₂⁽²⁾`. -/
def discreteHumbertPsi2₂Term (a c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((ascPochhammer ℂ (p.1 + p.2)).eval a *
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
    ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
      (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

/-- Unfolding identity for `discreteHumbertPsi2₂Term`. -/
theorem discreteHumbertPsi2₂Term_def (a c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteHumbertPsi2₂Term a c₁ c₂ t k x y p =
      ((ascPochhammer ℂ (p.1 + p.2)).eval a *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2 := by rfl

@[simp, grind =]
theorem discreteHumbertPsi2₂Term_zero (a c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbertPsi2₂Term a c₁ c₂ t k x y (0, 0) = 1 := by simp [discreteHumbertPsi2₂Term]

/-- The second discrete analogue of Humbert's function `ψ₂`. -/
def discreteHumbertPsi2₂ (a c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteHumbertPsi2₂Term a c₁ c₂ t k x y p

/-- Unfolding identity for `discreteHumbertPsi2₂`. -/
theorem discreteHumbertPsi2₂_def (a c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbertPsi2₂ a c₁ c₂ t k x y =
      ∑' p : ℕ × ℕ, discreteHumbertPsi2₂Term a c₁ c₂ t k x y p := by rfl

@[simp, grind =]
theorem discreteHumbertPsi2₂_zero_zero_xy (a c₁ c₂ t : ℂ) (k : ℕ) :
    discreteHumbertPsi2₂ a c₁ c₂ t k 0 0 = 1 := by
  simpa only [discreteHumbertPsi2₂_def, discreteHumbertPsi2₂Term_def] using
    tsum_prod_mul_pow_zero_zero _ (by simp)

/-! ### Section 3: Special Values -/

/-- When `k₁ = 0` and `k₂ = 0`, `ℱ₂⁽¹⁾` reduces to the classical Appell function `F_2`. -/
theorem discreteAppellF2₁_zero_zero (a b₁ b₂ c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ 0 0 x y =
      Hypergeometric.appellF2 a b₁ b₂ c₁ c₂ x y := by
  rw [discreteAppellF2₁_def, Hypergeometric.appellF2_def]
  congr 1 with p; simp [discreteAppellF2₁Term_def, Hypergeometric.appellF2Term_def]

/-- When `k₁ = 0` and `k₂ = 1`, `ℱ₂⁽¹⁾` reduces to the Kampé de Fériet function
`F^{1:1,2}_{0:1,1}(a : b₁; b₂, -t₂ / - : c₁; c₂; x, -y)`. -/
theorem discreteAppellF2₁_zero_one (a b₁ b₂ c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ 0 1 x y =
      kampeDeFeriet [a] [b₁] [b₂, -t₂] [] [c₁] [c₂] x (-y) := by
  rw [discreteAppellF2₁_def, kampeDeFeriet_def]; congr 1 with p
  simp only [discreteAppellF2₁Term_def, kampeDeFerietTerm_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one,
    one_mul, neg_eq_neg_one_mul y, mul_pow]; ring

/-- When `k₁ = 1` and `k₂ = 0`, `ℱ₂⁽¹⁾` reduces to the Kampé de Fériet function
`F^{1:2,1}_{0:1,1}(a : b₁, -t₁; b₂ / - : c₁; c₂; -x, y)`. -/
theorem discreteAppellF2₁_one_zero (a b₁ b₂ c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ 1 0 x y =
      kampeDeFeriet [a] [b₁, -t₁] [b₂] [] [c₁] [c₂] (-x) y := by
  rw [discreteAppellF2₁_def, kampeDeFeriet_def]; congr 1 with p
  simp only [discreteAppellF2₁Term_def, kampeDeFerietTerm_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one,
    one_mul, neg_eq_neg_one_mul x, mul_pow]; ring

/-- When `k₁ = 1` and `k₂ = 1`, `ℱ₂⁽¹⁾` reduces to the Kampé de Fériet function
`F^{1:2,2}_{0:1,1}(a : b₁, -t₁; b₂, -t₂ / - : c₁; c₂; -x, -y)`. -/
theorem discreteAppellF2₁_one_one (a b₁ b₂ c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ 1 1 x y =
      kampeDeFeriet [a] [b₁, -t₁] [b₂, -t₂] [] [c₁] [c₂] (-x) (-y) := by
  rw [discreteAppellF2₁_def, kampeDeFeriet_def]; congr 1 with p
  simp only [discreteAppellF2₁Term_def, kampeDeFerietTerm_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, one_mul, neg_eq_neg_one_mul x,
    neg_eq_neg_one_mul y, mul_pow]; ring

/-- When `k = 0`, `ℱ₂⁽²⁾` reduces to the classical Appell function `F_2`. -/
theorem discreteAppellF2₂_zero (a b₁ b₂ c₁ c₂ t x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t 0 x y =
      Hypergeometric.appellF2 a b₁ b₂ c₁ c₂ x y := by
  rw [discreteAppellF2₂_def, Hypergeometric.appellF2_def]
  congr 1 with p; simp [discreteAppellF2₂Term_def, Hypergeometric.appellF2Term_def]

/-- When `k = 1`, `ℱ₂⁽²⁾` reduces to the Kampé de Fériet function
`F^{2:1,1}_{0:1,1}(a, -t : b₁; b₂ / - : c₁; c₂; -x, -y)`. -/
theorem discreteAppellF2₂_one (a b₁ b₂ c₁ c₂ t x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t 1 x y =
      kampeDeFeriet [a, -t] [b₁] [b₂] [] [c₁] [c₂] (-x) (-y) := by
  rw [discreteAppellF2₂_def, kampeDeFeriet_def]; congr 1 with p
  simp only [discreteAppellF2₂Term_def, kampeDeFerietTerm_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, one_mul, neg_eq_neg_one_mul x,
    neg_eq_neg_one_mul y, mul_pow, pow_add]; ring

/-- Setting `k₁ = k₂ = k` in `ℱ₂⁽¹⁾` yields the third discrete Appell function `ℱ₂⁽³⁾`. -/
theorem discreteAppellF2₁_self_eq_discreteAppellF2₃ (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k : ℕ)
    (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k k x y =
      discreteAppellF2₃ a b₁ b₂ c₁ c₂ t₁ t₂ k x y := by
  rw [discreteAppellF2₁_def, discreteAppellF2₃_def]; congr 1 with p
  simp only [discreteAppellF2₁Term_def, add_mul, pow_add]; ring

@[simp, grind =]
theorem discreteAppellF2₃_zero_zero_xy (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k : ℕ) :
    discreteAppellF2₃ a b₁ b₂ c₁ c₂ t₁ t₂ k 0 0 = 1 := by
  rw [← discreteAppellF2₁_self_eq_discreteAppellF2₃]
  exact discreteAppellF2₁_zero_zero_xy a b₁ b₂ c₁ c₂ t₁ t₂ k k

end Papers.arxiv_2401_06501

end
