/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01709.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quotient Polynomials and Spectral Radii of Extremal Graphs for `arxiv-2408.01709`

Determines the exact characteristic quotient polynomials and spectral radii of the extremal graph
families `Y_{n,2,q}` (`matchingTuranGraph`), `T_{n,2,q}` (`starTuranGraph`), and `T_{n,2} + C_4`
(`c4TuranGraph`), proving Lemma 3.1, Proposition 3.2, the refutation and sharp repair of Example
3.3, and the Section 5 comparison between `T_{n,2} + C_4` and `T_{n,2,4}`.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset Set
open scoped Matrix

/-! ### 1. Quotient Polynomials -/

/-- Unified quotient characteristic polynomial for `Y_{n,2,q}` with partite sizes `(a, b)` and
`q` matching edges in the part of size `a`. -/
noncomputable def matchCharPoly (a b q x : ℝ) : ℝ :=
  x ^ 3 - x ^ 2 - a * b * x + a * b - 2 * b * q

/-- Evaluation of `matchCharPoly`. -/
@[simp]
theorem matchCharPoly_apply (a b q x : ℝ) :
    matchCharPoly a b q x = x ^ 3 - x ^ 2 - a * b * x + a * b - 2 * b * q := by
  rfl

/-- Quotient characteristic polynomial `f_1(x)` for `Y_{n,2,q}` when `n` is even. -/
noncomputable def matchCharPolyEven (n q : ℕ) (x : ℝ) : ℝ :=
  x ^ 3 - x ^ 2 - (n : ℝ) ^ 2 * x / 4 + (n : ℝ) ^ 2 / 4 - (q : ℝ) * (n : ℝ)

/-- Evaluation of `matchCharPolyEven`. -/
@[simp]
theorem matchCharPolyEven_apply (n q : ℕ) (x : ℝ) :
    matchCharPolyEven n q x =
      x ^ 3 - x ^ 2 - (n : ℝ) ^ 2 * x / 4 + (n : ℝ) ^ 2 / 4 - (q : ℝ) * (n : ℝ) := by
  rfl

/-- Quotient characteristic polynomial `f_2(x)` for `Y_{n,2,q}` when `n` is odd. -/
noncomputable def matchCharPolyOdd (n q : ℕ) (x : ℝ) : ℝ :=
  x ^ 3 - x ^ 2 - (n : ℝ) ^ 2 * x / 4 + x / 4 + (n : ℝ) ^ 2 / 4 - 1 / 4 +
    (q : ℝ) - (q : ℝ) * (n : ℝ)

/-- Evaluation of `matchCharPolyOdd`. -/
@[simp]
theorem matchCharPolyOdd_apply (n q : ℕ) (x : ℝ) :
    matchCharPolyOdd n q x =
      x ^ 3 - x ^ 2 - (n : ℝ) ^ 2 * x / 4 + x / 4 + (n : ℝ) ^ 2 / 4 - 1 / 4 +
        (q : ℝ) - (q : ℝ) * (n : ℝ) := by
  rfl

/-- Unified quotient characteristic polynomial for `T_{n,2,q}` with partite sizes `(a, b)` and
a star `K_{1,q}` in the part of size `a`. -/
noncomputable def starCharPoly (a b q x : ℝ) : ℝ :=
  x ^ 4 - (a * b + q) * x ^ 2 - 2 * b * q * x + a * b * q - b * q ^ 2 - b * q

/-- Evaluation of `starCharPoly`. -/
@[simp]
theorem starCharPoly_apply (a b q x : ℝ) :
    starCharPoly a b q x =
      x ^ 4 - (a * b + q) * x ^ 2 - 2 * b * q * x + a * b * q - b * q ^ 2 - b * q := by
  rfl

/-- Unified quotient characteristic polynomial for `T_{n,2} + C_4` with partite sizes `(a, b)`. -/
noncomputable def c4CharPoly (a b x : ℝ) : ℝ :=
  x ^ 3 - 2 * x ^ 2 - a * b * x + 2 * a * b - 8 * b

/-- Evaluation of `c4CharPoly`. -/
@[simp]
theorem c4CharPoly_apply (a b x : ℝ) :
    c4CharPoly a b x = x ^ 3 - 2 * x ^ 2 - a * b * x + 2 * a * b - 8 * b := by
  rfl

private lemma even_half_casts {n : ℕ} (hn : Even n) :
    (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) / 2 ∧ ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  rcases hn with ⟨k, rfl⟩
  have h1 : (k + k + 1) / 2 = k := by omega
  have h2 : (k + k) / 2 = k := by omega
  rw [h1, h2]
  push_cast
  constructor <;> ring

private lemma odd_half_casts {n : ℕ} (hn : Odd n) :
    (((n + 1) / 2 : ℕ) : ℝ) = ((n : ℝ) + 1) / 2 ∧
      ((n / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 := by
  rcases hn with ⟨k, rfl⟩
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]
  push_cast
  constructor <;> ring

/-- For even `n`, `matchCharPoly` specializes to `matchCharPolyEven`. -/
theorem matchCharPoly_even_eq {n : ℕ} (hn : Even n) (q : ℕ) (x : ℝ) :
    matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q x =
      matchCharPolyEven n q x := by
  obtain ⟨ha, hb⟩ := even_half_casts hn
  simp only [matchCharPoly_apply, matchCharPolyEven_apply, ha, hb]
  ring

/-- For odd `n`, `matchCharPoly` specializes to `matchCharPolyOdd`. -/
theorem matchCharPoly_odd_eq {n : ℕ} (hn : Odd n) (q : ℕ) (x : ℝ) :
    matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q x =
      matchCharPolyOdd n q x := by
  obtain ⟨ha, hb⟩ := odd_half_casts hn
  simp only [matchCharPoly_apply, matchCharPolyOdd_apply, ha, hb]
  ring

/-- For odd `n` and `q = 4`, `starCharPoly` equals the Section 5 polynomial `t(x)`. -/
theorem starCharPoly_four_odd_eq {n : ℕ} (hn : Odd n) (x : ℝ) :
    starCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) 4 x =
      9 - 10 * (n : ℝ) + (n : ℝ) ^ 2 + 4 * x - 4 * (n : ℝ) * x -
        15 * x ^ 2 / 4 - (n : ℝ) ^ 2 * x ^ 2 / 4 + x ^ 4 := by
  obtain ⟨ha, hb⟩ := odd_half_casts hn
  simp only [starCharPoly_apply, ha, hb]
  ring

/-- For odd `n`, `c4CharPoly` equals the Section 5 polynomial `g(x)`. -/
theorem c4CharPoly_odd_eq {n : ℕ} (hn : Odd n) (x : ℝ) :
    c4CharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) x =
      7 / 2 - 4 * (n : ℝ) + (n : ℝ) ^ 2 / 2 + x / 4 -
        (n : ℝ) ^ 2 * x / 4 - 2 * x ^ 2 + x ^ 3 := by
  obtain ⟨ha, hb⟩ := odd_half_casts hn
  simp only [c4CharPoly_apply, ha, hb]
  ring

/-! ### 2. Analytic Monotonicity and Helper Lemmas -/

private lemma half_mul_eq_sq_div_four (n : ℕ) :
    (((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ) = ((n ^ 2 / 4 : ℕ) : ℝ) := by
  rw [← card_evenPart n, ← card_oddPart n]
  exact_mod_cast card_evenPart_mul_card_oddPart n

private lemma half_mul_le_sq_div_four (n : ℕ) :
    (((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  rw [half_mul_eq_sq_div_four]
  have hnat : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
  have hcast : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

private lemma half_le_div_two (n : ℕ) : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  have hnat : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hcast : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
  linarith

private lemma sqrt_half_mul_le_half (n : ℕ) :
    Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) ≤ (n : ℝ) / 2 := by
  calc Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ))
      ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have h := half_mul_le_sq_div_four n
        linarith
    _ = (n : ℝ) / 2 := Real.sqrt_sq (by positivity)

private lemma continuous_matchCharPoly (a b q : ℝ) : Continuous (matchCharPoly a b q) := by
  have h : matchCharPoly a b q =
      fun x ↦ x ^ 3 - x ^ 2 - a * b * x + a * b - 2 * b * q := by
    ext x; exact matchCharPoly_apply a b q x
  rw [h]; fun_prop

private lemma continuous_starCharPoly (a b q : ℝ) : Continuous (starCharPoly a b q) := by
  have h : starCharPoly a b q =
      fun x ↦ x ^ 4 - (a * b + q) * x ^ 2 - 2 * b * q * x + a * b * q - b * q ^ 2 - b * q := by
    ext x; exact starCharPoly_apply a b q x
  rw [h]; fun_prop

private lemma continuous_c4CharPoly (a b : ℝ) : Continuous (c4CharPoly a b) := by
  have h : c4CharPoly a b = fun x ↦ x ^ 3 - 2 * x ^ 2 - a * b * x + 2 * a * b - 8 * b := by
    ext x; exact c4CharPoly_apply a b x
  rw [h]; fun_prop

private lemma matchCharPoly_strictMono {a b q x y : ℝ} (hab : 1 ≤ a * b)
    (hx : Real.sqrt (a * b) ≤ x) (hxy : x < y) :
    matchCharPoly a b q x < matchCharPoly a b q y := by
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (a * b) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hab
    linarith
  have hxsq : a * b ≤ x ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hx
    rw [Real.mul_self_sqrt (by linarith)] at hsq
    nlinarith
  have hdiff : matchCharPoly a b q y - matchCharPoly a b q x =
      (y - x) * ((x ^ 2 - a * b) + (y + x) * (y - 1)) := by
    simp only [matchCharPoly_apply]; ring
  have hpos : 0 < (y - x) * ((x ^ 2 - a * b) + (y + x) * (y - 1)) :=
    mul_pos (by linarith) (add_pos_of_nonneg_of_pos (by linarith)
      (mul_pos (by linarith) (by linarith)))
  linarith

private lemma starCharPoly_strictMono {a b q x y : ℝ} (hb : 1 ≤ b) (hab : b ≤ a)
    (hq : 0 ≤ q) (hq2 : 2 * q ≤ a * b) (hx : Real.sqrt (a * b) ≤ x) (hxy : x < y) :
    starCharPoly a b q x < starCharPoly a b q y := by
  have hnn : 0 ≤ a * b := mul_nonneg (by linarith) (by linarith)
  have hbx : b ≤ x := by
    have h1 : b ≤ Real.sqrt (a * b) := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hxsq : a * b ≤ x ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hx
    rw [Real.mul_self_sqrt hnn] at hsq
    nlinarith
  have hysq : a * b < y ^ 2 := by nlinarith
  have hdiff : starCharPoly a b q y - starCharPoly a b q x =
      (y - x) * ((y + x) * (y ^ 2 + x ^ 2 - a * b - q) - 2 * b * q) := by
    simp only [starCharPoly_apply]; ring
  have hfac : 2 * b * q < (y + x) * (y ^ 2 + x ^ 2 - a * b - q) := by
    calc 2 * b * q
        ≤ (y + x) * q := mul_le_mul_of_nonneg_right (by linarith) hq
      _ < (y + x) * (y ^ 2 + x ^ 2 - a * b - q) :=
          mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hpos : 0 < (y - x) * ((y + x) * (y ^ 2 + x ^ 2 - a * b - q) - 2 * b * q) :=
    mul_pos (by linarith) (by linarith)
  linarith

private lemma c4CharPoly_strictMono {a b x y : ℝ} (hab : 4 ≤ a * b)
    (hx : Real.sqrt (a * b) ≤ x) (hxy : x < y) :
    c4CharPoly a b x < c4CharPoly a b y := by
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.sqrt (a * b) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hxsq : a * b ≤ x ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hx
    rw [Real.mul_self_sqrt (by linarith)] at hsq
    nlinarith
  have hdiff : c4CharPoly a b y - c4CharPoly a b x =
      (y - x) * ((x ^ 2 - a * b) + (y + x) * (y - 2)) := by
    simp only [c4CharPoly_apply]; ring
  have hpos : 0 < (y - x) * ((x ^ 2 - a * b) + (y + x) * (y - 2)) :=
    mul_pos (by linarith) (add_pos_of_nonneg_of_pos (by linarith)
      (mul_pos (by linarith) (by linarith)))
  linarith

/-! ### 3. Spectral Radius of `Y_{n,2,q}` (Lemma 3.1) -/

private lemma eq_adjSpectralRadius_matchingTuranGraph_of_root {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 2 * q ≤ (n + 1) / 2) {r : ℝ}
    (hr : Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) < r)
    (hroot : matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q r = 0) :
    (matchingTuranGraph n q).adjSpectralRadius = r := by
  have hn2 : 2 ≤ n := by omega
  have ha : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  have hr1 : 1 < r := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (a * b) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  let v : Fin n → ℝ := fun u ↦
    if u.1 % 2 = 0 then (if u.1 < 4 * q then b / (r - 1) else b / r) else 1
  have hv_nn : ∀ u, 0 ≤ v u := fun u ↦ by dsimp only [v]; split_ifs <;> positivity
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨⟨1, by omega⟩, by simp [v]⟩
  have hodd_sum : ∑ w ∈ oddPart n, v w = b := by
    have hval : ∀ w ∈ oddPart n, v w = 1 := fun w hw ↦ by
      simp only [mem_oddPart] at hw; simp [v, hw]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one, card_oddPart]
  have heig : (matchingTuranGraph n q).adjMatrix ℝ *ᵥ v = r • v := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u.1 % 2 = 0
    · by_cases hlt : u.1 < 4 * q
      · let w0 : Fin n :=
          if h4 : u.1 % 4 = 0 then ⟨u.1 + 2, by omega⟩ else ⟨u.1 - 2, by omega⟩
        have hw0_val : w0.1 % 2 = 0 ∧ w0.1 < 4 * q := by
          dsimp only [w0]; split_ifs <;> simp only <;> omega
        have hw0_not_odd : w0 ∉ oddPart n := by simp only [mem_oddPart]; omega
        have hN : (matchingTuranGraph n q).neighborFinset u = insert w0 (oddPart n) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, matchingTuranGraph_adj, Finset.mem_insert,
            mem_oddPart, Fin.ext_iff]
          constructor
          · rintro (hpar | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · exact Or.inr (by omega)
            · left; dsimp only [w0]; split_ifs <;> simp only <;> omega
            · left; dsimp only [w0]; split_ifs <;> simp only <;> omega
          · rintro (hw | hodd)
            · right; refine ⟨u.1 / 4, by omega, ?_⟩
              dsimp only [w0] at hw
              split_ifs at hw <;> simp only at hw <;> [left; right] <;> omega
            · exact Or.inl (by omega)
        rw [hN, Finset.sum_insert hw0_not_odd, hodd_sum]
        simp only [v, hu, hlt, hw0_val.1, hw0_val.2, ↓reduceIte]
        field_simp [hrm1.ne']; ring
      · have hN : (matchingTuranGraph n q).neighborFinset u = oddPart n := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, matchingTuranGraph_adj, mem_oddPart]
          constructor
          · rintro (hpar | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;> omega
          · intro hw; exact Or.inl (by omega)
        rw [hN, hodd_sum]
        simp only [v, hu, hlt, ↓reduceIte]
        field_simp [hr0.ne']
    · have hN : (matchingTuranGraph n q).neighborFinset u = evenPart n := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, matchingTuranGraph_adj, mem_evenPart]
        constructor
        · rintro (hpar | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;> omega
        · intro hw; exact Or.inl (by omega)
      rw [hN]
      let X1 : Finset (Fin n) := (evenPart n).filter (fun w ↦ w.1 < 4 * q)
      let X2 : Finset (Fin n) := (evenPart n).filter (fun w ↦ ¬ w.1 < 4 * q)
      have hX1_card : X1.card = 2 * q := by
        have hbij : X1.card = (Finset.range (2 * q)).card := by
          refine Finset.card_bij (fun w _ ↦ w.1 / 2) ?_ ?_ ?_
          · intro w hw
            simp only [X1, Finset.mem_filter, mem_evenPart] at hw
            simp only [Finset.mem_range]; omega
          · intro w1 hw1 w2 hw2 heq
            simp only [X1, Finset.mem_filter, mem_evenPart] at hw1 hw2
            exact Fin.ext (by omega)
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨⟨2 * k, by omega⟩, ?_, by dsimp; omega⟩
            simp only [X1, Finset.mem_filter, mem_evenPart]; omega
        simpa using hbij
      have hdisj : Disjoint X1 X2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : X1 ∪ X2 = evenPart n := Finset.filter_union_filter_not_eq _ _
      have hX2_card : (X2.card : ℝ) = a - 2 * (q : ℝ) := by
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, card_evenPart, hX1_card] at hsum
        have hnat : X2.card + 2 * q = (n + 1) / 2 := by omega
        have hcast : (X2.card : ℝ) + 2 * (q : ℝ) = (((n + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        dsimp only [a]; linarith
      rw [← hunion, Finset.sum_union hdisj]
      have hsum1 : ∑ w ∈ X1, v w = 2 * (q : ℝ) * (b / (r - 1)) := by
        have hval : ∀ w ∈ X1, v w = b / (r - 1) := fun w hw ↦ by
          simp only [X1, Finset.mem_filter, mem_evenPart] at hw; simp [v, hw.1, hw.2]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hX1_card]
        push_cast; rfl
      have hsum2 : ∑ w ∈ X2, v w = (a - 2 * (q : ℝ)) * (b / r) := by
        have hval : ∀ w ∈ X2, v w = b / r := fun w hw ↦ by
          simp only [X2, Finset.mem_filter, mem_evenPart] at hw; simp [v, hw.1, hw.2]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hX2_card]
      rw [hsum1, hsum2]
      simp only [v, hu, ↓reduceIte, mul_one]
      have hpoly : r ^ 3 - r ^ 2 - a * b * r + a * b - 2 * b * (q : ℝ) = 0 := by
        simpa only [matchCharPoly_apply] using hroot
      field_simp [hr0.ne', hrm1.ne']; linarith
  exact ((connected_matchingTuranGraph hn2 q).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

private lemma exists_root_matchCharPoly {a b q : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q) :
    ∃ r : ℝ, Real.sqrt (a * b) < r ∧ matchCharPoly a b q r = 0 := by
  have hab2 : 2 ≤ a * b := by nlinarith
  have hbq1 : 1 ≤ b * q := by nlinarith
  let s := Real.sqrt (a * b)
  let M := a * b + 2 * b * q + 2
  have hs_lt : s < M := by
    have h1 : s ≤ a * b := by
      have hsq : s ^ 2 ≤ (a * b) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      exact le_of_sq_le_sq hsq (by linarith)
    dsimp only [M]; linarith
  have hfs : matchCharPoly a b q s < 0 := by
    have hsq : s ^ 2 = a * b := Real.sq_sqrt (by linarith)
    have hval : matchCharPoly a b q s = -2 * b * q := by
      simp only [matchCharPoly_apply]
      calc s ^ 3 - s ^ 2 - a * b * s + a * b - 2 * b * q
          = s * s ^ 2 - s ^ 2 - a * b * s + a * b - 2 * b * q := by ring
        _ = s * (a * b) - (a * b) - a * b * s + a * b - 2 * b * q := by rw [hsq]
        _ = -2 * b * q := by ring
    rw [hval]; linarith
  have hfM : 0 < matchCharPoly a b q M := by
    have hval : matchCharPoly a b q M = (M ^ 2 - a * b) * (M - 1) - 2 * b * q := by
      simp only [matchCharPoly_apply]; ring
    rw [hval]
    have hM2 : M ≤ M ^ 2 := by
      have hM1 : 1 ≤ M := by dsimp only [M]; linarith
      nlinarith
    have hdiff : 2 * b * q + 2 ≤ M ^ 2 - a * b := by dsimp only [M] at hM2 ⊢; linarith
    have hMsub : 1 ≤ M - 1 := by dsimp only [M]; linarith
    have hprod : 2 * b * q + 2 ≤ (M ^ 2 - a * b) * (M - 1) := by
      calc 2 * b * q + 2 = (2 * b * q + 2) * 1 := (mul_one _).symm
        _ ≤ (M ^ 2 - a * b) * (M - 1) :=
            mul_le_mul hdiff hMsub zero_le_one (by linarith)
    linarith
  obtain ⟨r, hr, hroot⟩ :=
    intermediate_value_Ioo hs_lt.le (continuous_matchCharPoly a b q).continuousOn ⟨hfs, hfM⟩
  exact ⟨r, hr.1, hroot⟩

/-- The spectral radius of `Y_{n,2,q}` strictly exceeds `√(⌊n^2 / 4⌋)` when `1 ≤ q` and
`2 * q ≤ (n + 1) / 2`. -/
theorem sqrt_lt_adjSpectralRadius_matchingTuranGraph_turan {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 2 * q ≤ (n + 1) / 2) :
    Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) <
      (matchingTuranGraph n q).adjSpectralRadius := by
  have ha : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  obtain ⟨r, hr, hroot⟩ := exists_root_matchCharPoly ha hb (Nat.one_le_cast.mpr hq1)
  rw [eq_adjSpectralRadius_matchingTuranGraph_of_root hq1 hq hr hroot]
  exact hr

/-- The spectral radius of `Y_{n,2,q}` is a root of `matchCharPoly ((n+1)/2) (n/2) q`. -/
theorem adjSpectralRadius_matchingTuranGraph_isRoot {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 2 * q ≤ (n + 1) / 2) :
    matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q
      (matchingTuranGraph n q).adjSpectralRadius = 0 := by
  have ha : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  obtain ⟨r, hr, hroot⟩ := exists_root_matchCharPoly ha hb (Nat.one_le_cast.mpr hq1)
  rw [eq_adjSpectralRadius_matchingTuranGraph_of_root hq1 hq hr hroot]
  exact hroot

/-- Lemma 3.1 (unified): `λ(Y_{n,2,q})` is the greatest real root of `matchCharPoly`. -/
theorem adjSpectralRadius_matchingTuranGraph_isGreatestRoot {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 2 * q ≤ (n + 1) / 2) :
    IsGreatest
      {x : ℝ | matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q x = 0}
      (matchingTuranGraph n q).adjSpectralRadius := by
  refine ⟨adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq, ?_⟩
  intro x hx
  by_contra hgt
  push Not at hgt
  have hsqrt := sqrt_lt_adjSpectralRadius_matchingTuranGraph_turan hq1 hq
  have ha : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hlt := matchCharPoly_strictMono (q := (q : ℝ)) (by nlinarith) hsqrt.le hgt
  rw [adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq, hx] at hlt
  exact lt_irrefl 0 hlt

/-- Lemma 3.1(a): For even `n`, `λ(Y_{n,2,q})` is the greatest real root of `matchCharPolyEven`. -/
theorem adjSpectralRadius_matchingTuranGraph_isGreatestRoot_even {n q : ℕ} (hn : Even n)
    (hq1 : 1 ≤ q) (hq : 2 * q ≤ (n + 1) / 2) :
    IsGreatest {x : ℝ | matchCharPolyEven n q x = 0}
      (matchingTuranGraph n q).adjSpectralRadius := by
  have hset : {x : ℝ | matchCharPolyEven n q x = 0} =
      {x : ℝ | matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; rw [matchCharPoly_even_eq hn]
  rw [hset]
  exact adjSpectralRadius_matchingTuranGraph_isGreatestRoot hq1 hq

/-- Lemma 3.1(b): For odd `n`, `λ(Y_{n,2,q})` is the greatest real root of `matchCharPolyOdd`. -/
theorem adjSpectralRadius_matchingTuranGraph_isGreatestRoot_odd {n q : ℕ} (hn : Odd n)
    (hq1 : 1 ≤ q) (hq : 2 * q ≤ (n + 1) / 2) :
    IsGreatest {x : ℝ | matchCharPolyOdd n q x = 0}
      (matchingTuranGraph n q).adjSpectralRadius := by
  have hset : {x : ℝ | matchCharPolyOdd n q x = 0} =
      {x : ℝ | matchCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; rw [matchCharPoly_odd_eq hn]
  rw [hset]
  exact adjSpectralRadius_matchingTuranGraph_isGreatestRoot hq1 hq

/-- Lemma 3.1 lower bound: `√(⌊n^2 / 4⌋ + 2q) < λ(Y_{n,2,q})` for `1 ≤ q` and `4 * q ≤ n`. -/
theorem sqrt_lt_adjSpectralRadius_matchingTuranGraph {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 4 * q ≤ n) :
    Real.sqrt (((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ)) <
      (matchingTuranGraph n q).adjSpectralRadius := by
  have hq_half : 2 * q ≤ (n + 1) / 2 := by omega
  have ha2 : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have h2q_le_b : 2 * (q : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ n / 2)
  have ha_le : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : (n + 1) / 2 ≤ n / 2 + 1)
  rw [← half_mul_eq_sq_div_four n]
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  set s := Real.sqrt (a * b + 2 * (q : ℝ))
  have hs_lt : s < b + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hfs : matchCharPoly a b q s < 0 := by
    have hsq : s ^ 2 = a * b + 2 * (q : ℝ) := Real.sq_sqrt (by positivity)
    have hval : matchCharPoly a b q s = 2 * (q : ℝ) * (s - (b + 1)) := by
      simp only [matchCharPoly_apply]
      calc s ^ 3 - s ^ 2 - a * b * s + a * b - 2 * b * (q : ℝ)
          = s * s ^ 2 - s ^ 2 - a * b * s + a * b - 2 * b * (q : ℝ) := by ring
        _ = s * (a * b + 2 * (q : ℝ)) - (a * b + 2 * (q : ℝ)) -
              a * b * s + a * b - 2 * b * (q : ℝ) := by rw [hsq]
        _ = 2 * (q : ℝ) * (s - (b + 1)) := by ring
    rw [hval]
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  by_contra hle
  push Not at hle
  have hroot := adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq_half
  have hsqrt := sqrt_lt_adjSpectralRadius_matchingTuranGraph_turan hq1 hq_half
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hroot; linarith
  · have hmono := matchCharPoly_strictMono (q := (q : ℝ)) (by nlinarith) hsqrt.le hlt
    rw [hroot] at hmono; linarith

/-- Lemma 3.1 upper bound: `λ(Y_{n,2,q}) < n/2 + 2q/n + 4q/n^2` for `1 ≤ q` and `4 * q ≤ n`. -/
theorem adjSpectralRadius_matchingTuranGraph_lt {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 4 * q ≤ n) :
    (matchingTuranGraph n q).adjSpectralRadius <
      (n : ℝ) / 2 + 2 * (q : ℝ) / (n : ℝ) + 4 * (q : ℝ) / (n : ℝ) ^ 2 := by
  have hq_half : 2 * q ≤ (n + 1) / 2 := by omega
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have ha2 : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hab_le := half_mul_le_sq_div_four n
  have hb_le := half_le_div_two n
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  set u : ℝ := (n : ℝ) / 2 + 2 * (q : ℝ) / (n : ℝ) + 4 * (q : ℝ) / (n : ℝ) ^ 2
  have hu_ge : (n : ℝ) / 2 ≤ u := by
    have hpos_d : 0 ≤ 2 * (q : ℝ) / (n : ℝ) + 4 * (q : ℝ) / (n : ℝ) ^ 2 := by positivity
    dsimp only [u]; linarith
  have hfu : 0 < matchCharPoly a b q u := by
    have hcmp : matchCharPoly ((n : ℝ) / 2) ((n : ℝ) / 2) q u ≤ matchCharPoly a b q u := by
      simp only [matchCharPoly_apply]
      have hu1 : 0 ≤ u - 1 := by linarith
      have h1 : a * b * (u - 1) ≤ ((n : ℝ) / 2 * ((n : ℝ) / 2)) * (u - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hu1
      have h2 : 2 * b * (q : ℝ) ≤ 2 * ((n : ℝ) / 2) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hpos : 0 < matchCharPoly ((n : ℝ) / 2) ((n : ℝ) / 2) q u := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hid : matchCharPoly ((n : ℝ) / 2) ((n : ℝ) / 2) q u =
          (2 * (q : ℝ) * (n : ℝ) ^ 2 *
              ((q : ℝ) * ((3 * (n : ℝ) - 2) * ((n : ℝ) + 2) ^ 2) - 2 * (n : ℝ) ^ 3) +
            (2 * (q : ℝ) * ((n : ℝ) + 2)) ^ 3) / (n : ℝ) ^ 6 := by
        simp only [matchCharPoly_apply, u]; field_simp [hn0]; ring
      rw [hid]
      refine div_pos ?_ (by positivity)
      have h1 : (3 * (n : ℝ) - 2) * ((n : ℝ) + 2) ^ 2 ≤
          (q : ℝ) * ((3 * (n : ℝ) - 2) * ((n : ℝ) + 2) ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) (sq_nonneg _)) hq1r
      have h2 : (3 * (n : ℝ) - 2) * ((n : ℝ) + 2) ^ 2 - 2 * (n : ℝ) ^ 3 =
          (n : ℝ) ^ 3 + 10 * (n : ℝ) ^ 2 + (4 * (n : ℝ) - 8) := by ring
      have hterm : 0 < (q : ℝ) * ((3 * (n : ℝ) - 2) * ((n : ℝ) + 2) ^ 2) - 2 * (n : ℝ) ^ 3 := by
        have : 0 < (n : ℝ) ^ 3 + 10 * (n : ℝ) ^ 2 + (4 * (n : ℝ) - 8) := by
          have : 0 < (n : ℝ) ^ 3 := by positivity
          have : 0 < 10 * (n : ℝ) ^ 2 := by positivity
          linarith
        linarith
      positivity
    linarith
  by_contra hle
  push Not at hle
  have hsqrt_le : Real.sqrt (a * b) ≤ u := (sqrt_half_mul_le_half n).trans hu_ge
  have hroot := adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq_half
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq] at hroot; linarith
  · have hmono := matchCharPoly_strictMono (q := (q : ℝ)) (by nlinarith) hsqrt_le hlt
    rw [hroot] at hmono; linarith

/-! ### 4. Spectral Radius of `T_{n,2,q}` and Proposition 3.2 -/

private lemma eq_adjSpectralRadius_starTuranGraph_of_root {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q)
    (hq : q + 1 ≤ (n + 1) / 2) {r : ℝ}
    (hr : Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) < r)
    (hroot : starCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q r = 0) :
    (starTuranGraph n q).adjSpectralRadius = r := by
  have ha : (q : ℝ) + 1 ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hq
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  have hnn : 0 ≤ a * b := mul_nonneg (by linarith) (by linarith)
  have hr0 : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
  have hrsq : a * b < r ^ 2 := by
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hr
    rw [Real.mul_self_sqrt hnn] at h1; nlinarith
  have hrq : 0 < r ^ 2 - (q : ℝ) := by nlinarith
  let v : Fin n → ℝ := fun u ↦
    if u.1 = 0 then (r + q) * b / (r ^ 2 - q)
    else if u.1 % 2 = 0 ∧ u.1 ≤ 2 * q then (r + 1) * b / (r ^ 2 - q)
    else if u.1 % 2 = 0 then b / r
    else 1
  have hv_nn : ∀ u, 0 ≤ v u := fun u ↦ by dsimp only [v]; split_ifs <;> positivity
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨⟨1, by omega⟩, by simp [v]⟩
  let L : Finset (Fin n) := (evenPart n).filter (fun w ↦ 0 < w.1 ∧ w.1 ≤ 2 * q)
  let R : Finset (Fin n) := (evenPart n).filter (fun w ↦ 2 * q < w.1)
  have hL_card : L.card = q := by
    have hbij : L.card = (Finset.range q).card := by
      refine Finset.card_bij (fun w _ ↦ w.1 / 2 - 1) ?_ ?_ ?_
      · intro w hw
        simp only [L, Finset.mem_filter, mem_evenPart] at hw
        simp only [Finset.mem_range]; omega
      · intro w1 hw1 w2 hw2 heq
        simp only [L, Finset.mem_filter, mem_evenPart] at hw1 hw2
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_range] at hi
        refine ⟨⟨2 * (i + 1), by omega⟩, ?_, by dsimp; omega⟩
        simp only [L, Finset.mem_filter, mem_evenPart]; omega
    simpa using hbij
  have hodd_sum : ∑ w ∈ oddPart n, v w = b := by
    have hval : ∀ w ∈ oddPart n, v w = 1 := fun w hw ↦ by
      simp only [mem_oddPart] at hw
      have h0 : w.1 ≠ 0 := by omega
      have h2 : w.1 % 2 ≠ 0 := by omega
      simp [v, h0, h2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one, card_oddPart]
  have hL_sum : ∑ w ∈ L, v w = (q : ℝ) * ((r + 1) * b / (r ^ 2 - q)) := by
    have hval : ∀ w ∈ L, v w = (r + 1) * b / (r ^ 2 - q) := fun w hw ↦ by
      simp only [L, Finset.mem_filter, mem_evenPart] at hw
      have h0 : w.1 ≠ 0 := by omega
      simp [v, h0, hw.1, hw.2.2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hL_card]
  have heig : (starTuranGraph n q).adjMatrix ℝ *ᵥ v = r • v := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu0 : u.1 = 0
    · have hdisj : Disjoint L (oddPart n) := by
        rw [Finset.disjoint_left]
        intro w hwL hwO
        simp only [L, Finset.mem_filter, mem_evenPart, mem_oddPart] at hwL hwO; omega
      have hN : (starTuranGraph n q).neighborFinset u = L ∪ oddPart n := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, starTuranGraph_adj, Finset.mem_union,
          L, Finset.mem_filter, mem_evenPart, mem_oddPart]
        constructor
        · rintro (hpar | ⟨_, i, hi, hw⟩ | ⟨hw0, i, hi, hu⟩)
          · exact Or.inr (by omega)
          · left; omega
          · omega
        · rintro (⟨hw2, hwpos, hwle⟩ | hodd)
          · right; left; exact ⟨hu0, w.1 / 2 - 1, by omega, by omega⟩
          · exact Or.inl (by omega)
      rw [hN, Finset.sum_union hdisj, hL_sum, hodd_sum]
      simp only [v, hu0, ↓reduceIte]
      field_simp [hrq.ne']; ring
    · by_cases huL : u.1 % 2 = 0 ∧ u.1 ≤ 2 * q
      · let z0 : Fin n := ⟨0, by omega⟩
        have hz0_not : z0 ∉ oddPart n := by simp [z0]
        have hN : (starTuranGraph n q).neighborFinset u = insert z0 (oddPart n) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, starTuranGraph_adj, Finset.mem_insert,
            mem_oddPart, Fin.ext_iff, z0]
          constructor
          · rintro (hpar | ⟨_, i, hi, hw⟩ | ⟨hw0, i, hi, hu⟩)
            · exact Or.inr (by omega)
            · omega
            · exact Or.inl hw0
          · rintro (hw0 | hodd)
            · right; right; exact ⟨hw0, u.1 / 2 - 1, by omega, by omega⟩
            · exact Or.inl (by omega)
        rw [hN, Finset.sum_insert hz0_not, hodd_sum]
        simp only [v, z0, hu0, huL, ↓reduceIte, and_self]
        field_simp [hrq.ne']; ring
      · by_cases hu2 : u.1 % 2 = 0
        · have hN : (starTuranGraph n q).neighborFinset u = oddPart n := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, starTuranGraph_adj, mem_oddPart]
            constructor
            · rintro (hpar | ⟨_, i, hi, hw⟩ | ⟨hw0, i, hi, hu⟩) <;> omega
            · intro hodd; exact Or.inl (by omega)
          rw [hN, hodd_sum]
          have hu_gt : ¬ u.1 ≤ 2 * q := by omega
          simp only [v, hu0, hu2, hu_gt, and_false, ↓reduceIte]
          field_simp [hr0.ne']
        · have hN : (starTuranGraph n q).neighborFinset u = evenPart n := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, starTuranGraph_adj, mem_evenPart]
            constructor
            · rintro (hpar | ⟨_, i, hi, hw⟩ | ⟨hw0, i, hi, hu⟩) <;> omega
            · intro hev; exact Or.inl (by omega)
          rw [hN]
          let z0 : Fin n := ⟨0, by omega⟩
          have hdisjLR : Disjoint L R := by
            rw [Finset.disjoint_left]
            intro w hwL hwR
            simp only [L, R, Finset.mem_filter] at hwL hwR; omega
          have hz0_not : z0 ∉ L ∪ R := by simp [z0, L, R]
          have hpart : evenPart n = insert z0 (L ∪ R) := by
            ext w
            simp only [Finset.mem_insert, Finset.mem_union, L, R, Finset.mem_filter,
              mem_evenPart, Fin.ext_iff, z0]
            omega
          have hR_card : (R.card : ℝ) = a - (q : ℝ) - 1 := by
            have hc := congrArg Finset.card hpart
            rw [card_evenPart, Finset.card_insert_of_notMem hz0_not,
              Finset.card_union_of_disjoint hdisjLR, hL_card] at hc
            have hcast : (((n + 1) / 2 : ℕ) : ℝ) = ((q : ℝ) + (R.card : ℝ)) + 1 := by
              exact_mod_cast hc
            dsimp only [a]; linarith
          have hR_sum : ∑ w ∈ R, v w = (a - (q : ℝ) - 1) * (b / r) := by
            have hval : ∀ w ∈ R, v w = b / r := fun w hw ↦ by
              simp only [R, Finset.mem_filter, mem_evenPart] at hw
              have h0 : w.1 ≠ 0 := by omega
              have hgt : ¬ w.1 ≤ 2 * q := by omega
              simp [v, h0, hw.1, hgt]
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hR_card]
          rw [hpart, Finset.sum_insert hz0_not, Finset.sum_union hdisjLR, hL_sum, hR_sum]
          simp only [v, z0, hu0, hu2, false_and, ↓reduceIte, mul_one]
          have hpoly : r ^ 4 - (a * b + (q : ℝ)) * r ^ 2 - 2 * b * (q : ℝ) * r +
              a * b * (q : ℝ) - b * (q : ℝ) ^ 2 - b * (q : ℝ) = 0 := by
            simpa only [starCharPoly_apply] using hroot
          field_simp [hr0.ne', hrq.ne']; linarith
  exact ((connected_starTuranGraph hn q).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

private lemma exists_root_starCharPoly_gt {a b q y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hneg : starCharPoly a b q y < 0) :
    ∃ r : ℝ, y < r ∧ starCharPoly a b q r = 0 := by
  let K : ℝ := a * b + q + 2 * b * q + b * q ^ 2 + b * q + 2
  let M : ℝ := max y K + 1
  have hyM : y < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hK2 : 2 ≤ K := by dsimp only [K]; nlinarith [sq_nonneg q]
  have hKM : K ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hM1 : 1 ≤ M := by linarith
  have hMM2 : M ≤ M ^ 2 := by nlinarith [hM1]
  have hM2_ge1 : 1 ≤ M ^ 2 := by linarith
  have hposM : 0 < starCharPoly a b q M := by
    simp only [starCharPoly_apply]
    have h1 : K ≤ M ^ 2 := hKM.trans hMM2
    have h2 : K * M ^ 2 ≤ M ^ 4 := by
      have : K * M ^ 2 ≤ M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
      linarith
    have h3 : 2 * b * q * M ≤ 2 * b * q * M ^ 2 :=
      mul_le_mul_of_nonneg_left hMM2 (by positivity)
    have h4 : b * q ^ 2 + b * q ≤ (b * q ^ 2 + b * q) * M ^ 2 :=
      le_mul_of_one_le_right (by positivity) hM2_ge1
    have h5 : 0 ≤ a * b * q := by positivity
    have hKexp : K * M ^ 2 = (a * b + q) * M ^ 2 + 2 * b * q * M ^ 2 +
        (b * q ^ 2 + b * q) * M ^ 2 + 2 * M ^ 2 := by
      dsimp only [K]; ring
    linarith
  obtain ⟨r, hr, hroot⟩ :=
    intermediate_value_Ioo hyM.le (continuous_starCharPoly a b q).continuousOn ⟨hneg, hposM⟩
  exact ⟨r, hr.1, hroot⟩

private lemma lt_adjSpectralRadius_starTuranGraph_of_starCharPoly_neg {n q : ℕ} (hn : 2 ≤ n)
    (hq1 : 1 ≤ q) (hq : q + 1 ≤ (n + 1) / 2) {y : ℝ}
    (hy : Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) ≤ y)
    (hneg : starCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q y < 0) :
    y < (starTuranGraph n q).adjSpectralRadius := by
  obtain ⟨r, hr, hroot⟩ :=
    exists_root_starCharPoly_gt (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hneg
  rw [eq_adjSpectralRadius_starTuranGraph_of_root hn hq1 hq (hy.trans_lt hr) hroot]
  exact hr

private lemma starCharPoly_sqrt_neg {a b q : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q) :
    starCharPoly a b q (Real.sqrt (a * b)) < 0 := by
  set s := Real.sqrt (a * b)
  have hsq : s ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha (by linarith))
  have hval : starCharPoly a b q s = -2 * b * q * s - b * q ^ 2 - b * q := by
    simp only [starCharPoly_apply]
    calc s ^ 4 - (a * b + q) * s ^ 2 - 2 * b * q * s + a * b * q - b * q ^ 2 - b * q
        = (s ^ 2) ^ 2 - (a * b + q) * s ^ 2 - 2 * b * q * s + a * b * q - b * q ^ 2 - b * q := by
          ring
      _ = (a * b) ^ 2 - (a * b + q) * (a * b) - 2 * b * q * s + a * b * q - b * q ^ 2 -
            b * q := by rw [hsq]
      _ = -2 * b * q * s - b * q ^ 2 - b * q := by ring
  rw [hval]
  have h1 : 0 ≤ 2 * b * q * s := by positivity
  have h2 : 0 ≤ b * q ^ 2 := by positivity
  have h3 : 1 ≤ b * q := by nlinarith
  linarith

/-- The spectral radius of `T_{n,2,q}` strictly exceeds `√(⌊n^2 / 4⌋)` when `2 ≤ n`, `1 ≤ q`,
and `q + 1 ≤ (n + 1) / 2`. -/
theorem sqrt_lt_adjSpectralRadius_starTuranGraph {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q)
    (hq : q + 1 ≤ (n + 1) / 2) :
    Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) <
      (starTuranGraph n q).adjSpectralRadius := by
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hneg := starCharPoly_sqrt_neg (Nat.cast_nonneg ((n + 1) / 2)) hb (Nat.one_le_cast.mpr hq1)
  exact lt_adjSpectralRadius_starTuranGraph_of_starCharPoly_neg hn hq1 hq le_rfl hneg

/-- The spectral radius of `T_{n,2,q}` is a root of `starCharPoly ((n+1)/2) (n/2) q`. -/
theorem adjSpectralRadius_starTuranGraph_isRoot {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q)
    (hq : q + 1 ≤ (n + 1) / 2) :
    starCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q
      (starTuranGraph n q).adjSpectralRadius = 0 := by
  have hb : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hneg := starCharPoly_sqrt_neg (Nat.cast_nonneg ((n + 1) / 2)) hb (Nat.one_le_cast.mpr hq1)
  obtain ⟨r, hr, hroot⟩ :=
    exists_root_starCharPoly_gt (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hneg
  rw [eq_adjSpectralRadius_starTuranGraph_of_root hn hq1 hq hr hroot]
  exact hroot

/-- `λ(T_{n,2,q})` is the greatest real root of `starCharPoly ((n+1)/2) (n/2) q`. -/
theorem adjSpectralRadius_starTuranGraph_isGreatestRoot {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q)
    (hq : q + 1 ≤ (n + 1) / 2) :
    IsGreatest
      {x : ℝ | starCharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) q x = 0}
      (starTuranGraph n q).adjSpectralRadius := by
  refine ⟨adjSpectralRadius_starTuranGraph_isRoot hn hq1 hq, ?_⟩
  intro x hx
  by_cases hle : x ≤ Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ))
  · exact hle.trans (sqrt_lt_adjSpectralRadius_starTuranGraph hn hq1 hq).le
  · push Not at hle
    exact (eq_adjSpectralRadius_starTuranGraph_of_root hn hq1 hq hle hx).ge

/-- Proposition 3.2: For `q ≥ 2` and `2 * q ≤ (n + 1) / 2`, `λ(Y_{n,2,q}) < λ(T_{n,2,q})`. -/
theorem adjSpectralRadius_matchingTuranGraph_lt_starTuranGraph {n q : ℕ} (hq2 : 2 ≤ q)
    (hq : 2 * q ≤ (n + 1) / 2) :
    (matchingTuranGraph n q).adjSpectralRadius < (starTuranGraph n q).adjSpectralRadius := by
  have hn2 : 2 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hqs : q + 1 ≤ (n + 1) / 2 := by omega
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hb1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  set x : ℝ := (matchingTuranGraph n q).adjSpectralRadius
  have hx_gt : Real.sqrt (a * b) < x :=
    sqrt_lt_adjSpectralRadius_matchingTuranGraph_turan hq1 hq
  have hroot : matchCharPoly a b q x = 0 :=
    adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq
  have hid : starCharPoly a b q x =
      (x + 1) * matchCharPoly a b q x - ((q : ℝ) - 1) * (x ^ 2 - a * b + b * (q : ℝ)) := by
    simp only [starCharPoly_apply, matchCharPoly_apply]; ring
  have hxsq : a * b < x ^ 2 := by
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hx_gt
    rw [Real.mul_self_sqrt (by positivity)] at h1; nlinarith
  have hneg : starCharPoly a b q x < 0 := by
    rw [hid, hroot, mul_zero, zero_sub]
    have hpos : 0 < ((q : ℝ) - 1) * (x ^ 2 - a * b + b * (q : ℝ)) :=
      mul_pos (by linarith) (by positivity)
    linarith
  exact lt_adjSpectralRadius_starTuranGraph_of_starCharPoly_neg hn2 hq1 hqs hx_gt.le hneg

/-! ### 5. Example 3.3: Refutation of `q = 0.8√n` and Sharp Repair -/

/-- Refutation of the literal threshold in Example 3.3: for every integer `n ≥ 110` and integer
`q = (4/5)√n`, `λ(T_{n,2,q-1}) < λ(Y_{n,2,q})`, reversing the inequality claimed in the paper. -/
theorem example_tightness_counterexample {n q : ℕ} (hn : 110 ≤ n)
    (hq : (q : ℝ) = (4 / 5 : ℝ) * Real.sqrt (n : ℝ)) :
    (starTuranGraph n (q - 1)).adjSpectralRadius <
      (matchingTuranGraph n q).adjSpectralRadius := by
  have hnr : (110 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hqsq : (q : ℝ) ^ 2 = (16 / 25 : ℝ) * (n : ℝ) := by
    rw [hq, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hq_ge8 : (8 : ℝ) < (q : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hq_ge9 : 9 ≤ q := by
    have : (8 : ℕ) < q := by exact_mod_cast hq_ge8
    omega
  have h4q_lt : 4 * (q : ℝ) < (n : ℝ) := by nlinarith
  have h4q_le : 4 * q ≤ n := by
    have : (4 * q : ℕ) < n := by exact_mod_cast h4q_lt
    omega
  have hq_half : 2 * q ≤ (n + 1) / 2 := by omega
  have hq1 : 1 ≤ q := by omega
  have hqm1_1 : 1 ≤ q - 1 := by omega
  have hqm1_half : (q - 1) + 1 ≤ (n + 1) / 2 := by omega
  have hn2 : 2 ≤ n := by omega
  have hb1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hba : ((n / 2 : ℕ) : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n / 2 ≤ (n + 1) / 2)
  have hb_ge : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n / 2) + 1 := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have h2q_le : 2 * ((q - 1 : ℕ) : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ) := by
    have hnat : 2 * (q - 1) ≤ ((n + 1) / 2) * (n / 2) := by
      have h1 : 2 * (q - 1) ≤ (n + 1) / 2 := by omega
      have h2 : 1 ≤ n / 2 := by omega
      exact le_mul_of_le_of_one_le h1 h2
    exact_mod_cast hnat
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  set x : ℝ := (matchingTuranGraph n q).adjSpectralRadius
  have hx_gt_sqrt : Real.sqrt (a * b) < x :=
    sqrt_lt_adjSpectralRadius_matchingTuranGraph_turan hq1 hq_half
  have hx_lo : (n : ℝ) / 2 < x := by
    have h1 := sqrt_lt_adjSpectralRadius_matchingTuranGraph hq1 h4q_le
    have hab_ge : ((n : ℝ) ^ 2 - 3) / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
      have hnat : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 := by omega
      have hcast : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    have h2 : (n : ℝ) / 2 < Real.sqrt (((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ)) := by
      rw [Real.lt_sqrt (by linarith)]; linarith
    exact h2.trans h1
  have hx_hi : x < (n : ℝ) / 2 + 3 * (q : ℝ) / (n : ℝ) := by
    have h1 := adjSpectralRadius_matchingTuranGraph_lt hq1 h4q_le
    have h2 : 4 * (q : ℝ) / (n : ℝ) ^ 2 < (q : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 4 * (q : ℝ) * (n : ℝ) < (q : ℝ) * (n : ℝ) ^ 2 := by
        have : (4 : ℝ) < (n : ℝ) := by linarith
        nlinarith [show (0 : ℝ) < (q : ℝ) * (n : ℝ) by positivity]
      exact this
    have h3 : 2 * (q : ℝ) / (n : ℝ) + (q : ℝ) / (n : ℝ) = 3 * (q : ℝ) / (n : ℝ) := by ring
    linarith
  have hxsq_sub : x ^ 2 - a * b < 3 * (q : ℝ) + 2 := by
    have hab_ge : ((n : ℝ) ^ 2 - 3) / 4 ≤ a * b := by
      rw [half_mul_eq_sq_div_four]
      have hnat : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 := by omega
      have hcast : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    have hxsq_lt : x ^ 2 < ((n : ℝ) / 2 + 3 * (q : ℝ) / (n : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hx_hi (by linarith) two_ne_zero
    have h9 : (3 * (q : ℝ) / (n : ℝ)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      have hsq9 : (3 * (q : ℝ)) ^ 2 = (144 / 25 : ℝ) * (n : ℝ) := by linarith [hqsq]
      rw [hsq9]
      have : (144 / 25 : ℝ) * (n : ℝ) < (n : ℝ) * (n : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    have hexp : ((n : ℝ) / 2 + 3 * (q : ℝ) / (n : ℝ)) ^ 2 =
        (n : ℝ) ^ 2 / 4 + 3 * (q : ℝ) + (3 * (q : ℝ) / (n : ℝ)) ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0]; ring
    linarith
  have hroot_y : matchCharPoly a b q x = 0 :=
    adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq_half
  have hpos_star : 0 < starCharPoly a b ((q - 1 : ℕ) : ℝ) x := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
    have hid : starCharPoly a b ((q : ℝ) - 1) x =
        (x + 1) * matchCharPoly a b q x - ((q : ℝ) - 2) * (x ^ 2 - a * b) -
          b * ((q : ℝ) ^ 2 - 3 * (q : ℝ) - 2 * x) := by
      simp only [starCharPoly_apply, matchCharPoly_apply]; ring
    rw [hid, hroot_y, mul_zero, zero_sub]
    have hxsq_pos : 0 < x ^ 2 - a * b := by
      have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hx_gt_sqrt
      rw [Real.mul_self_sqrt (by positivity)] at h1; nlinarith
    have hterm1 : ((q : ℝ) - 2) * (x ^ 2 - a * b) < (q : ℝ) * (3 * (q : ℝ) + 2) := by
      calc ((q : ℝ) - 2) * (x ^ 2 - a * b)
          ≤ (q : ℝ) * (x ^ 2 - a * b) := mul_le_mul_of_nonneg_right (by linarith) hxsq_pos.le
        _ < (q : ℝ) * (3 * (q : ℝ) + 2) := mul_lt_mul_of_pos_left hxsq_sub (by linarith)
    have hgap : (9 / 25 : ℝ) * (n : ℝ) + 3 * (q : ℝ) < 2 * x - ((q : ℝ) ^ 2 - 3 * (q : ℝ)) := by
      linarith
    have hterm2 : (((n : ℝ) - 1) / 2) * ((9 / 25 : ℝ) * (n : ℝ) + 3 * (q : ℝ)) <
        b * (2 * x - ((q : ℝ) ^ 2 - 3 * (q : ℝ))) := by
      calc (((n : ℝ) - 1) / 2) * ((9 / 25 : ℝ) * (n : ℝ) + 3 * (q : ℝ))
          ≤ b * ((9 / 25 : ℝ) * (n : ℝ) + 3 * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hb_ge (by positivity)
        _ < b * (2 * x - ((q : ℝ) ^ 2 - 3 * (q : ℝ))) :=
            mul_lt_mul_of_pos_left hgap (by linarith)
    have hdom : (q : ℝ) * (3 * (q : ℝ) + 2) <
        (((n : ℝ) - 1) / 2) * ((9 / 25 : ℝ) * (n : ℝ) + 3 * (q : ℝ)) := by
      have hdiff : (((n : ℝ) - 1) / 2) * ((9 / 25 : ℝ) * (n : ℝ) + 3 * (q : ℝ)) -
          (q : ℝ) * (3 * (q : ℝ) + 2) =
          (n : ℝ) * (9 * (n : ℝ) - 105) / 50 + (3 * (n : ℝ) - 7) * (q : ℝ) / 2 := by
        have : (q : ℝ) * (3 * (q : ℝ) + 2) = 3 * (q : ℝ) ^ 2 + 2 * (q : ℝ) := by ring
        rw [this, hqsq]; ring
      have hpos1 : 0 < (n : ℝ) * (9 * (n : ℝ) - 105) / 50 :=
        div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      have hpos2 : 0 < (3 * (n : ℝ) - 7) * (q : ℝ) / 2 :=
        div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      linarith
    linarith
  by_contra hle
  push Not at hle
  have hroot_s := adjSpectralRadius_starTuranGraph_isRoot hn2 hqm1_1 hqm1_half
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq] at hroot_s; linarith
  · have hmono := starCharPoly_strictMono hb1 hba (Nat.cast_nonneg _) h2q_le hx_gt_sqrt.le hlt
    rw [hroot_s] at hmono; linarith

/-- Concrete non-vacuity witness and counterexample to Example 3.3 at `n = 225, q = 12`:
`q = (4/5)√225` holds with `225 ≥ 110`, yet `λ(T_{225,2,11}) < λ(Y_{225,2,12})`. -/
theorem example_tightness_counterexample_225 :
    ((12 : ℕ) : ℝ) = (4 / 5 : ℝ) * Real.sqrt (225 : ℕ) ∧
      (starTuranGraph 225 (12 - 1)).adjSpectralRadius <
        (matchingTuranGraph 225 12).adjSpectralRadius := by
  have hq : ((12 : ℕ) : ℝ) = (4 / 5 : ℝ) * Real.sqrt (225 : ℕ) := by
    have hsqrt : Real.sqrt ((225 : ℕ) : ℝ) = 15 := by
      rw [show ((225 : ℕ) : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  exact ⟨hq, example_tightness_counterexample (by omega) hq⟩

/-- Sharp repair of Example 3.3: when `2 ≤ q`, `2 * q ≤ (n + 1) / 2`, and `n + 4 ≤ q^2 - 3q`,
we have `λ(Y_{n,2,q}) < λ(T_{n,2,q-1})` while `T_{n,2,q-1}` has `(q - 1) * ⌊n / 2⌋` triangles. -/
theorem example_tightness_repaired {n q : ℕ} (hq2 : 2 ≤ q) (hq : 2 * q ≤ (n + 1) / 2)
    (hbound : (n : ℝ) + 4 ≤ (q : ℝ) ^ 2 - 3 * (q : ℝ)) :
    (matchingTuranGraph n q).adjSpectralRadius <
        (starTuranGraph n (q - 1)).adjSpectralRadius ∧
      (starTuranGraph n (q - 1)).triangleCount = (q - 1) * (n / 2) := by
  have hq1 : 1 ≤ q := by omega
  have hqm1_1 : 1 ≤ q - 1 := by omega
  have hqm1_half : (q - 1) + 1 ≤ (n + 1) / 2 := by omega
  have hn2 : 2 ≤ n := by omega
  refine ⟨?_, triangleCount_starTuranGraph hqm1_half⟩
  have ha2 : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n + 1) / 2)
  have hb1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hab_le := half_mul_le_sq_div_four n
  have hb_le := half_le_div_two n
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  set x : ℝ := (matchingTuranGraph n q).adjSpectralRadius
  have hx_gt : Real.sqrt (a * b) < x :=
    sqrt_lt_adjSpectralRadius_matchingTuranGraph_turan hq1 hq
  have hroot : matchCharPoly a b q x = 0 :=
    adjSpectralRadius_matchingTuranGraph_isRoot hq1 hq
  have hx_lt : x < (n : ℝ) / 2 + 2 := by
    set u : ℝ := (n : ℝ) / 2 + 2
    have hfu : 0 < matchCharPoly a b q u := by
      have h4q : 4 * (q : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 * q ≤ n + 1)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hu1 : 0 ≤ u - 1 := by dsimp only [u]; linarith
      have h1 : a * b * (u - 1) ≤ ((n : ℝ) ^ 2 / 4) * (u - 1) :=
        mul_le_mul_of_nonneg_right hab_le hu1
      have h2 : 2 * b * (q : ℝ) ≤ (n : ℝ) * (q : ℝ) := by
        have := mul_le_mul_of_nonneg_right hb_le (by linarith : 0 ≤ (q : ℝ))
        linarith
      have hcmp : u ^ 3 - u ^ 2 - ((n : ℝ) ^ 2 / 4) * (u - 1) - (n : ℝ) * (q : ℝ) ≤
          matchCharPoly a b q u := by
        simp only [matchCharPoly_apply]; linarith
      have hcalc : u ^ 3 - u ^ 2 - ((n : ℝ) ^ 2 / 4) * (u - 1) =
          (n : ℝ) ^ 2 + 4 * (n : ℝ) + 4 := by
        dsimp only [u]; ring
      have hnq : (n : ℝ) * (q : ℝ) ≤ (n : ℝ) * (((n : ℝ) + 1) / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hn_nn
      have hsq_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      linarith
    by_contra hle
    push Not at hle
    have hsqrt_le : Real.sqrt (a * b) ≤ u := by
      have := sqrt_half_mul_le_half n
      dsimp only [u]; linarith
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq] at hroot; linarith
    · have hmono := matchCharPoly_strictMono (q := (q : ℝ)) (by nlinarith) hsqrt_le hlt
      rw [hroot] at hmono; linarith
  have hneg : starCharPoly a b ((q - 1 : ℕ) : ℝ) x < 0 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
    have hid : starCharPoly a b ((q : ℝ) - 1) x =
        (x + 1) * matchCharPoly a b q x - ((q : ℝ) - 2) * (x ^ 2 - a * b) -
          b * ((q : ℝ) ^ 2 - 3 * (q : ℝ) - 2 * x) := by
      simp only [starCharPoly_apply, matchCharPoly_apply]; ring
    rw [hid, hroot, mul_zero, zero_sub]
    have hxsq : a * b < x ^ 2 := by
      have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hx_gt
      rw [Real.mul_self_sqrt (by positivity)] at h1; nlinarith
    have h1 : 0 ≤ ((q : ℝ) - 2) * (x ^ 2 - a * b) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < b * ((q : ℝ) ^ 2 - 3 * (q : ℝ) - 2 * x) :=
      mul_pos (by linarith) (by linarith)
    linarith
  exact lt_adjSpectralRadius_starTuranGraph_of_starCharPoly_neg hn2 hqm1_1 hqm1_half hx_gt.le hneg

/-! ### 6. Section 5: Spectral Radius of `T_{n,2} + C_4` vs `T_{n,2,4}` -/

private lemma eq_adjSpectralRadius_c4TuranGraph_of_root {n : ℕ} (hn : 8 ≤ n) {r : ℝ}
    (hr : Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) < r)
    (hroot : c4CharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) r = 0) :
    (c4TuranGraph n).adjSpectralRadius = r := by
  have hn2 : 2 ≤ n := by omega
  have ha : (4 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (n + 1) / 2)
  have hb : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n / 2)
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  have hr2 : 2 < r := by
    have h1 : (2 : ℝ) ≤ Real.sqrt (a * b) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hr0 : 0 < r := by linarith
  have hrm2 : 0 < r - 2 := by linarith
  let v : Fin n → ℝ := fun u ↦
    if u.1 % 2 = 0 then (if u.1 < 8 then b / (r - 2) else b / r) else 1
  have hv_nn : ∀ u, 0 ≤ v u := fun u ↦ by dsimp only [v]; split_ifs <;> positivity
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨⟨1, by omega⟩, by simp [v]⟩
  have hodd_sum : ∑ w ∈ oddPart n, v w = b := by
    have hval : ∀ w ∈ oddPart n, v w = 1 := fun w hw ↦ by
      simp only [mem_oddPart] at hw; simp [v, hw]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one, card_oddPart]
  have heig : (c4TuranGraph n).adjMatrix ℝ *ᵥ v = r • v := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u.1 % 2 = 0
    · by_cases hlt : u.1 < 8
      · let w1 : Fin n := if u.1 = 0 ∨ u.1 = 4 then ⟨2, by omega⟩ else ⟨0, by omega⟩
        let w2 : Fin n := if u.1 = 0 ∨ u.1 = 4 then ⟨6, by omega⟩ else ⟨4, by omega⟩
        have hw12 : w1 ≠ w2 := by
          intro h
          have h1 := congrArg Fin.val h
          dsimp only [w1, w2] at h1
          split_ifs at h1; simp only at h1; omega
        have hw1_not : w1 ∉ oddPart n := by
          simp only [mem_oddPart, w1]; split_ifs <;> simp only <;> omega
        have hw2_not : w2 ∉ oddPart n := by
          simp only [mem_oddPart, w2]; split_ifs <;> simp only <;> omega
        have hN : (c4TuranGraph n).neighborFinset u = insert w1 (insert w2 (oddPart n)) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, c4TuranGraph_adj, Finset.mem_insert,
            mem_oddPart, Fin.ext_iff]
          constructor
          · rintro (hpar | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr (by omega))
            · dsimp only [w1, w2]; split_ifs; simp only; omega
            · dsimp only [w1, w2]; split_ifs <;> simp only <;> omega
          · rintro (hw | hw | hodd)
            · dsimp only [w1] at hw
              split_ifs at hw <;> simp only at hw <;> [right; right] <;> omega
            · dsimp only [w2] at hw
              split_ifs at hw <;> simp only at hw <;> [right; right] <;> omega
            · exact Or.inl (by omega)
        have hw1_not2 : w1 ∉ insert w2 (oddPart n) := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hw12, hw1_not⟩
        rw [hN, Finset.sum_insert hw1_not2, Finset.sum_insert hw2_not, hodd_sum]
        have hv1 : v w1 = b / (r - 2) := by
          have hw1_val : w1.1 % 2 = 0 ∧ w1.1 < 8 := by
            by_cases h04 : u.1 = 0 ∨ u.1 = 4 <;> simp [w1, h04]
          simp only [v, hw1_val.1, hw1_val.2, ↓reduceIte]
        have hv2 : v w2 = b / (r - 2) := by
          have hw2_val : w2.1 % 2 = 0 ∧ w2.1 < 8 := by
            by_cases h04 : u.1 = 0 ∨ u.1 = 4 <;> simp [w2, h04]
          simp only [v, hw2_val.1, hw2_val.2, ↓reduceIte]
        rw [hv1, hv2]
        simp only [v, hu, hlt, ↓reduceIte]
        field_simp [hrm2.ne']; ring
      · have hN : (c4TuranGraph n).neighborFinset u = oddPart n := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, c4TuranGraph_adj, mem_oddPart]
          constructor
          · rintro (hpar | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
          · intro hodd; exact Or.inl (by omega)
        rw [hN, hodd_sum]
        simp only [v, hu, hlt, ↓reduceIte]
        field_simp [hr0.ne']
    · have hN : (c4TuranGraph n).neighborFinset u = evenPart n := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, c4TuranGraph_adj, mem_evenPart]
        constructor
        · rintro (hpar | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        · intro hev; exact Or.inl (by omega)
      rw [hN]
      let C4 : Finset (Fin n) := (evenPart n).filter (fun w ↦ w.1 < 8)
      let R : Finset (Fin n) := (evenPart n).filter (fun w ↦ ¬ w.1 < 8)
      have hC4_card : C4.card = 4 := by
        have hbij : C4.card = (Finset.range 4).card := by
          refine Finset.card_bij (fun w _ ↦ w.1 / 2) ?_ ?_ ?_
          · intro w hw
            simp only [C4, Finset.mem_filter, mem_evenPart] at hw
            simp only [Finset.mem_range]; omega
          · intro w1 hw1 w2 hw2 heq
            simp only [C4, Finset.mem_filter, mem_evenPart] at hw1 hw2
            exact Fin.ext (by omega)
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨⟨2 * k, by omega⟩, ?_, by dsimp; omega⟩
            simp only [C4, Finset.mem_filter, mem_evenPart]; omega
        simpa using hbij
      have hdisj : Disjoint C4 R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : C4 ∪ R = evenPart n := Finset.filter_union_filter_not_eq _ _
      have hR_card : (R.card : ℝ) = a - 4 := by
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, card_evenPart, hC4_card] at hsum
        have hcast : (((n + 1) / 2 : ℕ) : ℝ) = (4 : ℝ) + (R.card : ℝ) := by exact_mod_cast hsum
        dsimp only [a]; linarith
      rw [← hunion, Finset.sum_union hdisj]
      have hsum1 : ∑ w ∈ C4, v w = 4 * (b / (r - 2)) := by
        have hval : ∀ w ∈ C4, v w = b / (r - 2) := fun w hw ↦ by
          simp only [C4, Finset.mem_filter, mem_evenPart] at hw; simp [v, hw.1, hw.2]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hC4_card]
        norm_num
      have hsum2 : ∑ w ∈ R, v w = (a - 4) * (b / r) := by
        have hval : ∀ w ∈ R, v w = b / r := fun w hw ↦ by
          simp only [R, Finset.mem_filter, mem_evenPart] at hw; simp [v, hw.1, hw.2]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hR_card]
      rw [hsum1, hsum2]
      simp only [v, hu, ↓reduceIte, mul_one]
      have hpoly : r ^ 3 - 2 * r ^ 2 - a * b * r + 2 * a * b - 8 * b = 0 := by
        simpa only [c4CharPoly_apply] using hroot
      field_simp [hr0.ne', hrm2.ne']; linarith
  exact ((connected_c4TuranGraph hn2).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

private lemma exists_root_c4CharPoly {a b : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    ∃ r : ℝ, Real.sqrt (a * b) < r ∧ c4CharPoly a b r = 0 := by
  have hab16 : 16 ≤ a * b := by nlinarith
  let s := Real.sqrt (a * b)
  let M := a * b + 8 * b + 3
  have hs_lt : s < M := by
    have h1 : s ≤ a * b := by
      have hsq : s ^ 2 ≤ (a * b) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      exact le_of_sq_le_sq hsq (by linarith)
    dsimp only [M]; linarith
  have hfs : c4CharPoly a b s < 0 := by
    have hsq : s ^ 2 = a * b := Real.sq_sqrt (by linarith)
    have hval : c4CharPoly a b s = -8 * b := by
      simp only [c4CharPoly_apply]
      calc s ^ 3 - 2 * s ^ 2 - a * b * s + 2 * a * b - 8 * b
          = s * s ^ 2 - 2 * s ^ 2 - a * b * s + 2 * a * b - 8 * b := by ring
        _ = s * (a * b) - 2 * (a * b) - a * b * s + 2 * a * b - 8 * b := by rw [hsq]
        _ = -8 * b := by ring
    rw [hval]; linarith
  have hfM : 0 < c4CharPoly a b M := by
    have hval : c4CharPoly a b M = (M ^ 2 - a * b) * (M - 2) - 8 * b := by
      simp only [c4CharPoly_apply]; ring
    rw [hval]
    have hM2 : M ≤ M ^ 2 := by
      have hM1 : 1 ≤ M := by dsimp only [M]; linarith
      nlinarith
    have hdiff : 8 * b + 3 ≤ M ^ 2 - a * b := by dsimp only [M] at hM2 ⊢; linarith
    have hMsub : 1 ≤ M - 2 := by dsimp only [M]; linarith
    have hprod : 8 * b + 3 ≤ (M ^ 2 - a * b) * (M - 2) := by
      calc 8 * b + 3 = (8 * b + 3) * 1 := (mul_one _).symm
        _ ≤ (M ^ 2 - a * b) * (M - 2) := mul_le_mul hdiff hMsub zero_le_one (by linarith)
    linarith
  obtain ⟨r, hr, hroot⟩ :=
    intermediate_value_Ioo hs_lt.le (continuous_c4CharPoly a b).continuousOn ⟨hfs, hfM⟩
  exact ⟨r, hr.1, hroot⟩

/-- The spectral radius of `c4TuranGraph n` strictly exceeds `√(⌊n^2 / 4⌋)` for `n ≥ 8`. -/
theorem sqrt_lt_adjSpectralRadius_c4TuranGraph {n : ℕ} (hn : 8 ≤ n) :
    Real.sqrt ((((n + 1) / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ)) <
      (c4TuranGraph n).adjSpectralRadius := by
  have ha : (4 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (n + 1) / 2)
  have hb : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n / 2)
  obtain ⟨r, hr, hroot⟩ := exists_root_c4CharPoly ha hb
  rw [eq_adjSpectralRadius_c4TuranGraph_of_root hn hr hroot]
  exact hr

/-- The spectral radius of `c4TuranGraph n` is a root of `c4CharPoly ((n+1)/2) (n/2)` for
`n ≥ 8`. -/
theorem adjSpectralRadius_c4TuranGraph_isRoot {n : ℕ} (hn : 8 ≤ n) :
    c4CharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ)
      (c4TuranGraph n).adjSpectralRadius = 0 := by
  have ha : (4 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (n + 1) / 2)
  have hb : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n / 2)
  obtain ⟨r, hr, hroot⟩ := exists_root_c4CharPoly ha hb
  rw [eq_adjSpectralRadius_c4TuranGraph_of_root hn hr hroot]
  exact hroot

/-- `λ(T_{n,2} + C_4)` is the greatest real root of `c4CharPoly ((n+1)/2) (n/2)` for `n ≥ 8`. -/
theorem adjSpectralRadius_c4TuranGraph_isGreatestRoot {n : ℕ} (hn : 8 ≤ n) :
    IsGreatest
      {x : ℝ | c4CharPoly (((n + 1) / 2 : ℕ) : ℝ) ((n / 2 : ℕ) : ℝ) x = 0}
      (c4TuranGraph n).adjSpectralRadius := by
  refine ⟨adjSpectralRadius_c4TuranGraph_isRoot hn, ?_⟩
  intro x hx
  by_contra hgt
  push Not at hgt
  have hsqrt := sqrt_lt_adjSpectralRadius_c4TuranGraph hn
  have ha : (4 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (n + 1) / 2)
  have hb : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n / 2)
  have hlt := c4CharPoly_strictMono (by nlinarith) hsqrt.le hgt
  rw [adjSpectralRadius_c4TuranGraph_isRoot hn, hx] at hlt
  exact lt_irrefl 0 hlt

/-- Section 5 comparison: for all `n ≥ 9` (the minimal order where `K_{1,4}` fits into the larger
partite set of `T_{n,2}`), `λ(T_{n,2} + C_4) < λ(T_{n,2,4})`. -/
theorem adjSpectralRadius_c4TuranGraph_lt_starTuranGraph_four {n : ℕ} (hn : 9 ≤ n) :
    (c4TuranGraph n).adjSpectralRadius < (starTuranGraph n 4).adjSpectralRadius := by
  have hn8 : 8 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hq4 : 4 + 1 ≤ (n + 1) / 2 := by omega
  have hb : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n / 2)
  set a : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  set b : ℝ := ((n / 2 : ℕ) : ℝ)
  set x : ℝ := (c4TuranGraph n).adjSpectralRadius
  have hx_gt : Real.sqrt (a * b) < x := sqrt_lt_adjSpectralRadius_c4TuranGraph hn8
  have hroot : c4CharPoly a b x = 0 := adjSpectralRadius_c4TuranGraph_isRoot hn8
  have hneg : starCharPoly a b ((4 : ℕ) : ℝ) x < 0 := by
    have hid : starCharPoly a b ((4 : ℕ) : ℝ) x = (x + 2) * c4CharPoly a b x - 4 * b := by
      simp only [starCharPoly_apply, c4CharPoly_apply, Nat.cast_ofNat]; ring
    rw [hid, hroot, mul_zero, zero_sub]
    linarith
  exact lt_adjSpectralRadius_starTuranGraph_of_starCharPoly_neg hn2 (by omega) hq4 hx_gt.le hneg

end Papers.arxiv_2408_01709
