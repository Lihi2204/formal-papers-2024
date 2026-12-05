module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etan Basser, Nicholas Ovenhouse, and Anuj
   Sakarda, "Some Aspects of Higher Continued Fractions", arXiv:2401.12859,
   https://arxiv.org/abs/2401.12859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12859.Continuity

import Mathlib.Topology.Order.IntermediateValue

/-!
# Reciprocal Inversion and Bijectivity on $[0, \infty)$

Formalizes the second half of Section 4 of Basser, Ovenhouse, and Sakarda
(`paper.tex`, lines 494–525) and the bijection remark in Section 1
(lines 161–163):

1. **Reciprocal inversion (Proposition 2, Example 7)**: the inversion identity
   $r_{i,m}(1/x) = r_{m-i,m}(x) / r_{m,m}(x)$ for $x \ge 1$ and its explicit evaluations at $1/n$
   for $m = 2$ and $m = 3$.
2. **Monotonicity and bijectivity on $[0, \infty)$ (Theorem 3 and Section 1 remark)**: strict
   monotonicity of $r_{i,m}$ on $[0, \infty)$ for $0 < i \le m$, and bijectivity
   $r_{i,m} : [0, \infty) \to [0, \infty)$.

## Main declarations

- `Papers.arxiv_2401_12859.higherCF_inv`, `Papers.arxiv_2401_12859.higherCF_inv_top`:
  reciprocal inversion identity for $x \ge 1$ (Proposition `\ref{lemma8}`).
- `Papers.arxiv_2401_12859.higherCF_inv_nat`, `Papers.arxiv_2401_12859.ex_inv_nat_m2`,
  `Papers.arxiv_2401_12859.ex_inv_nat_m3`: evaluations at $1/n$ (Example 7).
- `Papers.arxiv_2401_12859.higherCF_strictMonoOn_Ici_zero`,
  `Papers.arxiv_2401_12859.higherCF_bijOn_Ici_zero`: strict monotonicity and bijectivity of
  $r_{i,m}$ on $[0, \infty)$ (Theorem `\ref{thm3}` and Section 1 remark).

## Source correspondence

From `paper.tex`:
- Section 1 (lines 161–163): bijectivity of $r_{i,m}$ on $[0, \infty)$.
- Section 4 (`\label{lemma8}`, Example 7, lines 494–525).

## Formalization Notes

None.
-/

@[expose] public section

open Set Topology

namespace Papers.arxiv_2401_12859

section InversionAndIciZero

/-- **Section 4, Proposition 2**: for all `x ≥ 1` and `i ≤ m`,
`r_{i,m}(1 / x) = r_{m-i,m}(x) / r_{m,m}(x)`. -/
theorem higherCF_inv (i m : ℕ) {x : ℝ} (hx : 1 ≤ x) (hi : i ≤ m) :
    higherCF i m x⁻¹ = higherCF (m - i) m x / higherCF m m x := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · rw [inv_one, ← Int.cast_one,
      higherCF_int i m 1 hi, higherCF_int (m - i) m 1 (by omega), higherCF_int m m 1 le_rfl]
    simp
  · have hx_pos : 0 < x := by linarith
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hinv_lt1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
    have hfl : ⌊x⁻¹⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : Int.fract x⁻¹ = x⁻¹ := by rw [Int.fract, hfl]; simp
    have hfr_ne : Int.fract x⁻¹ ≠ 0 := by rw [hfr]; exact hinv_pos.ne'
    have hrec := higherCF_rec i m hi hfr_ne
    dsimp only at hrec
    rw [hfl, hfr, inv_inv] at hrec
    have hnum : (((lambdaMatrix m 0).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x))
        ⟨m - i, by omega⟩ = higherCF (m - i) m x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        lambdaMatrix_zero, antiDiagMatrix_apply, higherCFVec_def]
      have hs : (∑ k : Fin (m + 1),
          ((if (m - i) + k.val = m then (1 : ℤ) else 0 : ℤ) : ℝ) * higherCF (m - k.val) m x) =
          ∑ k : Fin (m + 1), if k = ⟨i, by omega⟩ then higherCF (m - i) m x else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = ⟨i, by omega⟩
        · subst hk
          have hsum_m : m - i + i = m := by omega
          simp [hsum_m]
        · have hne_sum : m - i + k.val ≠ m := by
            intro heq; apply hk; ext; simp; omega
          simp [hk, hne_sum]
      rw [hs, Finset.sum_ite_eq']
      simp
    rw [hrec, hnum]

/-- **Section 4, Proposition 2 (`i = m` specialization)**: for `x ≥ 1` and
`1 ≤ m`, `r_{m,m}(1 / x) = (r_{m,m}(x))⁻¹`. -/
theorem higherCF_inv_top (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    higherCF m m x⁻¹ = (higherCF m m x)⁻¹ := by
  have h := higherCF_inv m m hx le_rfl
  rw [Nat.sub_self, higherCF_zero, one_div] at h
  exact h

/-- **Section 4, Example 7 (general formula)**: for a positive integer `n ≥ 1` and `i ≤ m`,
`r_{i,m}(1 / n) = multichoose n (m - i) / multichoose n m`. -/
theorem higherCF_inv_nat (i m n : ℕ) (hn : 1 ≤ n) (hi : i ≤ m) :
    higherCF i m (n : ℝ)⁻¹ =
      (Nat.multichoose n (m - i) : ℝ) / (Nat.multichoose n m : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [higherCF_inv i m hn1 hi, ← Int.cast_natCast n,
    higherCF_int (m - i) m (n : ℤ) (by omega), higherCF_int m m (n : ℤ) le_rfl,
    int_multichoose_natCast, int_multichoose_natCast, Int.cast_natCast, Int.cast_natCast]

/-- **Section 4, Example 7 (`m = 2`)**: for `1 ≤ n`, `r_{2,2}(1/n) = 2 / (n(n+1))` and
`r_{1,2}(1/n) = 2 / (n+1)`. -/
theorem ex_inv_nat_m2 {n : ℕ} (hn : 1 ≤ n) :
    higherCF 2 2 (n : ℝ)⁻¹ = 2 / ((n : ℝ) * ((n : ℝ) + 1)) ∧
    higherCF 1 2 (n : ℝ)⁻¹ = 2 / ((n : ℝ) + 1) := by
  have h2 := higherCF_inv_nat 2 2 n hn le_rfl
  have h1 := higherCF_inv_nat 1 2 n hn (by omega)
  have hmc1 : (Nat.multichoose n 1 : ℝ) = (n : ℝ) := by simp
  have hmc2 : (Nat.multichoose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hid : (2 : ℝ) * (Nat.multichoose n 2 : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.multichoose n 1 : ℝ) := by
      exact_mod_cast nat_succ_mul_multichoose_succ n 1
    rw [hmc1] at hid
    push_cast at hid
    linarith
  have hmc0 : (Nat.multichoose n 0 : ℝ) = 1 := by simp
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [h2, Nat.sub_self, hmc0, hmc2]
    field_simp [hn_ne, hn1_ne]
  · rw [h1, show 2 - 1 = 1 by omega, hmc1, hmc2]
    field_simp [hn_ne, hn1_ne]

/-- **Section 4, Example 7 (`m = 3`)**: for `1 ≤ n`, `r_{3,3}(1/n) = 6 / (n(n+1)(n+2))`,
`r_{2,3}(1/n) = 6 / ((n+1)(n+2))`, and `r_{1,3}(1/n) = 3 / (n+2)`. -/
theorem ex_inv_nat_m3 {n : ℕ} (hn : 1 ≤ n) :
    higherCF 3 3 (n : ℝ)⁻¹ = 6 / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ∧
    higherCF 2 3 (n : ℝ)⁻¹ = 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ∧
    higherCF 1 3 (n : ℝ)⁻¹ = 3 / ((n : ℝ) + 2) := by
  have h3 := higherCF_inv_nat 3 3 n hn le_rfl
  have h2 := higherCF_inv_nat 2 3 n hn (by omega)
  have h1 := higherCF_inv_nat 1 3 n hn (by omega)
  have hmc1 : (Nat.multichoose n 1 : ℝ) = (n : ℝ) := by simp
  have hmc2 : (Nat.multichoose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hid : (2 : ℝ) * (Nat.multichoose n 2 : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.multichoose n 1 : ℝ) := by
      exact_mod_cast nat_succ_mul_multichoose_succ n 1
    rw [hmc1] at hid
    push_cast at hid
    linarith
  have hmc3 : (Nat.multichoose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
    have hid : (3 : ℝ) * (Nat.multichoose n 3 : ℝ) =
        ((n + 2 : ℕ) : ℝ) * (Nat.multichoose n 2 : ℝ) := by
      exact_mod_cast nat_succ_mul_multichoose_succ n 2
    rw [hmc2] at hid
    push_cast at hid
    linarith
  have hmc0 : (Nat.multichoose n 0 : ℝ) = 1 := by simp
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, Nat.sub_self, hmc0, hmc3]
    field_simp [hn_ne, hn1_ne, hn2_ne]
  · rw [h2, show 3 - 2 = 1 by omega, hmc1, hmc3]
    field_simp [hn_ne, hn1_ne, hn2_ne]
  · rw [h1, show 3 - 1 = 2 by omega, hmc2, hmc3]
    field_simp [hn_ne, hn1_ne, hn2_ne]
    norm_num

@[simp]
theorem higherCF_zero_arg {i m : ℕ} (hi0 : 0 < i) (hi : i ≤ m) :
    higherCF i m 0 = 0 := by
  rw [← Int.cast_zero, higherCF_int i m 0 hi]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi0
  simp

theorem higherCF_pos_of_pos {i m : ℕ} {x : ℝ} (hx : 0 < x) (hi : i ≤ m) :
    0 < higherCF i m x := by
  by_cases hx1 : 1 ≤ x
  · exact higherCF_pos_of_one_le i m hx1 hi
  · have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr (by linarith)
    rw [← inv_inv x, higherCF_inv i m hinv hi]
    exact div_pos (higherCF_pos_of_one_le (m - i) m hinv (by omega))
      (higherCF_pos_of_one_le m m hinv le_rfl)

/-- **Section 4, Theorem 3**: for all `0 < i ≤ m`, `r_{i,m}` is strictly
increasing on `[0, ∞)`. -/
theorem higherCF_strictMonoOn_Ici_zero (m : ℕ) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ m) :
    StrictMonoOn (higherCF i m) (Set.Ici 0) := by
  have hIoc : StrictMonoOn (higherCF i m) (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx.1
    have hy_pos : 0 < y := hy.1
    have hx_inv : 1 ≤ x⁻¹ := (one_le_inv₀ hx_pos).mpr hx.2
    have hy_inv : 1 ≤ y⁻¹ := (one_le_inv₀ hy_pos).mpr hy.2
    have hinv_lt : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx_pos hxy
    have hmono := higherCF_top_div_strictMonoOn_Ici_one m (by omega : m - i < m)
      hy_inv hx_inv hinv_lt
    have hpos_y : 0 < higherCF m m y⁻¹ / higherCF (m - i) m y⁻¹ :=
      div_pos (higherCF_pos_of_one_le m m hy_inv le_rfl)
        (higherCF_pos_of_one_le (m - i) m hy_inv (by omega))
    have hinv_ratio := inv_strictAnti₀ hpos_y hmono
    rw [inv_div, inv_div] at hinv_ratio
    rw [← inv_inv x, ← inv_inv y, higherCF_inv i m hx_inv hi, higherCF_inv i m hy_inv hi]
    exact hinv_ratio
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [higherCF_zero_arg hi0 hi]
    exact higherCF_pos_of_pos hxy hi
  · by_cases hy1 : y ≤ 1
    · exact hIoc ⟨hx_pos, by linarith⟩ ⟨by linarith, hy1⟩ hxy
    · push Not at hy1
      by_cases hx1 : 1 ≤ x
      · exact higherCF_strictMonoOn_Ici_one m hi0 hi hx1 hy1.le hxy
      · have h1 : higherCF i m x < higherCF i m 1 :=
          hIoc ⟨hx_pos, by linarith⟩ ⟨zero_lt_one, le_rfl⟩ (by linarith)
        have h2 : higherCF i m 1 < higherCF i m y :=
          higherCF_strictMonoOn_Ici_one m hi0 hi le_rfl hy1.le hy1
        exact lt_trans h1 h2

/-- **Section 1 remark (lines 161–163)**: for every `0 < i ≤ m`, `r_{i,m}` maps `[0, ∞)`
bijectively onto `[0, ∞)`. -/
theorem higherCF_bijOn_Ici_zero (m : ℕ) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ m) :
    Set.BijOn (higherCF i m) (Set.Ici 0) (Set.Ici 0) := by
  refine ⟨fun x hx ↦ ?_, (higherCF_strictMonoOn_Ici_zero m hi0 hi).injOn, fun y hy ↦ ?_⟩
  · have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp [higherCF_zero_arg hi0 hi]
    · exact (higherCF_pos_of_pos hx_pos hi).le
  · have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · exact ⟨0, le_rfl, higherCF_zero_arg hi0 hi⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt y
      let b : ℕ := max N 1
      have hb1 : 1 ≤ b := le_max_right N 1
      have hN_le : y ≤ (b : ℝ) := le_trans hN.le (Nat.cast_le.mpr (le_max_left N 1))
      have hb_le_mc : (b : ℝ) ≤ (Nat.multichoose b i : ℝ) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi0
        have hnat : b ≤ Nat.multichoose b (k + 1) := by
          clear hk hi0 hi
          induction k with
          | zero => simp
          | succ k ih =>
            exact le_trans ih (nat_multichoose_mono_right hb1 (by omega))
        rw [hk]
        exact_mod_cast hnat
      have hfb : y ≤ higherCF i m (b : ℝ) := by
        rw [← Int.cast_natCast b, higherCF_int i m (b : ℤ) hi, int_multichoose_natCast,
          Int.cast_natCast]
        exact le_trans hN_le hb_le_mc
      have h0_le_b : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hmem : y ∈ Set.Icc (higherCF i m 0) (higherCF i m (b : ℝ)) := by
        rw [higherCF_zero_arg hi0 hi]
        exact ⟨hy0, hfb⟩
      obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc h0_le_b
        (continuous_higherCF i m hi).continuousOn hmem
      exact ⟨x, Set.mem_Ici.mpr hx_mem.1, hfx⟩

end InversionAndIciZero

end Papers.arxiv_2401_12859
