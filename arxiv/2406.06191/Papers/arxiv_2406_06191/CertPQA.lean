module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs
public import Papers.arxiv_2406_06191.CertMatveev

/-!
# Soundness of Periodic Quadratic Algorithm (`pqaMinPellFour_sound`)

This module proves the quadratic-form invariant and Legendre unimodular lattice lower bound showing
that `pqaMinPellFour b s` computes the exact minimal positive Pell-four solution
`(Pell.minPellFourM b, Pell.minPellFourN b)` for nonsquare `b ≥ 2`.
-/

@[expose] public section

open Real

namespace Papers.arxiv_2406_06191

/-! ### Part 2: PQA Soundness (`pqaMinPellFour_sound`) -/

private lemma pellFour_coords_in_lattice {b qStop P0 pPrev pCurr qPrev qCurr M N : ℕ}
    {ε_sign : ℤ}
    (hmode : (qStop = 2 ∧ b % 4 ≤ 1 ∧ P0 = b % 2) ∨ (qStop = 1 ∧ 2 ≤ b % 4 ∧ P0 = 0))
    (hdet : (pCurr : ℤ) * (qPrev : ℤ) - (pPrev : ℤ) * (qCurr : ℤ) = -ε_sign)
    (heps : ε_sign = 1 ∨ ε_sign = -1)
    (hsol : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4) :
    let U0 : ℤ := if qStop = 2 then 2 * (pPrev : ℤ) - (P0 : ℤ) * (qPrev : ℤ) else 2 * (pPrev : ℤ)
    let V0 : ℤ := if qStop = 2 then (qPrev : ℤ) else 2 * (qPrev : ℤ)
    let U1 : ℤ := if qStop = 2 then 2 * (pCurr : ℤ) - (P0 : ℤ) * (qCurr : ℤ) else 2 * (pCurr : ℤ)
    let V1 : ℤ := if qStop = 2 then (qCurr : ℤ) else 2 * (qCurr : ℤ)
    ∃ lam mu : ℤ, (M : ℤ) = lam * U0 + mu * U1 ∧ (N : ℤ) = lam * V0 + mu * V1 := by
  have heps_sq : ε_sign ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  rcases hmode with ⟨rfl, hb4, rfl⟩ | ⟨rfl, hb4, rfl⟩
  · simp only [↓reduceIte]
    have hpar : ((M : ℤ) + (b % 2 : ℕ) * (N : ℤ)) % 2 = 0 := by
      have hb4_nat : b % 4 = 0 ∨ b % 4 = 1 := by omega
      have hsq_mod : ((M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2) % 4 = 0 := by
        rcases hsol with h | h <;> omega
      have hM4 : (M : ℤ) % 4 = 0 ∨ (M : ℤ) % 4 = 1 ∨ (M : ℤ) % 4 = 2 ∨ (M : ℤ) % 4 = 3 := by
        omega
      have hN4 : (N : ℤ) % 4 = 0 ∨ (N : ℤ) % 4 = 1 ∨ (N : ℤ) % 4 = 2 ∨ (N : ℤ) % 4 = 3 := by
        omega
      rcases hb4_nat with hb0_nat | hb1_nat
      · have hb2_eq : b % 2 = 0 := by omega
        have hb0 : (b : ℤ) % 4 = 0 := by exact_mod_cast hb0_nat
        rw [hb2_eq]; push_cast
        rcases hM4 with hm | hm | hm | hm <;> rcases hN4 with hn | hn | hn | hn
        all_goals
          first
          | omega
          | (exfalso
             rw [Int.sub_emod, show (M : ℤ) ^ 2 = (M : ℤ) * (M : ℤ) by ring,
               show (N : ℤ) ^ 2 = (N : ℤ) * (N : ℤ) by ring, Int.mul_emod (M : ℤ),
               Int.mul_emod (b : ℤ), Int.mul_emod (N : ℤ), hm, hn, hb0] at hsq_mod
             omega)
      · have hb2_eq : b % 2 = 1 := by omega
        have hb1 : (b : ℤ) % 4 = 1 := by exact_mod_cast hb1_nat
        rw [hb2_eq]; push_cast
        rcases hM4 with hm | hm | hm | hm <;> rcases hN4 with hn | hn | hn | hn
        all_goals
          first
          | omega
          | (exfalso
             rw [Int.sub_emod, show (M : ℤ) ^ 2 = (M : ℤ) * (M : ℤ) by ring,
               show (N : ℤ) ^ 2 = (N : ℤ) * (N : ℤ) by ring, Int.mul_emod (M : ℤ),
               Int.mul_emod (b : ℤ), Int.mul_emod (N : ℤ), hm, hn, hb1] at hsq_mod
             omega)
    set m : ℤ := ((M : ℤ) + (b % 2 : ℕ) * (N : ℤ)) / 2
    have h2m : 2 * m = (M : ℤ) + (b % 2 : ℕ) * (N : ℤ) := by omega
    refine ⟨-ε_sign * ((N : ℤ) * (pCurr : ℤ) - m * (qCurr : ℤ)),
      -ε_sign * (m * (qPrev : ℤ) - (N : ℤ) * (pPrev : ℤ)), ?_, ?_⟩
    · rcases heps with rfl | rfl
      · linear_combination -h2m + (2 * m - (b % 2 : ℕ) * (N : ℤ)) * hdet
      · linear_combination -h2m - (2 * m - (b % 2 : ℕ) * (N : ℤ)) * hdet
    · rcases heps with rfl | rfl
      · linear_combination (N : ℤ) * hdet
      · linear_combination -(N : ℤ) * hdet
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have heven : (M : ℤ) % 2 = 0 ∧ (N : ℤ) % 2 = 0 := by
      have hb_mod : (b : ℤ) % 4 = 2 ∨ (b : ℤ) % 4 = 3 := by omega
      have hsq_mod : ((M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2) % 4 = 0 := by
        rcases hsol with h | h <;> omega
      have hM4 : (M : ℤ) % 4 = 0 ∨ (M : ℤ) % 4 = 1 ∨ (M : ℤ) % 4 = 2 ∨ (M : ℤ) % 4 = 3 := by
        omega
      have hN4 : (N : ℤ) % 4 = 0 ∨ (N : ℤ) % 4 = 1 ∨ (N : ℤ) % 4 = 2 ∨ (N : ℤ) % 4 = 3 := by
        omega
      rcases hb_mod with hb2 | hb3 <;>
        rcases hM4 with hm | hm | hm | hm <;>
        rcases hN4 with hn | hn | hn | hn
      all_goals
        first
        | exact ⟨by omega, by omega⟩
        | (exfalso
           rw [Int.sub_emod, show (M : ℤ) ^ 2 = (M : ℤ) * (M : ℤ) by ring,
             show (N : ℤ) ^ 2 = (N : ℤ) * (N : ℤ) by ring, Int.mul_emod (M : ℤ),
             Int.mul_emod (b : ℤ), Int.mul_emod (N : ℤ), hm, hn] at hsq_mod
           try (rw [hb2] at hsq_mod)
           try (rw [hb3] at hsq_mod)
           omega)
    set m : ℤ := (M : ℤ) / 2
    set n : ℤ := (N : ℤ) / 2
    have h2m : 2 * m = (M : ℤ) := by omega
    have h2n : 2 * n = (N : ℤ) := by omega
    refine ⟨-ε_sign * (n * (pCurr : ℤ) - m * (qCurr : ℤ)),
      -ε_sign * (m * (qPrev : ℤ) - n * (pPrev : ℤ)), ?_, ?_⟩
    · rcases heps with rfl | rfl
      · linear_combination -h2m + 2 * m * hdet
      · linear_combination -h2m - 2 * m * hdet
    · rcases heps with rfl | rfl
      · linear_combination -h2n + 2 * n * hdet
      · linear_combination -h2n - 2 * n * hdet

private def PQAInv (b s qStop : ℕ) (st : PQARes) : Prop :=
  let c : ℕ := if qStop = 2 then 2 else 4
  let P0 : ℕ := if qStop = 2 then b % 2 else 0
  match st with
  | .done _ _ false => True
  | .done p q true =>
    let U : ℕ := if qStop = 2 then 2 * p - P0 * q else 2 * p
    let V : ℕ := if qStop = 2 then q else 2 * q
    P0 * q ≤ 2 * p ∧ 1 ≤ U ∧ 1 ≤ V ∧ Pell.IsPellFourSol b U V ∧
      (∀ M N : ℕ, Pell.IsPellFourSol b M N → V ≤ N)
  | .step P Q a pPrev pCurr qPrev qCurr =>
    ∃ (ε_sign : ℤ) (step0 : Bool),
      (ε_sign = 1 ∨ ε_sign = -1) ∧
      1 ≤ Q ∧ P ≤ s ∧ Q ≤ P + s ∧
      (step0 = true → Q = qStop ∧ qPrev = 0 ∧ qCurr = 1 ∧ ε_sign = 1) ∧
      (step0 = false → qStop < Q ∧ 1 ≤ qPrev) ∧
      1 ≤ pCurr ∧ 1 ≤ qCurr ∧ P0 * qPrev ≤ 2 * pPrev ∧ P0 * qCurr ≤ 2 * pCurr ∧
      let U0 : ℤ := if qStop = 2 then 2 * (pPrev : ℤ) - (P0 : ℤ) * (qPrev : ℤ) else 2 * (pPrev : ℤ)
      let V0 : ℤ := if qStop = 2 then (qPrev : ℤ) else 2 * (qPrev : ℤ)
      let U1 : ℤ := if qStop = 2 then 2 * (pCurr : ℤ) - (P0 : ℤ) * (qCurr : ℤ) else 2 * (pCurr : ℤ)
      let V1 : ℤ := if qStop = 2 then (qCurr : ℤ) else 2 * (qCurr : ℤ)
      let Pn : ℤ := (a : ℤ) * (Q : ℤ) - (P : ℤ)
      (pCurr : ℤ) * (qPrev : ℤ) - (pPrev : ℤ) * (qCurr : ℤ) = -ε_sign ∧
      U0 ^ 2 - (b : ℤ) * V0 ^ 2 = ε_sign * (c : ℤ) * (Q : ℤ) ∧
      U0 * U1 - (b : ℤ) * V0 * V1 = ε_sign * (c : ℤ) * Pn ∧
      (Q : ℤ) * (U1 ^ 2 - (b : ℤ) * V1 ^ 2) = -ε_sign * (c : ℤ) * ((b : ℤ) - Pn ^ 2) ∧
      (∀ M N : ℕ, Pell.IsPellFourSol b M N → V1.toNat ≤ N)

lemma isPellFourSol_int_iff {b M N : ℕ} :
    Pell.IsPellFourSol b M N ↔
      1 ≤ M ∧ 1 ≤ N ∧
        ((M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
          (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4) := by
  constructor
  · rintro (⟨hM, hN, h⟩ | ⟨hM, hN, h⟩)
    · refine ⟨hM, hN, Or.inl ?_⟩
      have hZ : ((M ^ 2 : ℕ) : ℤ) = ((b * N ^ 2 + 4 : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hZ; omega
    · refine ⟨hM, hN, Or.inr ?_⟩
      have hZ : ((M ^ 2 + 4 : ℕ) : ℤ) = ((b * N ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hZ; omega
  · rintro ⟨hM, hN, h | h⟩
    · left; refine ⟨hM, hN, ?_⟩
      have : ((M ^ 2 : ℕ) : ℤ) = ((b * N ^ 2 + 4 : ℕ) : ℤ) := by push_cast; omega
      exact Nat.cast_injective this
    · right; refine ⟨hM, hN, ?_⟩
      have : ((M ^ 2 + 4 : ℕ) : ℤ) = ((b * N ^ 2 : ℕ) : ℤ) := by push_cast; omega
      exact Nat.cast_injective this

private lemma not_three_sM_lt_two_s1 {b qStop Q Q' qCurr M N : ℕ} {ε_sign U1 V1 : ℤ}
    {step0 : Bool} (hb : 2 ≤ b)
    (hmode : (qStop = 2 ∧ b % 4 ≤ 1) ∨ (qStop = 1 ∧ 2 ≤ b % 4))
    (heps : ε_sign = 1 ∨ ε_sign = -1)
    (hst0_imp : step0 = true → ε_sign = 1)
    (hst1_imp : step0 = false → qStop < Q)
    (hgt : qStop < Q') (hQQ_le_b : Q * Q' ≤ b) (hqC : 1 ≤ qCurr)
    (hM1 : 1 ≤ M) (hMN_norm : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4)
    (_hU1_nn : 0 ≤ U1) (hV1_pos : 1 ≤ V1) (hN_ge_V1 : V1 ≤ (N : ℤ))
    (hV1_def : V1 = if qStop = 2 then (qCurr : ℤ) else 2 * (qCurr : ℤ))
    (hU1_norm : U1 ^ 2 - (b : ℤ) * V1 ^ 2 =
      -ε_sign * ((if qStop = 2 then 2 else 4 : ℕ) : ℤ) * (Q' : ℤ))
    (hcQ'_ge6 : 6 ≤ ((if qStop = 2 then 2 else 4 : ℕ) : ℤ) * (Q' : ℤ))
    (h32 : 3 * ((M : ℝ) + (N : ℝ) * Real.sqrt b) < 2 * ((U1 : ℝ) + (V1 : ℝ) * Real.sqrt b)) :
    False := by
  have hb_posR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_posR
  have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_posR.le
  have hN_ge_V1R : (V1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_V1
  cases step0 with
  | true =>
    have he1 := hst0_imp rfl
    subst he1
    have hU1_sq : U1 ^ 2 ≤ (b : ℤ) * V1 ^ 2 - 6 := by linarith only [hU1_norm, hcQ'_ge6]
    have hM_sq : (b : ℤ) * V1 ^ 2 - 4 ≤ (M : ℤ) ^ 2 := by
      have hNV : V1 ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith only [hN_ge_V1, hV1_pos]
      have hmul_b : (b : ℤ) * V1 ^ 2 ≤ (b : ℤ) * (N : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left hNV (by positivity)
      rcases hMN_norm with h4 | h4 <;> linarith only [hmul_b, h4]
    have hU1_lt_M : U1 < (M : ℤ) := by
      have hM1Z : (1 : ℤ) ≤ M := by exact_mod_cast hM1
      nlinarith only [hU1_sq, hM_sq, hM1Z]
    have hU1_lt_MR : (U1 : ℝ) < (M : ℝ) := by exact_mod_cast hU1_lt_M
    have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM1
    nlinarith only [h32, hU1_lt_MR, hN_ge_V1R, hsb_pos, hM_posR]
  | false =>
    have hQ_gt := hst1_imp rfl
    have h2U1_gt : 3 * (M : ℝ) + (V1 : ℝ) * Real.sqrt b < 2 * (U1 : ℝ) := by
      nlinarith only [h32, hN_ge_V1R, hsb_pos]
    have h4U1_gt : (3 * (M : ℝ) + (V1 : ℝ) * Real.sqrt b) ^ 2 < 4 * (U1 : ℝ) ^ 2 := by
      have hl_pos : 0 < 3 * (M : ℝ) + (V1 : ℝ) * Real.sqrt b := by
        have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        have : (1 : ℝ) ≤ V1 := by exact_mod_cast hV1_pos
        positivity
      nlinarith only [h2U1_gt, hl_pos]
    have hsq_exp : (3 * (M : ℝ) + (V1 : ℝ) * Real.sqrt b) ^ 2 =
        9 * (M : ℝ) ^ 2 + (b : ℝ) * (V1 : ℝ) ^ 2 +
          6 * (M : ℝ) * (V1 : ℝ) * Real.sqrt b := by
      linear_combination (V1 : ℝ) ^ 2 * hsqb
    have hM_sqR : (b : ℝ) * (V1 : ℝ) ^ 2 - 4 ≤ (M : ℝ) ^ 2 := by
      have hNV : V1 ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith only [hN_ge_V1, hV1_pos]
      have hmul_b : (b : ℤ) * V1 ^ 2 ≤ (b : ℤ) * (N : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left hNV (by positivity)
      have hZ : (b : ℤ) * V1 ^ 2 - 4 ≤ (M : ℤ) ^ 2 := by
        rcases hMN_norm with h4 | h4 <;> linarith only [hmul_b, h4]
      exact_mod_cast hZ
    set c : ℕ := if qStop = 2 then 2 else 4
    have hU1_sqR : (U1 : ℝ) ^ 2 ≤ (b : ℝ) * (V1 : ℝ) ^ 2 + (c : ℝ) * (Q' : ℝ) := by
      have hZ : U1 ^ 2 ≤ (b : ℤ) * V1 ^ 2 + (c : ℤ) * (Q' : ℤ) := by
        rcases heps with rfl | rfl <;> linarith only [hU1_norm, hcQ'_ge6]
      exact_mod_cast hZ
    rcases hmode with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hb9 : 9 ≤ b := by nlinarith only [hQQ_le_b, hQ_gt, hgt]
      have hcQ'_lt_b : (c : ℝ) * (Q' : ℝ) ≤ (b : ℝ) := by
        have hc2 : c = 2 := rfl
        rw [hc2, Nat.cast_ofNat]
        have h3Q : 3 * Q' ≤ b := by nlinarith only [hQQ_le_b, hQ_gt]
        have hR : 3 * (Q' : ℝ) ≤ (b : ℝ) := by exact_mod_cast h3Q
        have hQ'_nn : (0 : ℝ) ≤ Q' := Nat.cast_nonneg Q'
        linarith only [hR, hQ'_nn]
      have hM_ge2 : (2 : ℝ) ≤ M := by
        have hMZ : 4 ≤ (M : ℤ) ^ 2 := by
          have hb9Z : (9 : ℤ) ≤ b := by exact_mod_cast hb9
          have h9V : (9 : ℤ) ≤ (b : ℤ) * V1 ^ 2 := by nlinarith only [hb9Z, hV1_pos]
          have hNV : V1 ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith only [hN_ge_V1, hV1_pos]
          have hmb : (b : ℤ) * V1 ^ 2 ≤ (b : ℤ) * (N : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_left hNV (by positivity)
          rcases hMN_norm with h4 | h4 <;> linarith only [h9V, hmb, h4]
        have hM2Z : (2 : ℤ) ≤ M := by nlinarith only [hMZ]
        exact_mod_cast hM2Z
      have hsb_ge3 : (3 : ℝ) ≤ Real.sqrt b := by
        rw [Real.le_sqrt (by norm_num) hb_posR.le]
        have hb9R : (9 : ℝ) ≤ b := by exact_mod_cast hb9
        linarith only [hb9R]
      have hV1R : (1 : ℝ) ≤ V1 := by exact_mod_cast hV1_pos
      have hV1_sq1 : (1 : ℝ) ≤ (V1 : ℝ) ^ 2 := by nlinarith only [hV1R]
      have hbV1 : (b : ℝ) ≤ (b : ℝ) * (V1 : ℝ) ^ 2 :=
        le_mul_of_one_le_right hb_posR.le hV1_sq1
      have h6MV : (36 : ℝ) ≤ 6 * (M : ℝ) * (V1 : ℝ) * Real.sqrt b := by
        have hMV2 : (2 : ℝ) ≤ (M : ℝ) * (V1 : ℝ) := by nlinarith only [hM_ge2, hV1R]
        nlinarith only [hMV2, hsb_ge3]
      linarith only [h4U1_gt, hsq_exp, hM_sqR, hU1_sqR, hcQ'_lt_b, hbV1, h6MV]
    · have hV1_ge2 : (2 : ℝ) ≤ V1 := by
        have hV1_eq : V1 = 2 * (qCurr : ℤ) := by
          rw [hV1_def]; simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rw [hV1_eq]
        exact_mod_cast (by omega : (2 : ℤ) ≤ 2 * (qCurr : ℤ))
      have hb4_ge : (4 : ℝ) ≤ b := by
        have : 4 ≤ b := by nlinarith only [hQQ_le_b, hQ_gt, hgt]
        exact_mod_cast this
      have hcQ'_le2b : (c : ℝ) * (Q' : ℝ) ≤ 2 * (b : ℝ) := by
        have hc4 : c = 4 := rfl
        rw [hc4, Nat.cast_ofNat]
        have h2Q : 2 * Q' ≤ b := by nlinarith only [hQQ_le_b, hQ_gt]
        have hR : 2 * (Q' : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2Q
        linarith only [hR]
      have hV1_sq4 : (4 : ℝ) ≤ (V1 : ℝ) ^ 2 := by nlinarith only [hV1_ge2]
      have hbV4 : 4 * (b : ℝ) ≤ (b : ℝ) * (V1 : ℝ) ^ 2 := by nlinarith only [hb_posR, hV1_sq4]
      have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      have hsb_ge2 : (2 : ℝ) ≤ Real.sqrt b := by
        rw [Real.le_sqrt (by norm_num) hb_posR.le]; linarith only [hb4_ge]
      have h6MV : (24 : ℝ) ≤ 6 * (M : ℝ) * (V1 : ℝ) * Real.sqrt b := by
        have hMV2 : (2 : ℝ) ≤ (M : ℝ) * (V1 : ℝ) := by nlinarith only [hM1R, hV1_ge2]
        nlinarith only [hMV2, hsb_ge2]
      linarith only [h4U1_gt, hsq_exp, hM_sqR, hU1_sqR, hcQ'_le2b, hbV4, h6MV, hb4_ge]

private lemma pqaOne_preserves {b s qStop : ℕ} (hb : 2 ≤ b)
    (hs_lo : s * s < b) (hs_hi : b < (s + 1) * (s + 1))
    (hmode : (qStop = 2 ∧ b % 4 ≤ 1) ∨ (qStop = 1 ∧ 2 ≤ b % 4))
    {st : PQARes} (hinv : PQAInv b s qStop st) :
    PQAInv b s qStop (pqaOne b s qStop st) := by
  cases st with
  | done p q ok => exact hinv
  | step P Q a pPrev pCurr qPrev qCurr =>
    rw [pqaOne_step]
    dsimp only []
    split_ifs with h1 h2 hterm hgt ha'
    all_goals try trivial
    · -- Terminal branch: Q' == qStop
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 hterm
      obtain ⟨ε_sign, step0, heps, hQ1, hPs, _, _, _, hpC, hqC, _, hP0C,
        hdet, _, _, hQ_norm, hminV1⟩ := hinv
      set c : ℕ := if qStop = 2 then 2 else 4
      set P0 : ℕ := if qStop = 2 then b % 2 else 0
      set U : ℕ := if qStop = 2 then 2 * pCurr - P0 * qCurr else 2 * pCurr
      set V : ℕ := if qStop = 2 then qCurr else 2 * qCurr
      set P' : ℕ := a * Q - P
      set Q' : ℕ := (b - P' * P') / Q
      have hQ_mul : Q * Q' = b - P' * P' := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2.2)
      have hPn_eq : ((a : ℤ) * (Q : ℤ) - (P : ℤ)) = (P' : ℤ) := by
        dsimp [P']; rw [Nat.cast_sub h1.1]; push_cast; rfl
      have hb_sub : (b : ℤ) - (P' : ℤ) ^ 2 = (Q : ℤ) * (Q' : ℤ) := by
        have : ((b - P' * P' : ℕ) : ℤ) = ((Q * Q' : ℕ) : ℤ) := by rw [hQ_mul]
        rw [Nat.cast_sub h2.1.le] at this
        push_cast at this; linarith
      have hU1_eq : (if qStop = 2 then 2 * (pCurr : ℤ) - (P0 : ℤ) * (qCurr : ℤ)
          else 2 * (pCurr : ℤ)) = (U : ℤ) := by
        dsimp [U]; split_ifs
        · rw [Nat.cast_sub hP0C]; push_cast; rfl
        · push_cast; rfl
      have hV1_eq : (if qStop = 2 then (qCurr : ℤ) else 2 * (qCurr : ℤ)) = (V : ℤ) := by
        dsimp [V]; split_ifs <;> push_cast <;> rfl
      rw [hPn_eq, hb_sub, hU1_eq, hV1_eq] at hQ_norm
      have hQ_ne : (Q : ℤ) ≠ 0 := by omega
      have hnorm : (U : ℤ) ^ 2 - (b : ℤ) * (V : ℤ) ^ 2 = -ε_sign * (c : ℤ) * (Q' : ℤ) := by
        apply mul_left_cancel₀ hQ_ne
        linarith
      have hcq : (c : ℤ) * (Q' : ℤ) = 4 := by
        rw [hterm]; dsimp [c]; rcases hmode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hnorm4 : (U : ℤ) ^ 2 - (b : ℤ) * (V : ℤ) ^ 2 = 4 ∨
          (U : ℤ) ^ 2 - (b : ℤ) * (V : ℤ) ^ 2 = -4 := by
        rw [mul_assoc, hcq] at hnorm
        rcases heps with rfl | rfl <;> [right; left] <;> omega
      have hV_ge1 : 1 ≤ V := by dsimp [V]; split_ifs <;> omega
      have hU_ge1 : 1 ≤ U := by
        by_contra! hU0
        have hU_eq0 : U = 0 := by omega
        rw [hU_eq0] at hnorm4
        push_cast at hnorm4; norm_num at hnorm4
        rcases eq_or_lt_of_le hV_ge1 with hV1_eq | hV2_lt
        · rw [← hV1_eq] at hnorm4
          push_cast at hnorm4; norm_num at hnorm4
          have hb4_eq : b = 4 := by rcases hnorm4 with h | h <;> omega
          rw [hb4_eq] at hs_lo hs_hi
          rcases le_or_gt s 1 with hs1 | hs2
          · nlinarith only [hs_hi, hs1]
          · nlinarith only [hs_lo, hs2]
        · have hV4 : (4 : ℤ) ≤ (V : ℤ) ^ 2 := by
            have h2V : (2 : ℤ) ≤ V := by exact_mod_cast hV2_lt
            nlinarith only [h2V]
          have hb8 : (8 : ℤ) ≤ (b : ℤ) * (V : ℤ) ^ 2 := by
            have h2b : (2 : ℤ) ≤ b := by exact_mod_cast hb
            nlinarith only [h2b, hV4]
          rcases hnorm4 with h | h <;> linarith only [h, hb8]
      have hV_toNat : (if qStop = 2 then (qCurr : ℤ) else 2 * (qCurr : ℤ)).toNat = V := by
        rw [hV1_eq]; exact Int.toNat_natCast V
      rw [hV_toNat] at hminV1
      exact ⟨hP0C, hU_ge1, hV_ge1, isPellFourSol_int_iff.mpr ⟨hU_ge1, hV_ge1, hnorm4⟩, hminV1⟩
    · -- Non-terminal branch: Q' > qStop and a' >= 1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 hgt ha'
      obtain ⟨ε_sign, step0, heps, hQ1, hPs, hQ_le_Ps, hst0_imp, hst1_imp,
        hpC, hqC, hP0P, hP0C, hdet, hU0_norm, hcross, hQ_norm, hminV1⟩ := hinv
      set c : ℕ := if qStop = 2 then 2 else 4
      set P0 : ℕ := if qStop = 2 then b % 2 else 0
      set P' : ℕ := a * Q - P
      set Q' : ℕ := (b - P' * P') / Q
      set a' : ℕ := (P' + s) / Q'
      set pNext : ℕ := a' * pCurr + pPrev
      set qNext : ℕ := a' * qCurr + qPrev
      have hQ_mul : Q * Q' = b - P' * P' := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2.2)
      have hP'_le_s : P' ≤ s := by nlinarith [h2.1, hs_hi]
      have hQ'_ge1 : 1 ≤ Q' := by omega
      have hQ'_le_Ps : Q' ≤ P' + s :=
        (one_mul Q').symm.le.trans ((Nat.le_div_iff_mul_le hQ'_ge1).mp ha')
      have hpN_ge1 : 1 ≤ pNext := by dsimp only [pNext]; nlinarith only [ha', hpC]
      have hqN_ge1 : 1 ≤ qNext := by dsimp only [qNext]; nlinarith only [ha', hqC]
      have hP0N : P0 * qNext ≤ 2 * pNext := by
        dsimp only [pNext, qNext]; nlinarith only [hP0P, hP0C]
      set U0 : ℤ := if qStop = 2 then 2 * (pPrev : ℤ) - (P0 : ℤ) * (qPrev : ℤ) else 2 * (pPrev : ℤ)
      set V0 : ℤ := if qStop = 2 then (qPrev : ℤ) else 2 * (qPrev : ℤ)
      set U1 : ℤ := if qStop = 2 then 2 * (pCurr : ℤ) - (P0 : ℤ) * (qCurr : ℤ) else 2 * (pCurr : ℤ)
      set V1 : ℤ := if qStop = 2 then (qCurr : ℤ) else 2 * (qCurr : ℤ)
      set U2 : ℤ := if qStop = 2 then 2 * (pNext : ℤ) - (P0 : ℤ) * (qNext : ℤ) else 2 * (pNext : ℤ)
      set V2 : ℤ := if qStop = 2 then (qNext : ℤ) else 2 * (qNext : ℤ)
      have hU2_rec : U2 = (a' : ℤ) * U1 + U0 := by
        dsimp [U0, U1, U2, pNext, qNext]; split_ifs <;> ring
      have hV2_rec : V2 = (a' : ℤ) * V1 + V0 := by
        dsimp [V0, V1, V2, pNext, qNext]; split_ifs <;> ring
      have hPn_eq : ((a : ℤ) * (Q : ℤ) - (P : ℤ)) = (P' : ℤ) := by
        dsimp [P']; rw [Nat.cast_sub h1.1]; push_cast; rfl
      have hb_sub : (b : ℤ) - (P' : ℤ) ^ 2 = (Q : ℤ) * (Q' : ℤ) := by
        have : ((b - P' * P' : ℕ) : ℤ) = ((Q * Q' : ℕ) : ℤ) := by rw [hQ_mul]
        rw [Nat.cast_sub h2.1.le] at this; push_cast at this; linarith
      rw [hPn_eq] at hcross hQ_norm
      rw [hb_sub] at hQ_norm
      have hQ_ne : (Q : ℤ) ≠ 0 := by omega
      have hU1_norm : U1 ^ 2 - (b : ℤ) * V1 ^ 2 = (-ε_sign) * (c : ℤ) * (Q' : ℤ) := by
        apply mul_left_cancel₀ hQ_ne
        linarith
      set Pn' : ℤ := (a' : ℤ) * (Q' : ℤ) - (P' : ℤ)
      have hdet' : (pNext : ℤ) * (qCurr : ℤ) - (pCurr : ℤ) * (qNext : ℤ) = -(-ε_sign) := by
        dsimp [pNext, qNext]; linear_combination -hdet
      have hcross' : U1 * U2 - (b : ℤ) * V1 * V2 = (-ε_sign) * (c : ℤ) * Pn' := by
        rw [hU2_rec, hV2_rec]; dsimp [Pn']
        linear_combination (a' : ℤ) * hU1_norm + hcross
      have hQ'_norm :
          (Q' : ℤ) * (U2 ^ 2 - (b : ℤ) * V2 ^ 2) = -(-ε_sign) * (c : ℤ) * ((b : ℤ) - Pn' ^ 2) := by
        rw [hU2_rec, hV2_rec]; dsimp [Pn']
        linear_combination (a' : ℤ) ^ 2 * (Q' : ℤ) * hU1_norm +
          2 * (a' : ℤ) * (Q' : ℤ) * hcross + (Q' : ℤ) * hU0_norm -
          ε_sign * (c : ℤ) * hb_sub
      refine ⟨-ε_sign, false, by rcases heps with rfl | rfl <;> simp,
        hQ'_ge1, hP'_le_s, hQ'_le_Ps, (by simp), fun _ ↦ ⟨hgt, hqC⟩,
        hpN_ge1, hqN_ge1, hP0C, hP0N, hdet', hU1_norm, hcross', hQ'_norm, ?_⟩
      -- Prove ∀ M N, IsPellFourSol b M N → V2.toNat ≤ N:
      intro M N hsolMN
      have hV1_nn : 0 ≤ V1 := by dsimp [V1]; split_ifs <;> positivity
      have hV2_nn : 0 ≤ V2 := by dsimp [V2]; split_ifs <;> positivity
      have hN_ge_V1 : V1 ≤ (N : ℤ) := by
        have h := hminV1 M N hsolMN
        have : (V1.toNat : ℤ) = V1 := Int.toNat_of_nonneg hV1_nn
        omega
      suffices hN_ge_V2 : V2 ≤ (N : ℤ) by
        have : (V2.toNat : ℤ) = V2 := Int.toNat_of_nonneg hV2_nn
        omega
      by_contra! hN_lt_V2
      rcases isPellFourSol_int_iff.mp hsolMN with ⟨hM1, hN1, hMN_norm⟩
      have hmode' : (qStop = 2 ∧ b % 4 ≤ 1 ∧ P0 = b % 2) ∨ (qStop = 1 ∧ 2 ≤ b % 4 ∧ P0 = 0) := by
        dsimp [P0]; rcases hmode with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inl ⟨rfl, h, rfl⟩
        · exact Or.inr ⟨rfl, h, rfl⟩
      obtain ⟨lam, mu, hM_lin, hN_lin⟩ := pellFour_coords_in_lattice hmode' hdet'
        (by rcases heps with rfl | rfl <;> simp) hMN_norm
      have hcQ'_ge6 : 6 ≤ (c : ℤ) * (Q' : ℤ) := by
        dsimp only [c]
        rcases hmode with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp only [↓reduceIte]; omega
        · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega
      have hPn'_sq_lt : Pn' ^ 2 < (b : ℤ) := by
        have hdiv1 : a' * Q' ≤ P' + s := Nat.div_mul_le_self _ _
        have hdiv2 : P' + s < (a' + 1) * Q' :=
          (Nat.div_lt_iff_lt_mul hQ'_ge1).mp (Nat.lt_succ_self _)
        have hPn'_hi : Pn' ≤ (s : ℤ) := by dsimp only [Pn']; omega
        have hPn'_lo : -(s : ℤ) ≤ Pn' := by
          dsimp only [Pn']
          have hdiv2Z : (P' : ℤ) + s < ((a' : ℤ) + 1) * Q' := by exact_mod_cast hdiv2
          have hQ'Z : (Q' : ℤ) ≤ (P' : ℤ) + s := by exact_mod_cast hQ'_le_Ps
          have hP'Z : (P' : ℤ) ≤ s := by exact_mod_cast hP'_le_s
          linarith only [hdiv2Z, hQ'Z, hP'Z]
        have hs_sqZ : (s : ℤ) ^ 2 < (b : ℤ) := by
          have : ((s * s : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast hs_lo
          push_cast at this; linarith only [this]
        nlinarith only [hPn'_hi, hPn'_lo, hs_sqZ]
      have hU2_sign_pos : 0 < ε_sign * (U2 ^ 2 - (b : ℤ) * V2 ^ 2) := by
        have hmul_Q' : (Q' : ℤ) * (ε_sign * (U2 ^ 2 - (b : ℤ) * V2 ^ 2)) =
            (c : ℤ) * ((b : ℤ) - Pn' ^ 2) := by
          rcases heps with rfl | rfl
          · linear_combination hQ'_norm
          · linear_combination -hQ'_norm
        have hc_posZ : (1 : ℤ) ≤ c := by dsimp only [c]; split_ifs <;> decide
        have hrhs_pos : 0 < (c : ℤ) * ((b : ℤ) - Pn' ^ 2) := by
          nlinarith only [hc_posZ, hPn'_sq_lt]
        have hQ'1Z : (1 : ℤ) ≤ Q' := by exact_mod_cast hQ'_ge1
        nlinarith only [hmul_Q', hrhs_pos, hQ'1Z]
      by_cases hmu0 : mu = 0
      · rw [hmu0, zero_mul, add_zero] at hM_lin hN_lin
        have hnorm_lam : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 =
            lam ^ 2 * ((-ε_sign) * (c : ℤ) * (Q' : ℤ)) := by
          rw [hM_lin, hN_lin]; linear_combination lam ^ 2 * hU1_norm
        have hlam_ne : lam ≠ 0 := by intro h0; rw [h0, zero_mul] at hN_lin; omega
        have hlam_sq : 1 ≤ lam ^ 2 := by
          rcases lt_or_gt_of_ne hlam_ne with h | h <;> nlinarith only [h]
        have habs_ge6 : 6 ≤ |(M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2| := by
          have he1 : |-ε_sign| = 1 := by rcases heps with rfl | rfl <;> norm_num
          have hcQ_nn : 0 ≤ (c : ℤ) * (Q' : ℤ) := by omega
          rw [hnorm_lam, mul_assoc (-ε_sign), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam),
            he1, one_mul, abs_of_nonneg hcQ_nn]
          nlinarith only [hlam_sq, hcQ'_ge6]
        rcases hMN_norm with h4 | h4 <;> rw [h4] at habs_ge6 <;> norm_num at habs_ge6
      · have hV1_pos : 1 ≤ V1 := by dsimp only [V1]; split_ifs <;> omega
        have hopp : (lam ≤ -1 ∧ 1 ≤ mu) ∨ (1 ≤ lam ∧ mu ≤ -1) := by
          rcases lt_or_gt_of_ne hmu0 with hmu_neg | hmu_pos
          · right
            refine ⟨?_, by omega⟩
            have h1 : V1 ≤ lam * V1 := by
              nlinarith only [hN_ge_V1, hN_lin, hN_lt_V2, hmu_neg, hV2_nn]
            nlinarith only [h1, hV1_pos]
          · left
            refine ⟨?_, by omega⟩
            have h1 : lam * V1 < 0 := by
              nlinarith only [hN_lt_V2, hN_lin, hmu_pos, hV1_pos]
            nlinarith only [h1, hV1_pos]
        -- Real conjugate bound |M - N √b| > |U1 - V1 √b|:
        have hb_posR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_posR
        have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_posR.le
        have hU1_nn : 0 ≤ U1 := by
          dsimp [U1]; split_ifs
          · have : (P0 : ℤ) * (qCurr : ℤ) ≤ 2 * (pCurr : ℤ) := by exact_mod_cast hP0C
            omega
          · positivity
        have hU2_nn : 0 ≤ U2 := by
          dsimp [U2]; split_ifs
          · have : (P0 : ℤ) * (qNext : ℤ) ≤ 2 * (pNext : ℤ) := by exact_mod_cast hP0N
            omega
          · positivity
        set d1 : ℝ := (U1 : ℝ) - (V1 : ℝ) * Real.sqrt b
        set d2 : ℝ := (U2 : ℝ) - (V2 : ℝ) * Real.sqrt b
        set s1 : ℝ := (U1 : ℝ) + (V1 : ℝ) * Real.sqrt b
        set s2 : ℝ := (U2 : ℝ) + (V2 : ℝ) * Real.sqrt b
        have hs1_pos : 0 < s1 := by
          dsimp only [s1]
          have h1 : (0 : ℝ) ≤ U1 := by exact_mod_cast hU1_nn
          have h2 : (1 : ℝ) ≤ V1 := by exact_mod_cast hV1_pos
          nlinarith only [h1, h2, hsb_pos]
        have hs2_pos : 0 < s2 := by
          dsimp only [s2]
          have h1 : (0 : ℝ) ≤ U2 := by exact_mod_cast hU2_nn
          have h2 : (1 : ℝ) ≤ V2 := by
            have ha : (1 : ℝ) ≤ V1 := by exact_mod_cast hV1_pos
            have hb' : (V1 : ℝ) < (V2 : ℝ) := by exact_mod_cast (hN_ge_V1.trans_lt hN_lt_V2)
            linarith only [ha, hb']
          nlinarith only [h1, h2, hsb_pos]
        have hd1_prod : s1 * d1 = (-ε_sign : ℝ) * (c : ℝ) * (Q' : ℝ) := by
          have hR : (U1 : ℝ) ^ 2 - (b : ℝ) * (V1 : ℝ) ^ 2 =
              (-ε_sign : ℝ) * (c : ℝ) * (Q' : ℝ) := by exact_mod_cast hU1_norm
          dsimp only [s1, d1]; linear_combination hR - (V1 : ℝ) ^ 2 * hsqb
        have hd2_prod : (ε_sign : ℝ) * (s2 * d2) > 0 := by
          have hR : 0 < (ε_sign : ℝ) * ((U2 : ℝ) ^ 2 - (b : ℝ) * (V2 : ℝ) ^ 2) := by
            exact_mod_cast hU2_sign_pos
          have hid : (U2 : ℝ) ^ 2 - (b : ℝ) * (V2 : ℝ) ^ 2 = s2 * d2 := by
            dsimp only [s2, d2]; linear_combination (V2 : ℝ) ^ 2 * hsqb
          rwa [hid] at hR
        have hd1_sign : 0 < (-ε_sign : ℝ) * d1 := by
          have hpos_r : 0 < (-ε_sign : ℝ) ^ 2 * (c : ℝ) * (Q' : ℝ) := by
            have he2 : (-ε_sign : ℝ) ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
            rw [he2, one_mul]
            exact_mod_cast (by omega : 0 < (c : ℤ) * (Q' : ℤ))
          have hmul : s1 * ((-ε_sign : ℝ) * d1) = (-ε_sign : ℝ) ^ 2 * (c : ℝ) * (Q' : ℝ) := by
            linear_combination (-ε_sign : ℝ) * hd1_prod
          nlinarith only [hs1_pos, hpos_r, hmul]
        have hd2_sign : 0 < (ε_sign : ℝ) * d2 := by
          have hmul : s2 * ((ε_sign : ℝ) * d2) = (ε_sign : ℝ) * (s2 * d2) := by ring
          nlinarith only [hs2_pos, hd2_prod, hmul]
        have habs_gt : |d1| < |(M : ℝ) - (N : ℝ) * Real.sqrt b| := by
          have hlin : (M : ℝ) - (N : ℝ) * Real.sqrt b = (lam : ℝ) * d1 + (mu : ℝ) * d2 := by
            have hM_eqZ : (M : ℤ) = lam * U1 + mu * U2 := hM_lin
            have hN_eqZ : (N : ℤ) = lam * V1 + mu * V2 := hN_lin
            have hMR : (M : ℝ) = (lam : ℝ) * (U1 : ℝ) + (mu : ℝ) * (U2 : ℝ) := by
              exact_mod_cast hM_eqZ
            have hNR : (N : ℝ) = (lam : ℝ) * (V1 : ℝ) + (mu : ℝ) * (V2 : ℝ) := by
              exact_mod_cast hN_eqZ
            dsimp only [d1, d2]; rw [hMR, hNR]; ring
          rw [hlin]
          rcases heps with rfl | rfl <;> rcases hopp with ⟨hlam, hmu⟩ | ⟨hlam, hmu⟩
          · have hd1_neg : d1 < 0 := by norm_num at hd1_sign; linarith only [hd1_sign]
            have hd2_pos : 0 < d2 := by norm_num at hd2_sign; linarith only [hd2_sign]
            have hlR : (lam : ℝ) ≤ -1 := by exact_mod_cast hlam
            have hmR : (1 : ℝ) ≤ mu := by exact_mod_cast hmu
            rw [abs_of_neg hd1_neg, abs_of_pos (by nlinarith only [hd1_neg, hd2_pos, hlR, hmR])]
            nlinarith only [hd1_neg, hd2_pos, hlR, hmR]
          · have hd1_neg : d1 < 0 := by norm_num at hd1_sign; linarith only [hd1_sign]
            have hd2_pos : 0 < d2 := by norm_num at hd2_sign; linarith only [hd2_sign]
            have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
            have hmR : (mu : ℝ) ≤ -1 := by exact_mod_cast hmu
            rw [abs_of_neg hd1_neg, abs_of_neg (by nlinarith only [hd1_neg, hd2_pos, hlR, hmR])]
            nlinarith only [hd1_neg, hd2_pos, hlR, hmR]
          · have hd1_pos : 0 < d1 := by norm_num at hd1_sign; linarith only [hd1_sign]
            have hd2_neg : d2 < 0 := by norm_num at hd2_sign; linarith only [hd2_sign]
            have hlR : (lam : ℝ) ≤ -1 := by exact_mod_cast hlam
            have hmR : (1 : ℝ) ≤ mu := by exact_mod_cast hmu
            rw [abs_of_pos hd1_pos, abs_of_neg (by nlinarith only [hd1_pos, hd2_neg, hlR, hmR])]
            nlinarith only [hd1_pos, hd2_neg, hlR, hmR]
          · have hd1_pos : 0 < d1 := by norm_num at hd1_sign; linarith only [hd1_sign]
            have hd2_neg : d2 < 0 := by norm_num at hd2_sign; linarith only [hd2_sign]
            have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
            have hmR : (mu : ℝ) ≤ -1 := by exact_mod_cast hmu
            rw [abs_of_pos hd1_pos, abs_of_pos (by nlinarith only [hd1_pos, hd2_neg, hlR, hmR])]
            nlinarith only [hd1_pos, hd2_neg, hlR, hmR]
        -- Deduce 3 * (M + N √b) < 2 * (U1 + V1 √b):
        set sM : ℝ := (M : ℝ) + (N : ℝ) * Real.sqrt b
        have hsM_pos : 0 < sM := by dsimp [sM]; positivity
        have hM_abs : sM * |(M : ℝ) - (N : ℝ) * Real.sqrt b| = 4 := by
          have hid : sM * ((M : ℝ) - (N : ℝ) * Real.sqrt b) =
              (M : ℝ) ^ 2 - (b : ℝ) * (N : ℝ) ^ 2 := by
            dsimp [sM]; linear_combination -(N : ℝ) ^ 2 * hsqb
          rw [← abs_of_pos hsM_pos, ← abs_mul, hid]
          rcases hMN_norm with h4 | h4
          · have hR : (M : ℝ) ^ 2 - (b : ℝ) * (N : ℝ) ^ 2 = 4 := by exact_mod_cast h4
            rw [hR]; norm_num
          · have hR : (M : ℝ) ^ 2 - (b : ℝ) * (N : ℝ) ^ 2 = -4 := by exact_mod_cast h4
            rw [hR]; norm_num
        have hs1_abs : 6 ≤ s1 * |d1| := by
          rw [← abs_of_pos hs1_pos, ← abs_mul, hd1_prod, abs_mul, abs_mul]
          have he1 : |(-ε_sign : ℝ)| = 1 := by rcases heps with rfl | rfl <;> norm_num
          have hcQ6 : (6 : ℝ) ≤ (c : ℝ) * (Q' : ℝ) := by exact_mod_cast hcQ'_ge6
          rw [he1, one_mul, ← abs_mul, abs_of_nonneg (by linarith)]
          exact hcQ6
        have h32 : 3 * sM < 2 * s1 := by
          have hmul1 := mul_lt_mul_of_pos_left habs_gt hsM_pos
          rw [hM_abs] at hmul1
          have hmul2 := mul_lt_mul_of_pos_left hmul1 hs1_pos
          have hmul3 := mul_le_mul_of_nonneg_left hs1_abs hsM_pos.le
          have hcomm : s1 * (sM * |d1|) = sM * (s1 * |d1|) := by ring
          linarith only [hmul2, hmul3, hcomm]
        exact not_three_sM_lt_two_s1 hb hmode heps
          (fun h0 ↦ (hst0_imp h0).2.2.2) (fun h1' ↦ (hst1_imp h1').1)
          hgt (hQ_mul.le.trans (Nat.sub_le b (P' * P'))) hqC hM1 hMN_norm
          hU1_nn hV1_pos hN_ge_V1 rfl hU1_norm hcQ'_ge6 h32

private lemma pqaTree_preserves {b s qStop : ℕ} (hb : 2 ≤ b)
    (hs_lo : s * s < b) (hs_hi : b < (s + 1) * (s + 1))
    (hmode : (qStop = 2 ∧ b % 4 ≤ 1) ∨ (qStop = 1 ∧ 2 ≤ b % 4)) :
    ∀ (d : ℕ) {st : PQARes}, PQAInv b s qStop st → PQAInv b s qStop (pqaTree b s qStop d st)
  | 0, _, h => pqaOne_preserves hb hs_lo hs_hi hmode h
  | d + 1, st, h => by
    rw [pqaTree_succ]
    have h1 := pqaTree_preserves hb hs_lo hs_hi hmode d h
    cases htree : pqaTree b s qStop d st with
    | done p q ok => rwa [htree] at h1
    | step P Q a pPrev pCurr qPrev qCurr =>
      rw [htree] at h1
      exact pqaTree_preserves hb hs_lo hs_hi hmode d h1

/-- **Main Soundness Theorem for `pqaMinPellFour`**:
when `2 ≤ b`, `s^2 < b < (s + 1)^2`, `(pqaMinPellFour b s).ok = true`, and
`!(b == 5 && (pqaMinPellFour b s).M == 3)`, `pqaMinPellFour b s` computes the exact minimal
positive Pell-four coordinates `(Pell.minPellFourM b, Pell.minPellFourN b)`. -/
theorem pqaMinPellFour_sound {b s : ℕ} (hb : 2 ≤ b)
    (hs_lo : s * s < b) (hs_hi : b < (s + 1) * (s + 1))
    (hok : (pqaMinPellFour b s).ok = true)
    (hnot53 : !(b == 5 && (pqaMinPellFour b s).M == 3) = true) :
    (pqaMinPellFour b s).M = Pell.minPellFourM b ∧
      (pqaMinPellFour b s).N = Pell.minPellFourN b := by
  have hsq_nat : ¬ IsSquare b := by
    rintro ⟨k, rfl⟩
    rcases le_or_gt k s with hks | hks
    · nlinarith
    · have : s + 1 ≤ k := by omega
      nlinarith
  have hs_ge1 : 1 ≤ s := by
    by_contra! hs0
    have hs_eq0 : s = 0 := by omega
    rw [hs_eq0] at hs_hi; omega
  have hres : Pell.IsPellFourSol b (pqaMinPellFour b s).M (pqaMinPellFour b s).N ∧
      (∀ M' N' : ℕ, Pell.IsPellFourSol b M' N' → (pqaMinPellFour b s).N ≤ N') := by
    rw [pqaMinPellFour_def] at hok ⊢
    dsimp only [] at hok ⊢
    split_ifs at hok ⊢ with hb4
    · have hb5 : 5 ≤ b := by
        by_contra! hlt
        interval_cases b
        · omega
        · omega
        · exact hsq_nat ⟨2, by ring⟩
      have hs_ge2 : 2 ≤ s := by
        by_contra! hs1
        have hs_eq1 : s = 1 := by omega
        rw [hs_eq1] at hs_hi; omega
      set P0 := b % 2
      set a0 := (P0 + s) >>> 1
      have ha0_eq : a0 = (P0 + s) / 2 := Nat.shiftRight_eq_div_pow _ 1
      have ha0_ge1 : 1 ≤ a0 := by rw [ha0_eq]; omega
      have hinv0 : PQAInv b s 2 (.step P0 2 a0 1 a0 0 1) := by
        dsimp only [PQAInv, ↓reduceIte]
        change ∃ (ε_sign : ℤ) (step0 : Bool),
          (ε_sign = 1 ∨ ε_sign = -1) ∧
          1 ≤ 2 ∧ P0 ≤ s ∧ 2 ≤ P0 + s ∧
          (step0 = true → 2 = 2 ∧ 0 = 0 ∧ 1 = 1 ∧ ε_sign = 1) ∧
          (step0 = false → 2 < 2 ∧ 1 ≤ 0) ∧
          1 ≤ a0 ∧ 1 ≤ 1 ∧ P0 * 0 ≤ 2 * 1 ∧ P0 * 1 ≤ 2 * a0 ∧ _
        refine ⟨1, true, Or.inl rfl, by decide, by dsimp only [P0]; omega,
          by dsimp only [P0]; omega, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, (by simp),
          ha0_ge1, le_rfl, by omega, by dsimp only [P0]; omega,
          ?_, ?_, ?_, ?_, ?_⟩
        · push_cast; ring
        · simp only [↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte]; change _ = _ * ((a0 : ℤ) * 2 - (P0 : ℤ))
          dsimp only [P0]; push_cast; ring
        · simp only [↓reduceIte]; dsimp only [P0]; push_cast; ring
        · intro M' N' hsol'
          simpa using hsol'.one_le_right
      have hinv_fin := pqaTree_preserves hb hs_lo hs_hi (Or.inl ⟨rfl, hb4⟩) 8 hinv0
      cases htree : pqaTree b s 2 8 (.step P0 2 a0 1 a0 0 1) with
      | step _ _ _ _ _ _ _ =>
        have htree' : pqaTree b s 2 8 (.step (b % 2) 2 ((b % 2 + s) >>> 1) 1
            ((b % 2 + s) >>> 1) 0 1) = _ := htree
        rw [htree'] at hok; exact Bool.noConfusion hok
      | done p q ok_b =>
        rw [htree] at hinv_fin
        have htree' : pqaTree b s 2 8 (.step (b % 2) 2 ((b % 2 + s) >>> 1) 1
            ((b % 2 + s) >>> 1) 0 1) = .done p q ok_b := htree
        rw [htree'] at hok
        cases ok_b with
        | false => exact Bool.noConfusion hok
        | true =>
          dsimp only [PQAInv, ↓reduceIte] at hinv_fin ⊢
          exact ⟨hinv_fin.2.2.2.1, hinv_fin.2.2.2.2⟩
    · have hb4' : 2 ≤ b % 4 := by omega
      have h1_ne2 : (1 : ℕ) ≠ 2 := by decide
      have hinv0 : PQAInv b s 1 (.step 0 1 s 1 s 0 1) := by
        dsimp only [PQAInv]
        simp only [h1_ne2, ↓reduceIte]
        refine ⟨1, true, Or.inl rfl, le_rfl, Nat.zero_le s, by omega,
          by simp, by simp, hs_ge1, le_rfl, by omega, by omega,
          by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring, ?_⟩
        intro M' N' hsol'
        rcases isPellFourSol_int_iff.mp hsol' with ⟨_, hN'1, hnorm'⟩
        obtain ⟨_, _, _, hN_even⟩ := pellFour_coords_in_lattice (qStop := 1) (P0 := 0)
          (pPrev := 1) (pCurr := s) (qPrev := 0) (qCurr := 1) (ε_sign := 1)
          (Or.inr ⟨rfl, hb4', rfl⟩) (by push_cast; ring) (Or.inl rfl) hnorm'
        dsimp at hN_even
        have h2dvd : (2 : ℤ) ≤ (N' : ℤ) := by omega
        simpa using h2dvd
      have hinv_fin := pqaTree_preserves hb hs_lo hs_hi (Or.inr ⟨rfl, hb4'⟩) 8 hinv0
      have hok1 : (match pqaTree b s 1 8 (.step 0 1 s 1 s 0 1) with
          | .done p q ok => ({ M := 2 * p, N := 2 * q, ok := ok } : MinPellRes)
          | .step _ _ _ _ p _ q => { M := 2 * p, N := 2 * q, ok := false }).ok = true := hok
      cases htree : pqaTree b s 1 8 (.step 0 1 s 1 s 0 1) with
      | step _ _ _ _ _ _ _ => rw [htree] at hok1; exact Bool.noConfusion hok1
      | done p q ok_b =>
        rw [htree] at hinv_fin hok1
        cases ok_b with
        | false => exact Bool.noConfusion hok1
        | true =>
          dsimp only [PQAInv] at hinv_fin ⊢
          simp only [h1_ne2, ↓reduceIte] at hinv_fin
          exact ⟨hinv_fin.2.2.2.1, hinv_fin.2.2.2.2⟩
  rcases hres with ⟨hsol_MN, hmin_N⟩
  have hsol_0 := Pell.isPellFourSol_minPellFour_of_not_isSquare hsq_nat
  have hM₀_le : Pell.minPellFourM b ≤ (pqaMinPellFour b s).M := Nat.sInf_le ⟨_, hsol_MN⟩
  have hN_le_N₀ : (pqaMinPellFour b s).N ≤ Pell.minPellFourN b := hmin_N _ _ hsol_0
  have hN₀_le_of_eq : (pqaMinPellFour b s).M = Pell.minPellFourM b →
      Pell.minPellFourN b ≤ (pqaMinPellFour b s).N := by
    intro heq
    rw [Pell.minPellFourN_def, ← heq]
    exact Nat.sInf_le hsol_MN
  rcases isPellFourSol_int_iff.mp hsol_MN with ⟨hM1, hN1, hMN_int⟩
  rcases isPellFourSol_int_iff.mp hsol_0 with ⟨hM₀1, hN₀1, h0_int⟩
  generalize (pqaMinPellFour b s).M = M at *
  generalize (pqaMinPellFour b s).N = N at *
  generalize Pell.minPellFourM b = M₀ at *
  generalize Pell.minPellFourN b = N₀ at *
  have hM_eq : M = M₀ := by
    by_contra hne
    have hM₀_lt : M₀ < M := by omega
    rcases lt_or_eq_of_le hN_le_N₀ with hN_lt | hN_eq
    · have hN_diff : (1 : ℤ) ≤ (N₀ : ℤ) - (N : ℤ) := by omega
      have hN_sum : (3 : ℤ) ≤ (N₀ : ℤ) + (N : ℤ) := by omega
      have hN_sq : (3 : ℤ) ≤ (N₀ : ℤ) ^ 2 - (N : ℤ) ^ 2 := by nlinarith only [hN_diff, hN_sum]
      have hM_diff : (1 : ℤ) ≤ (M : ℤ) - (M₀ : ℤ) := by omega
      have hM_sum : (3 : ℤ) ≤ (M : ℤ) + (M₀ : ℤ) := by omega
      have hM_sq : (3 : ℤ) ≤ (M : ℤ) ^ 2 - (M₀ : ℤ) ^ 2 := by nlinarith only [hM_diff, hM_sum]
      have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb
      rcases hMN_int with h1 | h1 <;> rcases h0_int with h0 | h0 <;>
        nlinarith only [h1, h0, hN_sq, hM_sq, hbZ]
    · rw [← hN_eq] at h0_int
      have hdiff8 : (M : ℤ) ^ 2 - (M₀ : ℤ) ^ 2 = 8 := by
        have hltZ : (M₀ : ℤ) < (M : ℤ) := by omega
        have hsqZ : (M₀ : ℤ) ^ 2 < (M : ℤ) ^ 2 := by
          nlinarith only [hltZ, show (1 : ℤ) ≤ M₀ by exact_mod_cast hM₀1]
        rcases hMN_int with h1 | h1 <;> rcases h0_int with h0 | h0 <;> omega
      have hprod8 : ((M : ℤ) - (M₀ : ℤ)) * ((M : ℤ) + (M₀ : ℤ)) = 8 := by linarith only [hdiff8]
      have hM_le4 : M ≤ 4 := by
        rcases (by omega : (M : ℤ) - (M₀ : ℤ) = 1 ∨ 2 ≤ (M : ℤ) - (M₀ : ℤ)) with hd1 | hd2
        · rw [hd1, one_mul] at hprod8; omega
        · have hs4 : (M : ℤ) + (M₀ : ℤ) ≤ 4 := by
            nlinarith only [hprod8, hd2, show (1 : ℤ) ≤ M₀ by exact_mod_cast hM₀1,
              show (1 : ℤ) ≤ M by exact_mod_cast hM1]
          omega
      have hM₀_le3 : M₀ ≤ 3 := by omega
      have h31 : M = 3 ∧ M₀ = 1 := by
        interval_cases M <;> interval_cases M₀ <;> omega
      have hb5 : b = 5 := by
        rw [h31.2] at h0_int
        push_cast at h0_int
        have hbN_nn : 0 ≤ (b : ℤ) * (N : ℤ) ^ 2 := by positivity
        have hbN : (b : ℤ) * (N : ℤ) ^ 2 = 5 := by
          rcases h0_int with h0 | h0 <;> linarith only [h0, hbN_nn]
        have hN_sq1 : (N : ℤ) ^ 2 ≤ 5 := by
          nlinarith only [hbN, show (2 : ℤ) ≤ b by exact_mod_cast hb]
        have hN_le2 : N ≤ 2 := by
          have : (N : ℤ) ≤ 2 := by nlinarith only [hN_sq1]
          exact_mod_cast this
        interval_cases N <;> omega
      simp [hb5, h31.1] at hnot53
  exact ⟨hM_eq, le_antisymm hN_le_N₀ (hN₀_le_of_eq hM_eq)⟩

end Papers.arxiv_2406_06191
