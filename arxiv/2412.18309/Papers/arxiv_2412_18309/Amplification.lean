module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_18309.BlockEncoding
public import Papers.arxiv_2412_18309.QSP
public import Papers.arxiv_2412_18309.QSVT

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2412_18309.ErfApprox

/-!
# Uniform Singular Value Amplification (GSLW19 Theorem 30)

This module proves Lemma `lemma: amp_amp` (`main.tex:810-826`, Gilyén–Su–Low–Wiebe 2019 Theorem 30)
and its diagonal-preserving specialization for block encodings under standard Lean axioms.

## Main definitions
- `svThresholdProj`: singular value threshold projector `Π_{≤ τ}` for an SVD basis.

## Main results
- `lemma_amp_amp`: uniform singular value amplification (`main.tex:810-826`, GSLW19 Theorem 30).
- `l2_opNorm_diagonal_le`: operator-norm bound for a diagonal matrix.
- `blockEncoding_amplify_diagonal`: 1-ancilla diagonal-preserving amplification of a real diagonal
  block encoding, preserving exact real diagonality across iterations.
-/

namespace Papers.arxiv_2412_18309

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix Polynomial

public section

section LinearApproximationPolynomial

/-- Existence of an odd real polynomial of degree `O((γ / δ) log(γ / ε))` bounded by `1` on
`[-1, 1]` and approximating `γ x` to relative error `ε` on `(0, (1 - δ) / γ]`
(Gilyén et al. 2019 Lemma 14 / Corollary 16 / Theorem 30). -/
theorem exists_odd_poly_approx_linear {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (d : ℕ) (P : Polynomial ℝ),
      Odd d ∧
      (d : ℝ) ≤ 64 * (γ / δ) * Real.log (16 * γ / ε) + 5 ∧
      P.natDegree ≤ d ∧
      HasParity d P ∧
      (∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) ∧
      P.eval 0 = 0 ∧
      (∀ x : ℝ, 0 < x → x ≤ (1 - δ) / γ → |P.eval x / (γ * x) - 1| ≤ ε) := by
  have hγ0 : 0 < γ := by linarith
  have hlog8_gt1 : 1 < Real.log (8 * γ / ε) := by
    have h1 : Real.exp 1 < 8 * γ / ε := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h8 : (16 : ℝ) < 8 * γ / ε := by
        rw [lt_div_iff₀ hε0]; nlinarith
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (8 * γ / ε) := Real.log_lt_log (Real.exp_pos 1) h1
  have hlog16_ge : Real.log (8 * γ / ε) ≤ Real.log (16 * γ / ε) :=
    Real.log_le_log (by positivity) (by
      rw [div_le_div_iff_of_pos_right hε0]; linarith)
  have hlog16_gt1 : 1 < Real.log (16 * γ / ε) := lt_of_lt_of_le hlog8_gt1 hlog16_ge
  set L : ℝ := Real.log (16 * γ / ε)
  set L8 : ℝ := Real.log (8 * γ / ε)
  set k : ℝ := (2 * γ / δ) * Real.sqrt L8
  have hk_pos : 0 < k := mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
  set D : ℕ := Nat.ceil (4 * k * Real.sqrt L + 2 * L + 4 * k)
  have hD_ge : 4 * k * Real.sqrt L + 2 * L + 4 * k ≤ (D : ℝ) := Nat.le_ceil _
  have hDk : 4 * k ≤ (D : ℝ) := by
    have h1 : 0 ≤ 4 * k * Real.sqrt L := by positivity
    have h2 : 0 ≤ 2 * L := by linarith
    linarith
  have hD_le : (D : ℝ) ≤ 18 * (γ / δ) * L + 1 := by
    have hceil : (D : ℝ) < 4 * k * Real.sqrt L + 2 * L + 4 * k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsqrt_le : Real.sqrt L8 ≤ Real.sqrt L := Real.sqrt_le_sqrt hlog16_ge
    have hsqrt_L_le : Real.sqrt L ≤ L := by
      have : Real.sqrt L ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hk_sqrt : 4 * k * Real.sqrt L ≤ 8 * (γ / δ) * L := by
      calc
        4 * k * Real.sqrt L
          = 8 * (γ / δ) * (Real.sqrt L8 * Real.sqrt L) := by simp only [k]; ring
        _ ≤ 8 * (γ / δ) * (Real.sqrt L * Real.sqrt L) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)) (by positivity)
        _ = 8 * (γ / δ) * L := by rw [Real.mul_self_sqrt (by linarith)]
    have hk4 : 4 * k ≤ 8 * (γ / δ) * L := by
      calc
        4 * k = 8 * (γ / δ) * Real.sqrt L8 := by simp only [k]; ring
        _ ≤ 8 * (γ / δ) * Real.sqrt L :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ 8 * (γ / δ) * L :=
            mul_le_mul_of_nonneg_left hsqrt_L_le (by positivity)
    have h2L : 2 * L ≤ 2 * (γ / δ) * L := by
      have hgd : 1 ≤ γ / δ := by rw [one_le_div hδ0]; linarith
      nlinarith
    linarith
  -- Choose Chernoff parameter `t = min 1 (D / (4 k²))` so `2 exp(2 k² t² - t D) ≤ ε / (8 γ)`.
  set t : ℝ := min 1 ((D : ℝ) / (4 * k ^ 2))
  have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hchernoff : 2 * Real.exp (2 * k ^ 2 * t ^ 2 - t * (D : ℝ)) ≤ ε / (8 * γ) := by
    have hexp_le : 2 * k ^ 2 * t ^ 2 - t * (D : ℝ) ≤ -L := by
      by_cases hcase : (D : ℝ) / (4 * k ^ 2) ≤ 1
      · have ht_eq : t = (D : ℝ) / (4 * k ^ 2) := min_eq_right hcase
        rw [ht_eq]
        have hval : 2 * k ^ 2 * ((D : ℝ) / (4 * k ^ 2)) ^ 2 -
            ((D : ℝ) / (4 * k ^ 2)) * (D : ℝ) = -((D : ℝ) ^ 2 / (8 * k ^ 2)) := by
          field_simp [hk_pos.ne']; ring
        rw [hval, neg_le_neg_iff]
        have hD_sq : 16 * k ^ 2 * L ≤ (D : ℝ) ^ 2 := by
          have h1 : 4 * k * Real.sqrt L ≤ (D : ℝ) := by
            have : 0 ≤ 2 * L + 4 * k := by linarith
            linarith
          have hnonneg : 0 ≤ 4 * k * Real.sqrt L := by positivity
          have h2 : (4 * k * Real.sqrt L) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
          have h3 : (4 * k * Real.sqrt L) ^ 2 = 16 * k ^ 2 * L := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
          linarith
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k ^ 2)]
        nlinarith
      · push Not at hcase
        have ht_eq : t = 1 := min_eq_left hcase.le
        rw [ht_eq]
        have h4k2 : 4 * k ^ 2 < (D : ℝ) := (one_lt_div (by positivity)).mp hcase
        have h2L : 2 * L ≤ (D : ℝ) := by
          have : 0 ≤ 4 * k * Real.sqrt L + 4 * k := by positivity
          linarith
        linarith
    calc
      2 * Real.exp (2 * k ^ 2 * t ^ 2 - t * (D : ℝ))
        ≤ 2 * Real.exp (-L) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = 2 * (16 * γ / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / (8 * γ) := by field_simp [hγ0.ne', hε0.ne']; ring
  have herf_approx : ∀ y : ℝ, |y| ≤ 2 →
      |(erfApproxPoly k D).eval y - errFn (k * y)| ≤ ε / (8 * γ) := fun y hy ↦
    (abs_erfApproxPoly_sub_errFn_le hk_pos hDk ht0 ht1 hy).trans hchernoff
  -- Build the even window `Q₀(x) = (E_D(x + c) - E_D(x - c)) / 2` and odd `P(x) = γ x Q₀(x) / s`.
  set c : ℝ := (1 - δ / 2) / γ
  have hc0 : 0 < c := div_pos (by linarith) hγ0
  have hc1 : c < 1 := by rw [div_lt_one hγ0]; linarith
  set s_norm : ℝ := 1 + ε / (4 * γ)
  have hs_pos : 0 < s_norm := by positivity
  have hs_gt1 : 1 < s_norm := by
    have : 0 < ε / (4 * γ) := by positivity
    linarith
  let E : Polynomial ℝ := erfApproxPoly k D
  let Q₀ : Polynomial ℝ := C (2 : ℝ)⁻¹ * (E.comp (X + C c) - E.comp (X - C c))
  let P : Polynomial ℝ := C (γ / s_norm) * X * Q₀
  have hQ₀_eval : ∀ x : ℝ, Q₀.eval x = (E.eval (x + c) - E.eval (x - c)) / 2 := by
    intro x
    simp only [Q₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    ring
  have hP_eval : ∀ x : ℝ, P.eval x = (γ / s_norm) * x * Q₀.eval x := by
    intro x
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hQ₀_even : ∀ x : ℝ, Q₀.eval (-x) = Q₀.eval x := by
    intro x
    rw [hQ₀_eval, hQ₀_eval]
    have h1 : E.eval (-x + c) = -E.eval (x - c) := by
      have := erfApproxPoly_eval_neg k D (x - c)
      convert this using 2; ring
    have h2 : E.eval (-x - c) = -E.eval (x + c) := by
      have := erfApproxPoly_eval_neg k D (x + c)
      convert this using 2; ring
    rw [h1, h2]; ring
  have hP_odd : ∀ x : ℝ, P.eval (-x) = -P.eval x := by
    intro x
    rw [hP_eval, hP_eval, hQ₀_even]; ring
  have hQ₀_deg : Q₀.natDegree ≤ 2 * D + 1 := by
    dsimp only [Q₀]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_comp_le).trans ?_
      have hlin : (X + C c).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul (natDegree_erfApproxPoly_le k D) hlin).trans (by omega)
    · refine (Polynomial.natDegree_comp_le).trans ?_
      have hlin : (X - C c).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul (natDegree_erfApproxPoly_le k D) hlin).trans (by omega)
  have hP_deg2 : P.natDegree ≤ 2 * D + 2 := by
    dsimp only [P]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (C (γ / s_norm) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (add_le_add h1 hQ₀_deg).trans (by omega)
  have ⟨hP_par, hP_deg⟩ := odd_poly_hasParity_and_natDegree hP_deg2 hP_odd
  -- Exact error-function window `R(x) = (errFn(k(x+c)) - errFn(k(x-c))) / 2`.
  let R : ℝ → ℝ := fun x ↦ (errFn (k * (x + c)) - errFn (k * (x - c))) / 2
  have hQ₀_R : ∀ x : ℝ, |x| ≤ 1 → |Q₀.eval x - R x| ≤ ε / (8 * γ) := by
    intro x hx
    rw [hQ₀_eval]
    dsimp only [R]
    have hx_le := abs_le.mp hx
    have hpc : |x + c| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmc : |x - c| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 := herf_approx (x + c) hpc
    have h2 := herf_approx (x - c) hmc
    have heq : (E.eval (x + c) - E.eval (x - c)) / 2 -
        (errFn (k * (x + c)) - errFn (k * (x - c))) / 2 =
        ((E.eval (x + c) - errFn (k * (x + c))) - (E.eval (x - c) - errFn (k * (x - c)))) / 2 := by
      ring
    rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    calc
      |(E.eval (x + c) - errFn (k * (x + c))) - (E.eval (x - c) - errFn (k * (x - c)))| / 2
        ≤ (|E.eval (x + c) - errFn (k * (x + c))| + |E.eval (x - c) - errFn (k * (x - c))|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ ≤ (ε / (8 * γ) + ε / (8 * γ)) / 2 :=
          div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
      _ = ε / (8 * γ) := by ring
  have hR_bdd : ∀ x : ℝ, |R x| ≤ 1 := by
    intro x
    dsimp only [R]
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have h1 := abs_errFn_le_one (k * (x + c))
    have h2 := abs_errFn_le_one (k * (x - c))
    calc
      |errFn (k * (x + c)) - errFn (k * (x - c))| / 2
        ≤ (|errFn (k * (x + c))| + |errFn (k * (x - c))|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ ≤ (1 + 1) / 2 := div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
      _ = 1 := by norm_num
  have htail_val : Real.exp (-(k * (δ / (2 * γ))) ^ 2) = ε / (8 * γ) := by
    have harg : k * (δ / (2 * γ)) = Real.sqrt L8 := by
      simp only [k]; field_simp [hγ0.ne', hδ0.ne']
    rw [harg, Real.sq_sqrt (by linarith), Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hγ0.ne', hε0.ne']
  have hε16 : ε / (8 * γ) = 2 * (ε / (16 * γ)) := by ring
  have hε8 : ε / (4 * γ) = 2 * (ε / (8 * γ)) := by ring
  have hε4 : ε / (2 * γ) = 2 * (ε / (4 * γ)) := by ring
  have hε316 : 3 * ε / (16 * γ) = ε / (16 * γ) + ε / (8 * γ) := by ring
  refine ⟨2 * D + 1, P, ⟨D, by ring⟩, ?_, hP_deg, hP_par, ?_, ?_, ?_⟩
  · have hcast : ((2 * D + 1 : ℕ) : ℝ) = 2 * (D : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hpos_term : 0 ≤ (γ / δ) * L := by positivity
    linarith
  · intro x hx
    rw [hP_eval]
    by_cases hxγ : |x| ≤ 1 / γ
    · have hγx : |γ * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos hγ0]
        calc γ * |x| ≤ γ * (1 / γ) := mul_le_mul_of_nonneg_left hxγ hγ0.le
          _ = 1 := mul_one_div_cancel hγ0.ne'
      have hQ_le : |Q₀.eval x| ≤ s_norm := by
        have h1 := hQ₀_R x hx
        have h2 := hR_bdd x
        have htri : |Q₀.eval x| ≤ |R x| + |Q₀.eval x - R x| := by
          have := abs_add_le (R x) (Q₀.eval x - R x)
          simpa using this
        have hε_step : ε / (8 * γ) ≤ ε / (4 * γ) := by
          apply div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
        linarith
      calc
        |(γ / s_norm) * x * Q₀.eval x|
          = |γ * x| * (|Q₀.eval x| / s_norm) := by
              rw [show (γ / s_norm) * x * Q₀.eval x = (γ * x) * (Q₀.eval x / s_norm) by ring]
              rw [abs_mul, abs_div, abs_of_pos hs_pos]
        _ ≤ 1 * 1 := mul_le_mul hγx ((div_le_one hs_pos).mpr hQ_le) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · push Not at hxγ
      have hR_small : |R x| ≤ ε / (16 * γ) := by
        have hR_even : R (-x) = R x := by
          dsimp only [R]
          have h1 : k * (-x + c) = -(k * (x - c)) := by ring
          have h2 : k * (-x - c) = -(k * (x + c)) := by ring
          rw [h1, h2, errFn_neg, errFn_neg]; ring
        suffices hpos_case : ∀ z : ℝ, 1 / γ < z → |R z| ≤ ε / (16 * γ) by
          rcases le_total 0 x with hx0 | hx0
          · exact hpos_case x (by rwa [abs_of_nonneg hx0] at hxγ)
          · rw [← hR_even]
            exact hpos_case (-x) (by rwa [abs_of_nonpos hx0] at hxγ)
        intro z hz
        have hzm : δ / (2 * γ) ≤ z - c := by
          have : 1 / γ - c = δ / (2 * γ) := by simp only [c]; ring
          linarith
        have hzp : δ / (2 * γ) ≤ z + c := by linarith
        have hkm : k * (δ / (2 * γ)) ≤ k * (z - c) :=
          mul_le_mul_of_nonneg_left hzm hk_pos.le
        have hkp : k * (δ / (2 * γ)) ≤ k * (z + c) :=
          mul_le_mul_of_nonneg_left hzp hk_pos.le
        have hu0 : 0 ≤ k * (δ / (2 * γ)) := by positivity
        have hm_ge : 1 - ε / (8 * γ) ≤ errFn (k * (z - c)) := by
          have h1 := one_sub_errFn_le_exp_neg_sq hu0
          rw [htail_val] at h1
          have h2 := errFn_mono hkm
          linarith
        have hm_le : errFn (k * (z - c)) ≤ 1 := errFn_le_one_of_nonneg (hu0.trans hkm)
        have hp_ge : 1 - ε / (8 * γ) ≤ errFn (k * (z + c)) := by
          have h1 := one_sub_errFn_le_exp_neg_sq hu0
          rw [htail_val] at h1
          have h2 := errFn_mono hkp
          linarith
        have hp_le : errFn (k * (z + c)) ≤ 1 := errFn_le_one_of_nonneg (hu0.trans hkp)
        dsimp only [R]
        rw [abs_le]
        constructor <;> linarith
      have hQ_small : |Q₀.eval x| ≤ 3 * ε / (16 * γ) := by
        have h1 := hQ₀_R x hx
        have htri : |Q₀.eval x| ≤ |R x| + |Q₀.eval x - R x| := by
          have := abs_add_le (R x) (Q₀.eval x - R x)
          simpa using this
        linarith
      have hγxQ : |γ * x * Q₀.eval x| ≤ 3 * ε / 16 := by
        rw [abs_mul, abs_mul, abs_of_pos hγ0]
        calc
          γ * |x| * |Q₀.eval x|
            ≤ γ * 1 * (3 * ε / (16 * γ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx hγ0.le) hQ_small (abs_nonneg _)
                (mul_nonneg hγ0.le zero_le_one)
          _ = 3 * ε / 16 := by field_simp [hγ0.ne']
      calc
        |(γ / s_norm) * x * Q₀.eval x|
          = |γ * x * Q₀.eval x| / s_norm := by
              rw [show (γ / s_norm) * x * Q₀.eval x = (γ * x * Q₀.eval x) / s_norm by ring]
              rw [abs_div, abs_of_pos hs_pos]
        _ ≤ (3 * ε / 16) / 1 := div_le_div₀ (by positivity) hγxQ zero_lt_one hs_gt1.le
        _ ≤ 1 := by linarith
  · rw [hP_eval]; ring
  · intro x hx0 hx_le
    have hx1 : |x| ≤ 1 := by
      rw [abs_of_pos hx0]
      have : (1 - δ) / γ ≤ 1 := by rw [div_le_one hγ0]; linarith
      linarith
    have hγx_ne : γ * x ≠ 0 := (mul_pos hγ0 hx0).ne'
    have hratio : P.eval x / (γ * x) = Q₀.eval x / s_norm := by
      rw [hP_eval]
      field_simp [hγx_ne, hs_pos.ne']
    rw [hratio]
    have hxp : δ / (2 * γ) ≤ x + c := by
      have hc_ge : δ / (2 * γ) ≤ c := by
        simp only [c]
        rw [div_le_div_iff₀ (by positivity) hγ0]
        nlinarith
      linarith
    have hxm : δ / (2 * γ) ≤ c - x := by
      have : c - (1 - δ) / γ = δ / (2 * γ) := by simp only [c]; ring
      linarith
    have hu0 : 0 ≤ k * (δ / (2 * γ)) := by positivity
    have h1 : 1 - ε / (8 * γ) ≤ errFn (k * (x + c)) := by
      have ht := one_sub_errFn_le_exp_neg_sq hu0
      rw [htail_val] at ht
      have hm := errFn_mono (mul_le_mul_of_nonneg_left hxp hk_pos.le)
      linarith
    have h2 : 1 - ε / (8 * γ) ≤ errFn (k * (c - x)) := by
      have ht := one_sub_errFn_le_exp_neg_sq hu0
      rw [htail_val] at ht
      have hm := errFn_mono (mul_le_mul_of_nonneg_left hxm hk_pos.le)
      linarith
    have hR_ge : 1 - ε / (8 * γ) ≤ R x := by
      dsimp only [R]
      have hneg : errFn (k * (x - c)) = -errFn (k * (c - x)) := by
        rw [show k * (x - c) = -(k * (c - x)) by ring, errFn_neg]
      rw [hneg]
      linarith
    have hR_le : R x ≤ 1 := (abs_le.mp (hR_bdd x)).2
    have hQR := abs_le.mp (hQ₀_R x hx1)
    have hQ_ge : 1 - ε / (4 * γ) ≤ Q₀.eval x := by linarith
    have hQ_le : Q₀.eval x ≤ s_norm := by
      have : ε / (8 * γ) ≤ ε / (4 * γ) :=
        div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
      linarith
    have hsub_le : s_norm - Q₀.eval x ≤ ε / (2 * γ) := by
      dsimp only [s_norm]; linarith
    have hsub_nonneg : 0 ≤ s_norm - Q₀.eval x := by linarith
    have hdiv_eq : Q₀.eval x / s_norm - 1 = -((s_norm - Q₀.eval x) / s_norm) := by
      field_simp [hs_pos.ne']; ring
    rw [hdiv_eq, abs_neg, abs_of_nonneg (div_nonneg hsub_nonneg hs_pos.le)]
    calc
      (s_norm - Q₀.eval x) / s_norm
        ≤ (ε / (2 * γ)) / 1 := div_le_div₀ (by positivity) hsub_le zero_lt_one hs_gt1.le
      _ = ε / (2 * γ) := div_one _
      _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        exact le_mul_of_one_le_right hε0.le (by linarith)


end LinearApproximationPolynomial

section UniformSingularValueAmplification

variable {ι κ : Type*}

/-- Singular value threshold projector `Π_{≤ τ} := ∑_{i : ς_i ≤ τ} |v_i⟩⟨v_i|`
(`main.tex:824`, GSLW19 Definition 24). -/
noncomputable def svThresholdProj [Fintype κ] (ς : κ → ℝ) (v : κ → ι → ℂ)
    (τ : ℝ) : Matrix ι ι ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ ς i ≤ τ), Matrix.vecMulVec (v i) (star (v i))

private theorem vecMulVec_mulVec [Fintype ι] (a b x : ι → ℂ) :
    Matrix.vecMulVec a (star b) *ᵥ x = (dotProduct (star b) x) • a := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private theorem svThresholdProj_mulVec [Fintype ι] [Fintype κ]
    (ς : κ → ℝ) (v : κ → ι → ℂ) (τ : ℝ) (x : ι → ℂ) :
    svThresholdProj ς v τ *ᵥ x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ς i ≤ τ), (dotProduct (star (v i)) x) • v i := by
  unfold svThresholdProj
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ vecMulVec_mulVec (v i) (v i) x

private theorem svThresholdProj_mulVec_basis [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ς : κ → ℝ) (v : κ → ι → ℂ) (τ : ℝ)
    (hv_orth : ∀ i j, dotProduct (star (v i)) (v j) = if i = j then 1 else 0) (j : κ) :
    svThresholdProj ς v τ *ᵥ v j = if ς j ≤ τ then v j else 0 := by
  rw [svThresholdProj_mulVec]
  by_cases hj : ς j ≤ τ
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hv_orth j j]
    · intro i _ hij
      simp [hv_orth i j, hij]
    · intro hmem
      exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := by
      intro h; subst h; exact hj (Finset.mem_filter.mp hi).2
    simp [hv_orth i j, hij]

private theorem svThresholdProj_mul_proj [Fintype ι] [Fintype κ]
    (ς : κ → ℝ) (w : κ → ι → ℂ) (τ : ℝ) {P : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hw_ran : ∀ i, P *ᵥ w i = w i) :
    svThresholdProj ς w τ * P = svThresholdProj ς w τ := by
  have h1 : ∀ i, Matrix.vecMulVec (w i) (star (w i)) * P =
      Matrix.vecMulVec (w i) (star (w i)) := by
    intro i
    have hrow : star (w i) ᵥ* P = star (w i) := by
      have h := congrArg star (hw_ran i)
      rw [Matrix.star_mulVec, hP.isHermitian.eq] at h
      exact h
    ext r c
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc
      ∑ k : ι, w i r * star (w i) k * P k c
        = w i r * ∑ k : ι, star (w i) k * P k c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = w i r * (star (w i) ᵥ* P) c := rfl
      _ = w i r * star (w i) c := by rw [hrow]
  unfold svThresholdProj
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ h1 i

/-- Lemma (`lemma: amp_amp`, `main.tex:810-826`, Gilyén et al. 2019 Theorem 30):
Uniform singular value amplification. Given a unitary `U` and orthogonal projectors `P₁, P₂` with
SVD `P₂ U P₁ = ∑ i, ς_i |w_i⟩⟨v_i|`, and parameters `γ > 1`, `δ, ε ∈ (0, 1/2)`, there exist an odd
query count `m ≤ 64 (γ / δ) log(16 γ / ε) + 5` and phase angles `(φ₀, Φ)` of length `m` such that
the single-ancilla real-part alternating phase modulation circuit `realAltPhaseMod U P₁ P₂ φ₀ Φ`
amplifies every singular value `ς_i ≤ (1 - δ) / γ` to `ς̃_i` satisfying
`|ς̃_i / (γ ς_i) - 1| ≤ ε` (and `ς̃_i = 0` when `ς_i = 0`). -/
theorem lemma_amp_amp [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂)
    {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ς : κ → ℝ) (v w : κ → ι → ℂ)
    (hς_nonneg : ∀ i, 0 ≤ ς i)
    (hv_orth : ∀ i j, dotProduct (star (v i)) (v j) = if i = j then 1 else 0)
    (hw_orth : ∀ i j, dotProduct (star (w i)) (w j) = if i = j then 1 else 0)
    (hv_ran : ∀ i, P₁ *ᵥ v i = v i)
    (hw_ran : ∀ i, P₂ *ᵥ w i = w i)
    (hsvd : P₂ * U * P₁ = ∑ i : κ, (ς i : ℂ) • Matrix.vecMulVec (w i) (star (v i))) :
    ∃ (φ₀ : ℝ) (Φ : List ℝ) (ς_tilde : κ → ℝ),
      Odd Φ.length ∧
      (Φ.length : ℝ) ≤ 64 * (γ / δ) * Real.log (16 * γ / ε) + 5 ∧
      svThresholdProj ς w ((1 - δ) / γ) *
          topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *
          svThresholdProj ς v ((1 - δ) / γ) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ς i ≤ (1 - δ) / γ),
          (ς_tilde i : ℂ) • Matrix.vecMulVec (w i) (star (v i)) ∧
      (∀ i, ς i = 0 → ς_tilde i = 0) ∧
      (∀ i, 0 < ς i → ς i ≤ (1 - δ) / γ → |ς_tilde i / (γ * ς i) - 1| ≤ ε) := by
  rcases exists_odd_poly_approx_linear hγ hδ0 hδ1 hε0 hε1 with
    ⟨d, P, hodd_d, hd_le, hdeg_P, hpar_P, hbdd_P, hP0, hP_approx⟩
  rcases exists_qsp_phases_real_R P hdeg_P hpar_P hbdd_P with ⟨φ₀, Φ, hlen, hΦ⟩
  refine ⟨φ₀, Φ, fun i ↦ P.eval (ς i), hlen ▸ hodd_d, hlen ▸ hd_le, ?_,
    fun i hi ↦ by dsimp only; rw [hi, hP0], fun i h0 hle ↦ hP_approx (ς i) h0 hle⟩
  set τ : ℝ := (1 - δ) / γ
  have hodd_mod : Φ.length % 2 ≠ 0 := by
    rw [hlen]
    rcases hodd_d with ⟨m, hm⟩
    omega
  -- Verify `P₂ *ᵥ (U *ᵥ v i) = ς_i • w i` and `P₁ *ᵥ (Uᴴ *ᵥ w i) = ς_i • v i` from the SVD.
  have hUv : ∀ i : κ, P₂ *ᵥ (U *ᵥ v i) = (ς i : ℂ) • w i := by
    intro i
    calc
      P₂ *ᵥ (U *ᵥ v i) = P₂ *ᵥ (U *ᵥ (P₁ *ᵥ v i)) := by rw [hv_ran i]
      _ = (P₂ * U * P₁) *ᵥ v i := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (∑ j : κ, (ς j : ℂ) • Matrix.vecMulVec (w j) (star (v j))) *ᵥ v i := by rw [hsvd]
      _ = ∑ j : κ, (ς j : ℂ) • (Matrix.vecMulVec (w j) (star (v j)) *ᵥ v i) := by
            rw [Matrix.sum_mulVec]
            exact Finset.sum_congr rfl fun j _ ↦ Matrix.smul_mulVec _ _ _
      _ = (ς i : ℂ) • w i := by
            rw [Finset.sum_eq_single i]
            · simp [vecMulVec_mulVec, hv_orth i i]
            · intro j _ hji
              simp [vecMulVec_mulVec, hv_orth j i, hji]
            · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hsvdH : P₁ * Uᴴ * P₂ = ∑ i : κ, (ς i : ℂ) • Matrix.vecMulVec (v i) (star (w i)) := by
    have h := congrArg Matrix.conjTranspose hsvd
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP₁.isHermitian.eq,
      hP₂.isHermitian.eq, ← Matrix.mul_assoc] at h
    rw [h, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    ext r c
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hUhw : ∀ i : κ, P₁ *ᵥ (Uᴴ *ᵥ w i) = (ς i : ℂ) • v i := by
    intro i
    calc
      P₁ *ᵥ (Uᴴ *ᵥ w i) = P₁ *ᵥ (Uᴴ *ᵥ (P₂ *ᵥ w i)) := by rw [hw_ran i]
      _ = (P₁ * Uᴴ * P₂) *ᵥ w i := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (∑ j : κ, (ς j : ℂ) • Matrix.vecMulVec (v j) (star (w j))) *ᵥ w i := by rw [hsvdH]
      _ = ∑ j : κ, (ς j : ℂ) • (Matrix.vecMulVec (v j) (star (w j)) *ᵥ w i) := by
            rw [Matrix.sum_mulVec]
            exact Finset.sum_congr rfl fun j _ ↦ Matrix.smul_mulVec _ _ _
      _ = (ς i : ℂ) • v i := by
            rw [Finset.sum_eq_single i]
            · simp [vecMulVec_mulVec, hw_orth i i]
            · intro j _ hji
              simp [vecMulVec_mulVec, hw_orth j i, hji]
            · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hς_le1 : ∀ i : κ, ς i ≤ τ → |ς i| ≤ 1 := by
    intro i hi
    rw [abs_of_nonneg (hς_nonneg i)]
    have hτ1 : τ ≤ 1 := by
      dsimp only [τ]; rw [div_le_one (by linarith)]; linarith
    exact hi.trans hτ1
  have hproj_left := svThresholdProj_mul_proj ς w τ hP₂ hw_ran
  -- Prove matrix equality by testing on arbitrary vectors `x : ι → ℂ`.
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, svThresholdProj_mulVec ς v τ x,
    Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hςi_le : ς i ≤ τ := (Finset.mem_filter.mp hi).2
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec, vecMulVec_mulVec]
  have hact := realAltPhaseMod_proj_action hU hP₁ hP₂ φ₀ Φ (hς_le1 i hςi_le)
    (hv_ran i) (hw_ran i) (hUv i) (hUhw i) (fun _ ↦ by rw [hv_orth i i, hw_orth i i])
  simp only [hodd_mod, ↓reduceIte, hΦ (ς i) (hς_le1 i hςi_le)] at hact
  have hstep : svThresholdProj ς w τ *ᵥ
      (topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *ᵥ v i) =
      ((P.eval (ς i) : ℝ) : ℂ) • w i := by
    calc
      svThresholdProj ς w τ *ᵥ (topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *ᵥ v i)
        = (svThresholdProj ς w τ * P₂) *ᵥ
            (topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *ᵥ v i) := by rw [hproj_left]
      _ = svThresholdProj ς w τ *ᵥ
            (P₂ *ᵥ (topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *ᵥ v i)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = svThresholdProj ς w τ *ᵥ (((P.eval (ς i) : ℝ) : ℂ) • w i) := by rw [hact]
      _ = ((P.eval (ς i) : ℝ) : ℂ) • (svThresholdProj ς w τ *ᵥ w i) := Matrix.mulVec_smul _ _ _
      _ = ((P.eval (ς i) : ℝ) : ℂ) • w i := by
            rw [svThresholdProj_mulVec_basis ς w τ hw_orth i]; simp [hςi_le]
  rw [hstep, smul_smul, smul_smul, mul_comm]

/-- Operator-norm bound for a complex diagonal matrix: `‖diag d‖ ≤ B` whenever `∀ i, ‖d i‖ ≤ B`. -/
theorem l2_opNorm_diagonal_le [Fintype ι] [DecidableEq ι] {d : ι → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i, ‖d i‖ ≤ B) :
    ‖Matrix.diagonal d‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)) v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)) v).ofLp i =
        d i * v.ofLp i := by
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    rw [hrow, norm_mul, mul_pow]
    have hdi : ‖d i‖ ^ 2 ≤ B ^ 2 := by nlinarith [hd i, norm_nonneg (d i)]
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  have h1 : 0 ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)) v‖ := norm_nonneg _
  have h2 : 0 ≤ B * ‖v‖ := mul_nonneg hB (norm_nonneg _)
  have hle : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)) v‖ ≤ B * ‖v‖ := by nlinarith
  exact hle

/-- Single-ancilla diagonal-preserving amplification of an exact real diagonal block encoding.
Given an exact block encoding `U` of `diag(x)` with `|x_i| ≤ (1 - δ) / γ`, produces a unitary
`U_amp` adding `1` ancilla qubit (`Bool`) that is simultaneously:
1. an **exact** block encoding of a real diagonal matrix `diag(y)` (preserving exact real
   diagonality for multi-step iterations), and
2. an `ε`-approximate block encoding of `diag(γ x)` with entrywise relative error
   `|y_i - γ x_i| ≤ ε γ |x_i| ≤ ε`. -/
theorem blockEncoding_amplify_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {x : ι → ℝ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : IsExactBlockEncoding z₀ (Matrix.diagonal fun i ↦ (x i : ℂ)) U)
    {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx : ∀ i, |x i| ≤ (1 - δ) / γ) :
    ∃ (y : ι → ℝ) (U_amp : Matrix ((Bool × α) × ι) ((Bool × α) × ι) ℂ),
      IsExactBlockEncoding (false, z₀) (Matrix.diagonal fun i ↦ (y i : ℂ)) U_amp ∧
      (∀ i, |y i - γ * x i| ≤ ε * γ * |x i|) ∧
      (∀ i, |y i - γ * x i| ≤ ε) ∧
      IsBlockEncoding (false, z₀) 1 ε (Matrix.diagonal fun i ↦ ((γ * x i : ℝ) : ℂ)) U_amp := by
  rcases exists_odd_poly_approx_linear hγ hδ0 hδ1 hε0 hε1 with
    ⟨d, P, hodd_d, _, hdeg_P, hpar_P, hbdd_P, hP0, hP_approx⟩
  rcases qsvt_diagonal_definite_parity_exact hU P hdeg_P hpar_P hbdd_P with ⟨U_amp, hU_amp⟩
  have hP_odd : ∀ t : ℝ, P.eval (-t) = -P.eval t := by
    intro t
    have hcomp : P.comp (-X) = -P := by
      ext k
      rw [coeff_comp_neg_X, Polynomial.coeff_neg]
      by_cases hk : P.coeff k = 0
      · simp [hk]
      · have hmod := (hasParity_iff d P).mp hpar_P k hk
        have hodd_k : Odd k := by
          rcases hodd_d with ⟨m, hm⟩
          exact Nat.odd_iff.mpr (by omega)
        rw [hodd_k.neg_one_pow]; ring
    have hev := congrArg (fun q : Polynomial ℝ ↦ q.eval t) hcomp
    simpa [Polynomial.eval_comp] using hev
  have hrel : ∀ i, |P.eval (x i) - γ * x i| ≤ ε * γ * |x i| := by
    intro i
    rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
    · have hp : 0 < -x i := neg_pos.mpr hneg
      have hle : -x i ≤ (1 - δ) / γ := by
        have := hx i; rwa [abs_of_neg hneg] at this
      have ha := hP_approx (-x i) hp hle
      have hγp : 0 < γ * (-x i) := mul_pos (by linarith) hp
      have hmul : |P.eval (-x i) - γ * (-x i)| ≤ ε * (γ * (-x i)) := by
        have h1 : |P.eval (-x i) / (γ * (-x i)) - 1| * (γ * (-x i)) ≤ ε * (γ * (-x i)) :=
          mul_le_mul_of_nonneg_right ha hγp.le
        have h2 : |P.eval (-x i) / (γ * (-x i)) - 1| * (γ * (-x i)) =
            |P.eval (-x i) - γ * (-x i)| := by
          calc
            |P.eval (-x i) / (γ * (-x i)) - 1| * (γ * (-x i))
              = |P.eval (-x i) / (γ * (-x i)) - 1| * |γ * (-x i)| := by rw [abs_of_pos hγp]
            _ = |(P.eval (-x i) / (γ * (-x i)) - 1) * (γ * (-x i))| := (abs_mul _ _).symm
            _ = |P.eval (-x i) - γ * (-x i)| := by
                  rw [sub_mul, div_mul_cancel₀ _ hγp.ne', one_mul]
        linarith
      rw [hP_odd (x i)] at hmul
      rw [abs_of_neg hneg]
      have heq : |P.eval (x i) - γ * x i| = |-P.eval (x i) - γ * (-x i)| := by
        rw [show -P.eval (x i) - γ * (-x i) = -(P.eval (x i) - γ * x i) by ring, abs_neg]
      rw [heq]; linarith
    · rw [hzero, hP0]; simp
    · have hle : x i ≤ (1 - δ) / γ := by
        have := hx i; rwa [abs_of_pos hpos] at this
      have ha := hP_approx (x i) hpos hle
      have hγp : 0 < γ * x i := mul_pos (by linarith) hpos
      have h1 : |P.eval (x i) / (γ * x i) - 1| * (γ * x i) ≤ ε * (γ * x i) :=
        mul_le_mul_of_nonneg_right ha hγp.le
      have h2 : |P.eval (x i) / (γ * x i) - 1| * (γ * x i) = |P.eval (x i) - γ * x i| := by
        calc
          |P.eval (x i) / (γ * x i) - 1| * (γ * x i)
            = |P.eval (x i) / (γ * x i) - 1| * |γ * x i| := by rw [abs_of_pos hγp]
          _ = |(P.eval (x i) / (γ * x i) - 1) * (γ * x i)| := (abs_mul _ _).symm
          _ = |P.eval (x i) - γ * x i| := by
                rw [sub_mul, div_mul_cancel₀ _ hγp.ne', one_mul]
      rw [abs_of_pos hpos]; linarith
  have habs : ∀ i, |P.eval (x i) - γ * x i| ≤ ε := by
    intro i
    have hγx : γ * |x i| ≤ 1 := by
      calc γ * |x i| ≤ γ * ((1 - δ) / γ) := mul_le_mul_of_nonneg_left (hx i) (by linarith)
        _ = 1 - δ := mul_div_cancel₀ _ (by linarith)
        _ ≤ 1 := by linarith
    calc
      |P.eval (x i) - γ * x i| ≤ ε * γ * |x i| := hrel i
      _ = ε * (γ * |x i|) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hγx hε0.le
      _ = ε := mul_one _
  refine ⟨fun i ↦ P.eval (x i), U_amp, hU_amp, hrel, habs, ?_⟩
  refine ⟨hU_amp.unitary, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  rw [hU_amp.block_eq]
  have hsub : Matrix.diagonal (fun i ↦ ((γ * x i : ℝ) : ℂ)) -
      Matrix.diagonal (fun i ↦ ((P.eval (x i) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i ↦ (((γ * x i - P.eval (x i) : ℝ) : ℂ))) := by
    ext r c; by_cases hrc : r = c <;> simp [hrc]
  rw [hsub]
  refine l2_opNorm_diagonal_le hε0.le fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact habs i

end UniformSingularValueAmplification

end

end Papers.arxiv_2412_18309

