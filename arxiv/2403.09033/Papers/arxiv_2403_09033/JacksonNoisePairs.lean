module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.AbsApprox
public import Papers.arxiv_2403_09033.JacksonKernel
public import Papers.arxiv_2403_09033.PolynomialApprox
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jackson-Kernel Moment-Matching Pairs for Support Size, Entropy, and Small-`ε` `ℓ₁` Distance

This module instantiates the discrete Jackson kernel from `JacksonKernel.lean` to construct
moment-matching distribution pairs for support size (`supportSize_jackson_pair`), Shannon entropy
(`entropy_jackson_pair`), and the small-`ε` regime of `ℓ₁` distance (`l1_jackson_pair_regime1`).
-/

open scoped BigOperators
open Polynomial.Chebyshev

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 3: Support-size moment-matching pair -/

/-- Support-size moment-matching pair on `Fin (6 * d)` (`d ≥ 4`):
exact matching moments through degree `d`, mean `7 / 8`, values in `{0} ∪ [1, 9 d²]`, and
zero-probability gap `μ₋(6 d - 1) - μ₊(6 d - 1) ≥ 1 / 128`. -/
theorem supportSize_jackson_pair {d : ℕ} (hd : 4 ≤ d) :
    ∃ (μP μM v : Fin (6 * d) → ℝ),
      (∀ j, 0 ≤ μP j) ∧ (∑ j : Fin (6 * d), μP j = 1) ∧
      (∀ j, 0 ≤ μM j) ∧ (∑ j : Fin (6 * d), μM j = 1) ∧
      (∀ j, 0 ≤ v j ∧ v j ≤ 9 * (d : ℝ) ^ 2) ∧
      (∀ j, v j = 0 ∨ 1 ≤ v j) ∧
      (∑ j : Fin (6 * d), μP j * v j = 7 / 8) ∧
      (∑ j : Fin (6 * d), μM j * v j = 7 / 8) ∧
      (∀ r ≤ d, ∑ j : Fin (6 * d), μP j * v j ^ r = ∑ j : Fin (6 * d), μM j * v j ^ r) ∧
      (1 / 128 ≤
        (∑ j : Fin (6 * d), μP j * (if v j = 0 then (0 : ℝ) else 1)) -
        (∑ j : Fin (6 * d), μM j * (if v j = 0 then (0 : ℝ) else 1))) := by
  let θ₀ : ℝ := Real.pi / (3 * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hθ₀_pos : 0 < θ₀ := div_pos Real.pi_pos (by positivity)
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    dsimp only [θ₀]
    rw [div_lt_iff₀ (by positivity)]
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have h1mcos_lb : 2 / (9 * (d : ℝ) ^ 2) ≤ 1 - Real.cos θ₀ := by
    have hhalf : 1 - Real.cos θ₀ = 2 * (Real.sin (θ₀ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ₀ / 2)
      rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
      have hs := Real.sin_sq_add_cos_sq (θ₀ / 2)
      linarith
    rw [hhalf]
    have hsin : (2 / Real.pi) * (θ₀ / 2) ≤ Real.sin (θ₀ / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have hval : (2 / Real.pi) * (θ₀ / 2) = 1 / (3 * (d : ℝ)) := by
      dsimp only [θ₀]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hd_pos.ne']
    rw [hval] at hsin
    have hsq : (1 / (3 * (d : ℝ))) ^ 2 ≤ (Real.sin (θ₀ / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    have hsq_eq : (1 / (3 * (d : ℝ))) ^ 2 = 1 / (9 * (d : ℝ) ^ 2) := by ring
    have hmul_eq : 2 * (1 / (9 * (d : ℝ) ^ 2)) = 2 / (9 * (d : ℝ) ^ 2) := by ring
    linarith
  have h1mcos_pos : 0 < 1 - Real.cos θ₀ := lt_of_lt_of_le (by positivity) h1mcos_lb
  let v : Fin (6 * d) → ℝ := fun j => (1 - Real.cos (θ₀ + jacksonAngle d j)) / (1 - Real.cos θ₀)
  let jLast : Fin (6 * d) := ⟨6 * d - 1, by omega⟩
  have hv_last : v jLast = 0 := by
    have hang : θ₀ + jacksonAngle d jLast = 2 * Real.pi := by
      simp only [θ₀, jacksonAngle_eq, jLast]
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hd_pos.ne']; ring
    simp [v, hang, Real.cos_two_pi]
  have hv_bounds : ∀ j : Fin (6 * d), 0 ≤ v j ∧ v j ≤ 9 * (d : ℝ) ^ 2 := fun j => by
    constructor
    · exact div_nonneg (by linarith [Real.cos_le_one (θ₀ + jacksonAngle d j)]) h1mcos_pos.le
    · have hnum : 1 - Real.cos (θ₀ + jacksonAngle d j) ≤ 2 := by
        linarith [Real.neg_one_le_cos (θ₀ + jacksonAngle d j)]
      calc v j ≤ 2 / (1 - Real.cos θ₀) := div_le_div_of_nonneg_right hnum h1mcos_pos.le
        _ ≤ 2 / (2 / (9 * (d : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mcos_lb
        _ = 9 * (d : ℝ) ^ 2 := by field_simp [hd_pos.ne']
  have hv_dichot : ∀ j : Fin (6 * d), v j = 0 ∨ 1 ≤ v j := fun j => by
    by_cases hlast : j = jLast
    · left; rw [hlast, hv_last]
    · right
      have hj_lt : j.1 < 6 * d - 1 := by
        have hne : j.1 ≠ 6 * d - 1 := fun h => hlast (Fin.ext h)
        omega
      have hang_eq : θ₀ + jacksonAngle d j = ((j.1 + 1 : ℕ) : ℝ) * θ₀ := by
        simp only [θ₀, jacksonAngle_eq]; push_cast; ring
      have hang_lo : θ₀ ≤ θ₀ + jacksonAngle d j := by
        rw [hang_eq]
        have h1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1 + 1)
        nlinarith
      have hang_hi : θ₀ + jacksonAngle d j ≤ 2 * Real.pi - θ₀ := by
        rw [hang_eq]
        have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (6 * (d : ℝ) - 1) := by
          have : j.1 + 1 ≤ 6 * d - 1 := by omega
          have hreal : ((j.1 + 1 : ℕ) : ℝ) ≤ ((6 * d - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : 1 ≤
            6 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hreal
          exact hreal
        have h6 : (6 * (d : ℝ)) * θ₀ = 2 * Real.pi := by
          dsimp only [θ₀]; field_simp [hd_pos.ne']; ring
        nlinarith
      have hcos_le : Real.cos (θ₀ + jacksonAngle d j) ≤ Real.cos θ₀ := by
        by_cases hpi : θ₀ + jacksonAngle d j ≤ Real.pi
        · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
            ⟨by linarith, hpi⟩ hang_lo
        · rw [← Real.cos_two_pi_sub (θ₀ + jacksonAngle d j)]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
            ⟨by linarith, by linarith⟩ (by linarith)
      rw [one_le_div h1mcos_pos]
      linarith
  -- Compute `mean_v = ∑ j, jacksonMuP d j * v j` and bound `1 ≤ mean_v ≤ 8`.
  let mean_v : ℝ := ∑ j : Fin (6 * d), jacksonMuP d j * v j
  have hmean_eq : mean_v = (1 - jacksonCoeff d 1 * Real.cos θ₀) / (1 - Real.cos θ₀) := by
    simp only [mean_v, v, mul_div_assoc', ← Finset.sum_div, mul_sub, mul_one,
      Finset.sum_sub_distrib, sum_jacksonMuP hd, sum_jacksonMuP_cos_add hd θ₀]
  have hb1_le_one : jacksonCoeff d 1 ≤ 1 := by
    rw [jacksonCoeff_one (by omega), div_le_one (by positivity)]; linarith
  have hmean_ge_one : 1 ≤ mean_v := by
    rw [hmean_eq, one_le_div h1mcos_pos]
    have hcos_nn : 0 ≤ Real.cos θ₀ := by
      refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ?_⟩
      dsimp only [θ₀]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [Real.pi_pos]
    nlinarith
  have hmean_le_eight : mean_v ≤ 8 := by
    rw [hmean_eq, div_le_iff₀ h1mcos_pos]
    have h1mb1 : 1 - jacksonCoeff d 1 ≤ 3 / (2 * (d : ℝ) ^ 2) := by
      rw [jacksonCoeff_one (by omega)]
      have hden : (0 : ℝ) < 2 * (d : ℝ) ^ 2 + 1 := by positivity
      rw [show 1 - (2 * (d : ℝ) ^ 2 - 2) / (2 * (d : ℝ) ^ 2 + 1) =
          3 / (2 * (d : ℝ) ^ 2 + 1) by field_simp [hden.ne']; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hcos_le1 : Real.cos θ₀ ≤ 1 := Real.cos_le_one θ₀
    have h1m : 1 - jacksonCoeff d 1 * Real.cos θ₀ =
        (1 - jacksonCoeff d 1) + jacksonCoeff d 1 * (1 - Real.cos θ₀) := by ring
    have hnum_le : 1 - jacksonCoeff d 1 ≤ 7 * (1 - Real.cos θ₀) := by
      have h2 : 3 / (2 * (d : ℝ) ^ 2) ≤ 7 * (2 / (9 * (d : ℝ) ^ 2)) := by
        have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
        rw [div_le_iff₀ (by positivity)]
        field_simp [hd2.ne']; norm_num
      linarith
    nlinarith
  -- Lower bound on `-jacksonWeight d jLast ≥ 1 / 12`.
  have hw_last : 1 / 12 ≤ -jacksonWeight d jLast := by
    have hodd : (-1 : ℝ) ^ jLast.1 = -1 := by
      have hsub : jLast.1 = 2 * (3 * d - 1) + 1 := by dsimp only [jLast]; omega
      rw [hsub, pow_succ, pow_mul]; norm_num
    have hang_last : jacksonAngle d jLast = 2 * Real.pi - θ₀ := by
      simp only [jacksonAngle_eq, θ₀, jLast]
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hd_pos.ne']; ring
    have hfejer_ge : (d : ℝ) / 2 ≤ fejerKernel d (jacksonAngle d jLast) := by
      have heq : fejerKernel d (jacksonAngle d jLast) = fejerKernel d θ₀ := by
        rw [fejerKernel_eq, fejerKernel_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hang_last, mul_sub, show (a : ℝ) * (2 * Real.pi) = (a : ℤ) * (2 * Real.pi) by rfl,
          Real.cos_int_mul_two_pi_sub]
      rw [heq]
      have hterm_ge : ∀ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1),
          (1 / 2 : ℝ) * fejerCoeff d a ≤ fejerCoeff d a * Real.cos ((a : ℝ) * θ₀) := fun a ha => by
        rw [Finset.mem_Icc] at ha
        have hcos_ge : 1 / 2 ≤ Real.cos ((a : ℝ) * θ₀) := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_three]
          refine Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, ?_⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
          · have habs : |(a : ℝ)| ≤ (d : ℝ) := by
              rw [abs_le]
              constructor
              · exact_mod_cast (by omega : -(d : ℤ) ≤ a)
              · exact_mod_cast (by omega : a ≤ (d : ℤ))
            have : |(a : ℝ) * θ₀| ≤ Real.pi / 3 := by
              rw [abs_mul, abs_of_pos hθ₀_pos]
              dsimp only [θ₀]
              calc |(a : ℝ)| * (Real.pi / (3 * (d : ℝ)))
                  ≤ (d : ℝ) * (Real.pi / (3 * (d : ℝ))) :=
                    mul_le_mul_of_nonneg_right habs hθ₀_pos.le
                _ = Real.pi / 3 := by field_simp [hd_pos.ne']
            linarith [Real.pi_pos]
          · have habs : |(a : ℝ)| ≤ (d : ℝ) := by
              rw [abs_le]
              constructor
              · exact_mod_cast (by omega : -(d : ℤ) ≤ a)
              · exact_mod_cast (by omega : a ≤ (d : ℤ))
            rw [abs_mul, abs_of_pos hθ₀_pos]
            dsimp only [θ₀]
            calc |(a : ℝ)| * (Real.pi / (3 * (d : ℝ)))
                ≤ (d : ℝ) * (Real.pi / (3 * (d : ℝ))) :=
                  mul_le_mul_of_nonneg_right habs hθ₀_pos.le
              _ = Real.pi / 3 := by field_simp [hd_pos.ne']
        nlinarith [fejerCoeff_nonneg d a]
      calc (d : ℝ) / 2
          = (1 / 2 : ℝ) * fejerKernel d 0 := by rw [fejerKernel_zero (by omega)]; ring
        _ = ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), (1 / 2 : ℝ) * fejerCoeff d a := by
            rw [fejerKernel_eq]; simp [Finset.mul_sum]
        _ ≤ ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1),
              fejerCoeff d a * Real.cos ((a : ℝ) * θ₀) := Finset.sum_le_sum hterm_ge
        _ = fejerKernel d θ₀ := (fejerKernel_eq d θ₀).symm
    have hjk_ge : (d : ℝ) / 4 ≤ jacksonKernel d (jacksonAngle d jLast) := by
      rw [jacksonKernel_eq]
      have hc_pos : 0 < jacksonConst d := jacksonConst_pos (by omega)
      have hc_le : jacksonConst d ≤ (d : ℝ) := jacksonConst_le (by omega)
      rw [le_div_iff₀ hc_pos]
      nlinarith
    rw [jacksonWeight_eq, hodd]
    have h6d_pos : (0 : ℝ) < ((6 * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show -(2 * -1 * jacksonKernel d (jacksonAngle d jLast) / ((6 * d : ℕ) : ℝ)) =
        2 * jacksonKernel d (jacksonAngle d jLast) / (6 * (d : ℝ)) by push_cast; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Mix with point mass at `jLast` (where `v jLast = 0`) using `γ = 7 / (8 * mean_v)`.
  let γ : ℝ := 7 / (8 * mean_v)
  have hγ_pos : 0 < γ := div_pos (by norm_num) (by linarith)
  have hγ_le_one : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one (by linarith)]; linarith
  have hγ_ge : 7 / 64 ≤ γ := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  let μP : Fin (6 * d) → ℝ := fun j => (if j = jLast then 1 - γ else 0) + γ * jacksonMuP d j
  let μM : Fin (6 * d) → ℝ := fun j => (if j = jLast then 1 - γ else 0) + γ * jacksonMuM d j
  refine ⟨μP, μM, v, ?_, ?_, ?_, ?_, hv_bounds, hv_dichot, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [μP]; split_ifs
    · exact add_nonneg (by linarith) (mul_nonneg hγ_pos.le (jacksonMuP_nonneg d j))
    · exact add_nonneg le_rfl (mul_nonneg hγ_pos.le (jacksonMuP_nonneg d j))
  · simp only [μP, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, sum_jacksonMuP hd, mul_one]; ring
  · intro j; dsimp only [μM]; split_ifs
    · exact add_nonneg (by linarith) (mul_nonneg hγ_pos.le (jacksonMuM_nonneg d j))
    · exact add_nonneg le_rfl (mul_nonneg hγ_pos.le (jacksonMuM_nonneg d j))
  · simp only [μM, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, sum_jacksonMuM hd, mul_one]; ring
  · have h1 : ∑ j : Fin (6 * d), μP j * v j = γ * mean_v := by
      simp only [μP, mean_v, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hv_last, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum]
    rw [h1]; dsimp only [γ]; field_simp [show mean_v ≠ 0 by linarith]
  · have hdiff : ∑ j : Fin (6 * d), μP j * v j - ∑ j : Fin (6 * d), μM j * v j = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ j, μP j * v j - μM j * v j = γ * (jacksonWeight d j * v j) := fun j => by
        simp only [μP, μM]
        have := jacksonMuP_sub_jacksonMuM d j
        linear_combination v j * γ * this
      simp_rw [hpt, ← Finset.mul_sum]
      have h0 := sum_jacksonWeight_affine_pow_eq_zero hd θ₀
        (1 / (1 - Real.cos θ₀)) (-(1 / (1 - Real.cos θ₀))) (r := 1) (by omega)
      have hv_aff : ∀ j, v j = (1 / (1 - Real.cos θ₀) + -(1 / (1 - Real.cos θ₀)) *
          Real.cos (θ₀ + jacksonAngle d j)) ^ 1 := fun j => by simp only [v, pow_one]; ring
      simp_rw [hv_aff, h0, mul_zero]
    have h1 : ∑ j : Fin (6 * d), μP j * v j = 7 / 8 := by
      have h1' : ∑ j : Fin (6 * d), μP j * v j = γ * mean_v := by
        simp only [μP, mean_v, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hv_last, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum]
      rw [h1']; dsimp only [γ]; field_simp [show mean_v ≠ 0 by linarith]
    linarith
  · intro r hr
    suffices h : ∑ j : Fin (6 * d), μP j * v j ^ r - ∑ j : Fin (6 * d), μM j * v j ^ r = 0 by
      linarith
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j, μP j * v j ^ r - μM j * v j ^ r = γ * (jacksonWeight d j * v j ^ r) :=
      fun j => by
        simp only [μP, μM]
        have := jacksonMuP_sub_jacksonMuM d j
        linear_combination v j ^ r * γ * this
    simp_rw [hpt, ← Finset.mul_sum]
    have hv_aff : ∀ j, v j = 1 / (1 - Real.cos θ₀) + -(1 / (1 - Real.cos θ₀)) *
        Real.cos (θ₀ + jacksonAngle d j) := fun j => by simp only [v]; ring
    simp_rw [hv_aff]
    rw [sum_jacksonWeight_affine_pow_eq_zero hd θ₀ _ _ hr, mul_zero]
  · -- Support gap: `∑ (μP - μM) 1_{v ≠ 0} = -(μP jLast - μM jLast) ≥ (7/64)*(1/12) ≥ 1/128`.
    have hnonzero : ∀ j : Fin (6 * d), (if v j = 0 then (0 : ℝ) else 1) =
        1 - if j = jLast then (1 : ℝ) else 0 := fun j => by
      by_cases hj : j = jLast
      · subst hj; simp [hv_last]
      · have hv_ne : v j ≠ 0 := by
          rcases hv_dichot j with h0 | h1
          · exfalso
            have hj_lt : j.1 < 6 * d - 1 := by
              have hne : j.1 ≠ 6 * d - 1 := fun h => hj (Fin.ext h)
              omega
            have hcos_eq : Real.cos (θ₀ + jacksonAngle d j) = 1 := by
              have := (div_eq_zero_iff.mp h0).resolve_right h1mcos_pos.ne'
              linarith
            have hang_lo : θ₀ ≤ θ₀ + jacksonAngle d j := by
              have h1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1 + 1)
              have hang_eq : θ₀ + jacksonAngle d j = ((j.1 + 1 : ℕ) : ℝ) * θ₀ := by
                simp only [θ₀, jacksonAngle_eq]; push_cast; ring
              rw [hang_eq]; nlinarith
            have hang_hi : θ₀ + jacksonAngle d j ≤ 2 * Real.pi - θ₀ := by
              have hang_eq : θ₀ + jacksonAngle d j = ((j.1 + 1 : ℕ) : ℝ) * θ₀ := by
                simp only [θ₀, jacksonAngle_eq]; push_cast; ring
              rw [hang_eq]
              have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ 6 * (d : ℝ) - 1 := by
                have hreal : ((j.1 + 1 : ℕ) : ℝ) ≤ ((6 * d - 1 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : j.1 + 1 ≤ 6 * d - 1)
                rw [Nat.cast_sub (by omega : 1 ≤ 6 * d), Nat.cast_mul, Nat.cast_ofNat,
                  Nat.cast_one] at hreal
                exact hreal
              have h6 : (6 * (d : ℝ)) * θ₀ = 2 * Real.pi := by
                dsimp only [θ₀]; field_simp [hd_pos.ne']; ring
              nlinarith
            have hcos_lt : Real.cos (θ₀ + jacksonAngle d j) < 1 := by
              have hcos_le : Real.cos (θ₀ + jacksonAngle d j) ≤ Real.cos θ₀ := by
                by_cases hpi : θ₀ + jacksonAngle d j ≤ Real.pi
                · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
                    ⟨by linarith, hpi⟩ hang_lo
                · rw [← Real.cos_two_pi_sub (θ₀ + jacksonAngle d j)]
                  exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
                    ⟨by linarith, by linarith⟩ (by linarith)
              linarith
            linarith
          · linarith
        simp [hj, hv_ne]
    have hgap_eq :
        (∑ j : Fin (6 * d), μP j * (if v j = 0 then (0 : ℝ) else 1)) -
          (∑ j : Fin (6 * d), μM j * (if v j = 0 then (0 : ℝ) else 1)) =
        γ * (-jacksonWeight d jLast) := by
      rw [← Finset.sum_sub_distrib]
      have hdiff_j : ∀ j, μP j * (if v j = 0 then (0 : ℝ) else 1) -
          μM j * (if v j = 0 then (0 : ℝ) else 1) =
          γ * jacksonWeight d j -
            γ * jacksonWeight d j * (if j = jLast then (1 : ℝ) else 0) := fun j => by
        rw [← sub_mul, hnonzero j, mul_sub, mul_one]
        have hsub : μP j - μM j = γ * jacksonWeight d j := by
          simp only [μP, μM]
          linear_combination γ * jacksonMuP_sub_jacksonMuM d j
        rw [hsub]
      simp_rw [hdiff_j, Finset.sum_sub_distrib]
      have hsum_w : ∑ j : Fin (6 * d), γ * jacksonWeight d j = 0 := by
        rw [← Finset.mul_sum]
        have h0 := sum_jacksonWeight_cos_eq_zero hd (m := 0) (by omega)
        simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
        rw [h0, mul_zero]
      rw [hsum_w, zero_sub]
      have hite : ∑ j : Fin (6 * d), γ * jacksonWeight d j * (if j = jLast then (1 : ℝ) else 0) =
          γ * jacksonWeight d jLast := by
        simp [mul_ite]
      rw [hite]; ring
    rw [hgap_eq]
    nlinarith

/-! ### Part 4: Shannon-entropy moment-matching pair -/

/-- Shannon-entropy moment-matching pair on `Fin (6 * d)` (`d ≥ 4`):
exact matching moments through degree `d`, mean `1`, values in `[0, 2 d²]`, and
`∑ (μ₊ - μ₋) * (v * log v) ≥ 1 / 512`. -/
theorem entropy_jackson_pair {d : ℕ} (hd : 4 ≤ d) :
    ∃ (μP μM v : Fin (6 * d) → ℝ),
      (∀ j, 0 ≤ μP j) ∧ (∑ j : Fin (6 * d), μP j = 1) ∧
      (∀ j, 0 ≤ μM j) ∧ (∑ j : Fin (6 * d), μM j = 1) ∧
      (∀ j, 0 ≤ v j ∧ v j ≤ 2 * (d : ℝ) ^ 2) ∧
      (∑ j : Fin (6 * d), μP j * v j = 1) ∧
      (∑ j : Fin (6 * d), μM j * v j = 1) ∧
      (∀ r ≤ d, ∑ j : Fin (6 * d), μP j * v j ^ r = ∑ j : Fin (6 * d), μM j * v j ^ r) ∧
      (1 / 1024 ≤
        (∑ j : Fin (6 * d), μP j * (v j * Real.log (v j))) -
        (∑ j : Fin (6 * d), μM j * (v j * Real.log (v j)))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  let scale : ℝ := (2 * (d : ℝ) ^ 2 + 1) / 3
  have hscale_pos : 0 < scale := by positivity
  let x : Fin (6 * d) → ℝ := fun j => (1 - Real.cos (jacksonAngle d j)) / 2
  let v : Fin (6 * d) → ℝ := fun j => (2 * scale) * x j
  have hx_bounds : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j => by
    dsimp only [x]
    constructor <;> linarith [Real.neg_one_le_cos (jacksonAngle d j),
      Real.cos_le_one (jacksonAngle d j)]
  have hv_eq : ∀ j, v j = scale + (-scale) * Real.cos (0 + jacksonAngle d j) := fun j => by
    simp only [v, x, zero_add]; ring
  have hv_bounds : ∀ j, 0 ≤ v j ∧ v j ≤ 2 * (d : ℝ) ^ 2 := fun j => by
    constructor
    · exact mul_nonneg (by positivity) (hx_bounds j).1
    · calc v j ≤ 2 * scale * 1 := mul_le_mul_of_nonneg_left (hx_bounds j).2 (by positivity)
        _ = (4 * (d : ℝ) ^ 2 + 2) / 3 := by dsimp only [scale]; ring
        _ ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
  have hmeanP : ∑ j : Fin (6 * d), jacksonMuP d j * v j = 1 := by
    simp_rw [hv_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_jacksonMuP hd, one_mul]
    have h2 : ∑ j : Fin (6 * d), jacksonMuP d j * (-scale * Real.cos (0 + jacksonAngle d j)) =
        -scale * (jacksonCoeff d 1 * Real.cos 0) := by
      have hpt : ∀ j, jacksonMuP d j * (-scale * Real.cos (0 + jacksonAngle d j)) =
          -scale * (jacksonMuP d j * Real.cos (0 + jacksonAngle d j)) := fun j => by ring
      simp_rw [hpt, ← Finset.mul_sum, sum_jacksonMuP_cos_add hd 0]
    rw [h2, Real.cos_zero, mul_one, jacksonCoeff_one (by omega)]
    dsimp only [scale]
    have hden : 2 * (d : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hmom : ∀ r ≤ d,
      ∑ j : Fin (6 * d), jacksonMuP d j * v j ^ r = ∑ j : Fin (6 * d), jacksonMuM d j * v j ^ r :=
    fun r hr => by
      suffices h : ∑ j : Fin (6 * d), jacksonMuP d j * v j ^ r -
          ∑ j : Fin (6 * d), jacksonMuM d j * v j ^ r = 0 by linarith
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, jacksonMuP_sub_jacksonMuM, hv_eq]
      exact sum_jacksonWeight_affine_pow_eq_zero hd 0 scale (-scale) hr
  have hmeanM : ∑ j : Fin (6 * d), jacksonMuM d j * v j = 1 := by
    have h1 := hmom 1 (by omega)
    simp only [pow_one] at h1
    linarith
  refine ⟨jacksonMuP d, jacksonMuM d, v, jacksonMuP_nonneg d, sum_jacksonMuP hd,
    jacksonMuM_nonneg d, sum_jacksonMuM hd, hv_bounds, hmeanP, hmeanM, hmom, ?_⟩
  -- Express `∑ w_j (v_j log v_j) = (2 * scale) * ∑ w_j (x_j log x_j)`.
  have hlog_scale :
      (∑ j : Fin (6 * d), jacksonMuP d j * (v j * Real.log (v j))) -
        (∑ j : Fin (6 * d), jacksonMuM d j * (v j * Real.log (v j))) =
      (2 * scale) * ∑ j : Fin (6 * d), jacksonWeight d j * (x j * Real.log (x j)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, jacksonMuP_sub_jacksonMuM]
    have hpt : ∀ j : Fin (6 * d),
        jacksonWeight d j * (v j * Real.log (v j)) =
          (2 * scale) * (jacksonWeight d j * (x j * Real.log (x j))) +
            Real.log (2 * scale) * (jacksonWeight d j * v j) := fun j => by
      by_cases hx0 : x j = 0
      · simp [v, hx0]
      · have hxp : 0 < x j := lt_of_le_of_ne (hx_bounds j).1 (Ne.symm hx0)
        have hlog : Real.log (v j) = Real.log (2 * scale) + Real.log (x j) := by
          dsimp only [v]; exact Real.log_mul (by positivity) hxp.ne'
        rw [hlog]; dsimp only [v]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv_zero : ∑ j : Fin (6 * d), jacksonWeight d j * v j = 0 := by
      simp_rw [hv_eq]
      simpa using sum_jacksonWeight_affine_pow_eq_zero hd 0 scale (-scale) (r := 1) (by omega)
    rw [hv_zero, mul_zero, add_zero]
  rw [hlog_scale]
  -- Apply `abs_xLogX_sub_eval_le` at `L := 100 * d ^ 2` to avoid `tsum` entirely!
  let L : ℕ := 100 * d ^ 2
  have hL_ge : 3 * d + d / 2 ≤ L := by
    have h1 : 3 * d + d / 2 ≤ 4 * d := by omega
    have h2 : 4 * d ≤ 100 * d ^ 2 := by nlinarith
    dsimp only [L]; omega
  have happrox :
      |∑ j : Fin (6 * d), jacksonWeight d j * (x j * Real.log (x j)) -
        ∑ j : Fin (6 * d), jacksonWeight d j * (xLogXPoly L).eval (x j)| ≤
      1 / ((L : ℝ) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc |∑ j : Fin (6 * d), jacksonWeight d j * (x j * Real.log (x j) - (xLogXPoly L).eval (x j))|
        ≤ ∑ j : Fin (6 * d),
            |jacksonWeight d j * (x j * Real.log (x j) - (xLogXPoly L).eval (x j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (6 * d), |jacksonWeight d j| * (1 / (2 * (L : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_xLogX_sub_eval_le (by dsimp only [L]; nlinarith) (hx_bounds j).1 (hx_bounds j).2)
            (abs_nonneg _)
      _ = (∑ j : Fin (6 * d), |jacksonWeight d j|) * (1 / (2 * (L : ℝ) ^ 2)) := by
          rw [← Finset.sum_mul]
      _ = 2 * (1 / (2 * (L : ℝ) ^ 2)) := by rw [sum_abs_jacksonWeight hd]
      _ = 1 / ((L : ℝ) ^ 2) := by ring
  -- Evaluate `∑ j, w_j * (xLogXPoly L).eval (x j)` cleanly: EVERY term `m ∈ [2, L]` is `≥ 0`!
  have hpoly_sum :
      ∑ j : Fin (6 * d), jacksonWeight d j * (xLogXPoly L).eval (x j) =
        ∑ m ∈ Finset.Icc 2 L,
          (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) *
            ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
    have heval : ∀ j : Fin (6 * d),
        (xLogXPoly L).eval (x j) =
          (1 / 2 - Real.log 2) + (-(3 / 4 - Real.log 2)) * Real.cos (jacksonAngle d j) +
          ∑ m ∈ Finset.Icc 2 L,
            (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos ((m : ℝ) * jacksonAngle d j) :=
      fun j => xLogXPoly_eval_half_one_sub_cos L (jacksonAngle d j)
    simp_rw [heval, mul_add, Finset.sum_add_distrib]
    have h0 : ∑ j : Fin (6 * d), jacksonWeight d j * (1 / 2 - Real.log 2) = 0 := by
      rw [← Finset.sum_mul]
      have hw0 := sum_jacksonWeight_cos_eq_zero hd (m := 0) (by omega)
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hw0
      rw [hw0, zero_mul]
    have h1 : ∑ j : Fin (6 * d),
        jacksonWeight d j * (-(3 / 4 - Real.log 2) * Real.cos (jacksonAngle d j)) = 0 := by
      have hpt : ∀ j, jacksonWeight d j * (-(3 / 4 - Real.log 2) * Real.cos (jacksonAngle d j)) =
          -(3 / 4 - Real.log 2) * (jacksonWeight d j * Real.cos ((1 : ℤ) * jacksonAngle d j)) :=
        fun j => by simp; ring
      simp_rw [hpt, ← Finset.mul_sum, sum_jacksonWeight_cos_eq_zero hd (m := 1) (by omega),
        mul_zero]
    rw [h0, h1, zero_add, zero_add]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Lower bound the positive cosine sum by keeping `m ∈ [3 d, 3 d + d / 2]`.
  have hpoly_lb : 1 / (512 * (d : ℝ) ^ 2) ≤
      ∑ j : Fin (6 * d), jacksonWeight d j * (xLogXPoly L).eval (x j) := by
    rw [hpoly_sum]
    have hsub : Finset.Icc (3 * d) (3 * d + d / 2) ⊆ Finset.Icc 2 L := by
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    have hnonneg : ∀ m ∈ Finset.Icc 2 L,
        0 ≤ (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) *
          ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      have hden : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by nlinarith
      exact mul_nonneg (by positivity)
        (by simpa using sum_jacksonWeight_cos_nonneg hd (m : ℤ))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnonneg m hm)
    calc 1 / (512 * (d : ℝ) ^ 2)
        ≤ ((d / 2 + 1 : ℕ) : ℝ) * ((1 / (64 * (d : ℝ) ^ 3)) * (1 / 4)) := by
          have hnat : d ≤ 2 * (d / 2 + 1) := by omega
          have hreal : (d : ℝ) ≤ 2 * ((d / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos hd_pos 3
          have hstep : 1 / (512 * (d : ℝ) ^ 2) =
            (d : ℝ) / 2 * ((1 / (64 * (d : ℝ) ^ 3)) * (1 / 4)) := by
            field_simp [hd_pos.ne']; ring
          rw [hstep]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ∑ _m ∈ Finset.Icc (3 * d) (3 * d + d / 2), (1 / (64 * (d : ℝ) ^ 3)) * (1 / 4) := by
          rw [Finset.sum_const, Nat.card_Icc, show 3 * d + d / 2 + 1 - 3 * d = d / 2 + 1 by omega,
            nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Icc (3 * d) (3 * d + d / 2),
            (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) *
              ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          have hm_le : (m : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * d)
          have hden_pos : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by nlinarith
          have hm3 : (m : ℝ) ^ 3 ≤ (4 * (d : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by linarith) hm_le 3
          have hden_le : (m : ℝ) * ((m : ℝ) ^ 2 - 1) ≤ 64 * (d : ℝ) ^ 3 := by
            have h43 : (4 * (d : ℝ)) ^ 3 = 64 * (d : ℝ) ^ 3 := by ring
            nlinarith
          have hinv : 1 / (64 * (d : ℝ) ^ 3) ≤ 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
          exact mul_le_mul hinv (sum_jacksonWeight_cos_ge_quarter hd hm.1 hm.2)
            (by norm_num) (by positivity)
  have herr_small : 1 / ((L : ℝ) ^ 2) ≤ 1 / (1024 * (d : ℝ) ^ 2) := by
    have hL_real : (L : ℝ) = 100 * (d : ℝ) ^ 2 := by dsimp only [L]; push_cast; ring
    rw [hL_real, div_le_div_iff₀ (by positivity) (by positivity)]
    have hd2_ge : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hsq : (100 * (d : ℝ) ^ 2) ^ 2 = 10000 * ((d : ℝ) ^ 2) ^ 2 := by ring
    nlinarith [sq_pos_of_pos hd_pos]
  have hsum_lb : 1 / (1024 * (d : ℝ) ^ 2) ≤
      ∑ j : Fin (6 * d), jacksonWeight d j * (x j * Real.log (x j)) := by
    have hlb := (abs_le.mp happrox).1
    have hhalf : 1 / (512 * (d : ℝ) ^ 2) - 1 / (1024 * (d : ℝ) ^ 2) = 1 / (1024 * (d : ℝ) ^ 2) := by
      ring
    linarith
  have h2scale_ge : (4 / 3 : ℝ) * (d : ℝ) ^ 2 ≤ 2 * scale := by
    dsimp only [scale]; linarith
  calc (1 / 1024 : ℝ)
      ≤ ((4 / 3 : ℝ) * (d : ℝ) ^ 2) * (1 / (1024 * (d : ℝ) ^ 2)) := by
        have hd2 : (d : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hd_pos).ne'
        rw [show ((4 / 3 : ℝ) * (d : ℝ) ^ 2) * (1 / (1024 * (d : ℝ) ^ 2)) = 1 / 768 by
          field_simp [hd2]; ring]
        norm_num
    _ ≤ (2 * scale) * ∑ j : Fin (6 * d), jacksonWeight d j * (x j * Real.log (x j)) :=
        mul_le_mul h2scale_ge hsum_lb (by positivity) (by positivity)

/-! ### Part 5: `ℓ₁`-distance moment-matching pairs (Regimes 1 and 2) -/

/-- `ℓ₁`-distance moment-matching pair (Regime 1: small `ε`, `0 < ε ≤ 1 / (4096 * d)` with `d` even,
`d ≥ 4`): exact moments `0..d`, mean `1`, values in `[1/2, 3/2]` with `|v_j - 1| ≤ 2048 * ε * d`,
and `E_{μ₋}[|v - 1|] - E_{μ₊}[|v - 1|] ≥ 4 * ε`. -/
theorem l1_jackson_pair_regime1 {d : ℕ} (hd : 4 ≤ d) (heven : Even d) {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / (4096 * (d : ℝ))) :
    ∃ (μP μM v : Fin (6 * d) → ℝ),
      (∀ j, 0 ≤ μP j) ∧ (∑ j : Fin (6 * d), μP j = 1) ∧
      (∀ j, 0 ≤ μM j) ∧ (∑ j : Fin (6 * d), μM j = 1) ∧
      (∀ j, 1 / 2 ≤ v j ∧ v j ≤ 3 / 2 ∧ |v j - 1| ≤ 2048 * ε * (d : ℝ)) ∧
      (∑ j : Fin (6 * d), μP j * v j = 1) ∧
      (∑ j : Fin (6 * d), μM j * v j = 1) ∧
      (∀ r ≤ d, ∑ j : Fin (6 * d), μP j * v j ^ r = ∑ j : Fin (6 * d), μM j * v j ^ r) ∧
      (4 * ε ≤
        (∑ j : Fin (6 * d), μM j * |v j - 1|) - (∑ j : Fin (6 * d), μP j * |v j - 1|)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 2048 * ε * (d : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp only [α]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4096 * (d : ℝ))).mp hε_hi
    linarith
  let v : Fin (6 * d) → ℝ := fun j => 1 + (-α) * Real.cos (Real.pi / 2 + jacksonAngle d j)
  have hv_sin : ∀ j, v j - 1 = α * Real.sin (jacksonAngle d j) := fun j => by
    simp only [v]
    rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
    ring
  have hv_bounds : ∀ j, 1 / 2 ≤ v j ∧ v j ≤ 3 / 2 ∧ |v j - 1| ≤ α := fun j => by
    have habs : |v j - 1| ≤ α := by
      rw [hv_sin j, abs_mul, abs_of_pos hα_pos]
      exact mul_le_of_le_one_right hα_pos.le (Real.abs_sin_le_one _)
    have h1 := abs_le.mp habs
    exact ⟨by linarith, by linarith, habs⟩
  have hmeanP : ∑ j : Fin (6 * d), jacksonMuP d j * v j = 1 := by
    simp_rw [v, mul_add, mul_one, Finset.sum_add_distrib, sum_jacksonMuP hd]
    have h2 : ∑ j : Fin (6 * d),
        jacksonMuP d j * (-α * Real.cos (Real.pi / 2 + jacksonAngle d j)) =
        -α * (jacksonCoeff d 1 * Real.cos (Real.pi / 2)) := by
      have hpt : ∀ j, jacksonMuP d j * (-α * Real.cos (Real.pi / 2 + jacksonAngle d j)) =
          -α * (jacksonMuP d j * Real.cos (Real.pi / 2 + jacksonAngle d j)) := fun j => by ring
      simp_rw [hpt, ← Finset.mul_sum, sum_jacksonMuP_cos_add hd (Real.pi / 2)]
    rw [h2, Real.cos_pi_div_two, mul_zero, mul_zero, add_zero]
  have hmom : ∀ r ≤ d,
      ∑ j : Fin (6 * d), jacksonMuP d j * v j ^ r = ∑ j : Fin (6 * d), jacksonMuM d j * v j ^ r :=
    fun r hr => by
      suffices h : ∑ j : Fin (6 * d), jacksonMuP d j * v j ^ r -
          ∑ j : Fin (6 * d), jacksonMuM d j * v j ^ r = 0 by linarith
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, jacksonMuP_sub_jacksonMuM]
      exact sum_jacksonWeight_affine_pow_eq_zero hd (Real.pi / 2) 1 (-α) hr
  have hmeanM : ∑ j : Fin (6 * d), jacksonMuM d j * v j = 1 := by
    have h1 := hmom 1 (by omega)
    simp only [pow_one] at h1; linarith
  refine ⟨jacksonMuP d, jacksonMuM d, v, jacksonMuP_nonneg d, sum_jacksonMuP hd,
    jacksonMuM_nonneg d, sum_jacksonMuM hd, hv_bounds, hmeanP, hmeanM, hmom, ?_⟩
  have hgap_eq :
      (∑ j : Fin (6 * d), jacksonMuM d j * |v j - 1|) -
        (∑ j : Fin (6 * d), jacksonMuP d j * |v j - 1|) =
      α * (∑ j : Fin (6 * d), jacksonWeight d j * (-|Real.sin (jacksonAngle d j)|)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv_sin j, abs_mul, abs_of_pos hα_pos]
    have hsub := jacksonMuP_sub_jacksonMuM d j
    linear_combination -α * |Real.sin (jacksonAngle d j)| * hsub
  rw [hgap_eq]
  -- Use `abs_abs_sin_sub_absSinSeries_le` at `L := 1000 * d`!
  let L : ℕ := 1000 * d
  have happrox :
      |∑ j : Fin (6 * d), jacksonWeight d j * (-|Real.sin (jacksonAngle d j)|) -
        ∑ j : Fin (6 * d), jacksonWeight d j * (-absSinSeries L (jacksonAngle d j))| ≤
      4 / (Real.pi * (2 * (L : ℝ) + 1)) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin (6 * d),
        jacksonWeight d j * (-|Real.sin (jacksonAngle d j)|) -
          jacksonWeight d j * (-absSinSeries L (jacksonAngle d j)) =
        -(jacksonWeight d j * (|Real.sin (jacksonAngle d j)| -
          absSinSeries L (jacksonAngle d j))) := fun j => by ring
    simp_rw [hpt, Finset.sum_neg_distrib, abs_neg]
    calc |∑ j : Fin (6 * d), jacksonWeight d j *
            (|Real.sin (jacksonAngle d j)| - absSinSeries L (jacksonAngle d j))|
        ≤ ∑ j : Fin (6 * d), |jacksonWeight d j| * (2 / (Real.pi * (2 * (L : ℝ) + 1))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_abs_sin_sub_absSinSeries_le L _) (abs_nonneg _)
      _ = 2 * (2 / (Real.pi * (2 * (L : ℝ) + 1))) := by
          rw [← Finset.sum_mul, sum_abs_jacksonWeight hd]
      _ = 4 / (Real.pi * (2 * (L : ℝ) + 1)) := by ring
  have hseries_eq :
      ∑ j : Fin (6 * d), jacksonWeight d j * (-absSinSeries L (jacksonAngle d j)) =
        (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 L,
          (1 / (4 * (m : ℝ) ^ 2 - 1)) *
            ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((2 * m : ℕ) * jacksonAngle d j) := by
    have hpt : ∀ j,
        jacksonWeight d j * (-absSinSeries L (jacksonAngle d j)) =
          jacksonWeight d j * (-(2 / Real.pi)) +
          (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 L,
            (1 / (4 * (m : ℝ) ^ 2 - 1)) *
              (jacksonWeight d j * Real.cos ((2 * m : ℕ) * jacksonAngle d j)) := fun j => by
      rw [absSinSeries_eq, Finset.mul_sum, Finset.mul_sum]
      have : ∀ m : ℕ, (4 / Real.pi) * ((1 / (4 * (m : ℝ) ^ 2 - 1)) *
            (jacksonWeight d j * Real.cos ((2 * m : ℕ) * jacksonAngle d j))) =
          jacksonWeight d j * ((4 / Real.pi) *
            (Real.cos (2 * (m : ℝ) * jacksonAngle d j) / (4 * (m : ℝ) ^ 2 - 1))) := fun m => by
        push_cast; ring
      simp_rw [this, ← Finset.mul_sum]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hw0 := sum_jacksonWeight_cos_eq_zero hd (m := 0) (by omega)
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hw0
    rw [hw0, zero_mul, zero_add, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
  obtain ⟨h, rfl⟩ := heven
  have hh : 2 ≤ h := by omega
  -- Keep `m ∈ [3 * h, 3 * h + h / 2]`, so `2 * m ∈ [6 * h, 6 * h + h] = [3 * d, 3 * d + d / 2]`.
  have hseries_lb : 1 / (256 * ((h + h : ℕ) : ℝ)) ≤
      ∑ j : Fin (6 * (h + h)),
        jacksonWeight (h + h) j * (-absSinSeries L (jacksonAngle (h + h) j)) := by
    rw [hseries_eq]
    have hsub : Finset.Icc (3 * h) (3 * h + h / 2) ⊆ Finset.Icc 1 L := by
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; dsimp only [L]; omega
    have hnn : ∀ m ∈ Finset.Icc 1 L,
        0 ≤ (1 / (4 * (m : ℝ) ^ 2 - 1)) *
          ∑ j : Fin (6 * (h + h)), jacksonWeight (h + h) j *
            Real.cos ((2 * m : ℕ) * jacksonAngle (h + h) j) := fun m hm => by
      rw [Finset.mem_Icc] at hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
      exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith))
        (by simpa using sum_jacksonWeight_cos_nonneg (d := h + h) (by omega) ((2 * m : ℕ) : ℤ))
    have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm
    have hslice_lb :
        ((h / 2 + 1 : ℕ) : ℝ) * ((1 / (16 * ((h + h : ℕ) : ℝ) ^ 2)) * (1 / 4)) ≤
          ∑ m ∈ Finset.Icc (3 * h) (3 * h + h / 2),
            (1 / (4 * (m : ℝ) ^ 2 - 1)) *
              ∑ j : Fin (6 * (h + h)), jacksonWeight (h + h) j *
                Real.cos ((2 * m : ℕ) * jacksonAngle (h + h) j) := by
      calc ((h / 2 + 1 : ℕ) : ℝ) * ((1 / (16 * ((h + h : ℕ) : ℝ) ^ 2)) * (1 / 4))
          = ∑ _m ∈ Finset.Icc (3 * h) (3 * h + h / 2),
              (1 / (16 * ((h + h : ℕ) : ℝ) ^ 2)) * (1 / 4) := by
            rw [Finset.sum_const, Nat.card_Icc, show 3 * h + h / 2 + 1 - 3 * h = h / 2 + 1 by omega,
              nsmul_eq_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_Icc] at hm
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
            have h2m_le : (2 * (m : ℝ)) ≤ 4 * ((h + h : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * m ≤ 4 * (h + h))
            have hden_pos : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
            have hden_le : 4 * (m : ℝ) ^ 2 - 1 ≤ 16 * ((h + h : ℕ) : ℝ) ^ 2 := by nlinarith
            have hinv : 1 / (16 * ((h + h : ℕ) : ℝ) ^ 2) ≤ 1 / (4 * (m : ℝ) ^ 2 - 1) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
            exact mul_le_mul hinv
              (sum_jacksonWeight_cos_ge_quarter (d := h + h) (by omega) (by omega) (by omega))
              (by norm_num) (by positivity)
    have h4pi : (1 : ℝ) ≤ 4 / Real.pi := by
      rw [one_le_div Real.pi_pos]; exact Real.pi_lt_four.le
    have hcard_ge : ((h + h : ℕ) : ℝ) / 4 ≤ ((h / 2 + 1 : ℕ) : ℝ) := by
      have hnat : h + h ≤ 4 * (h / 2 + 1) := by omega
      have hreal : ((h + h : ℕ) : ℝ) ≤ 4 * ((h / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hprod_lb : 1 / (256 * ((h + h : ℕ) : ℝ)) ≤
        (4 / Real.pi) * (((h / 2 + 1 : ℕ) : ℝ) *
          ((1 / (16 * ((h + h : ℕ) : ℝ) ^ 2)) * (1 / 4))) := by
      have hdne : ((h + h : ℕ) : ℝ) ≠ 0 := hd_pos.ne'
      have h1 : 1 / (256 * ((h + h : ℕ) : ℝ)) =
          1 * ((((h + h : ℕ) : ℝ) / 4) * ((1 / (16 * ((h + h : ℕ) : ℝ) ^ 2)) * (1 / 4))) := by
        field_simp [hdne]; ring
      rw [h1]
      exact mul_le_mul h4pi
        (mul_le_mul_of_nonneg_right hcard_ge (by positivity))
        (by positivity) (by positivity)
    exact hprod_lb.trans (mul_le_mul_of_nonneg_left (hslice_lb.trans hge) (by positivity))
  have herr_small : 4 / (Real.pi * (2 * (L : ℝ) + 1)) ≤ 1 / (512 * ((h + h : ℕ) : ℝ)) := by
    have hL_real : (L : ℝ) = 1000 * ((h + h : ℕ) : ℝ) := by dsimp only [L]; push_cast; ring
    rw [hL_real, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [hd_pos]
  have hnet : 1 / (512 * ((h + h : ℕ) : ℝ)) ≤
      ∑ j : Fin (6 * (h + h)), jacksonWeight (h + h) j * (-|Real.sin (jacksonAngle (h +
        h) j)|) := by
    have hhalf : 1 / (256 * ((h + h : ℕ) : ℝ)) - 1 / (512 * ((h + h : ℕ) : ℝ)) =
        1 / (512 * ((h + h : ℕ) : ℝ)) := by ring
    linarith [(abs_le.mp happrox).1]
  have hdne : ((h + h : ℕ) : ℝ) ≠ 0 := hd_pos.ne'
  calc 4 * ε = α * (1 / (512 * ((h + h : ℕ) : ℝ))) := by
        dsimp only [α]; field_simp [hdne]; ring
    _ ≤ α * ∑ j : Fin (6 * (h + h)),
          jacksonWeight (h + h) j * (-|Real.sin (jacksonAngle (h + h) j)|) :=
        mul_le_mul_of_nonneg_left hnet hα_pos.le


end

end Papers.arxiv_2403_09033
