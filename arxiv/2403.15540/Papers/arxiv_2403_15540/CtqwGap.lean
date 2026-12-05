module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_15540.BinomialMoments
public import Papers.arxiv_2403_15540.CtqwSpectrum

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic CTQW Root Trapping and Spectral Gap (`arXiv:2403.15540`)

This module formalizes Appendix A (Eqs. A10–A16) at the optimal CTQW parameter
`α*(n) = (1/2) S_1(n)`, proving:
- Exact secular trapping of `δ_+ = λ_0 - n` and `δ_- = n - λ_1` around
  `ξ = 2 / (√(2^n) √(S_2(n)))`, with quadratic shift cancellation yielding
  `Δ = α*(δ_+ + δ_-) = 2 α* ξ + O(2^{-n})` (Eq. A14) and `Δ = (2 / √(2^n))(1 + O(1/n))`
  (Eq. A16).

## Main definitions

- `ctqwXi`, `deltaPlus`, `deltaMinus`, `spectralGap`: leading root scale
  `ξ = 2 / (√(2^n) √S_2)`, root offsets `δ_±`, and spectral gap `Δ = α*(δ_+ + δ_-)`.
- `secRemPlus`, `secRemMinus`: shifted secular remainder sums for `δ_±`.

## Main results

- `abs_spectralGap_sub_two_alpha_xi_le`, `spectralGap_sub_main_isBigO`: Appendix A Eq. (A14).
- `spectralGap_asymptotic`: Appendix A Eq. (A16).
-/

public section

namespace Papers.arxiv_2403_15540

open Finset Filter Asymptotics

/-! ### Leading root scale `ξ`, offsets `δ_±`, and spectral gap `Δ` -/

/-- Leading root offset scale `ξ(n) = 2 / (√(2^n) √(S_2(n)))` (Appendix A, Eq. A13). -/
noncomputable def ctqwXi (n : ℕ) : ℝ :=
  2 / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (invMoment n 2))

/-- Upper root offset `δ_+(n) = λ_0(α*(n)) - n` (Appendix A). -/
noncomputable def deltaPlus (n : ℕ) : ℝ :=
  secularRoot n (alphaStar n) 0 - (n : ℝ)

/-- Lower root offset `δ_-(n) = n - λ_1(α*(n))` (Appendix A). -/
noncomputable def deltaMinus (n : ℕ) : ℝ :=
  (n : ℝ) - secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩

/-- Spectral gap `Δ(n) = α*(n) (λ_0 - λ_1) = α*(n) (δ_+ + δ_-)` (Appendix A, Eq. A14). -/
noncomputable def spectralGap (n : ℕ) : ℝ :=
  alphaStar n * (deltaPlus n + deltaMinus n)

/-- Formula for `ctqwXi`. -/
lemma ctqwXi_eq (n : ℕ) :
    ctqwXi n = 2 / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (invMoment n 2)) := by rfl

/-- Formula for `deltaPlus`. -/
lemma deltaPlus_eq (n : ℕ) : deltaPlus n = secularRoot n (alphaStar n) 0 - (n : ℝ) := by rfl

/-- Formula for `deltaMinus`. -/
lemma deltaMinus_eq (n : ℕ) :
    deltaMinus n = (n : ℝ) - secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩ := by rfl

/-- Formula for `spectralGap`. -/
lemma spectralGap_eq (n : ℕ) :
    spectralGap n = alphaStar n * (deltaPlus n + deltaMinus n) := by rfl

/-! ### Elementary growth helpers (`n^4 ≤ 2^n`, phase chord bound) -/

lemma pow_four_le_two_pow {n : ℕ} (hn : 16 ≤ n) : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := by
  have hnat : n ^ 4 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
        have hm2 : 16 ≤ m := hm
        have hstep : 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ m ^ 4 := by
          have h16 : 16 * m ^ 3 ≤ m ^ 4 := by
            have := Nat.mul_le_mul_right (m ^ 3) hm2
            simpa [pow_succ, mul_comm] using this
          have hm3 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          have hm1 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) m
          have h0 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
          omega
        have hexp : (m + 1) ^ 4 = m ^ 4 + (4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) := by ring
        omega
      calc
        (m + 1) ^ 4 ≤ 2 * m ^ 4 := h1
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by ring
  exact_mod_cast hnat

lemma sq_le_sqrt_two_pow {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ n) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := pow_four_le_two_pow hn
  linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]

lemma norm_exp_I_mul_sub_one_le (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ≤ |φ| := by
  have hsq : ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ^ 2 ≤ |φ| ^ 2 := by
    have hmul : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, zero_add]
    have htrig : (Real.cos φ - 1) * (Real.cos φ - 1) + Real.sin φ * Real.sin φ =
        4 * Real.sin (φ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul' (φ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        have heq : 2 * (φ / 2) = φ := by ring
        rw [heq] at h2
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (φ / 2)), ← sq_abs (φ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith [show 4 * (φ / 2) ^ 2 = φ ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-! ### Exact shifted secular identities for `δ_+` and `δ_-` -/

/-- Shifted upper secular remainder sum. -/
noncomputable def secRemPlus (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + δ))

/-- Shifted lower secular remainder sum. -/
noncomputable def secRemMinus (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) - δ))

/-- Formula for `secRemPlus`. -/
lemma secRemPlus_eq (n : ℕ) (δ : ℝ) :
    secRemPlus n δ =
      ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + δ)) := by rfl

/-- Formula for `secRemMinus`. -/
lemma secRemMinus_eq (n : ℕ) (δ : ℝ) :
    secRemMinus n δ =
      ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) - δ)) := by rfl

lemma sum_fin_split_zero {n : ℕ} (f : ℕ → ℝ) :
    (∑ k : Fin (n + 1), f k.val) = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Fin.sum_univ_eq_sum_range f (n + 1)]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]

private lemma secularFn_n_add_sub_alphaStar {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    secularFn n ((n : ℝ) + δ) - alphaStar n =
      binomProb n 0 / δ - δ * secRemPlus n δ := by
  rw [secularFn_eq, sum_fin_split_zero (fun k ↦ binomProb n k / (((n : ℝ) +
    δ) - ((n : ℝ) - 2 * (k : ℝ)))),
    alphaStar_eq, secRemPlus, Finset.mul_sum, Finset.mul_sum]
  have h0 : ((n : ℝ) + δ) - ((n : ℝ) - 2 * ((0 : ℕ) : ℝ)) = δ := by simp
  rw [h0]
  have htail :
      (∑ k ∈ Finset.Icc 1 n, binomProb n k / (((n : ℝ) + δ) - ((n : ℝ) - 2 * (k : ℝ)))) -
        (∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) * (binomProb n k / (k : ℝ))) =
      -(∑ k ∈ Finset.Icc 1 n, δ * (binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + δ)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : ((n : ℝ) + δ) - ((n : ℝ) - 2 * (k : ℝ)) = 2 * (k : ℝ) + δ := by ring
    rw [hden]
    have h2k : 2 * (k : ℝ) + δ ≠ 0 := by positivity
    field_simp [hkpos.ne', h2k]
    ring
  linarith

private lemma alphaStar_sub_secularFn_n_sub {n : ℕ} {δ : ℝ} (_ : 0 < δ) (hδ2 : δ < 2) :
    alphaStar n - secularFn n ((n : ℝ) - δ) =
      binomProb n 0 / δ - δ * secRemMinus n δ := by
  rw [secularFn_eq, sum_fin_split_zero (fun k ↦ binomProb n k / (((n : ℝ) - δ) - ((n : ℝ) -
    2 * (k : ℝ)))),
    alphaStar_eq, secRemMinus, Finset.mul_sum, Finset.mul_sum]
  have h0 : binomProb n 0 / (((n : ℝ) - δ) - ((n : ℝ) - 2 * ((0 : ℕ) : ℝ))) =
      -(binomProb n 0 / δ) := by
    have : ((n : ℝ) - δ) - ((n : ℝ) - 2 * ((0 : ℕ) : ℝ)) = -δ := by simp
    rw [this, div_neg]
  rw [h0]
  have htail :
      (∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) * (binomProb n k / (k : ℝ))) -
        (∑ k ∈ Finset.Icc 1 n, binomProb n k / (((n : ℝ) - δ) - ((n : ℝ) - 2 * (k : ℝ)))) =
      -(∑ k ∈ Finset.Icc 1 n, δ * (binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) - δ)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : ((n : ℝ) - δ) - ((n : ℝ) - 2 * (k : ℝ)) = 2 * (k : ℝ) - δ := by ring
    rw [hden]
    have h2k : 2 * (k : ℝ) - δ ≠ 0 := by linarith
    have hkpos : (k : ℝ) ≠ 0 := by linarith
    field_simp [hkpos, h2k]
    ring
  linarith

lemma deltaPlus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < deltaPlus n := by
  rw [deltaPlus_eq]
  linarith [secularRoot_zero_gt n (alphaStar_pos hn)]

lemma deltaMinus_mem {n : ℕ} (hn : 1 ≤ n) : 0 < deltaMinus n ∧ deltaMinus n < 2 := by
  rw [deltaMinus_eq]
  have hfin : (⟨min 1 n, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ := by
    ext; simp; omega
  rw [hfin]
  have hmem := secularRoot_succ_mem n (alphaStar_pos hn) ⟨0, by omega⟩
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, Nat.cast_one, mul_one] at hmem
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

lemma inv_sq_deltaPlus_eq {n : ℕ} (hn : 1 ≤ n) :
    binomProb n 0 / deltaPlus n ^ 2 = secRemPlus n (deltaPlus n) := by
  have hpos := deltaPlus_pos hn
  have hroot : secularFn n ((n : ℝ) + deltaPlus n) = alphaStar n := by
    have : (n : ℝ) + deltaPlus n = secularRoot n (alphaStar n) 0 := by rw [deltaPlus_eq]; ring
    rw [this]; exact secularFn_secularRoot n (alphaStar_pos hn) 0
  have hsub := secularFn_n_add_sub_alphaStar (n := n) hpos
  rw [hroot, sub_self] at hsub
  have h1 : binomProb n 0 / deltaPlus n = deltaPlus n * secRemPlus n (deltaPlus n) := by linarith
  have hne := hpos.ne'
  calc
    binomProb n 0 / deltaPlus n ^ 2 = (binomProb n 0 / deltaPlus n) / deltaPlus n := by
      field_simp [hne]
    _ = (deltaPlus n * secRemPlus n (deltaPlus n)) / deltaPlus n := by rw [h1]
    _ = secRemPlus n (deltaPlus n) := by field_simp [hne]

lemma inv_sq_deltaMinus_eq {n : ℕ} (hn : 1 ≤ n) :
    binomProb n 0 / deltaMinus n ^ 2 = secRemMinus n (deltaMinus n) := by
  rcases deltaMinus_mem hn with ⟨hpos, hlt2⟩
  have hroot : secularFn n ((n : ℝ) - deltaMinus n) = alphaStar n := by
    have : (n : ℝ) - deltaMinus n = secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩ := by
      rw [deltaMinus_eq]; ring
    rw [this]; exact secularFn_secularRoot n (alphaStar_pos hn) _
  have hsub := alphaStar_sub_secularFn_n_sub (n := n) hpos hlt2
  rw [hroot, sub_self] at hsub
  have h1 : binomProb n 0 / deltaMinus n = deltaMinus n * secRemMinus n (deltaMinus n) := by
    linarith
  have hne := hpos.ne'
  calc
    binomProb n 0 / deltaMinus n ^ 2 = (binomProb n 0 / deltaMinus n) / deltaMinus n := by
      field_simp [hne]
    _ = (deltaMinus n * secRemMinus n (deltaMinus n)) / deltaMinus n := by rw [h1]
    _ = secRemMinus n (deltaMinus n) := by field_simp [hne]

private lemma inv_sq_ctqwXi_eq {n : ℕ} (hn : 1 ≤ n) :
    binomProb n 0 / ctqwXi n ^ 2 = invMoment n 2 / 4 := by
  rw [ctqwXi_eq, binomProb_eq]
  simp only [Nat.choose_zero_right, Nat.cast_one]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn
  rw [div_pow, mul_pow, Real.sq_sqrt h2n.le, Real.sq_sqrt hS2.le]
  field_simp [h2n.ne', hS2.ne']
  ring

lemma ctqwXi_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ctqwXi n := by
  rw [ctqwXi_eq]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn
  positivity

lemma ctqwXi_le {n : ℕ} (hn : 16 ≤ n) :
    ctqwXi n ≤ 2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hS2lo : 2 / (n : ℝ) ^ 2 ≤ invMoment n 2 := by
    have hge := invMoment_two_ge hn1
    have hpow : (6 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcast : (16 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast this
      linarith
    have hdiv : 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    linarith [show 4 / (n : ℝ) ^ 2 - 2 / (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 2 by ring]
  have hsqrt_lo : 1 / (n : ℝ) ≤ Real.sqrt (invMoment n 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by ring
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  rw [ctqwXi_eq]
  have hden : Real.sqrt ((2 : ℝ) ^ n) * (1 / (n : ℝ)) ≤
      Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (invMoment n 2) :=
    mul_le_mul_of_nonneg_left hsqrt_lo (Real.sqrt_nonneg _)
  calc
    2 / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (invMoment n 2))
        ≤ 2 / (Real.sqrt ((2 : ℝ) ^ n) * (1 / (n : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
          field_simp [show (n : ℝ) ≠ 0 by linarith, (Real.sqrt_pos.mpr h2n).ne']

lemma ctqwXi_le_eighth {n : ℕ} (hn : 16 ≤ n) : ctqwXi n ≤ 1 / 8 := by
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq := sq_le_sqrt_two_pow hn
  calc
    ctqwXi n ≤ 2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := ctqwXi_le hn
    _ ≤ 2 * (n : ℝ) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = 2 / (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by linarith]
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-! ### Trapping `δ_+` and `δ_-` and proving quadratic gap cancellation (Appendix A) -/

lemma xi_lt_deltaPlus {n : ℕ} (hn : 1 ≤ n) : ctqwXi n < deltaPlus n := by
  have hdp := deltaPlus_pos hn
  have hxi := ctqwXi_pos hn
  have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
  have hrem_lt : secRemPlus n (deltaPlus n) < invMoment n 2 / 4 := by
    rw [secRemPlus, invMoment_eq, Finset.sum_div]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k hk ↦ ?_
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpk : 0 < binomProb n k := binomProb_pos (Finset.mem_Icc.mp hk).2
    have hden_lt : 4 * (k : ℝ) ^ 2 < 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) := by nlinarith
    have hdiv := div_lt_div_of_pos_left hpk (by positivity) hden_lt
    have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
    linarith
  rw [← inv_sq_deltaPlus_eq hn, ← inv_sq_ctqwXi_eq hn] at hrem_lt
  have hsq : ctqwXi n ^ 2 < deltaPlus n ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hdp) (sq_pos_of_pos hxi)] at hrem_lt
    nlinarith
  nlinarith

lemma deltaPlus_lt_two_xi {n : ℕ} (hn : 16 ≤ n) : deltaPlus n < 2 * ctqwXi n := by
  have hn1 : 1 ≤ n := by omega
  have hxi := ctqwXi_pos hn1
  have hxi8 := ctqwXi_le_eighth hn
  have hrem_ge : invMoment n 2 / 6 ≤ secRemPlus n (2 * ctqwXi n) := by
    rw [secRemPlus, invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 2 * (k : ℝ) * (2 * (k : ℝ) + 2 * ctqwXi n) ≤ 6 * (k : ℝ) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 2 / 6 = binomProb n k / (6 * (k : ℝ) ^ 2) := by ring
    linarith
  have hlt : secularFn n ((n : ℝ) + 2 * ctqwXi n) < alphaStar n := by
    have hsub := secularFn_n_add_sub_alphaStar (n := n) (show 0 < 2 * ctqwXi n by linarith)
    have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
    have hp : binomProb n 0 / (2 * ctqwXi n) ^ 2 = invMoment n 2 / 16 := by
      have h1 := inv_sq_ctqwXi_eq hn1
      have h2 : binomProb n 0 / (2 * ctqwXi n) ^ 2 = (binomProb n 0 / ctqwXi n ^ 2) / 4 := by ring
      linarith
    have hnum : binomProb n 0 / (2 * ctqwXi n) < (2 * ctqwXi n) * secRemPlus n (2 * ctqwXi n) := by
      have h1 : binomProb n 0 / (2 * ctqwXi n) =
          (2 * ctqwXi n) * (binomProb n 0 / (2 * ctqwXi n) ^ 2) := by
        field_simp [hxi.ne']
      rw [h1, hp]
      nlinarith
    linarith
  have hroot : secularFn n ((n : ℝ) + deltaPlus n) = alphaStar n := by
    have : (n : ℝ) + deltaPlus n = secularRoot n (alphaStar n) 0 := by rw [deltaPlus_eq]; ring
    rw [this]; exact secularFn_secularRoot n (alphaStar_pos hn1) 0
  by_contra hge
  push Not at hge
  have hmono : secularFn n ((n : ℝ) + deltaPlus n) ≤ secularFn n ((n : ℝ) + 2 * ctqwXi n) := by
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq]
    · exact ((secularFn_strictAntiOn_Ioi n)
        (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith [deltaPlus_pos hn1])) (by linarith)).le
  linarith

lemma deltaMinus_lt_xi {n : ℕ} (hn : 1 ≤ n) : deltaMinus n < ctqwXi n := by
  rcases deltaMinus_mem hn with ⟨hdm, hdm2⟩
  have hxi := ctqwXi_pos hn
  have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
  have hrem_gt : invMoment n 2 / 4 < secRemMinus n (deltaMinus n) := by
    rw [secRemMinus, invMoment_eq, Finset.sum_div]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpk : 0 < binomProb n k := binomProb_pos (Finset.mem_Icc.mp hk).2
    have hden_pos : 0 < 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) := by nlinarith
    have hden_lt : 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) < 4 * (k : ℝ) ^ 2 := by nlinarith
    have hdiv := div_lt_div_of_pos_left hpk hden_pos hden_lt
    have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
    linarith
  rw [← inv_sq_deltaMinus_eq hn, ← inv_sq_ctqwXi_eq hn] at hrem_gt
  have hsq : deltaMinus n ^ 2 < ctqwXi n ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hxi) (sq_pos_of_pos hdm)] at hrem_gt
    nlinarith
  nlinarith

private lemma half_xi_lt_deltaMinus {n : ℕ} (hn : 16 ≤ n) : ctqwXi n / 2 < deltaMinus n := by
  have hn1 : 1 ≤ n := by omega
  have hxi := ctqwXi_pos hn1
  have hxi8 := ctqwXi_le_eighth hn
  have hrem_le : secRemMinus n (ctqwXi n / 2) ≤ invMoment n 2 / 2 := by
    rw [secRemMinus, invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 2 * (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) - ctqwXi n / 2) := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 2 / 2 = binomProb n k / (2 * (k : ℝ) ^ 2) := by ring
    linarith
  have hlt : secularFn n ((n : ℝ) - ctqwXi n / 2) < alphaStar n := by
    have hsub := alphaStar_sub_secularFn_n_sub (n := n)
      (show 0 < ctqwXi n / 2 by linarith) (show ctqwXi n / 2 < 2 by linarith)
    have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
    have hp : binomProb n 0 / (ctqwXi n / 2) ^ 2 = invMoment n 2 := by
      have h1 := inv_sq_ctqwXi_eq hn1
      have h2 : binomProb n 0 / (ctqwXi n / 2) ^ 2 = 4 * (binomProb n 0 / ctqwXi n ^ 2) := by ring
      linarith
    have hnum : (ctqwXi n / 2) * secRemMinus n (ctqwXi n / 2) < binomProb n 0 / (ctqwXi n / 2) := by
      have h1 : binomProb n 0 / (ctqwXi n / 2) =
          (ctqwXi n / 2) * (binomProb n 0 / (ctqwXi n / 2) ^ 2) := by
        field_simp [hxi.ne']
      rw [h1, hp]
      nlinarith
    linarith
  have hroot : secularFn n ((n : ℝ) - deltaMinus n) = alphaStar n := by
    have : (n : ℝ) - deltaMinus n = secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩ := by
      rw [deltaMinus_eq]; ring
    rw [this]; exact secularFn_secularRoot n (alphaStar_pos hn1) _
  rcases deltaMinus_mem hn1 with ⟨hdm0, hdm2⟩
  by_contra hle
  push Not at hle
  have hmono : secularFn n ((n : ℝ) - ctqwXi n / 2) ≥ secularFn n ((n : ℝ) - deltaMinus n) := by
    rcases eq_or_lt_of_le hle with heq | hlt'
    · rw [heq]
    · have hanti := secularFn_strictAntiOn_Ioo n ⟨0, by omega⟩
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, Nat.cast_one, mul_one] at hanti
      exact (hanti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).le
  linarith

lemma secRemPlus_err_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ (invMoment n 3 / 8) * δ - (invMoment n 2 / 4 - secRemPlus n δ) ∧
      (invMoment n 3 / 8) * δ - (invMoment n 2 / 4 - secRemPlus n δ) ≤
        (invMoment n 3 / 16) * δ ^ 2 := by
  -- Note: `S_2/4 - secRemPlus δ = (S_3/8) δ - R_+` with `0 ≤ R_+ ≤ (S_3/16) δ^2`.
  have hR_eq :
      (invMoment n 3 / 8) * δ - (invMoment n 2 / 4 - secRemPlus n δ) =
        ∑ k ∈ Finset.Icc 1 n,
          binomProb n k * δ ^ 2 / (8 * (k : ℝ) ^ 3 * (2 * (k : ℝ) + δ)) := by
    rw [invMoment_eq, invMoment_eq, secRemPlus, Finset.sum_div, Finset.sum_div, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2k : 2 * (k : ℝ) + δ ≠ 0 := by positivity
    field_simp [hkpos.ne', h2k]
    ring
  have hR_nn : 0 ≤ (invMoment n 3 / 8) * δ - (invMoment n 2 / 4 - secRemPlus n δ) := by
    rw [hR_eq]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact div_nonneg (mul_nonneg (binomProb_nonneg n k) (sq_nonneg δ)) (by positivity)
  have hR_le :
      (invMoment n 3 / 8) * δ - (invMoment n 2 / 4 - secRemPlus n δ) ≤
        (invMoment n 3 / 16) * δ ^ 2 := by
    rw [hR_eq, invMoment_eq, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 16 * (k : ℝ) ^ 3 ≤ 8 * (k : ℝ) ^ 3 * (2 * (k : ℝ) + δ) := by
      have h1 : 2 ≤ 2 * (k : ℝ) + δ := by linarith
      have hk3 : 0 ≤ 8 * (k : ℝ) ^ 3 := by positivity
      nlinarith
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (binomProb_nonneg n k) (sq_nonneg δ)) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 3 / 16 * δ ^ 2 =
        binomProb n k * δ ^ 2 / (16 * (k : ℝ) ^ 3) := by ring
    linarith
  exact ⟨hR_nn, hR_le⟩

lemma secRemMinus_err_le (n : ℕ) {δ : ℝ} (_ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ (secRemMinus n δ - invMoment n 2 / 4) - (invMoment n 3 / 8) * δ ∧
      (secRemMinus n δ - invMoment n 2 / 4) - (invMoment n 3 / 8) * δ ≤
        (invMoment n 3 / 8) * δ ^ 2 := by
  have hR_eq :
      (secRemMinus n δ - invMoment n 2 / 4) - (invMoment n 3 / 8) * δ =
        ∑ k ∈ Finset.Icc 1 n,
          binomProb n k * δ ^ 2 / (8 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - δ)) := by
    rw [invMoment_eq, invMoment_eq, secRemMinus, Finset.sum_div, Finset.sum_div, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2k : 2 * (k : ℝ) - δ ≠ 0 := by linarith
    field_simp [show (k : ℝ) ≠ 0 by linarith, h2k]
    ring
  constructor
  · rw [hR_eq]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2k : 0 < 2 * (k : ℝ) - δ := by linarith
    exact div_nonneg (mul_nonneg (binomProb_nonneg n k) (sq_nonneg δ)) (by positivity)
  · rw [hR_eq, invMoment_eq, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 8 * (k : ℝ) ^ 3 ≤ 8 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - δ) := by
      have h1 : 1 ≤ 2 * (k : ℝ) - δ := by linarith
      have hk3 : 0 ≤ 8 * (k : ℝ) ^ 3 := by positivity
      nlinarith
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (binomProb_nonneg n k) (sq_nonneg δ)) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 3 / 8 * δ ^ 2 =
        binomProb n k * δ ^ 2 / (8 * (k : ℝ) ^ 3) := by ring
    linarith

private lemma deltaPlus_sub_xi_le {n : ℕ} (hn : 16 ≤ n) :
    deltaPlus n - ctqwXi n ≤ 2 * (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hxi := ctqwXi_pos hn1
  have hdp := deltaPlus_pos hn1
  have hlo := xi_lt_deltaPlus hn1
  have hhi := deltaPlus_lt_two_xi hn
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hid : deltaPlus n ^ 2 - ctqwXi n ^ 2 =
      (deltaPlus n ^ 2 / (invMoment n 2 / 4)) *
        (invMoment n 2 / 4 - secRemPlus n (deltaPlus n)) := by
    rw [← inv_sq_deltaPlus_eq hn1, ← inv_sq_ctqwXi_eq hn1]
    have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
    field_simp [hdp.ne', hxi.ne', hp0.ne']
  have herr : invMoment n 2 / 4 - secRemPlus n (deltaPlus n) ≤
      (invMoment n 3 / 8) * deltaPlus n := by
    linarith [(secRemPlus_err_le n hdp.le).1]
  have hnum : deltaPlus n ^ 2 - ctqwXi n ^ 2 ≤
      4 * (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 3 := by
    rw [hid]
    have h1 : deltaPlus n ^ 2 / (invMoment n 2 / 4) ≤ (4 * ctqwXi n ^ 2) / (invMoment n 2 / 4) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : invMoment n 2 / 4 - secRemPlus n (deltaPlus n) ≤ (invMoment n 3 / 4) * ctqwXi n := by
      have hS3 : 0 ≤ invMoment n 3 := (invMoment_pos (p := 3) hn1).le
      nlinarith
    have hnn : 0 ≤ invMoment n 2 / 4 - secRemPlus n (deltaPlus n) := by
      rw [← inv_sq_deltaPlus_eq hn1, ← inv_sq_ctqwXi_eq hn1]
      have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
      have hsq : ctqwXi n ^ 2 ≤ deltaPlus n ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_left hp0.le (sq_pos_of_pos hxi) hsq]
    have hmul := mul_le_mul h1 h2 hnn (by positivity)
    have hsim : (4 * ctqwXi n ^ 2) / (invMoment n 2 / 4) * ((invMoment n 3 / 4) * ctqwXi n) =
        4 * (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 3 := by
      field_simp [hS2.ne']
    linarith
  have hfac : deltaPlus n ^ 2 - ctqwXi n ^ 2 =
    (deltaPlus n - ctqwXi n) * (deltaPlus n + ctqwXi n) := by
    ring
  have hsum_ge : 2 * ctqwXi n ≤ deltaPlus n + ctqwXi n := by linarith
  have h2 := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ deltaPlus n - ctqwXi n by linarith)
  nlinarith

private lemma xi_sub_deltaMinus_le {n : ℕ} (hn : 16 ≤ n) :
    ctqwXi n - deltaMinus n ≤ (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hxi := ctqwXi_pos hn1
  rcases deltaMinus_mem hn1 with ⟨hdm, _⟩
  have hhi := deltaMinus_lt_xi hn1
  have hlo := half_xi_lt_deltaMinus hn
  have hxi8 := ctqwXi_le_eighth hn
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hid : ctqwXi n ^ 2 - deltaMinus n ^ 2 =
      (deltaMinus n ^ 2 / (invMoment n 2 / 4)) *
        (secRemMinus n (deltaMinus n) - invMoment n 2 / 4) := by
    rw [← inv_sq_deltaMinus_eq hn1, ← inv_sq_ctqwXi_eq hn1]
    have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
    field_simp [hdm.ne', hxi.ne', hp0.ne']
  have herr : secRemMinus n (deltaMinus n) - invMoment n 2 / 4 ≤
      (invMoment n 3 / 4) * ctqwXi n := by
    have h2 := (secRemMinus_err_le n hdm.le (by linarith)).2
    have hS3 : 0 ≤ invMoment n 3 := (invMoment_pos (p := 3) hn1).le
    have hdm_sq : deltaMinus n ^ 2 ≤ deltaMinus n := by nlinarith
    nlinarith
  have hnum : ctqwXi n ^ 2 - deltaMinus n ^ 2 ≤
      (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 3 := by
    rw [hid]
    have h1 : deltaMinus n ^ 2 / (invMoment n 2 / 4) ≤ ctqwXi n ^ 2 / (invMoment n 2 / 4) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hnn : 0 ≤ secRemMinus n (deltaMinus n) - invMoment n 2 / 4 := by
      have hS3 : 0 ≤ invMoment n 3 := (invMoment_pos (p := 3) hn1).le
      have hprod : 0 ≤ (invMoment n 3 / 8) * deltaMinus n := by positivity
      linarith [(secRemMinus_err_le n hdm.le (by linarith)).1]
    have hmul := mul_le_mul h1 herr hnn (by positivity)
    have hsim : ctqwXi n ^ 2 / (invMoment n 2 / 4) * ((invMoment n 3 / 4) * ctqwXi n) =
        (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 3 := by
      field_simp [hS2.ne']
    linarith
  have hfac : ctqwXi n ^ 2 - deltaMinus n ^ 2 =
    (ctqwXi n - deltaMinus n) * (ctqwXi n + deltaMinus n) := by
    ring
  have hsum_ge : ctqwXi n ≤ ctqwXi n + deltaMinus n := by linarith
  have h2 := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ ctqwXi n - deltaMinus n by linarith)
  nlinarith

private lemma deltaPlus_near_xi {n : ℕ} (hn16 : 16 ≤ n)
    (hr_le1 : invMoment n 3 / invMoment n 2 ≤ 1) :
    |deltaPlus n - ctqwXi n - (invMoment n 3 / invMoment n 2 / 4) * ctqwXi n ^ 2| ≤
      10 * (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 3 := by
  have hn1 : 1 ≤ n := by omega
  have hxi := ctqwXi_pos hn1
  have hdp := deltaPlus_pos hn1
  have hdp_lo := xi_lt_deltaPlus hn1
  have hdp_hi := deltaPlus_lt_two_xi hn16
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS3 : 0 < invMoment n 3 := invMoment_pos (p := 3) hn1
  let r : ℝ := invMoment n 3 / invMoment n 2
  have hr_pos : 0 < r := div_pos hS3 hS2
  have hid : deltaPlus n - ctqwXi n =
      (deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4))) *
        (invMoment n 2 / 4 - secRemPlus n (deltaPlus n)) := by
    rw [← inv_sq_deltaPlus_eq hn1, ← inv_sq_ctqwXi_eq hn1]
    have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
    field_simp [hdp.ne', hxi.ne', hp0.ne', show deltaPlus n + ctqwXi n ≠ 0 by linarith]
    ring
  let Rp : ℝ := (invMoment n 3 / 8) * deltaPlus n - (invMoment n 2 / 4 -
    secRemPlus n (deltaPlus n))
  have hRp := secRemPlus_err_le n hdp.le
  have hval : deltaPlus n - ctqwXi n =
      (r / 2) * (deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n)) -
        (deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4))) * Rp := by
    rw [hid]
    have hsub : invMoment n 2 / 4 - secRemPlus n (deltaPlus n) =
        (invMoment n 3 / 8) * deltaPlus n - Rp := by simp only [Rp]; ring
    rw [hsub]
    simp only [r]
    field_simp [hS2.ne', show deltaPlus n + ctqwXi n ≠ 0 by linarith]
    ring
  have hterm1 : 0 ≤ deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n) - ctqwXi n ^ 2 / 2 ∧
      deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n) - ctqwXi n ^ 2 / 2 ≤
        7 * r * ctqwXi n ^ 3 := by
    have heq : deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n) - ctqwXi n ^ 2 / 2 =
        (deltaPlus n - ctqwXi n) *
          (2 * deltaPlus n ^ 2 + 2 * deltaPlus n * ctqwXi n + ctqwXi n ^ 2) /
            (2 * (deltaPlus n + ctqwXi n)) := by
      field_simp [show deltaPlus n + ctqwXi n ≠ 0 by linarith]; ring
    rw [heq]
    constructor
    · positivity
    · have hd := deltaPlus_sub_xi_le hn16
      have hpoly : 2 * deltaPlus n ^ 2 + 2 * deltaPlus n * ctqwXi n + ctqwXi n ^ 2 ≤
          13 * ctqwXi n ^ 2 := by nlinarith
      have hden : 4 * ctqwXi n ≤ 2 * (deltaPlus n + ctqwXi n) := by linarith
      calc
        (deltaPlus n - ctqwXi n) *
            (2 * deltaPlus n ^ 2 + 2 * deltaPlus n * ctqwXi n + ctqwXi n ^ 2) /
              (2 * (deltaPlus n + ctqwXi n))
            ≤ (2 * r * ctqwXi n ^ 2 * (13 * ctqwXi n ^ 2)) / (4 * ctqwXi n) :=
              (div_le_div_of_nonneg_right
                (mul_le_mul hd hpoly (by positivity) (by positivity)) (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        _ = (13 / 2 : ℝ) * r * ctqwXi n ^ 3 := by field_simp [hxi.ne']; ring
        _ ≤ 7 * r * ctqwXi n ^ 3 := by
              have hrc : 0 ≤ r * ctqwXi n ^ 3 := by positivity
              linarith
  have hterm2 : 0 ≤ (deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4))) * Rp ∧
      (deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4))) * Rp ≤
        2 * r * ctqwXi n ^ 3 := by
    constructor
    · exact mul_nonneg (by positivity) hRp.1
    · have hfac : deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4)) ≤
          (4 * ctqwXi n ^ 2) / (2 * ctqwXi n * (invMoment n 2 / 4)) := by
        refine (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hRp2 : Rp ≤ (invMoment n 3 / 4) * ctqwXi n ^ 2 := by
        have hsq : deltaPlus n ^ 2 ≤ 4 * ctqwXi n ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq
          (show (0 : ℝ) ≤ invMoment n 3 / 16 by positivity)
        dsimp only [Rp]
        linarith [hRp.2, show (invMoment n 3 / 16) * (4 * ctqwXi n ^ 2) =
          (invMoment n 3 / 4) * ctqwXi n ^ 2 by ring]
      have hmul := mul_le_mul hfac hRp2 hRp.1 (by positivity)
      have hsim : (4 * ctqwXi n ^ 2) / (2 * ctqwXi n * (invMoment n 2 / 4)) *
          ((invMoment n 3 / 4) * ctqwXi n ^ 2) = 2 * r * ctqwXi n ^ 3 := by
        simp only [r]; field_simp [hxi.ne', hS2.ne']; ring
      linarith
  change |deltaPlus n - ctqwXi n - (r / 4) * ctqwXi n ^ 2| ≤ 10 * r * ctqwXi n ^ 3
  rw [hval]
  have hdiff :
      (r / 2) * (deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n)) -
        (deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4))) * Rp -
        (r / 4) * ctqwXi n ^ 2 =
      (r / 2) * (deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n) - ctqwXi n ^ 2 / 2) -
        (deltaPlus n ^ 2 / ((deltaPlus n + ctqwXi n) * (invMoment n 2 / 4))) * Rp := by ring
  rw [hdiff, abs_le]
  have h1_nn :
      0 ≤ (r / 2) * (deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n) - ctqwXi n ^ 2 / 2) :=
    mul_nonneg (by positivity) hterm1.1
  have h1 : (r / 2) * (deltaPlus n ^ 3 / (deltaPlus n + ctqwXi n) - ctqwXi n ^ 2 / 2) ≤
      (7 / 2 : ℝ) * r * ctqwXi n ^ 3 := by
    have ha := mul_le_mul_of_nonneg_left hterm1.2 (show 0 ≤ r / 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hr_le1
      (show (0 : ℝ) ≤ (7 / 2 : ℝ) * r * ctqwXi n ^ 3 by positivity)
    linarith [show r / 2 * (7 * r * ctqwXi n ^ 3) =
      r * ((7 / 2 : ℝ) * r * ctqwXi n ^ 3) by ring]
  have hrc : 0 ≤ r * ctqwXi n ^ 3 := by positivity
  constructor <;> linarith [h1_nn, h1, hterm2.1, hterm2.2, hrc]

private lemma deltaMinus_near_xi {n : ℕ} (hn16 : 16 ≤ n)
    (hr_le1 : invMoment n 3 / invMoment n 2 ≤ 1) :
    |ctqwXi n - deltaMinus n - (invMoment n 3 / invMoment n 2 / 4) * ctqwXi n ^ 2| ≤
      4 * (invMoment n 3 / invMoment n 2) * ctqwXi n ^ 3 := by
  have hn1 : 1 ≤ n := by omega
  have hxi := ctqwXi_pos hn1
  have hxi8 := ctqwXi_le_eighth hn16
  rcases deltaMinus_mem hn1 with ⟨hdm, _⟩
  have hdm_lo := half_xi_lt_deltaMinus hn16
  have hdm_hi := deltaMinus_lt_xi hn1
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS3 : 0 < invMoment n 3 := invMoment_pos (p := 3) hn1
  let r : ℝ := invMoment n 3 / invMoment n 2
  have hr_pos : 0 < r := div_pos hS3 hS2
  have hid : ctqwXi n - deltaMinus n =
      (deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4))) *
        (secRemMinus n (deltaMinus n) - invMoment n 2 / 4) := by
    rw [← inv_sq_deltaMinus_eq hn1, ← inv_sq_ctqwXi_eq hn1]
    have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
    field_simp [hdm.ne', hxi.ne', hp0.ne', show ctqwXi n + deltaMinus n ≠ 0 by linarith]
    ring
  let Rm : ℝ := (secRemMinus n (deltaMinus n) - invMoment n 2 / 4) -
    (invMoment n 3 / 8) * deltaMinus n
  have hRm := secRemMinus_err_le n hdm.le (by linarith)
  have hval : ctqwXi n - deltaMinus n =
      (r / 2) * (deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n)) +
        (deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4))) * Rm := by
    rw [hid]
    have hadd : secRemMinus n (deltaMinus n) - invMoment n 2 / 4 =
        (invMoment n 3 / 8) * deltaMinus n + Rm := by simp only [Rm]; ring
    rw [hadd]
    simp only [r]
    field_simp [hS2.ne', show ctqwXi n + deltaMinus n ≠ 0 by linarith]
    ring
  have hterm1 : 0 ≤ ctqwXi n ^ 2 / 2 - deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n) ∧
      ctqwXi n ^ 2 / 2 - deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n) ≤
        2 * r * ctqwXi n ^ 3 := by
    have heq : ctqwXi n ^ 2 / 2 - deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n) =
        (ctqwXi n - deltaMinus n) *
          (2 * deltaMinus n ^ 2 + 2 * deltaMinus n * ctqwXi n + ctqwXi n ^ 2) /
            (2 * (ctqwXi n + deltaMinus n)) := by
      field_simp [show ctqwXi n + deltaMinus n ≠ 0 by linarith]; ring
    rw [heq]
    constructor
    · positivity
    · have hd := xi_sub_deltaMinus_le hn16
      have hpoly : 2 * deltaMinus n ^ 2 + 2 * deltaMinus n * ctqwXi n + ctqwXi n ^ 2 ≤
          5 * ctqwXi n ^ 2 := by nlinarith
      have hden : 3 * ctqwXi n ≤ 2 * (ctqwXi n + deltaMinus n) := by linarith
      calc
        (ctqwXi n - deltaMinus n) *
            (2 * deltaMinus n ^ 2 + 2 * deltaMinus n * ctqwXi n + ctqwXi n ^ 2) /
              (2 * (ctqwXi n + deltaMinus n))
            ≤ (r * ctqwXi n ^ 2 * (5 * ctqwXi n ^ 2)) / (3 * ctqwXi n) :=
              (div_le_div_of_nonneg_right
                (mul_le_mul hd hpoly (by positivity) (by positivity)) (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        _ = (5 / 3 : ℝ) * r * ctqwXi n ^ 3 := by field_simp [hxi.ne']
        _ ≤ 2 * r * ctqwXi n ^ 3 := by
              have hrc : 0 ≤ r * ctqwXi n ^ 3 := by positivity
              linarith
  have hterm2 : 0 ≤ (deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4))) * Rm ∧
      (deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4))) * Rm ≤
        r * ctqwXi n ^ 3 := by
    constructor
    · exact mul_nonneg (by positivity) hRm.1
    · have hfac : deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4)) ≤
          ctqwXi n ^ 2 / (ctqwXi n * (invMoment n 2 / 4)) := by
        refine (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hRm2 : Rm ≤ (invMoment n 3 / 8) * ctqwXi n ^ 2 := by
        have hsq : deltaMinus n ^ 2 ≤ ctqwXi n ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq
          (show (0 : ℝ) ≤ invMoment n 3 / 8 by positivity)
        dsimp only [Rm]
        linarith [hRm.2]
      have hmul := mul_le_mul hfac hRm2 hRm.1 (by positivity)
      have hsim : ctqwXi n ^ 2 / (ctqwXi n * (invMoment n 2 / 4)) *
          ((invMoment n 3 / 8) * ctqwXi n ^ 2) = (1 / 2 : ℝ) * r * ctqwXi n ^ 3 := by
        simp only [r]; field_simp [hxi.ne', hS2.ne']; ring
      have hrc : 0 ≤ r * ctqwXi n ^ 3 := by positivity
      linarith
  change |ctqwXi n - deltaMinus n - (r / 4) * ctqwXi n ^ 2| ≤ 4 * r * ctqwXi n ^ 3
  rw [hval]
  have hdiff :
      (r / 2) * (deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n)) +
        (deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4))) * Rm -
        (r / 4) * ctqwXi n ^ 2 =
      -((r / 2) * (ctqwXi n ^ 2 / 2 - deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n))) +
        (deltaMinus n ^ 2 / ((ctqwXi n + deltaMinus n) * (invMoment n 2 / 4))) * Rm := by ring
  rw [hdiff, abs_le]
  have h1_nn :
      0 ≤ (r / 2) * (ctqwXi n ^ 2 / 2 - deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n)) :=
    mul_nonneg (by positivity) hterm1.1
  have h1 : (r / 2) * (ctqwXi n ^ 2 / 2 - deltaMinus n ^ 3 / (ctqwXi n + deltaMinus n)) ≤
      r * ctqwXi n ^ 3 := by
    have ha := mul_le_mul_of_nonneg_left hterm1.2 (show 0 ≤ r / 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hr_le1
      (show (0 : ℝ) ≤ r * ctqwXi n ^ 3 by positivity)
    linarith [show r / 2 * (2 * r * ctqwXi n ^ 3) = r * (r * ctqwXi n ^ 3) by ring]
  have hrc : 0 ≤ r * ctqwXi n ^ 3 := by positivity
  constructor <;> linarith [h1_nn, h1, hterm2.1, hterm2.2, hrc]

lemma abs_spectralGap_sub_two_alpha_xi_le {n : ℕ} (hn : 600 ≤ n) :
    |spectralGap n - 2 * alphaStar n * ctqwXi n| ≤ 400000 / (2 : ℝ) ^ n := by
  have hn16 : 16 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hxi := ctqwXi_pos hn1
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS3 : 0 < invMoment n 3 := invMoment_pos (p := 3) hn1
  let r : ℝ := invMoment n 3 / invMoment n 2
  have hr_pos : 0 < r := div_pos hS3 hS2
  have hr_le : r ≤ 512 / (n : ℝ) := by
    have hS3_hi := invMoment_three_le hn1
    have hS2_lo : 2 / (n : ℝ) ^ 2 ≤ invMoment n 2 := by
      have hge := invMoment_two_ge hn1
      have hpow : (6 : ℝ) ≤ (2 : ℝ) ^ n := by
        have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hcast : (16 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast this
        linarith
      have hdiv : 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 2 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (n : ℝ)]
      linarith [show 4 / (n : ℝ) ^ 2 - 2 / (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 2 by ring]
    calc
      r = invMoment n 3 / invMoment n 2 := rfl
      _ ≤ (1024 / (n : ℝ) ^ 3) / (2 / (n : ℝ) ^ 2) :=
            (div_le_div_of_nonneg_right hS3_hi hS2.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hS2_lo)
      _ = 512 / (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
  have hr_le1 : r ≤ 1 := by
    have : 512 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hplus_near := deltaPlus_near_xi hn16 hr_le1
  have hminus_near := deltaMinus_near_xi hn16 hr_le1
  have hsum_err : |deltaPlus n + deltaMinus n - 2 * ctqwXi n| ≤ 14 * r * ctqwXi n ^ 3 := by
    have heq : deltaPlus n + deltaMinus n - 2 * ctqwXi n =
        (deltaPlus n - ctqwXi n - (r / 4) * ctqwXi n ^ 2) -
          (ctqwXi n - deltaMinus n - (r / 4) * ctqwXi n ^ 2) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  have halpha_le : alphaStar n ≤ 2 / (n : ℝ) := by
    have h := abs_alphaStar_sub_inv_le hn1
    rw [abs_le] at h
    have h8 : 8 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    linarith [show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]
  have hxi3 : ctqwXi n ^ 3 ≤ 8 * (n : ℝ) / (2 : ℝ) ^ n := by
    have hxi_le := ctqwXi_le hn16
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq := sq_le_sqrt_two_pow hn16
    have h1 : ctqwXi n ^ 3 ≤ (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) ^ 3 :=
      pow_le_pow_left₀ hxi.le hxi_le 3
    have h2 : (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) ^ 3 =
        8 * (n : ℝ) ^ 3 / ((2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n)) := by
      rw [div_pow, mul_pow]
      have hc : Real.sqrt ((2 : ℝ) ^ n) ^ 3 = (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) := by
        rw [pow_succ, Real.sq_sqrt h2n.le]
      rw [hc]; ring
    have h3 : 8 * (n : ℝ) ^ 3 / ((2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n)) ≤
        8 * (n : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) h2n]
      have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤
        8 * (n : ℝ) * (2 : ℝ) ^ n by positivity)
      linarith [show 8 * (n : ℝ) * (2 : ℝ) ^ n * (n : ℝ) ^ 2 =
        8 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n by ring,
        show 8 * (n : ℝ) * (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) =
          8 * (n : ℝ) * ((2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n)) by ring]
    linarith
  rw [spectralGap_eq]
  have hfac : alphaStar n * (deltaPlus n + deltaMinus n) - 2 * alphaStar n * ctqwXi n =
      alphaStar n * (deltaPlus n + deltaMinus n - 2 * ctqwXi n) := by ring
  rw [hfac, abs_mul, abs_of_pos (alphaStar_pos hn1)]
  have hstep : alphaStar n * (14 * r * ctqwXi n ^ 3) ≤ 400000 / (2 : ℝ) ^ n := by
    have h1 : alphaStar n * (14 * r * ctqwXi n ^ 3) ≤
        (2 / (n : ℝ)) * (14 * (512 / (n : ℝ)) * (8 * (n : ℝ) / (2 : ℝ) ^ n)) := by
      refine mul_le_mul halpha_le ?_ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hxi3 (by positivity)
        (by positivity)
    have h2 : (2 / (n : ℝ)) * (14 * (512 / (n : ℝ)) * (8 * (n : ℝ) / (2 : ℝ) ^ n)) =
        114688 / ((n : ℝ) * (2 : ℝ) ^ n) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (2 : ℝ) ^ n ≠ 0 by positivity]; ring
    have h3 : 114688 / ((n : ℝ) * (2 : ℝ) ^ n) ≤ 400000 / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by linarith
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    linarith
  exact (mul_le_mul_of_nonneg_left hsum_err (alphaStar_pos hn1).le).trans hstep

/-- Appendix A, Eq. (A14): `Δ(n) = 2 α*(n) ξ(n) + O(2^{-n})`. -/
theorem spectralGap_sub_main_isBigO :
    (fun n : ℕ ↦ spectralGap n - 2 * alphaStar n * ctqwXi n) =O[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨400000, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
  have hR : ‖(2 : ℝ) ^ (-(n : ℤ))‖ = 1 / (2 : ℝ) ^ n := by
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg, zpow_natCast,
      one_div]
  rw [Real.norm_eq_abs, hR]
  have h := abs_spectralGap_sub_two_alpha_xi_le hn
  linarith [show 400000 * (1 / (2 : ℝ) ^ n) = 400000 / (2 : ℝ) ^ n by ring]

/-- Appendix A, Eq. (A16): `√(2^n) Δ(n) = 2 + O(1 / n)`. -/
theorem spectralGap_asymptotic :
    (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n) * spectralGap n - 2) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n) * (2 * alphaStar n * ctqwXi n) - 2) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    have hratio := invMoment_one_div_sqrt_invMoment_two_sub_one_isBigO
    have hev : ∀ᶠ n : ℕ in atTop,
        Real.sqrt ((2 : ℝ) ^ n) * (2 * alphaStar n * ctqwXi n) - 2 =
          2 * (invMoment n 1 / Real.sqrt (invMoment n 2) - 1) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      rw [alphaStar_eq_half_invMoment_one, ctqwXi_eq]
      have h2n : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := by positivity
      have hS2 : Real.sqrt (invMoment n 2) ≠ 0 := (Real.sqrt_pos.mpr (invMoment_pos (p :=
        2) hn)).ne'
      field_simp [h2n, hS2]
    exact (Asymptotics.isBigO_congr hev (Filter.Eventually.of_forall fun _ ↦ rfl)).mpr
      (hratio.const_mul_left 2)
  have h2 :
      (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n) * (spectralGap n - 2 * alphaStar n * ctqwXi n)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨400000, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
    have hn16 : 16 ≤ n := by omega
    have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq := sq_le_sqrt_two_pow hn16
    have habs := abs_spectralGap_sub_two_alpha_xi_le hn
    have hR : ‖1 / (n : ℝ)‖ = 1 / (n : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hR]
    calc
      Real.sqrt ((2 : ℝ) ^ n) * |spectralGap n - 2 * alphaStar n * ctqwXi n|
          ≤ Real.sqrt ((2 : ℝ) ^ n) * (400000 / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg _)
      _ = 400000 / Real.sqrt ((2 : ℝ) ^ n) := by
            have hsq2 : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
              Real.mul_self_sqrt h2n.le
            field_simp [(Real.sqrt_pos.mpr h2n).ne', h2n.ne']
            linarith [show Real.sqrt ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n from Real.sq_sqrt h2n.le]
      _ ≤ 400000 / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ ≤ 400000 * (1 / (n : ℝ)) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
            nlinarith
  have hadd := h1.add h2
  have heq : (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n) * spectralGap n - 2) =
      fun n : ℕ ↦ (Real.sqrt ((2 : ℝ) ^ n) * (2 * alphaStar n * ctqwXi n) - 2) +
        Real.sqrt ((2 : ℝ) ^ n) * (spectralGap n - 2 * alphaStar n * ctqwXi n) := by
    funext n; ring
  rw [heq]
  exact hadd


end Papers.arxiv_2403_15540
