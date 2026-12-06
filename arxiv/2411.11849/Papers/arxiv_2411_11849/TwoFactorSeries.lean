module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_11849.MainIdentity
public import Papers.arxiv_2411_11849.HalfIntegerHarmonic

import PaperLib.NumberTheory.Harmonic.EulerSum
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Two-Factor Denominator Reciprocal Binomial and Harmonic Series

This module formalizes the two-factor denominator results from Section 4 of Adegoke–Frontczak
(`arXiv:2411.11849v1`, lines 334–462): Lemma 3, Theorem 6, Theorem 7, Corollary 8, Theorem 9,
and Remarks 7, 9, 10, and 11, together with the
asymptotic tail estimate $1 / ((N + 1)\binom{N + z}{N}) \to 0$ on $\mathrm{Re}(z) > -1$.

## Main declarations

- `tendsto_one_div_succ_mul_gammaChoose_zero`: asymptotic decay
  $1 / ((N + 1)\binom{N + z}{N}) \to 0$ as $N \to \infty$ for $\mathrm{Re}(z) > -1$.
- `hasSum_one_div_mul_add_one_gammaChoose`, `tsum_one_div_mul_add_one_gammaChoose`: Lemma 3,
  $\sum_{n=1}^\infty \frac{1}{n(n+1)\binom{n+z}{n}} = z(H_z^{(2)} - \zeta(2)) + 1$.
- `hasSum_two_pow_div_mul_add_one_centralBinom`, `tsum_two_pow_div_mul_add_one_centralBinom`,
  `tsum_two_pow_div_mul_add_one_centralBinom_zero`, `tsum_two_pow_div_mul_add_one_centralBinom_one`,
  `tsum_two_pow_div_mul_add_one_centralBinom_two`: Theorem 6 and its specializations at
  $m' = 0, 1, 2$.
- `hasSum_harmonicDiff_div_mul_add_one_gammaChoose`,
  `tsum_harmonicDiff_div_mul_add_one_gammaChoose`,
  `hasSum_harmonic_add_div_mul_add_one_gammaChoose`,
  `tsum_harmonic_add_div_mul_add_one_gammaChoose`,
  `hasSum_harmonic_div_mul_add_one`, `tsum_harmonic_div_mul_add_one`,
  `hasSum_harmonic_div_mul_add_one_sq`, `tsum_harmonic_div_mul_add_one_sq`,
  `tsum_harmonic_div_sq_mul_add_one_sq`: Theorem 7, Chu's identity
  (`Eq. (36)`, Remark 9), and Remark 10.
- `hasSum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom`,
  `tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom`,
  `tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom_zero`,
  `tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom_one`: Corollary 8 and its
  specializations at $m' = 0, 1$.
- `hasSum_second_harmonicDiff_div_mul_add_one_gammaChoose`,
  `tsum_second_harmonicDiff_div_mul_add_one_gammaChoose`,
  `hasSum_harmonic_sq_add_two_div_mul_add_one`, `tsum_harmonic_sq_add_two_div_mul_add_one`,
  `tsum_two_pow_mul_oddHarmonic_sq_add_two_div_mul_add_one`,
  `hasSum_harmonic_sq_div_mul_add_one`, `tsum_harmonic_sq_div_mul_add_one`: Theorem 9, its
  specializations at $z = 0$ and $z = -1/2$, and Remark 11.

## Source correspondence

- `arXiv:2411.11849v1`, Section 4:
  - Lemma 3 (`Eq. (30)`, lines 334–339): `hasSum_one_div_mul_add_one_gammaChoose`,
    `tsum_one_div_mul_add_one_gammaChoose`.
  - Theorem 6 (lines 366–379): `hasSum_two_pow_div_mul_add_one_centralBinom`,
    `tsum_two_pow_div_mul_add_one_centralBinom`, and `_zero` / `_one` / `_two` specializations.
  - Theorem 7 (`Eqs. (35)–(37)`, lines 381–391) & Remarks 9–10 (lines 407–416):
    `hasSum_harmonicDiff_div_mul_add_one_gammaChoose`,
    `hasSum_harmonic_add_div_mul_add_one_gammaChoose`, `tsum_harmonic_div_mul_add_one`,
    `tsum_harmonic_div_mul_add_one_sq`, `tsum_harmonic_div_sq_mul_add_one_sq`.
  - Corollary 8 (lines 418–431): `hasSum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom`,
    `tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom`, and `_zero` / `_one`
    specializations.
  - Theorem 9 (lines 436–447) & Remark 11 (lines 452–462):
    `hasSum_second_harmonicDiff_div_mul_add_one_gammaChoose`,
    `tsum_harmonic_sq_add_two_div_mul_add_one`,
    `tsum_two_pow_mul_oddHarmonic_sq_add_two_div_mul_add_one`, `tsum_harmonic_sq_div_mul_add_one`.

## Formalization Notes

- In `arXiv:2411.11849v1` (lines 335, 382, 437), Lemma 3, Theorem 7, and Theorem 9 are stated
  for $z \in \mathbb{C} \setminus \mathbb{Z}^-$, whereas the series converge on
  $\mathrm{Re}(z) > -1$.
-/

public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset
open scoped Topology

/-! ### Asymptotic Decay of $1 / ((N + 1)\binom{N + z}{N})$ -/

private lemma inv_real_gammaChoose_eq_factorial_div_prod' (n : ℕ) {σ : ℝ} (hσ : -1 < σ) :
    1 / Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) =
      (n.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) := by
  have hσC : -1 < (σ : ℂ).re := by simpa using hσ
  have hC := inv_gammaChoose_natCast_add_eq_factorial_div_prod n
    (not_neg_natCast_of_neg_one_lt_re hσC)
  have hcast_lhs : 1 / gammaChoose ((n : ℂ) + (σ : ℂ)) (n : ℂ) =
      ((1 / Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_add, gammaChoose_ofReal]
    push_cast; rfl
  have hcast_rhs :
      (n.factorial : ℂ) / ∏ k ∈ Finset.Icc 1 n, ((σ : ℂ) + (k : ℂ)) =
        (((n.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) : ℝ) : ℂ) := by
    have hprod_cast :
        (∏ k ∈ Finset.Icc 1 n, ((σ : ℂ) + (k : ℂ))) =
          ((∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      congr 1; ext k; push_cast; rfl
    rw [hprod_cast]
    push_cast; rfl
  rw [hcast_lhs, hcast_rhs] at hC
  exact Complex.ofReal_injective hC

private lemma prod_Icc_le_prod_Icc' {f g : ℕ → ℝ} (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, 0 ≤ f k ∧ f k ≤ g k) :
    ∏ k ∈ Finset.Icc 1 n, f k ≤ ∏ k ∈ Finset.Icc 1 n, g k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
    have hm1 := h (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
    have hsub : ∀ k ∈ Finset.Icc 1 m, 0 ≤ f k ∧ f k ≤ g k := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact h k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 m, f k :=
      Finset.prod_nonneg fun k hk ↦ (hsub k hk).1
    exact mul_le_mul hm1.2 (ih hsub) hprod_nn (hm1.1.trans hm1.2)

private lemma harmonic_Icc_le_one_add_log' {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / (((m + 1 : ℕ) : ℝ)) ≤
        Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) := by
      have harg : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      rw [Real.log_div hm0.ne' hm1.ne'] at hlog
      have hrew : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / (((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1.ne']; ring
      linarith
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    linarith

private lemma prod_Icc_natCast_eq_factorial (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnotmem, ih, Nat.factorial_succ]
    push_cast; ring

/-- Asymptotic tail estimate: for every complex number $z$ with $\mathrm{Re}(z) > -1$,
$$\lim_{N \to \infty} \frac{1}{(N + 1)\binom{N + z}{N}} = 0.$$ -/
theorem tendsto_one_div_succ_mul_gammaChoose_zero {z : ℂ} (hz : -1 < z.re) :
    Tendsto
      (fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℂ) * gammaChoose ((N : ℂ) + z) (N : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let σ : ℝ := min z.re 0
  have hσ_gt : -1 < σ := lt_min hz (by norm_num)
  have hσ_le_zero : σ ≤ 0 := min_le_right _ _
  have hσ_le_z : σ ≤ z.re := min_le_left _ _
  let γ : ℝ := (1 - σ) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt_one : γ < 1 := by dsimp [γ]; linarith
  have hγσ_pos : 0 < γ + σ := by dsimp [γ]; linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((-γ * σ) / (γ + σ))
  have hK₀_bound : -γ * σ ≤ (γ + σ) * (K₀ : ℝ) := by
    rw [div_lt_iff₀ hγσ_pos] at hK₀
    linarith
  let C₀ : ℝ := ∏ k ∈ Finset.Icc 1 K₀, ((k : ℝ) / (σ + (k : ℝ)))
  have hC₀_pos : 0 < C₀ := by
    refine Finset.prod_pos fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact div_pos (by linarith) (by linarith)
  let M : ℝ := C₀ * Real.exp γ
  have hM_nonneg : 0 ≤ M := by positivity
  have hlim_dom : Tendsto (fun N : ℕ ↦ M * (N : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ - 1))).comp
        tendsto_natCast_atTop_atTop
      refine h1.congr fun N ↦ ?_
      dsimp
      congr 1
      ring
    simpa using hpow.const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_dom
  filter_upwards [eventually_ge_atTop (K₀ + 1)] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hinv_le : 1 / Real.gammaChoose ((N : ℝ) + σ) (N : ℝ) ≤
      M * (N : ℝ) ^ γ := by
    rw [inv_real_gammaChoose_eq_factorial_div_prod' N hσ_gt, ← prod_Icc_natCast_eq_factorial N,
      ← Finset.prod_div_distrib]
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 K₀ ∪ Finset.Icc (K₀ + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K₀) (Finset.Icc (K₀ + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have htail_le :
        ∏ k ∈ Finset.Icc (K₀ + 1) N, ((k : ℝ) / (σ + (k : ℝ))) ≤
          ∏ k ∈ Finset.Icc (K₀ + 1) N, Real.exp (γ / (k : ℝ)) := by
      suffices hsub : ∀ s : Finset ℕ, s ⊆ Finset.Icc (K₀ + 1) N →
          ∏ k ∈ s, ((k : ℝ) / (σ + (k : ℝ))) ≤ ∏ k ∈ s, Real.exp (γ / (k : ℝ)) from
        hsub (Finset.Icc (K₀ + 1) N) Finset.Subset.rfl
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert k s hk_not_mem ih =>
        intro hs
        rw [Finset.prod_insert hk_not_mem, Finset.prod_insert hk_not_mem]
        have hstep : ∀ j ∈ insert k s,
            0 ≤ (j : ℝ) / (σ + (j : ℝ)) ∧
              (j : ℝ) / (σ + (j : ℝ)) ≤ Real.exp (γ / (j : ℝ)) := by
          intro j hj
          have hj_mem := hs hj
          rw [Finset.mem_Icc] at hj_mem
          have hjK : (K₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show K₀ ≤ j by omega)
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
          have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
          have hσj_pos : 0 < σ + (j : ℝ) := by linarith
          refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
          have hquot : (j : ℝ) / (σ + (j : ℝ)) = 1 + (-σ) / (σ + (j : ℝ)) := by
            field_simp [hσj_pos.ne']; ring
          have hfrac_le : (-σ) / (σ + (j : ℝ)) ≤ γ / (j : ℝ) := by
            rw [div_le_div_iff₀ hσj_pos hj_pos]
            nlinarith
          have hexp := Real.add_one_le_exp (γ / (j : ℝ))
          linarith
        have hk0 := hstep k (Finset.mem_insert_self k s)
        exact mul_le_mul hk0.2
          (ih (Finset.Subset.trans (Finset.subset_insert k s) hs))
          (Finset.prod_nonneg fun j hj ↦ (hstep j (Finset.mem_insert_of_mem hj)).1)
          (le_trans hk0.1 hk0.2)
    have hexp_le :
        ∏ k ∈ Finset.Icc (K₀ + 1) N, Real.exp (γ / (k : ℝ)) ≤
          Real.exp γ * (N : ℝ) ^ γ := by
      rw [← Real.exp_sum]
      have hsum_sub :
          (∑ k ∈ Finset.Icc (K₀ + 1) N, γ / (k : ℝ)) ≤
            ∑ k ∈ Finset.Icc 1 N, γ / (k : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ by positivity)
        rw [Finset.mem_Icc] at hk ⊢; omega
      have hsum_harm :
          (∑ k ∈ Finset.Icc 1 N, γ / (k : ℝ)) ≤ γ * (1 + Real.log (N : ℝ)) := by
        have hmul : (∑ k ∈ Finset.Icc 1 N, γ / (k : ℝ)) =
            γ * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log' (by omega)) hγ_pos.le
      calc
        Real.exp (∑ k ∈ Finset.Icc (K₀ + 1) N, γ / (k : ℝ))
          ≤ Real.exp (γ * (1 + Real.log (N : ℝ))) :=
            Real.exp_le_exp.mpr (hsum_sub.trans hsum_harm)
        _ = Real.exp γ * Real.exp (Real.log (N : ℝ) * γ) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp γ * (N : ℝ) ^ γ := by
            rw [Real.rpow_def_of_pos hN_pos]
    calc
      C₀ * ∏ k ∈ Finset.Icc (K₀ + 1) N, ((k : ℝ) / (σ + (k : ℝ)))
        ≤ C₀ * (Real.exp γ * (N : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left (htail_le.trans hexp_le) hC₀_pos.le
      _ = M * (N : ℝ) ^ γ := by dsimp [M]; ring
  have hnorm_eq :
      ‖1 / (((N + 1 : ℕ) : ℂ) * gammaChoose ((N : ℂ) + z) (N : ℂ))‖ =
        (1 / ((N + 1 : ℕ) : ℝ)) *
          ‖1 / gammaChoose ((N : ℂ) + z) (N : ℂ)‖ := by
    rw [one_div, mul_inv, norm_mul, norm_inv, Complex.norm_natCast]
    simp only [one_div]
  rw [hnorm_eq]
  have hstep1 :
      (1 / ((N + 1 : ℕ) : ℝ)) * ‖1 / gammaChoose ((N : ℂ) + z) (N : ℂ)‖ ≤
        (1 / ((N + 1 : ℕ) : ℝ)) * (M * (N : ℝ) ^ γ) :=
    mul_le_mul_of_nonneg_left
      ((norm_inv_gammaChoose_natCast_add_le N hσ_gt hσ_le_z).trans hinv_le)
      (by positivity)
  have hstep2 : (1 / ((N + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.le_succ N)
  calc
    (1 / ((N + 1 : ℕ) : ℝ)) * ‖1 / gammaChoose ((N : ℂ) + z) (N : ℂ)‖
      ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (M * (N : ℝ) ^ γ) := hstep1
    _ ≤ (N : ℝ) ^ (-1 : ℝ) * (M * (N : ℝ) ^ γ) :=
        mul_le_mul_of_nonneg_right hstep2 (by positivity)
    _ = M * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ γ) := by ring
    _ = M * (N : ℝ) ^ (γ - 1) := by
        rw [← Real.rpow_add hN_pos, show (-1 : ℝ) + γ = γ - 1 by ring]

/-! ### Lemma 3 and Theorem 6 -/

private lemma one_div_mul_eq_one_div_mul_one_div (a b : ℂ) :
    1 / (a * b) = (1 / a) * (1 / b) := by
  rw [one_div, one_div, one_div, mul_inv]

/-- **Lemma 3 (`Eq. (30)` of `arXiv:2411.11849v1`)** in `HasSum` form: for every complex
number $z$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{1}{n(n + 1)\binom{n + z}{n}} =
z\left(H_z^{(2)} - \zeta(2)\right) + 1.$$ -/
theorem hasSum_one_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (z * (genHarmonic 2 z - riemannZeta 2) + 1) := by
  have hnonpole := not_neg_natCast_of_neg_one_lt_re hz
  let t : ℕ → ℂ := fun n ↦
    1 / (((n + 1 : ℕ) : ℂ) * gammaChoose ((n : ℂ) + z) (n : ℂ))
  have hterm : ∀ m : ℕ,
      1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) =
        (t m - t (m + 1)) -
          z * (1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) := by
    intro m
    have hsucc := inv_gammaChoose_natCast_add_succ m hnonpole
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have hzm1 : z + (m : ℂ) + 1 ≠ 0 := hnonpole m
    have hcast_m1 : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    have hcast_m2 : ((m + 1 + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    dsimp [t]
    rw [hcast_m2, one_div_mul_eq_one_div_mul_one_div (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)),
      one_div_mul_eq_one_div_mul_one_div ((m + 1 : ℕ) : ℂ),
      one_div_mul_eq_one_div_mul_one_div ((m + 2 : ℕ) : ℂ),
      one_div_mul_eq_one_div_mul_one_div (((m + 1 : ℕ) : ℂ) ^ 2),
      hsucc, hcast_m1]
    field_simp [hm1, hm2, hzm1]
    push_cast
    ring
  have hsumm_lhs :
      Summable (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) := by
    refine (summable_coeff_div_gammaChoose
      (a := fun n : ℕ ↦ 1 / ((n : ℂ) * ((n : ℂ) + 1))) (M := 1) zero_le_one (fun m ↦ ?_) hz).congr
      fun m ↦ ?_
    · rw [norm_div, norm_one, norm_mul, Complex.norm_natCast]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hcast_re : (((m + 1 : ℕ) : ℂ) + 1) = (((m + 1 : ℕ) : ℝ) + 1 : ℝ) := by
        push_cast; rfl
      rw [hcast_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · have hcast : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, div_div]
  have hsumm_z :
      Summable (fun m : ℕ ↦
        z * (1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))) :=
    (hasSum_one_div_sq_mul_gammaChoose hz).summable.mul_left z
  have hsumm_tel : Summable (fun m : ℕ ↦ t m - t (m + 1)) := by
    refine (hsumm_lhs.add hsumm_z).congr fun m ↦ ?_
    rw [hterm m]
    ring
  have htel : HasSum (fun m : ℕ ↦ t m - t (m + 1)) 1 := by
    have ht_lim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (t m - t (m + 1))) atTop (𝓝 1) := by
      have hpart (N : ℕ) : ∑ m ∈ Finset.range N, (t m - t (m + 1)) = t 0 - t N := by
        simpa using Finset.sum_range_sub' t N
      simp_rw [hpart]
      have ht0 : t 0 = 1 := by
        dsimp [t]
        rw [one_div_mul_eq_one_div_mul_one_div, inv_gammaChoose_natCast_add_zero hnonpole]
        norm_num
      rw [ht0]
      have htN : Tendsto t atTop (𝓝 0) := tendsto_one_div_succ_mul_gammaChoose_zero hz
      simpa using tendsto_const_nhds.sub htN
    have huniq := tendsto_nhds_unique hsumm_tel.hasSum.tendsto_sum_nat ht_lim
    have hh := hsumm_tel.hasSum
    rwa [huniq] at hh
  have hsub := htel.sub ((hasSum_one_div_sq_mul_gammaChoose hz).mul_left z)
  rw [show z * (genHarmonic 2 z - riemannZeta 2) + 1 =
      1 - z * (riemannZeta 2 - genHarmonic 2 z) by ring]
  exact hsub.congr_fun hterm

/-- **Lemma 3 (`Eq. (30)` of `arXiv:2411.11849v1`)** in `tsum` form: for every complex
number $z$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{1}{n(n + 1)\binom{n + z}{n}} =
z\left(H_z^{(2)} - \zeta(2)\right) + 1.$$ -/
theorem tsum_one_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      z * (genHarmonic 2 z - riemannZeta 2) + 1 :=
  (hasSum_one_div_mul_add_one_gammaChoose hz).tsum_eq

/-- **Theorem 6 of `arXiv:2411.11849v1`** in `HasSum` form: for every integer $m' \ge 0$,
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)\binom{2(n + m')}{n + m'}\binom{n + m'}{m'}} =
\frac{1}{\binom{2m'}{m'}}\left(\left(m' - \frac{1}{2}\right)\left(4\,O_{m'}^{(2)} -
3\,\zeta(2)\right) + 1\right).$$ -/
theorem hasSum_two_pow_div_mul_add_one_centralBinom (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ)))
      ((1 / (Nat.centralBinom m' : ℂ)) *
        (((m' : ℂ) - 1 / 2) * (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) + 1)) := by
  have hz : -1 < ((m' : ℂ) - 1 / 2).re := by
    have hm' : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
    norm_num; linarith
  have hlem3 := (hasSum_one_div_mul_add_one_gammaChoose hz).mul_left
    ((Nat.centralBinom m' : ℂ)⁻¹)
  have hcb_ne : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have hharm : genHarmonic 2 ((m' : ℂ) - 1 / 2) =
      -2 * riemannZeta 2 + 4 * oddGenHarmonic 2 (m' : ℂ) := by
    simpa using genHarmonic_two_intCast_sub_half (m' : ℤ)
  have hrhs :
      (1 / (Nat.centralBinom m' : ℂ)) *
          (((m' : ℂ) - 1 / 2) * (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) + 1) =
        (Nat.centralBinom m' : ℂ)⁻¹ *
          (((m' : ℂ) - 1 / 2) * (genHarmonic 2 ((m' : ℂ) - 1 / 2) - riemannZeta 2) + 1) := by
    rw [hharm]
    field_simp [hcb_ne]
    ring
  rw [hrhs]
  refine hlem3.congr_fun fun m ↦ ?_
  have hbin := inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m'
  rw [one_div_mul_eq_one_div_mul_one_div (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)), hbin]
  field_simp [hcb_ne]

/-- **Theorem 6 of `arXiv:2411.11849v1`** in `tsum` form. -/
theorem tsum_two_pow_div_mul_add_one_centralBinom (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ))) =
      (1 / (Nat.centralBinom m' : ℂ)) *
        (((m' : ℂ) - 1 / 2) * (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) + 1) :=
  (hasSum_two_pow_div_mul_add_one_centralBinom m').tsum_eq

/-- First specialization of Theorem 6 ($m' = 0$, line 374 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)\binom{2n}{n}} = \frac{\pi^2}{4} + 1.$$ -/
theorem tsum_two_pow_div_mul_add_one_centralBinom_zero :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.centralBinom (m + 1) : ℂ))) =
      (Real.pi : ℂ) ^ 2 / 4 + 1 := by
  have h := tsum_two_pow_div_mul_add_one_centralBinom 0
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    Nat.cast_zero, oddGenHarmonic_zero_right, mul_zero, zero_sub] at h
  rw [h, riemannZeta_two]
  ring

/-- Second specialization of Theorem 6 ($m' = 1$, line 375 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)^2 \binom{2(n + 1)}{n + 1}} =
\frac{3}{2} - \frac{\pi^2}{8}.$$ -/
theorem tsum_two_pow_div_mul_add_one_centralBinom_one :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 2) : ℂ))) =
      3 / 2 - (Real.pi : ℂ) ^ 2 / 8 := by
  have h := tsum_two_pow_div_mul_add_one_centralBinom 1
  have hodd1 : oddGenHarmonic 2 ((1 : ℕ) : ℂ) = 1 := by
    rw [oddGenHarmonic_natCast]; simp; norm_num
  have hcb1 : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  have hcongr :
      (∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 1 + 1) : ℂ) * (((m + 1 + 1).choose 1) : ℂ))) =
        ∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 *
              (Nat.centralBinom (m + 2) : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    have hch : (m + 1 + 1).choose 1 = m + 2 := by simp
    rw [hch]
    push_cast
    ring
  rw [← hcongr, h, hodd1, hcb1, Nat.cast_one, riemannZeta_two]
  ring

/-- Third specialization of Theorem 6 ($m' = 2$, line 376 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)^2(n + 2)\binom{2(n + 2)}{n + 2}} =
\frac{23}{36} - \frac{\pi^2}{16}.$$ -/
theorem tsum_two_pow_div_mul_add_one_centralBinom_two :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 3) : ℂ))) =
      23 / 36 - (Real.pi : ℂ) ^ 2 / 16 := by
  have h := congrArg ((1 / 2 : ℂ) * ·) (tsum_two_pow_div_mul_add_one_centralBinom 2)
  have hodd2 : oddGenHarmonic 2 ((2 : ℕ) : ℂ) = 10 / 9 := by
    have h2 := oddGenHarmonic_natCast 2 2
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton] at h2
    norm_num at h2
    exact h2
  have hcb2 : (Nat.centralBinom 2 : ℂ) = 6 := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    norm_num [Nat.choose]
  have hcongr :
      (1 / 2 : ℂ) *
        (∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 1 + 2) : ℂ) * (((m + 1 + 2).choose 2) : ℂ))) =
        ∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 3) : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hch : 2 * (m + 3).choose 2 = (m + 3) * (m + 2) := by
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.choose_succ_succ,
          Nat.choose_one_right]
        linarith
    have hchC : (2 : ℂ) * (((m + 3).choose 2) : ℂ) =
        ((m + 3 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) := by
      exact_mod_cast hch
    have hd1 :
        ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 3) : ℂ) * (((m + 3).choose 2) : ℂ) ≠ 0 := by
      exact_mod_cast (show (m + 1) * (m + 2) * (m + 3).centralBinom * (m + 3).choose 2 ≠ 0 from
        mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero (m + 1)))
          (Nat.centralBinom_pos (m + 3)).ne') (Nat.choose_pos (by omega)).ne')
    have hd2 :
        ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 3) : ℂ) ≠ 0 := by
      exact_mod_cast (show (m + 1) * (m + 2) ^ 2 * (m + 3) * (m + 3).centralBinom ≠ 0 from
        mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) (pow_ne_zero 2
          (Nat.succ_ne_zero (m + 1)))) (Nat.succ_ne_zero (m + 2)))
          (Nat.centralBinom_pos (m + 3)).ne')
    rw [show m + 1 + 2 = m + 3 by omega, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (by norm_num) hd1) hd2]
    calc
      1 * (2 : ℂ) ^ (2 * (m + 1)) *
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 3) : ℂ))
        = (2 : ℂ) ^ (2 * (m + 1)) *
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.centralBinom (m + 3) : ℂ) *
              (((m + 3 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))) := by ring
      _ = (2 : ℂ) ^ (2 * (m + 1)) *
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.centralBinom (m + 3) : ℂ) *
              ((2 : ℂ) * (((m + 3).choose 2) : ℂ))) := by
            rw [← hchC]
      _ = (2 : ℂ) ^ (2 * (m + 1)) *
            (2 * (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 3) : ℂ) * (((m + 3).choose 2) : ℂ))) := by ring
  rw [← hcongr, h, hodd2, hcb2, Nat.cast_ofNat, riemannZeta_two]
  ring

/-! ### Theorem 7, Corollary 8, and Remarks 9–10 -/

private lemma norm_inv_twoFactor_le (m : ℕ) :
    ‖1 / (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1))‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_natCast]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcast_re : (((m + 1 : ℕ) : ℂ) + 1) = (((m + 1 : ℕ) : ℝ) + 1 : ℝ) := by
    push_cast; rfl
  rw [hcast_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Intermediate derivative identity (`Eq. (38)`, line 395 of `arXiv:2411.11849v1`) in
`HasSum` form: for every complex number $z$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{H_{n + z} - H_z}{n(n + 1)\binom{n + z}{n}} =
\zeta(2) - H_z^{(2)} - 2z\left(\zeta(3) - H_z^{(3)}\right).$$ -/
theorem hasSum_harmonicDiff_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (riemannZeta 2 - genHarmonic 2 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z)) := by
  let a : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) * ((n : ℂ) + 1))
  let F : ℂ → ℂ := fun w ↦ w * (genHarmonic 2 w - riemannZeta 2) + 1
  have ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) :=
    fun m ↦ norm_inv_twoFactor_le m
  have hF : ∀ w : ℂ, -1 < w.re →
      HasSum (fun m : ℕ ↦
        a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)) (F w) := by
    intro w hw
    refine (hasSum_one_div_mul_add_one_gammaChoose hw).congr_fun fun m ↦ ?_
    dsimp [a]
    have hcast : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, div_div]
  have hd_F : HasDerivAt F
      (-(riemannZeta 2 - genHarmonic 2 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z))) z := by
    have hz_shift : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
      simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using not_neg_natCast_of_neg_one_lt_re hz j
    have hd_h2 := (hasDerivAt_genHarmonic (r := 2) (by decide) hz_shift).sub_const
      (riemannZeta 2)
    have hmul := ((hasDerivAt_id' z).mul hd_h2).add_const (1 : ℂ)
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceAdd]
    ring
  have hd_series := (hasSum_deriv_tsum_div_gammaChoose zero_le_one ha hF hz).neg
  rw [hd_F.deriv, neg_neg] at hd_series
  refine hd_series.congr_fun fun m ↦ ?_
  dsimp [a]
  have hcast : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast]
  ring

/-- Intermediate derivative identity (`Eq. (38)`, line 395 of `arXiv:2411.11849v1`) in
`tsum` form. -/
theorem tsum_harmonicDiff_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      riemannZeta 2 - genHarmonic 2 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z) :=
  (hasSum_harmonicDiff_div_mul_add_one_gammaChoose hz).tsum_eq

/-- **Theorem 7 (`Eq. (35)` of `arXiv:2411.11849v1`)** in `HasSum` form: for every
complex number $z$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{H_{n + z}}{n(n + 1)\binom{n + z}{n}} =
\left(\zeta(2) - H_z^{(2)}\right)\left(1 - z H_z\right) + H_z -
2z\left(\zeta(3) - H_z^{(3)}\right).$$ -/
theorem hasSum_harmonic_add_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((riemannZeta 2 - genHarmonic 2 z) * (1 - z * genHarmonic 1 z) +
        genHarmonic 1 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z)) := by
  have hadd := (hasSum_harmonicDiff_div_mul_add_one_gammaChoose hz).add
    ((hasSum_one_div_mul_add_one_gammaChoose hz).mul_left (genHarmonic 1 z))
  rw [show (riemannZeta 2 - genHarmonic 2 z) * (1 - z * genHarmonic 1 z) +
      genHarmonic 1 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z) =
      (riemannZeta 2 - genHarmonic 2 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z)) +
        genHarmonic 1 z * (z * (genHarmonic 2 z - riemannZeta 2) + 1) by ring]
  refine hadd.congr_fun fun m ↦ ?_
  ring

/-- **Theorem 7 (`Eq. (35)` of `arXiv:2411.11849v1`)** in `tsum` form. -/
theorem tsum_harmonic_add_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      (riemannZeta 2 - genHarmonic 2 z) * (1 - z * genHarmonic 1 z) +
        genHarmonic 1 z - 2 * z * (riemannZeta 3 - genHarmonic 3 z) :=
  (hasSum_harmonic_add_div_mul_add_one_gammaChoose hz).tsum_eq

/-- First specialization of Theorem 7 ($z = 0$, Remark 9 of
`arXiv:2411.11849v1`, Chu's identity) in `HasSum` form:
$$\sum_{n=1}^\infty \frac{H_n}{n(n + 1)} = \frac{\pi^2}{6}.$$ -/
theorem hasSum_harmonic_div_mul_add_one :
    HasSum
      (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)))
      ((Real.pi : ℂ) ^ 2 / 6) := by
  have h := hasSum_harmonic_add_div_mul_add_one_gammaChoose (z := 0) (by norm_num)
  simp only [add_zero, genHarmonic_one_natCast, gammaChoose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one, genHarmonic_zero_right, sub_zero, mul_zero, zero_mul,
    riemannZeta_two] at h
  exact h

/-- First specialization of Theorem 7 ($z = 0$, Remark 9) in `tsum` form:
$$\sum_{n=1}^\infty \frac{H_n}{n(n + 1)} = \frac{\pi^2}{6}.$$ -/
theorem tsum_harmonic_div_mul_add_one :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))) =
      (Real.pi : ℂ) ^ 2 / 6 :=
  hasSum_harmonic_div_mul_add_one.tsum_eq

/-- Second specialization of Theorem 7 ($z = 1$, line 389 of
`arXiv:2411.11849v1`) in `HasSum` form:
$$\sum_{n=1}^\infty \frac{H_n}{n(n + 1)^2} = \zeta(2) - \zeta(3).$$ -/
theorem hasSum_harmonic_div_mul_add_one_sq :
    HasSum
      (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2))
      (riemannZeta 2 - riemannZeta 3) := by
  have h1 := hasSum_harmonic_add_div_mul_add_one_gammaChoose (z := 1) (by norm_num)
  have hh1 : genHarmonic 1 (1 : ℂ) = 1 := by
    simpa [Nat.cast_one] using genHarmonic_one_natCast 1
  have hh2 : genHarmonic 2 (1 : ℂ) = 1 := by
    simpa [Nat.cast_one] using genHarmonic_natCast 2 1
  have hh3 : genHarmonic 3 (1 : ℂ) = 1 := by
    simpa [Nat.cast_one] using genHarmonic_natCast 3 1
  have h1' :
      HasSum
        (fun m : ℕ ↦
          ((harmonic (m + 1) : ℂ) + 1 / ((m + 2 : ℕ) : ℂ)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2))
        (3 - 2 * riemannZeta 3) := by
    have hrhs :
        (3 : ℂ) - 2 * riemannZeta 3 =
          (riemannZeta 2 - genHarmonic 2 1) * (1 - 1 * genHarmonic 1 1) +
            genHarmonic 1 1 - 2 * 1 * (riemannZeta 3 - genHarmonic 3 1) := by
      rw [hh1, hh2, hh3]
      ring
    rw [hrhs]
    refine h1.congr_fun fun m ↦ ?_
    have harg : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    have hch : gammaChoose ((m + 2 : ℕ) : ℂ) ((m + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := by
      rw [gammaChoose_natCast]
      have hc : (m + 2).choose (m + 1) = m + 2 := by
        rw [← Nat.choose_symm (by omega), show m + 2 - (m + 1) = 1 by omega,
          Nat.choose_one_right]
      exact_mod_cast hc
    rw [harg, hch, genHarmonic_one_natCast (m + 2), harmonic_succ (m + 1)]
    push_cast
    ring
  have htel :
      HasSum (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℂ) - 1 / ((m + 2 : ℕ) : ℂ)) 1 := by
    have hsumm :
        Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℂ) - 1 / ((m + 2 : ℕ) : ℂ)) := by
      refine Summable.of_norm_bounded
        (Harmonic.summable_one_div_nat_add_one_pow (n := 2) (by decide)) fun m ↦ ?_
      have hdiff : 1 / ((m + 1 : ℕ) : ℂ) - 1 / ((m + 2 : ℕ) : ℂ) =
          1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)) := by
        push_cast
        have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        field_simp [hm1, hm2]; ring
      rw [hdiff, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hle : ((m : ℝ) + 1) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
    have ht :
        Tendsto
          (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℂ) - 1 / ((m + 2 : ℕ) : ℂ)))
          atTop (𝓝 1) := by
      have hpart (N : ℕ) :
          (∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℂ) - 1 / ((m + 2 : ℕ) : ℂ))) =
            1 - 1 / ((N + 1 : ℕ) : ℂ) := by
        have hs := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ)) N
        simpa [Nat.add_assoc] using hs
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun N : ℕ ↦ ‖1 / ((N + 1 : ℕ) : ℂ)‖) =
            fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1) := by
          ext N
          rw [norm_div, norm_one, Complex.norm_natCast]
          push_cast; rfl
        rw [hnorm]
        exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hh := hsumm.hasSum
    rwa [tendsto_nhds_unique hh.tendsto_sum_nat ht] at hh
  have hz2 : HasSum (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℂ) ^ 2) (riemannZeta 2 - 1) := by
    have hsumm : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ 2) := by
      refine Summable.of_norm_bounded
        (Harmonic.summable_one_div_nat_add_one_pow (n := 2) (by decide)) fun k ↦ ?_
      simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]
      push_cast; exact le_rfl
    have hzeta2 : HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ 2) (riemannZeta 2) := by
      have hsum := hsumm.hasSum
      have heq : (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℂ) ^ 2) = riemannZeta 2 := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          riemannZeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
        refine tsum_congr fun k ↦ ?_
        norm_cast
      rwa [heq] at hsum
    have hzeta2' :
        HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ 2)
          ((riemannZeta 2 - 1) + ∑ i ∈ Finset.range 1, 1 / ((i + 1 : ℕ) : ℂ) ^ 2) := by
      simpa [Finset.sum_range_one] using hzeta2
    have h := (hasSum_nat_add_iff 1).mpr hzeta2'
    refine h.congr_fun fun m ↦ ?_
    push_cast; ring
  have hz3 : HasSum (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℂ) ^ 3) (riemannZeta 3 - 1) := by
    have hsumm : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ 3) := by
      refine Summable.of_norm_bounded
        (Harmonic.summable_one_div_nat_add_one_pow (n := 3) (by decide)) fun k ↦ ?_
      simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]
      push_cast; exact le_rfl
    have hzeta3 : HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ 3) (riemannZeta 3) := by
      have hsum := hsumm.hasSum
      have heq : (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℂ) ^ 3) = riemannZeta 3 := by
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
          riemannZeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
        refine tsum_congr fun k ↦ ?_
        norm_cast
      rwa [heq] at hsum
    have hzeta3' :
        HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ 3)
          ((riemannZeta 3 - 1) + ∑ i ∈ Finset.range 1, 1 / ((i + 1 : ℕ) : ℂ) ^ 3) := by
      simpa [Finset.sum_range_one] using hzeta3
    have h := (hasSum_nat_add_iff 1).mpr hzeta3'
    refine h.congr_fun fun m ↦ ?_
    push_cast; ring
  have hrem :
      HasSum (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 3))
        (3 - riemannZeta 2 - riemannZeta 3) := by
    rw [show (3 : ℂ) - riemannZeta 2 - riemannZeta 3 =
        1 - (riemannZeta 2 - 1) - (riemannZeta 3 - 1) by ring]
    refine ((htel.sub hz2).sub hz3).congr_fun fun m ↦ ?_
    push_cast
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    field_simp [hm1, hm2]
    ring
  rw [show riemannZeta 2 - riemannZeta 3 =
      (3 - 2 * riemannZeta 3) - (3 - riemannZeta 2 - riemannZeta 3) by ring]
  refine (h1'.sub hrem).congr_fun fun m ↦ ?_
  push_cast
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  field_simp [hm1, hm2]
  ring

/-- Second specialization of Theorem 7 ($z = 1$) in `tsum` form:
$$\sum_{n=1}^\infty \frac{H_n}{n(n + 1)^2} = \zeta(2) - \zeta(3).$$ -/
theorem tsum_harmonic_div_mul_add_one_sq :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2)) =
      riemannZeta 2 - riemannZeta 3 :=
  hasSum_harmonic_div_mul_add_one_sq.tsum_eq

/-- Remark 10 of `arXiv:2411.11849v1` (line 414):
$$\sum_{n=1}^\infty \frac{H_n}{n^2 (n + 1)^2} = 3\,\zeta(3) - 2\,\zeta(2).$$ -/
theorem tsum_harmonic_div_sq_mul_add_one_sq :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ) ^ 2)) =
      3 * riemannZeta 3 - 2 * riemannZeta 2 := by
  have heuler12_real :
      HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)
        (2 * (riemannZeta 3).re) := by
    have h12 := Harmonic.linearEulerSum_one_two
    rw [Harmonic.linearEulerSum_def] at h12
    have hsumm :
        Summable (fun m : ℕ ↦ (harmonic (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine (Harmonic.summable_linearEulerSum (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)).congr
        fun m ↦ ?_
      rw [Nat.cast_one, Harmonic.genHarmonic_one]
      push_cast; rfl
    have htsum_eq :
        (∑' m : ℕ, (harmonic (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) =
          2 * (riemannZeta 3).re := by
      rw [← h12]
      refine tsum_congr fun m ↦ ?_
      rw [Nat.cast_one, Harmonic.genHarmonic_one]; push_cast; rfl
    have hh := hsumm.hasSum
    rwa [htsum_eq] at hh
  have heuler12 :
      HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 2)
        (2 * riemannZeta 3) := by
    have hcast :
        (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 2) =
          fun m : ℕ ↦ (((harmonic (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext m; push_cast; rfl
    rw [hcast, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      ← Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 3)]
    exact_mod_cast heuler12_real
  have hchu :
      HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)))
        (riemannZeta 2) := by
    simpa [riemannZeta_two] using hasSum_harmonic_div_mul_add_one
  have hb4jk2f8 :
      HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)))
        (2 * riemannZeta 3 - riemannZeta 2) := by
    refine (heuler12.sub hchu).congr_fun fun m ↦ ?_
    push_cast
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    field_simp [hm1, hm2]
    ring
  have hdiff := (hb4jk2f8.sub hasSum_harmonic_div_mul_add_one_sq).tsum_eq
  have hcongr :
      (∑' m : ℕ,
          ((harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)) -
            (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2))) =
        ∑' m : ℕ,
          (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ) ^ 2) := by
    refine tsum_congr fun m ↦ ?_
    push_cast
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    field_simp [hm1, hm2]
    ring
  rw [← hcongr, hdiff]
  ring

/-- **Corollary 8 of `arXiv:2411.11849v1`** in `HasSum` form: for every integer $m' \ge 0$,
$$\sum_{n=1}^\infty \frac{2^{2n} O_{n + m'}}{n(n + 1)\binom{2(n + m')}{n + m'}\binom{n + m'}{m'}} =
\frac{1}{2\binom{2m'}{m'}}\left(3\zeta(2) - 4 O_{m'}^{(2)}\right)\left(1 - O_{m'}(2m' - 1)\right) +
\frac{O_{m'}}{\binom{2m'}{m'}} -
\frac{2m' - 1}{2\binom{2m'}{m'}}\left(7\zeta(3) - 8 O_{m'}^{(3)}\right).$$ -/
theorem hasSum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ)))
      ((1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (3 * riemannZeta 2 - 4 * oddGenHarmonic 2 (m' : ℂ)) *
          (1 - oddGenHarmonic 1 (m' : ℂ) * (2 * (m' : ℂ) - 1)) +
        oddGenHarmonic 1 (m' : ℂ) / (Nat.centralBinom m' : ℂ) -
        ((2 * (m' : ℂ) - 1) / (2 * (Nat.centralBinom m' : ℂ))) *
          (7 * riemannZeta 3 - 8 * oddGenHarmonic 3 (m' : ℂ))) := by
  have hz : -1 < ((m' : ℂ) - 1 / 2).re := by
    have hm' : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
    norm_num; linarith
  have hcb_ne : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have hdiff := (hasSum_harmonicDiff_div_mul_add_one_gammaChoose hz).mul_left
    ((2 * (Nat.centralBinom m' : ℂ))⁻¹)
  have hdiff' :
      HasSum
        (fun m : ℕ ↦
          (2 : ℂ) ^ (2 * (m + 1)) *
            (oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) - oddGenHarmonic 1 (m' : ℂ)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ)))
        ((1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (3 * riemannZeta 2 - 4 * oddGenHarmonic 2 (m' : ℂ) -
            (2 * (m' : ℂ) - 1) * (7 * riemannZeta 3 - 8 * oddGenHarmonic 3 (m' : ℂ)))) := by
    have hh2 : genHarmonic 2 ((m' : ℂ) - 1 / 2) =
        -2 * riemannZeta 2 + 4 * oddGenHarmonic 2 (m' : ℂ) := by
      simpa using genHarmonic_two_intCast_sub_half (m' : ℤ)
    have hh3 : genHarmonic 3 ((m' : ℂ) - 1 / 2) =
        -6 * riemannZeta 3 + 8 * oddGenHarmonic 3 (m' : ℂ) := by
      have h3 := genHarmonic_succ_intCast_sub_half 2 (m' : ℤ)
      rw [Nat.cast_ofNat, show (2 : ℂ) + 1 = 3 by norm_num,
        show (2 : ℂ) ^ (2 + 1) = 8 by norm_num, genHarmonic_three_neg_one_half] at h3
      linear_combination h3
    have hrhs1 :
        (1 / (2 * (Nat.centralBinom m' : ℂ))) *
            (3 * riemannZeta 2 - 4 * oddGenHarmonic 2 (m' : ℂ) -
              (2 * (m' : ℂ) - 1) * (7 * riemannZeta 3 - 8 * oddGenHarmonic 3 (m' : ℂ))) =
          (2 * (Nat.centralBinom m' : ℂ))⁻¹ *
            (riemannZeta 2 - genHarmonic 2 ((m' : ℂ) - 1 / 2) -
              2 * ((m' : ℂ) - 1 / 2) * (riemannZeta 3 - genHarmonic 3 ((m' : ℂ) - 1 / 2))) := by
      rw [hh2, hh3]
      field_simp [hcb_ne]
      ring
    rw [hrhs1]
    refine hdiff.congr_fun fun m ↦ ?_
    have harg : ((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2) =
        ((m + 1 + m' : ℕ) : ℂ) - 1 / 2 := by
      push_cast; ring
    have hh1_nm : genHarmonic 1 (((m + 1 + m' : ℕ) : ℂ) - 1 / 2) =
        2 * oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) - 2 * (Real.log 2 : ℂ) := by
      simpa using genHarmonic_one_intCast_sub_half ((m + 1 + m' : ℕ) : ℤ)
    have hh1_m : genHarmonic 1 ((m' : ℂ) - 1 / 2) =
        2 * oddGenHarmonic 1 (m' : ℂ) - 2 * (Real.log 2 : ℂ) := by
      simpa using genHarmonic_one_intCast_sub_half (m' : ℤ)
    have hbin := inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m'
    rw [harg, hh1_nm, hh1_m, div_eq_mul_one_div _ (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
      gammaChoose (((m + 1 + m' : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)),
      one_div_mul_eq_one_div_mul_one_div (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)),
      ← harg, hbin]
    push_cast
    field_simp [hcb_ne]
    ring
  have hthm6 := (hasSum_two_pow_div_mul_add_one_centralBinom m').mul_left
    (oddGenHarmonic 1 (m' : ℂ))
  have hrhs2 :
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (3 * riemannZeta 2 - 4 * oddGenHarmonic 2 (m' : ℂ)) *
          (1 - oddGenHarmonic 1 (m' : ℂ) * (2 * (m' : ℂ) - 1)) +
        oddGenHarmonic 1 (m' : ℂ) / (Nat.centralBinom m' : ℂ) -
        ((2 * (m' : ℂ) - 1) / (2 * (Nat.centralBinom m' : ℂ))) *
          (7 * riemannZeta 3 - 8 * oddGenHarmonic 3 (m' : ℂ)) =
        (1 / (2 * (Nat.centralBinom m' : ℂ))) *
            (3 * riemannZeta 2 - 4 * oddGenHarmonic 2 (m' : ℂ) -
              (2 * (m' : ℂ) - 1) * (7 * riemannZeta 3 - 8 * oddGenHarmonic 3 (m' : ℂ))) +
          oddGenHarmonic 1 (m' : ℂ) *
            ((1 / (Nat.centralBinom m' : ℂ)) *
              (((m' : ℂ) - 1 / 2) * (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) + 1)) := by
    field_simp [hcb_ne]
    ring
  rw [hrhs2]
  refine (hdiff'.add hthm6).congr_fun fun m ↦ ?_
  ring

/-- **Corollary 8 of `arXiv:2411.11849v1`** in `tsum` form. -/
theorem tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ))) =
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (3 * riemannZeta 2 - 4 * oddGenHarmonic 2 (m' : ℂ)) *
          (1 - oddGenHarmonic 1 (m' : ℂ) * (2 * (m' : ℂ) - 1)) +
        oddGenHarmonic 1 (m' : ℂ) / (Nat.centralBinom m' : ℂ) -
        ((2 * (m' : ℂ) - 1) / (2 * (Nat.centralBinom m' : ℂ))) *
          (7 * riemannZeta 3 - 8 * oddGenHarmonic 3 (m' : ℂ)) :=
  (hasSum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom m').tsum_eq

/-- First specialization of Corollary 8 ($m' = 0$, line 428 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n} O_n}{n(n + 1)\binom{2n}{n}} =
\frac{\pi^2}{4} + \frac{7}{2}\zeta(3).$$ -/
theorem tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom_zero :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.centralBinom (m + 1) : ℂ))) =
      (Real.pi : ℂ) ^ 2 / 4 + 7 / 2 * riemannZeta 3 := by
  have h := tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom 0
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    Nat.cast_zero, oddGenHarmonic_zero_right, mul_zero, sub_zero, zero_div] at h
  rw [h, riemannZeta_two]
  ring

/-- Second specialization of Corollary 8 ($m' = 1$, line 429 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n} O_{n + 1}}{n(n + 1)^2\binom{2(n + 1)}{n + 1}} =
\frac{5}{2} - \frac{7}{4}\zeta(3).$$ -/
theorem tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom_one :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 2 : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 2) : ℂ))) =
      5 / 2 - 7 / 4 * riemannZeta 3 := by
  have h := tsum_two_pow_mul_oddHarmonic_div_mul_add_one_centralBinom 1
  have hodd1 : oddGenHarmonic 1 ((1 : ℕ) : ℂ) = 1 := by
    rw [oddGenHarmonic_natCast]; simp; norm_num
  have hodd2 : oddGenHarmonic 2 ((1 : ℕ) : ℂ) = 1 := by
    rw [oddGenHarmonic_natCast]; simp; norm_num
  have hodd3 : oddGenHarmonic 3 ((1 : ℕ) : ℂ) = 1 := by
    rw [oddGenHarmonic_natCast]; simp; norm_num
  have hcb1 : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  have hcongr :
      (∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 + 1 : ℕ) : ℂ) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 1 + 1) : ℂ) * (((m + 1 + 1).choose 1) : ℂ))) =
        ∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 2 : ℕ) : ℂ) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 *
              (Nat.centralBinom (m + 2) : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    have hch : (m + 1 + 1).choose 1 = m + 2 := by simp
    rw [hch, show m + 1 + 1 = m + 2 by omega]
    push_cast
    ring
  rw [← hcongr, h, hodd1, hodd2, hodd3, hcb1, Nat.cast_one]
  ring

/-! ### Theorem 9 and Remark 11 -/

/-- **Theorem 9 of `arXiv:2411.11849v1`** (line 439) in `HasSum` form: for every complex number
$z$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty
\frac{(H_{n + z} - H_z)^2 + H_{n + z}^{(2)} - H_z^{(2)}}{n(n + 1)\binom{n + z}{z}} =
4\left(\zeta(3) - H_z^{(3)}\right) - 6z\left(\zeta(4) - H_z^{(4)}\right).$$ -/
theorem hasSum_second_harmonicDiff_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z))
      (4 * (riemannZeta 3 - genHarmonic 3 z) - 6 * z * (riemannZeta 4 - genHarmonic 4 z)) := by
  let a : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) * ((n : ℂ) + 1))
  let G : ℂ → ℂ := fun w ↦
    riemannZeta 2 - genHarmonic 2 w - 2 * w * (riemannZeta 3 - genHarmonic 3 w)
  have ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) :=
    fun m ↦ norm_inv_twoFactor_le m
  have hG : ∀ w : ℂ, -1 < w.re →
      HasSum (fun m : ℕ ↦
        a (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ))) (G w) := by
    intro w hw
    refine (hasSum_harmonicDiff_div_mul_add_one_gammaChoose hw).congr_fun fun m ↦ ?_
    dsimp [a]
    have hcast : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
    ring
  have hd_G : HasDerivAt
      (fun w : ℂ ↦ riemannZeta 2 - genHarmonic 2 w - 2 * w * (riemannZeta 3 - genHarmonic 3 w))
      (-(4 * (riemannZeta 3 - genHarmonic 3 z) -
        6 * z * (riemannZeta 4 - genHarmonic 4 z))) z := by
    have hz_shift : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
      simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using not_neg_natCast_of_neg_one_lt_re hz j
    have hd_h2 := (hasDerivAt_genHarmonic (r := 2) (by decide) hz_shift).const_sub
      (riemannZeta 2)
    have hd_h3 := (hasDerivAt_genHarmonic (r := 3) (by decide) hz_shift).const_sub
      (riemannZeta 3)
    have hprod := (hasDerivAt_id' z).mul hd_h3
    refine ((hd_h2.sub (hprod.const_mul (2 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp; ring)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceAdd]
    ring
  have hd_series := hasSum_second_deriv_tsum_div_gammaChoose zero_le_one ha hG hz
  have hd_eq : deriv G z = deriv
      (fun w : ℂ ↦ riemannZeta 2 - genHarmonic 2 w - 2 * w * (riemannZeta 3 - genHarmonic 3 w)) z :=
    rfl
  rw [hd_eq, hd_G.deriv, neg_neg] at hd_series
  refine hd_series.congr_fun fun m ↦ ?_
  dsimp [a]
  have hcast : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, ← gammaChoose_natCast_add_natCast (m + 1) z]
  ring

/-- **Theorem 9 of `arXiv:2411.11849v1`** in `tsum` form. -/
theorem tsum_second_harmonicDiff_div_mul_add_one_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z)) =
      4 * (riemannZeta 3 - genHarmonic 3 z) - 6 * z * (riemannZeta 4 - genHarmonic 4 z) :=
  (hasSum_second_harmonicDiff_div_mul_add_one_gammaChoose hz).tsum_eq

/-- First specialization of Theorem 9 ($z = 0$, line 444 of
`arXiv:2411.11849v1`) in `HasSum` form:
$$\sum_{n=1}^\infty \frac{H_n^2 + H_n^{(2)}}{n(n + 1)} = 4\,\zeta(3).$$ -/
theorem hasSum_harmonic_sq_add_two_div_mul_add_one :
    HasSum
      (fun m : ℕ ↦
        ((harmonic (m + 1) : ℂ) ^ 2 + genHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)))
      (4 * riemannZeta 3) := by
  have h := hasSum_second_harmonicDiff_div_mul_add_one_gammaChoose (z := 0) (by norm_num)
  have hchoose_zero : ∀ m : ℕ, gammaChoose ((m + 1 : ℕ) : ℂ) 0 = 1 := fun m ↦ by
    simpa [Nat.cast_zero] using gammaChoose_natCast (m + 1) 0
  simp only [add_zero, genHarmonic_one_natCast, genHarmonic_zero_right, sub_zero,
    hchoose_zero, mul_one, mul_zero, zero_mul] at h
  exact h

/-- First specialization of Theorem 9 ($z = 0$) in `tsum` form:
$$\sum_{n=1}^\infty \frac{H_n^2 + H_n^{(2)}}{n(n + 1)} = 4\,\zeta(3).$$ -/
theorem tsum_harmonic_sq_add_two_div_mul_add_one :
    (∑' m : ℕ,
        ((harmonic (m + 1) : ℂ) ^ 2 + genHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))) =
      4 * riemannZeta 3 :=
  hasSum_harmonic_sq_add_two_div_mul_add_one.tsum_eq

/-- Second specialization of Theorem 9 ($z = -1/2$, line 445 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n}\left(O_n^2 + O_n^{(2)}\right)}{n(n + 1)\binom{2n}{n}} =
\frac{\pi^4}{8} + 7\,\zeta(3).$$ -/
theorem tsum_two_pow_mul_oddHarmonic_sq_add_two_div_mul_add_one :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) *
            (oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) ^ 2 + oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.centralBinom (m + 1) : ℂ))) =
      (Real.pi : ℂ) ^ 4 / 8 + 7 * riemannZeta 3 := by
  have h := congrArg ((1 / 4 : ℂ) * ·)
    (tsum_second_harmonicDiff_div_mul_add_one_gammaChoose (z := -1 / 2) (by norm_num))
  have hcongr :
      (1 / 4 : ℂ) *
        (∑' m : ℕ,
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + (-1 / 2)) - genHarmonic 1 (-1 / 2)) ^ 2 +
              (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + (-1 / 2)) - genHarmonic 2 (-1 / 2))) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
              gammaChoose (((m + 1 : ℕ) : ℂ) + (-1 / 2)) (-1 / 2))) =
        ∑' m : ℕ,
          (2 : ℂ) ^ (2 * (m + 1)) *
            (oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) ^ 2 + oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.centralBinom (m + 1) : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have harg : ((m + 1 : ℕ) : ℂ) + (-1 / 2) = ((m + 1 : ℕ) : ℂ) - 1 / 2 := by ring
    have hh1 : genHarmonic 1 (((m + 1 : ℕ) : ℂ) - 1 / 2) - genHarmonic 1 (-1 / 2) =
        2 * oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) := by
      simpa using genHarmonic_sub_half_sub 1 ((m + 1 : ℕ) : ℂ)
    have hh2 : genHarmonic 2 (((m + 1 : ℕ) : ℂ) - 1 / 2) - genHarmonic 2 (-1 / 2) =
        4 * oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ) := by
      have h2 := genHarmonic_sub_half_sub 2 ((m + 1 : ℕ) : ℂ)
      rw [show (2 : ℂ) ^ 2 = 4 by norm_num] at h2
      exact h2
    have hsym := gammaChoose_natCast_add_natCast (m + 1) (-1 / 2 : ℂ)
    have hbin := inv_gammaChoose_natCast_sub_half (m + 1)
    rw [← hsym, harg, hh1, hh2, ← div_div, ← div_div,
      div_eq_mul_one_div _ (gammaChoose (((m + 1 : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)),
      hbin]
    ring
  rw [← hcongr, h, genHarmonic_three_neg_one_half, genHarmonic_four_neg_one_half, riemannZeta_four]
  ring

/-- **Remark 11 of `arXiv:2411.11849v1`** (line 459) in `HasSum` form, obtained by subtracting
Xu's identity (`hasSum_genHarmonic_two_div_mul_add_one`) from Theorem 9 (`Eq. (44)`):
$$\sum_{n=1}^\infty \frac{H_n^2}{n(n + 1)} = 3\,\zeta(3).$$ -/
theorem hasSum_harmonic_sq_div_mul_add_one :
    HasSum
      (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)))
      (3 * riemannZeta 3) := by
  have hxu :
      HasSum
        (fun m : ℕ ↦
          genHarmonic 2 ((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)))
        (riemannZeta 3) := by
    have hcast :
        (fun m : ℕ ↦
          genHarmonic 2 ((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))) =
          fun m : ℕ ↦
            ((Harmonic.genHarmonic (m + 1) 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℝ) : ℂ) := by
      ext m
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, genHarmonic_natCast_eq_real]
      push_cast; rfl
    rw [hcast, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      ← Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 3)]
    exact_mod_cast hasSum_genHarmonic_two_div_mul_add_one
  rw [show 3 * riemannZeta 3 = 4 * riemannZeta 3 - riemannZeta 3 by ring]
  refine (hasSum_harmonic_sq_add_two_div_mul_add_one.sub hxu).congr_fun fun m ↦ ?_
  ring

/-- **Remark 11 of `arXiv:2411.11849v1`** (line 459) in `tsum` form:
$$\sum_{n=1}^\infty \frac{H_n^2}{n(n + 1)} = 3\,\zeta(3).$$ -/
theorem tsum_harmonic_sq_div_mul_add_one :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))) =
      3 * riemannZeta 3 :=
  hasSum_harmonic_sq_div_mul_add_one.tsum_eq

end Papers.arxiv_2411_11849
