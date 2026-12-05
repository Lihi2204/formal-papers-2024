module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "On reverse
   Markov-Nikol'skii inequalities for polynomials with restricted zeros", arXiv:2405.19158,
   https://arxiv.org/abs/2405.19158, DOI: https://doi.org/10.1016/j.jat.2024.106097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19158.Defs
public import Papers.arxiv_2405_19158.JacobiExtremal

/-!
# Order-Sharpness of Reverse Markov–Nikol'skii Inequalities (`arXiv:2405.19158v1`)

Two-sided $L^p$, weighted $L^p$, uniform $L^\infty$, and canonical `MeasureTheory.lpNorm`
degree-order sharpness asymptotics on $[-1, 1]$ for the extremal symmetric Jacobi polynomial
family $Q_n(x) = (1 - x^2)^n \in \Pi_{2n} \subseteq \Pi_{2n}(D^+)$.

## Main declarations

- `isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow`,
  `isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_weighted`.
- `isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly`,
  `isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_sqrt`,
  `isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_one_sub_sq`,
  `isTheta_sSup_abs_eval_derivative_derivative_jacobiSymmetricPoly_mul_sqrt`.
- `isTheta_lpNorm_jacobiSymmetricPolyComplex`,
  `isTheta_lpNorm_derivative_jacobiSymmetricPolyComplex`,
  `isTheta_lpNorm_derivative_jacobiSymmetricPolyComplex_div`,
  `isTheta_lpNorm_derivative_mul_sqrt_jacobiSymmetricPolyComplex_div`,
  `isTheta_lpNorm_derivative_geom_mean_jacobiSymmetricPolyComplex_div`,
  `isTheta_lpNorm_second_derivative_jacobiSymmetricPolyComplex`,
  `isTheta_lpNorm_second_derivative_jacobiSymmetricPolyComplex_div`.

## Source correspondence

- `main.tex` (`arXiv:2405.19158v1`, lines 79–85 and 164–175):
  - Line 174: `isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow`,
    `isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_weighted`.
  - Lines 164–166 (order-sharpness of `\label{Theorem 1}`, `\label{Theorem 2}`, `\label{Cor 1}`,
    `\label{Cor 2}`): `isTheta_lpNorm_derivative_jacobiSymmetricPolyComplex_div`,
    `isTheta_lpNorm_derivative_geom_mean_jacobiSymmetricPolyComplex_div`,
    `isTheta_lpNorm_derivative_mul_sqrt_jacobiSymmetricPolyComplex_div`,
    `isTheta_lpNorm_second_derivative_jacobiSymmetricPolyComplex_div`.
-/

public section

namespace Papers.arxiv_2405_19158

open Polynomial Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Polynomial ENNReal Topology

/-! ### Two-Sided $L^p$ and Weighted $L^p$ Second-Derivative Integral Order-Sharpness -/

private lemma exp_neg_two_le_one_sub_inv_rpow {M : ℝ} (hM : 2 ≤ M) :
    Real.exp (-2) ≤ (1 - 1 / M) ^ M := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have h1M : 0 < 1 - 1 / M := sub_pos.mpr ((div_lt_one hM0).mpr (by linarith))
  have hlog : Real.log ((1 - 1 / M)⁻¹) ≤ 2 / M := by
    rw [show (1 - 1 / M)⁻¹ = 1 + 1 / (M - 1) by field_simp; ring]
    calc Real.log (1 + 1 / (M - 1)) ≤ 1 + 1 / (M - 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (M - 1) := by ring
      _ ≤ 2 / M := by rw [div_le_div_iff₀ hM1 hM0]; linarith
  rw [Real.log_inv] at hlog
  have h2 := mul_le_mul_of_nonneg_right hlog hM0.le
  rw [div_mul_cancel₀ _ hM0.ne'] at h2
  rw [Real.rpow_def_of_pos h1M]; exact Real.exp_le_exp.mpr (by linarith)

private lemma integral_sub_Icc_le_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ x in (0 : ℝ)..δ, f x ≤ ∫ x in (-1 : ℝ)..1, f x := by
  have h1 : ∫ x in (0 : ℝ)..δ, f x ≤ ∫ x in (0 : ℝ)..1, f x := by
    have h0 : 0 ≤ ∫ x in δ..1, f x :=
      intervalIntegral.integral_nonneg hδ1 fun x hx ↦ hf0 x ⟨by linarith [hx.1], hx.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 δ)
      (hf.intervalIntegrable δ 1)]; linarith
  have h2 : ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in (-1 : ℝ)..1, f x := by
    have h0 : 0 ≤ ∫ x in (-1 : ℝ)..0, f x :=
      intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 0) fun x hx ↦
        hf0 x ⟨hx.1, by linarith [hx.2]⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
      (hf.intervalIntegrable 0 1)]; linarith
  exact h1.trans h2

private lemma jacobiSecondDeriv_core_bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < 1 / (2 * √(2 * (n : ℝ) - 1)) ∧ 1 / (2 * √(2 * (n : ℝ) - 1)) < 1 ∧
      1 / (2 * √2) * (n : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 / (2 * √(2 * (n : ℝ) - 1)) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_gt : 2 < √(2 * (n : ℝ) - 1) := by rw [lt_sqrt zero_le_two]; linarith
  have hsqrt_le : √(2 * (n : ℝ) - 1) ≤ √2 * √(n : ℝ) := by
    rw [← sqrt_mul zero_le_two]; exact sqrt_le_sqrt (by linarith)
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  calc 1 / (2 * √2) * (n : ℝ) ^ (-1 / 2 : ℝ) = 1 / (2 * (√2 * √(n : ℝ))) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
        ring
    _ ≤ 1 / (2 * √(2 * (n : ℝ) - 1)) := by gcongr

private lemma jacobiSecondDeriv_core_lower {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / (2 * √(2 * (n : ℝ) - 1)))) :
    (2⁻¹ : ℝ) ≤ 1 - x ^ 2 ∧
      (9 / 8 : ℝ) * (n : ℝ) ≤ |(jacobiSymmetricPoly n).derivative.derivative.eval x| := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hδ₂_lt_one := (jacobiSecondDeriv_core_bounds hn).2.1
  have hx_sq : x ^ 2 ≤ 1 / (4 * (2 * (n : ℝ) - 1)) := by
    calc x ^ 2 ≤ (1 / (2 * √(2 * (n : ℝ) - 1))) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      _ = 1 / (4 * (2 * (n : ℝ) - 1)) := by rw [div_pow, one_pow, mul_pow, sq_sqrt hA.le]; ring
  have hx_sq_quarter : x ^ 2 ≤ 1 / 4 :=
    hx_sq.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hfac1 : 3 / 4 ≤ |x ^ 2 * (2 * (n : ℝ) - 1) - 1| := by
    have hprod : x ^ 2 * (2 * (n : ℝ) - 1) ≤ 1 / 4 := by
      calc x ^ 2 * (2 * (n : ℝ) - 1) ≤ 1 / (4 * (2 * (n : ℝ) - 1)) * (2 * (n : ℝ) - 1) := by gcongr
        _ = 1 / 4 := by field_simp [hA.ne']
    exact le_trans (by linarith) (neg_le_abs _)
  have hbern : 3 / 4 ≤ (1 - x ^ 2) ^ (n - 2) := by
    have hb := one_add_mul_le_pow
      (by nlinarith [hx.1, hx.2, hδ₂_lt_one] : (-2 : ℝ) ≤ -(x ^ 2)) (n - 2)
    have hsub_le : ((n - 2 : ℕ) : ℝ) * x ^ 2 ≤ 1 / 4 := by
      calc ((n - 2 : ℕ) : ℝ) * x ^ 2 ≤ (2 * (n : ℝ) - 1) * (1 / (4 * (2 * (n : ℝ) - 1))) :=
            mul_le_mul (by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith)
              hx_sq (sq_nonneg x) hA.le
        _ = 1 / 4 := by field_simp [hA.ne']
    rw [← sub_eq_add_neg] at hb; linarith
  refine ⟨by linarith, ?_⟩
  rw [eval_derivative_derivative_jacobiSymmetricPoly (by omega), abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
    abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - x ^ 2) (n - 2))]
  calc (9 / 8 : ℝ) * (n : ℝ) = 2 * (n : ℝ) * (3 / 4) * (3 / 4) := by ring
    _ ≤ 2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * |x ^ 2 * (2 * (n : ℝ) - 1) - 1| := by gcongr

private lemma jacobiSecondDeriv_step_integral_lower_isBigO {g : ℕ → ℝ → ℝ} (C p : ℝ) (hC : 0 < C)
    (hg_cont : ∀ n, Continuous (g n)) (hg0 : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g n x)
    (hpt : ∀ n : ℕ, 4 ≤ n → ∀ x ∈ Icc (0 : ℝ) (1 / (2 * √(2 * (n : ℝ) - 1))),
      C * (n : ℝ) ^ p ≤ g n x) :
    (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) =O[atTop] (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1, g n x) := by
  refine IsBigO.of_bound (1 / (2 * √2) * C)⁻¹ ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨hδ₂_pos, hδ₂_lt_one, hδ₂_ge⟩ := jacobiSecondDeriv_core_bounds hn
  set δ₂ : ℝ := 1 / (2 * √(2 * (n : ℝ) - 1))
  have hfull : 1 / (2 * √2) * C * (n : ℝ) ^ (p - 1 / 2) ≤ ∫ x in (-1 : ℝ)..1, g n x := by
    calc 1 / (2 * √2) * C * (n : ℝ) ^ (p - 1 / 2) =
          (1 / (2 * √2) * (n : ℝ) ^ (-1 / 2 : ℝ)) * (C * (n : ℝ) ^ p) := by
            rw [show p - 1 / 2 = (-1 / 2 : ℝ) + p by ring, Real.rpow_add hn_pos]; ring
      _ ≤ δ₂ * (C * (n : ℝ) ^ p) := by gcongr
      _ ≤ ∫ x in (0 : ℝ)..δ₂, g n x := by
          have hle := intervalIntegral.integral_mono_on hδ₂_pos.le
            (intervalIntegrable_const (μ := volume)) ((hg_cont n).intervalIntegrable 0 δ₂)
            (hpt n hn)
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith [hle]
      _ ≤ ∫ x in (-1 : ℝ)..1, g n x :=
          integral_sub_Icc_le_Icc (hg_cont n) (hg0 n) hδ₂_pos.le hδ₂_lt_one.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) (hg0 n))]
  exact (le_inv_mul_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hfull)

/-- Two-sided $L^p$ integral asymptotic for `(jacobiSymmetricPoly n).derivative.derivative` on
$[-1, 1]$: for every $p > 0$, $\int_{-1}^1 |Q_n''(x)|^p\,dx = \Theta(n^{p - 1/2})$. -/
theorem isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow {p : ℝ}
    (hp : 0 < p) :
    (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p)
      =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) := by
  have hbeta := isTheta_beta_add_mul_natCast hp (1 - 2 * p) (c := p - 1 / 2) (by linarith)
  have htail_bigO : (fun n : ℕ ↦ 2 ^ (1 + 2 * p) * (n : ℝ) ^ (2 * p) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * p) * (1 - x ^ 2) ^ (((n - 2 : ℕ) : ℝ) * p)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) := by
    have h_int_theta :
        (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, x ^ (2 * p) * (1 - x ^ 2) ^ (((n - 2 : ℕ) : ℝ) * p))
          =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(p + 1 / 2))) := by
      refine EventuallyEq.trans_isTheta ?_
        ((hbeta.const_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0)).trans_eventuallyEq ?_)
      · filter_upwards [eventually_ge_atTop 2] with n hn
        rw [integral_rpow_mul_one_sub_sq_rpow (by linarith)
            (by linarith [mul_nonneg (Nat.cast_nonneg (n - 2)) hp.le]),
          Nat.cast_sub hn, Nat.cast_ofNat, show (2 * p + 1) / 2 = (p - 1 / 2) + 1 by ring,
          show ((n : ℝ) - 2) * p + 1 = p * (n : ℝ) + (1 - 2 * p) by ring]
        ring
      · filter_upwards with n; congr 1; ring
    have hpref_theta : (fun n : ℕ ↦ 2 ^ (1 + 2 * p) * (n : ℝ) ^ (2 * p)) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 * p)) :=
      (isTheta_const_mul_left (Real.rpow_pos_of_pos two_pos _).ne').mpr isTheta_rfl
    refine (hpref_theta.mul h_int_theta).isBigO.trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  obtain ⟨C₀, hC₀⟩ := (((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) atTop).const_mul_left
    (2 ^ (1 + p))).add htail_bigO).bound
  have h_upper : (fun n : ℕ ↦
      ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) := by
    refine IsBigO.of_bound C₀ ?_
    filter_upwards [eventually_ge_atTop 2, hC₀] with n hn hbound
    have hnonneg_lhs : 0 ≤ ∫ x in (-1 : ℝ)..1,
        |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hlt := integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow_lt hp hn
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_lhs]
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg_lhs.trans hlt.le)] at hbound
    exact hlt.le.trans hbound
  refine ⟨h_upper, jacobiSecondDeriv_step_integral_lower_isBigO ((9 / 8 : ℝ) ^ p) p
    (by positivity)
    (fun _ ↦ (continuous_abs.comp (Polynomial.continuous _)).rpow_const fun _ ↦ Or.inr hp.le)
    (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_⟩
  intro n hn x hx
  rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow (by positivity) (jacobiSecondDeriv_core_lower hn hx).2 hp.le

/-- Weighted $L^p[-1, 1]$ integral order-sharpness for
`(jacobiSymmetricPoly n).derivative.derivative` with weight $(1 - x^2)^{(p - 1)/(2p)}$ for
$1 \le p$: $\int_{-1}^1 (|Q_n''(x)| (1 - x^2)^{(p - 1)/(2p)})^p\,dx = \Theta(n^{p - 1/2})$. -/
theorem isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_weighted
    {p : ℝ} (hp : 1 ≤ p) :
    (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1,
        (|(jacobiSymmetricPoly n).derivative.derivative.eval x| *
          (1 - x ^ 2) ^ ((p - 1) / (2 * p))) ^ p) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) := by
  have hp0 : 0 < p := by linarith
  have hexp_nonneg : 0 ≤ (p - 1) / (2 * p) := div_nonneg (by linarith) (by positivity)
  have hunweighted := isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow hp0
  let fw : ℕ → ℝ → ℝ := fun n x ↦
    (|(jacobiSymmetricPoly n).derivative.derivative.eval x| *
      (1 - x ^ 2) ^ ((p - 1) / (2 * p))) ^ p
  have hfw_cont : ∀ n, Continuous (fw n) := fun n ↦
    ((continuous_abs.comp (Polynomial.continuous _)).mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
        Or.inr hexp_nonneg)).rpow_const fun _ ↦ Or.inr hp0.le
  have hfw_nonneg : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ fw n x := fun n x hx ↦
    Real.rpow_nonneg
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)) p
  have h_upper : (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1, fw n x) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2)) := by
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)) hunweighted.isBigO
    have hu_cont : Continuous
        (fun x : ℝ ↦ |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p) :=
      (continuous_abs.comp (Polynomial.continuous _)).rpow_const fun _ ↦ Or.inr hp0.le
    have hle : ∫ x in (-1 : ℝ)..1, fw n x ≤
        ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hfw_cont n).intervalIntegrable (-1) 1) (hu_cont.intervalIntegrable (-1) 1)
        fun x hx ↦ ?_
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hw_le_one : (1 - x ^ 2) ^ ((p - 1) / (2 * p)) ≤ 1 :=
        Real.rpow_le_one h1x (by nlinarith [sq_nonneg x]) hexp_nonneg
      exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h1x _))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw_le_one (abs_nonneg _)) hp0.le
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) (hfw_nonneg n)),
      abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num)
        fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact hle
  refine ⟨h_upper, jacobiSecondDeriv_step_integral_lower_isBigO
    ((2⁻¹ : ℝ) ^ ((p - 1) / 2) * (9 / 8 : ℝ) ^ p) p (by positivity)
    hfw_cont hfw_nonneg fun n hn x hx ↦ ?_⟩
  obtain ⟨h1x_half, hbase⟩ := jacobiSecondDeriv_core_lower hn hx
  have hw_pow : (2⁻¹ : ℝ) ^ ((p - 1) / 2) ≤ ((1 - x ^ 2) ^ ((p - 1) / (2 * p))) ^ p := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ 1 - x ^ 2),
      show (p - 1) / (2 * p) * p = (p - 1) / 2 by field_simp [hp0.ne']]
    exact Real.rpow_le_rpow (by positivity) h1x_half (by linarith)
  rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (by linarith) _),
    mul_assoc, ← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
  calc (2⁻¹ : ℝ) ^ ((p - 1) / 2) * ((9 / 8 : ℝ) * (n : ℝ)) ^ p =
        ((9 / 8 : ℝ) * (n : ℝ)) ^ p * (2⁻¹ : ℝ) ^ ((p - 1) / 2) := by ring
    _ ≤ |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p *
          ((1 - x ^ 2) ^ ((p - 1) / (2 * p))) ^ p :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hbase hp0.le) hw_pow (by positivity)
        (Real.rpow_nonneg (abs_nonneg _) _)

/-! ### Uniform and Weighted $L^\infty[-1, 1]$ Order-Sharpness -/

private lemma isTheta_sSup_Icc_of_bounds {F : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hF : ∀ n, Continuous (F n)) (hF0 : ∀ n, 0 ≤ F n 0) (hb : ∀ n, 0 ≤ b n)
    (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (N : ℕ)
    (hup : ∀ n, N ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1, F n x ≤ C₂ * b n)
    (hlow : ∀ n, N ≤ n → ∃ x ∈ Icc (-1 : ℝ) 1, C₁ * b n ≤ F n x) :
    (fun n : ℕ ↦ sSup (F n '' Icc (-1 : ℝ) 1)) =Θ[atTop] b := by
  have hnonneg : ∀ n, 0 ≤ sSup (F n '' Icc (-1 : ℝ) 1) := fun n ↦
    le_csSup_of_le (isCompact_Icc.image (hF n)).bddAbove ⟨0, by norm_num, rfl⟩ (hF0 n)
  refine ⟨IsBigO.of_bound C₂ ?_, IsBigO.of_bound C₁⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hsup_le : sSup (F n '' Icc (-1 : ℝ) 1) ≤ C₂ * b n := by
      refine csSup_le ⟨F n 0, 0, by norm_num, rfl⟩ ?_
      rintro y ⟨x, hx, rfl⟩; exact hup n hn x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnonneg n), abs_of_nonneg (hb n)]
    exact hsup_le
  · filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨x, hx, hpt⟩ := hlow n hn
    have hsup_ge := hpt.trans (le_csSup (isCompact_Icc.image (hF n)).bddAbove ⟨x, hx, rfl⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb n), abs_of_nonneg (hnonneg n)]
    exact (le_inv_mul_iff₀ hC₁).mpr (by simpa [mul_comm] using hsup_ge)

private lemma deriv_jacobiSymmetricPoly_upper {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobiSymmetricPoly n).derivative.eval x| ≤ 2 * √2 * √(n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hpow_exp : (1 - x ^ 2) ^ (n - 1) ≤ Real.exp (-(((n - 1 : ℕ) : ℝ) * x ^ 2)) := by
    calc (1 - x ^ 2) ^ (n - 1) ≤ (Real.exp (-x ^ 2)) ^ (n - 1) :=
          pow_le_pow_left₀ h1x (Real.one_sub_le_exp_neg (x ^ 2)) (n - 1)
      _ = Real.exp (-(((n - 1 : ℕ) : ℝ) * x ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hsqrt_nm1 : 0 < √((n - 1 : ℕ) : ℝ) := sqrt_pos.mpr hnm1
  let y : ℝ := √((n - 1 : ℕ) : ℝ) * |x|
  have hy_sq : y ^ 2 = ((n - 1 : ℕ) : ℝ) * x ^ 2 := by
    simp only [y, mul_pow, sq_sqrt hnm1.le, sq_abs]
  have hy_bound : y * Real.exp (-y ^ 2) ≤ 1 := by
    have hle : y ^ 2 ≤ Real.exp (2 * y ^ 2) := by
      have h := Real.add_one_le_exp (2 * y ^ 2); nlinarith [sq_nonneg y]
    have hsq : (y * Real.exp (-y ^ 2)) ^ 2 ≤ 1 := by
      rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -y ^ 2 = -(2 * y ^ 2) by ring,
        Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hle
    exact (le_abs_self _).trans
      ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs, one_pow]))
  have hsqrt_ratio : (n : ℝ) / √((n - 1 : ℕ) : ℝ) ≤ √2 * √(n : ℝ) := by
    have hle : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hsq_le : (n : ℝ) ^ 2 ≤ (√2 * √(n : ℝ)) ^ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [mul_pow, sq_sqrt zero_le_two, sq_sqrt (by linarith)]; nlinarith
    rw [div_le_iff₀ hsqrt_nm1, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      sq_sqrt hnm1.le]
    exact hsq_le
  rw [eval_derivative_jacobiSymmetricPoly, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
    abs_of_nonneg (pow_nonneg h1x (n - 1))]
  calc 2 * (n : ℝ) * |x| * (1 - x ^ 2) ^ (n - 1)
      ≤ 2 * (n : ℝ) * |x| * Real.exp (-y ^ 2) := by rw [hy_sq]; gcongr
    _ = (2 * ((n : ℝ) / √((n - 1 : ℕ) : ℝ))) * (y * Real.exp (-y ^ 2)) := by
        dsimp [y]; field_simp [hsqrt_nm1.ne']
    _ ≤ (2 * (√2 * √(n : ℝ))) * 1 := by gcongr
    _ = 2 * √2 * √(n : ℝ) := by ring

private lemma deriv_jacobiSymmetricPoly_lower {n : ℕ} (hn : 2 ≤ n) :
    1 / √(n : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ≤ 1 - (1 / √(n : ℝ)) ^ 2 ∧
      2 * Real.exp (-2) * √(n : ℝ) ≤
        |(jacobiSymmetricPoly n).derivative.eval (1 / √(n : ℝ))| := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
  have h1n_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr (by linarith))
  have hpow : Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) :=
    (exp_neg_two_le_one_sub_inv_rpow hn2).trans_eq (Real.rpow_natCast _ n) |>.trans
      (pow_le_pow_of_le_one h1n_nonneg (by linarith [show (0 : ℝ) ≤ 1 / n by positivity])
        (Nat.sub_le n 1))
  have hsq : (1 / √(n : ℝ)) ^ 2 = 1 / (n : ℝ) := by rw [div_pow, one_pow, sq_sqrt hn_pos.le]
  refine ⟨⟨by linarith [show (0 : ℝ) ≤ 1 / √(n : ℝ) by positivity],
      (div_le_one hsqrt_pos).mpr (by rw [← sqrt_one]; exact sqrt_le_sqrt (by linarith))⟩,
    by rw [hsq]; have : 1 / (n : ℝ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one two_pos hn2; linarith, ?_⟩
  rw [eval_derivative_jacobiSymmetricPoly, hsq, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(n : ℝ)),
    abs_of_nonneg (pow_nonneg h1n_nonneg (n - 1)),
    show 2 * (n : ℝ) * (1 / √(n : ℝ)) = 2 * √(n : ℝ) by
      field_simp [hsqrt_pos.ne']; rw [sq_sqrt hn_pos.le]]
  calc 2 * Real.exp (-2) * √(n : ℝ) = 2 * √(n : ℝ) * Real.exp (-2) := by ring
    _ ≤ 2 * √(n : ℝ) * (1 - 1 / (n : ℝ)) ^ (n - 1) := by gcongr

private lemma isTheta_sSup_deriv_one_sub_sq_rpow {α : ℝ} (hα : 0 ≤ α) :
    (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
        |(jacobiSymmetricPoly n).derivative.eval x| * (1 - x ^ 2) ^ α) '' Icc (-1 : ℝ) 1))
      =Θ[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
  refine isTheta_sSup_Icc_of_bounds
    (fun _ ↦ (continuous_abs.comp (Polynomial.continuous _)).mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hα))
    (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _))
    (fun _ ↦ Real.sqrt_nonneg _)
    (2 * Real.exp (-2) * (1 / 2 : ℝ) ^ α) (2 * √2) (by positivity) 2 ?_ ?_
  · intro n hn x hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hw : (1 - x ^ 2) ^ α ≤ 1 := Real.rpow_le_one h1x (by nlinarith [sq_nonneg x]) hα
    calc |(jacobiSymmetricPoly n).derivative.eval x| * (1 - x ^ 2) ^ α
        ≤ |(jacobiSymmetricPoly n).derivative.eval x| * 1 := by gcongr
      _ ≤ 2 * √2 * √(n : ℝ) := (mul_one _).trans_le (deriv_jacobiSymmetricPoly_upper hn hx)
  · intro n hn
    obtain ⟨hx0, hw0, hlow0⟩ := deriv_jacobiSymmetricPoly_lower hn
    refine ⟨1 / √(n : ℝ), hx0, ?_⟩
    calc 2 * Real.exp (-2) * (1 / 2 : ℝ) ^ α * √(n : ℝ) =
          (2 * Real.exp (-2) * √(n : ℝ)) * (1 / 2 : ℝ) ^ α := by ring
      _ ≤ |(jacobiSymmetricPoly n).derivative.eval (1 / √(n : ℝ))| *
            (1 - (1 / √(n : ℝ)) ^ 2) ^ α :=
        mul_le_mul hlow0 (Real.rpow_le_rpow (by norm_num) hw0 hα) (by positivity) (abs_nonneg _)

/-- Uniform $L^\infty[-1, 1]$ order-sharpness for `(jacobiSymmetricPoly n).derivative`:
$\|Q_n'\|_{L^\infty[-1, 1]} = \Theta(\sqrt{n})$. -/
theorem isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly :
    (fun n : ℕ ↦ sSup ((fun x : ℝ ↦ |(jacobiSymmetricPoly n).derivative.eval x|) '' Icc (-1 : ℝ) 1))
      =Θ[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
  simpa using isTheta_sSup_deriv_one_sub_sq_rpow (le_refl 0)

/-- Weighted $L^\infty[-1, 1]$ order-sharpness for `(jacobiSymmetricPoly n).derivative` with
Chebyshev weight $\sqrt{1 - x^2}$:
$\|Q_n'(x)\sqrt{1 - x^2}\|_{L^\infty[-1, 1]} = \Theta(\sqrt{n})$. -/
theorem isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_sqrt :
    (fun n : ℕ ↦ sSup ((fun x : ℝ ↦ |(jacobiSymmetricPoly n).derivative.eval x| * √(1 - x ^ 2)) ''
        Icc (-1 : ℝ) 1)) =Θ[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
  simpa only [Real.sqrt_eq_rpow] using
    isTheta_sSup_deriv_one_sub_sq_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Weighted $L^\infty[-1, 1]$ order-sharpness for `(jacobiSymmetricPoly n).derivative` with
weight $1 - x^2$: $\|Q_n'(x)(1 - x^2)\|_{L^\infty[-1, 1]} = \Theta(\sqrt{n})$. -/
theorem isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_one_sub_sq :
    (fun n : ℕ ↦ sSup ((fun x : ℝ ↦ |(jacobiSymmetricPoly n).derivative.eval x| * (1 - x ^ 2)) ''
        Icc (-1 : ℝ) 1)) =Θ[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
  simpa only [Real.rpow_one] using isTheta_sSup_deriv_one_sub_sq_rpow zero_le_one

/-- Weighted $L^\infty[-1, 1]$ order-sharpness for `(jacobiSymmetricPoly n).derivative.derivative`
with Chebyshev weight $\sqrt{1 - x^2}$:
$\|Q_n''(x)\sqrt{1 - x^2}\|_{L^\infty[-1, 1]} = \Theta(n)$. -/
theorem isTheta_sSup_abs_eval_derivative_derivative_jacobiSymmetricPoly_mul_sqrt :
    (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
        |(jacobiSymmetricPoly n).derivative.derivative.eval x| * √(1 - x ^ 2)) '' Icc (-1 : ℝ) 1))
      =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isTheta_sSup_Icc_of_bounds
    (fun _ ↦ (continuous_abs.comp (Polynomial.continuous _)).mul
      (continuous_sqrt.comp (by fun_prop)))
    (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (fun n ↦ Nat.cast_nonneg n) 2 12 (by positivity) 3 ?_ ?_
  · intro n hn x hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsqrt_le : √(1 - x ^ 2) ≤ 1 := by
      nth_rw 2 [← sqrt_one]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    have hpow_le : (1 - x ^ 2) ^ (n - 2) ≤ 1 := pow_le_one₀ h1x (by nlinarith [sq_nonneg x])
    rw [eval_derivative_derivative_jacobiSymmetricPoly (by omega), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
      abs_of_nonneg (pow_nonneg h1x (n - 2))]
    rcases le_or_gt |x| (1 / √(2 * (n : ℝ) - 1)) with hinner | houter
    · have hfac := abs_sq_mul_two_mul_sub_one_sub_one_le_one (by omega) hinner
      calc 2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * |x ^ 2 * (2 * (n : ℝ) - 1) - 1| * √(1 - x ^ 2)
          ≤ 2 * (n : ℝ) * 1 * 1 * 1 := by gcongr
        _ ≤ 12 * (n : ℝ) := by linarith
    · have hfac_pos := sq_mul_two_mul_sub_one_sub_one_pos (by omega) houter
      have hfac_lt := sq_mul_two_mul_sub_one_sub_one_lt (by omega) houter
      have hpow_exp : (1 - x ^ 2) ^ (n - 2) ≤ Real.exp (-(((n - 2 : ℕ) : ℝ) * x ^ 2)) := by
        calc (1 - x ^ 2) ^ (n - 2) ≤ (Real.exp (-x ^ 2)) ^ (n - 2) :=
              pow_le_pow_left₀ h1x (Real.one_sub_le_exp_neg (x ^ 2)) (n - 2)
          _ = Real.exp (-(((n - 2 : ℕ) : ℝ) * x ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hnm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hu_exp : ((n - 2 : ℕ) : ℝ) * x ^ 2 * Real.exp (-(((n - 2 : ℕ) : ℝ) * x ^ 2)) ≤ 1 := by
        have hexp : ((n - 2 : ℕ) : ℝ) * x ^ 2 ≤ Real.exp (((n - 2 : ℕ) : ℝ) * x ^ 2) := by
          linarith [Real.add_one_le_exp (((n - 2 : ℕ) : ℝ) * x ^ 2)]
        rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr hexp
      calc 2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * |x ^ 2 * (2 * (n : ℝ) - 1) - 1| * √(1 - x ^ 2)
          ≤ 2 * (n : ℝ) * Real.exp (-(((n - 2 : ℕ) : ℝ) * x ^ 2)) *
              (2 * (n : ℝ) * x ^ 2) * 1 := by rw [abs_of_pos hfac_pos]; gcongr
        _ = (4 * (n : ℝ) ^ 2 / ((n - 2 : ℕ) : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * x ^ 2 * Real.exp (-(((n - 2 : ℕ) : ℝ) * x ^ 2))) := by
            field_simp [hnm2.ne']; ring
        _ ≤ (4 * (n : ℝ) ^ 2 / ((n - 2 : ℕ) : ℝ)) * 1 := by gcongr
        _ ≤ 12 * (n : ℝ) := by
            rw [mul_one, div_le_iff₀ hnm2, Nat.cast_sub (by omega), Nat.cast_ofNat]
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith
  · intro n hn
    refine ⟨0, by norm_num, ?_⟩
    rw [eval_derivative_derivative_jacobiSymmetricPoly (by omega)]
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-! ### Degree-Order Sharpness on Canonical `MeasureTheory.lpNorm` Carriers -/

private lemma isTheta_rpow_const_of_pos {f g : ℕ → ℝ} (hfg : f =Θ[atTop] g)
    (hf : ∀ᶠ n in atTop, 0 < f n) (hg : ∀ᶠ n in atTop, 0 < g n) (α : ℝ) :
    (fun n ↦ (f n) ^ α) =Θ[atTop] (fun n ↦ (g n) ^ α) := by
  obtain ⟨C₂, hC₂⟩ := hfg.1.bound
  obtain ⟨C₁, hC₁⟩ := hfg.2.bound
  let K₂ : ℝ := max C₂ 1
  let K₁ : ℝ := max C₁ 1
  have hK₂ : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₁ : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hup : ∀ᶠ n in atTop, f n ≤ K₂ * g n := by
    filter_upwards [hf, hg, hC₂] with n hfn hgn hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hfn, abs_of_pos hgn] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hgn.le)
  have hlo : ∀ᶠ n in atTop, g n ≤ K₁ * f n := by
    filter_upwards [hf, hg, hC₁] with n hfn hgn hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hfn, abs_of_pos hgn] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfn.le)
  have hpos : ∀ {u v : ℕ → ℝ} {K : ℝ}, 0 < K → (∀ᶠ n in atTop, 0 < u n) →
      (∀ᶠ n in atTop, 0 < v n) → (∀ᶠ n in atTop, u n ≤ K * v n) → ∀ {β : ℝ}, 0 ≤ β →
      (fun n ↦ (u n) ^ β) =O[atTop] (fun n ↦ (v n) ^ β) := by
    intro u v K hK hu hv hle β hβ
    refine IsBigO.of_bound (K ^ β) ?_
    filter_upwards [hu, hv, hle] with n hun hvn h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hun _),
      abs_of_pos (Real.rpow_pos_of_pos hvn _)]
    exact (Real.rpow_le_rpow hun.le h hβ).trans_eq (Real.mul_rpow hK.le hvn.le)
  have hneg : ∀ {u v : ℕ → ℝ} {K : ℝ}, 0 < K → (∀ᶠ n in atTop, 0 < u n) →
      (∀ᶠ n in atTop, 0 < v n) → (∀ᶠ n in atTop, v n ≤ K * u n) → ∀ {β : ℝ}, β < 0 →
      (fun n ↦ (u n) ^ β) =O[atTop] (fun n ↦ (v n) ^ β) := by
    intro u v K hK hu hv hle β hβ
    refine IsBigO.of_bound ((K ^ β)⁻¹) ?_
    filter_upwards [hu, hv, hle] with n hun hvn h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hun _),
      abs_of_pos (Real.rpow_pos_of_pos hvn _)]
    have hr : K ^ β * u n ^ β ≤ v n ^ β :=
      Real.mul_rpow hK.le hun.le ▸ Real.rpow_le_rpow_of_nonpos hvn h hβ.le
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hK β)).mpr (by simpa [mul_comm] using hr)
  rcases le_or_gt 0 α with hα | hα
  · exact ⟨hpos hK₂ hf hg hup hα, hpos hK₁ hg hf hlo hα⟩
  · exact ⟨hneg hK₁ hf hg hlo hα, hneg hK₂ hg hf hup hα⟩

private lemma isTheta_sqrt_two_mul_rpow (α : ℝ) :
    (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ α) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α / 2)) := by
  refine EventuallyEq.trans_isTheta ?_
    ((isTheta_const_mul_left (Real.rpow_pos_of_pos (sqrt_pos.mpr zero_lt_two) α).ne').mpr
      isTheta_rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.sqrt_mul zero_le_two, Real.mul_rpow (sqrt_nonneg 2) (sqrt_nonneg _),
    Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]

private lemma isTheta_sqrt_two_mul :
    (fun n : ℕ ↦ √(n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ √(2 * (n : ℝ))) := by
  have h1 := isTheta_sqrt_two_mul_rpow 1
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow] at h1; exact h1.symm

private lemma isTheta_rpow_of_isTheta_natCast {I : ℕ → ℝ} {α β : ℝ}
    (hI : I =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α)) (hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ I n) :
    (fun n : ℕ ↦ (I n) ^ β) =Θ[atTop] (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (2 * α * β)) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < I n := by
    obtain ⟨C, hC⟩ := hI.2.bound
    filter_upwards [eventually_ge_atTop 1, hnn, hC] with n hn h0 hb
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos α),
      abs_of_nonneg h0] at hb
    by_contra! hle
    rw [le_antisymm hle h0, mul_zero] at hb; linarith [Real.rpow_pos_of_pos hn_pos α]
  have hpow := isTheta_rpow_const_of_pos hI hpos
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact Real.rpow_pos_of_pos (by positivity) _) β
  refine hpow.trans
    (EventuallyEq.trans_isTheta ?_ (isTheta_sqrt_two_mul_rpow (2 * α * β)).symm)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [← Real.rpow_mul hn_pos.le]; congr 1; ring

private lemma lpNorm_Icc_ofReal_eq_rpow {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    lpNorm f (ENNReal.ofReal r) (volume.restrict (Icc (-1 : ℝ) 1)) =
      (∫ x in (-1 : ℝ)..1, ‖f x‖ ^ r) ^ (1 / r) := by
  rw [lpNorm_restrict_Icc_ofReal_eq hr hf.continuousOn,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]

private lemma cont_jacobiComplex_eval (n : ℕ) :
    Continuous fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ) := by fun_prop

private lemma cont_jacobiComplex_deriv_eval (n : ℕ) :
    Continuous fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ) := by fun_prop

private lemma sSup_image_norm_mul_eq {f g : ℝ → ℝ} (hg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) :
    sSup ((fun x : ℝ ↦ ‖f x * g x‖) '' Icc (-1 : ℝ) 1) =
      sSup ((fun x : ℝ ↦ |f x| * g x) '' Icc (-1 : ℝ) 1) := by
  congr 1; ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    simp [Real.norm_eq_abs, abs_of_nonneg (hg x hx)]

private lemma isTheta_lpNorm_deriv_weight_top {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ w x)
    (hsSup : (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
        |(jacobiSymmetricPoly n).derivative.eval x| * w x) '' Icc (-1 : ℝ) 1)) =Θ[atTop]
      (fun n : ℕ ↦ √(n : ℝ))) :
    (fun n : ℕ ↦ lpNorm (fun x : ℝ ↦
        ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * w x) ⊤
        (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop] (fun n : ℕ ↦ √(2 * (n : ℝ))) := by
  refine EventuallyEq.trans_isTheta (Eventually.of_forall fun n ↦ ?_)
    (hsSup.trans isTheta_sqrt_two_mul)
  dsimp only
  have hcont : Continuous fun x : ℝ ↦
      ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * w x :=
    (cont_jacobiComplex_deriv_eval n).norm.mul hw
  rw [lpNorm_restrict_Icc_top_eq_sSup (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn,
    sSup_image_norm_mul_eq hw0]
  simp only [norm_eval_derivative_jacobiSymmetricPolyComplex_ofReal, abs_abs]

/-- Canonical `MeasureTheory.lpNorm` degree-order asymptotic for `jacobiSymmetricPolyComplex n`
on $[-1, 1]$: for every $q \ne 0$, $\|Q_n\|_{L^q[-1, 1]} = \Theta\bigl((\sqrt{2n})^{-1/q}\bigr)$. -/
theorem isTheta_lpNorm_jacobiSymmetricPolyComplex {q : ℝ≥0∞} (hq : q ≠ 0) :
    (fun n : ℕ ↦ lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
        (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (-q.toReal⁻¹)) := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp only [ENNReal.toReal_top, inv_zero, neg_zero, Real.rpow_zero]
    refine EventuallyEq.trans_isTheta (Eventually.of_forall fun n ↦ ?_) isTheta_rfl
    dsimp only
    rw [lpNorm_restrict_Icc_top_eq_sSup (by norm_num : (-1 : ℝ) < 1)
      (cont_jacobiComplex_eval n).continuousOn]
    simp only [norm_eval_jacobiSymmetricPolyComplex_ofReal, sSup_abs_eval_jacobiSymmetricPoly n]
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    have heq : (fun n : ℕ ↦ lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
        (volume.restrict (Icc (-1 : ℝ) 1))) =
        (fun n : ℕ ↦ (∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).eval x| ^ q.toReal) ^
          (1 / q.toReal)) := funext fun n ↦ by
      conv_lhs => enter [2]; rw [(ENNReal.ofReal_toReal hq_top).symm]
      rw [lpNorm_Icc_ofReal_eq_rpow (cont_jacobiComplex_eval n) hr]
      simp only [norm_eval_jacobiSymmetricPolyComplex_ofReal]
    rw [heq, show -q.toReal⁻¹ = 2 * (-(1 / 2 : ℝ)) * (1 / q.toReal) by ring]
    exact isTheta_rpow_of_isTheta_natCast (isTheta_integral_abs_eval_jacobiSymmetricPoly_rpow hr)
      (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)

/-- Canonical `MeasureTheory.lpNorm` degree-order asymptotic for the derivative of
`jacobiSymmetricPolyComplex n` on $[-1, 1]$ for finite $p > 0$:
$\|Q_n'\|_{L^p[-1, 1]} = \Theta\bigl((\sqrt{2n})^{1 - 1/p}\bigr)$. -/
theorem isTheta_lpNorm_derivative_jacobiSymmetricPolyComplex {p : ℝ} (hp : 0 < p) :
    (fun n : ℕ ↦
        lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ))
          (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (1 - p⁻¹)) := by
  have heq : (fun n : ℕ ↦
      lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ))
        (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1))) =
      (fun n : ℕ ↦ (∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.eval x| ^ p) ^
        (1 / p)) := funext fun n ↦ by
    rw [lpNorm_Icc_ofReal_eq_rpow (cont_jacobiComplex_deriv_eval n) hp]
    simp only [norm_eval_derivative_jacobiSymmetricPolyComplex_ofReal]
  rw [heq, show 1 - p⁻¹ = 2 * ((p - 1) / 2) * (1 / p) by field_simp [hp.ne']]
  exact isTheta_rpow_of_isTheta_natCast
    (isTheta_integral_abs_eval_derivative_jacobiSymmetricPoly_rpow hp)
    (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)

private lemma isTheta_div_lpNorm_jacobi {num : ℕ → ℝ}
    (hnum : num =Θ[atTop] (fun n : ℕ ↦ √(2 * (n : ℝ)))) {q : ℝ≥0∞} (hq : 1 < q) :
    (fun n : ℕ ↦ num n / lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
        (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (1 + q.toReal⁻¹)) := by
  refine (hnum.div (isTheta_lpNorm_jacobiSymmetricPolyComplex
    (zero_lt_one.trans hq).ne')).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_pos : 0 < √(2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
  conv_lhs => lhs; rw [← Real.rpow_one (√(2 * (n : ℝ)))]
  rw [← Real.rpow_sub hsqrt_pos, sub_neg_eq_add]

/-- Order-sharpness of the uniform-to-$L^q$ reverse Markov–Nikol'skii inequality on
`jacobiSymmetricPolyComplex n` for $1 < q \le \infty$:
$\|Q_n'\|_{L^\infty[-1, 1]} / \|Q_n\|_{L^q[-1, 1]} = \Theta\bigl((\sqrt{2n})^{1 + 1/q}\bigr)$. -/
theorem isTheta_lpNorm_derivative_jacobiSymmetricPolyComplex_div {q : ℝ≥0∞} (hq : 1 < q) :
    (fun n : ℕ ↦
        lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)) ⊤
          (volume.restrict (Icc (-1 : ℝ) 1)) /
        lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
          (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (1 + q.toReal⁻¹)) := by
  refine isTheta_div_lpNorm_jacobi (EventuallyEq.trans_isTheta (Eventually.of_forall fun n ↦ ?_)
    (isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly.trans isTheta_sqrt_two_mul)) hq
  rw [lpNorm_restrict_Icc_top_eq_sSup (by norm_num : (-1 : ℝ) < 1)
    (cont_jacobiComplex_deriv_eval n).continuousOn]
  simp only [norm_eval_derivative_jacobiSymmetricPolyComplex_ofReal]

/-- Order-sharpness of the Chebyshev-weighted $L^\infty$-to-$L^q$ reverse Markov–Nikol'skii
inequality on `jacobiSymmetricPolyComplex n` for $1 < q \le \infty$:
$\|Q_n'(x)\sqrt{1 - x^2}\|_{L^\infty[-1, 1]} / \|Q_n\|_{L^q[-1, 1]} =
\Theta\bigl((\sqrt{2n})^{1 + 1/q}\bigr)$. -/
theorem isTheta_lpNorm_derivative_mul_sqrt_jacobiSymmetricPolyComplex_div {q : ℝ≥0∞}
    (hq : 1 < q) :
    (fun n : ℕ ↦
        lpNorm (fun x : ℝ ↦
            ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
          (volume.restrict (Icc (-1 : ℝ) 1)) /
        lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
          (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (1 + q.toReal⁻¹)) :=
  isTheta_div_lpNorm_jacobi (isTheta_lpNorm_deriv_weight_top (continuous_sqrt.comp (by fun_prop))
    (fun _ _ ↦ sqrt_nonneg _) isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_sqrt) hq

/-- Order-sharpness of the weighted geometric-mean reverse Markov–Nikol'skii inequality on
`jacobiSymmetricPolyComplex n` for $1 < q \le \infty$:
$\|Q_n'(x)\sqrt{1 - x^2}\|_\infty^{1 - 1/q} \|Q_n'(x)(1 - x^2)\|_\infty^{1/q} / \|Q_n\|_q =
\Theta\bigl((\sqrt{2n})^{1 + 1/q}\bigr)$. -/
theorem isTheta_lpNorm_derivative_geom_mean_jacobiSymmetricPolyComplex_div {q : ℝ≥0∞}
    (hq : 1 < q) :
    (fun n : ℕ ↦
        (lpNorm (fun x : ℝ ↦
            ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
          (volume.restrict (Icc (-1 : ℝ) 1))) ^ (1 - q.toReal⁻¹) *
        (lpNorm (fun x : ℝ ↦
            ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
          (volume.restrict (Icc (-1 : ℝ) 1))) ^ q.toReal⁻¹ /
        lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
          (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (1 + q.toReal⁻¹)) := by
  have h1 := isTheta_lpNorm_deriv_weight_top (continuous_sqrt.comp (by fun_prop))
    (fun _ _ ↦ sqrt_nonneg _) isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_sqrt
  have h2 := isTheta_lpNorm_deriv_weight_top (by fun_prop) (fun x hx ↦ by nlinarith [hx.1, hx.2])
    isTheta_sSup_abs_eval_derivative_jacobiSymmetricPoly_mul_one_sub_sq
  have hpos : ∀ {α : ℝ}, 0 ≤ α → ∀ᶠ n : ℕ in atTop, 0 < lpNorm (fun x : ℝ ↦
      ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ α) ⊤
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
    intro α hα; filter_upwards [eventually_ge_atTop 1] with n hn
    refine lpNorm_derivative_mul_one_sub_sq_rpow_pos ENNReal.top_ne_zero hα ?_
    rw [degree_jacobiSymmetricPolyComplex]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hpos_rhs : ∀ᶠ n : ℕ in atTop, 0 < √(2 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact sqrt_pos.mpr (by positivity)
  have hpos1 : ∀ᶠ n : ℕ in atTop, 0 < lpNorm (fun x : ℝ ↦
      ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
    simpa only [Real.sqrt_eq_rpow] using hpos (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hpos2 : ∀ᶠ n : ℕ in atTop, 0 < lpNorm (fun x : ℝ ↦
      ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
    simpa only [Real.rpow_one] using hpos zero_le_one
  have hnum := (isTheta_rpow_const_of_pos h1 hpos1 hpos_rhs (1 - q.toReal⁻¹)).mul
    (isTheta_rpow_const_of_pos h2 hpos2 hpos_rhs q.toReal⁻¹)
  refine (hnum.div (isTheta_lpNorm_jacobiSymmetricPolyComplex
    (zero_lt_one.trans hq).ne')).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_pos : 0 < √(2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
  rw [← Real.rpow_add hsqrt_pos, ← Real.rpow_sub hsqrt_pos]; congr 1; ring

private lemma cont_jacobiComplex_secondDeriv_weight {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Continuous (fun x : ℝ ↦
      ‖(jacobiSymmetricPolyComplex n).derivative.derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ α) :=
  (continuous_norm.comp ((jacobiSymmetricPolyComplex n).derivative.derivative.continuous.comp
    Complex.continuous_ofReal)).mul
    ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hα)

/-- Canonical `MeasureTheory.lpNorm` degree-order asymptotic for the weighted second derivative
of `jacobiSymmetricPolyComplex n` on $[-1, 1]$ for $1 \le p \le \infty$:
$\|Q_n''(x)(1 - x^2)^{(1 - 1/p)/2}\|_{L^p[-1, 1]} = \Theta\bigl((\sqrt{2n})^{2 - 1/p}\bigr)$. -/
theorem isTheta_lpNorm_second_derivative_jacobiSymmetricPolyComplex {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (fun n : ℕ ↦
        lpNorm (fun x : ℝ ↦
            ‖(jacobiSymmetricPolyComplex n).derivative.derivative.eval (x : ℂ)‖ *
              (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p
          (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (2 - p.toReal⁻¹)) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [ENNReal.toReal_top, inv_zero, sub_zero]
    refine EventuallyEq.trans_isTheta (Eventually.of_forall fun n ↦ ?_)
      (isTheta_sSup_abs_eval_derivative_derivative_jacobiSymmetricPoly_mul_sqrt.trans
        (EventuallyEq.trans_isTheta (Eventually.of_forall fun _ ↦ by norm_num)
          (isTheta_sqrt_two_mul_rpow 2).symm))
    dsimp only
    rw [lpNorm_restrict_Icc_top_eq_sSup (by norm_num : (-1 : ℝ) < 1)
      (cont_jacobiComplex_secondDeriv_weight (by norm_num : (0 : ℝ) ≤ 1 / 2) n).continuousOn,
      sSup_image_norm_mul_eq (g := fun x ↦ (1 - x ^ 2) ^ ((1 : ℝ) / 2))
        fun x hx ↦ Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _]
    simp only [norm_eval_derivative_derivative_jacobiSymmetricPolyComplex_ofReal,
      Real.sqrt_eq_rpow, abs_abs]
  · have hr : 1 ≤ p.toReal := by simpa using (ENNReal.toReal_mono hp_top hp)
    have hr_pos : 0 < p.toReal := zero_lt_one.trans_le hr
    have hexp : (1 - p.toReal⁻¹) / 2 = (p.toReal - 1) / (2 * p.toReal) := by
      field_simp [hr_pos.ne']
    have heq : (fun n : ℕ ↦ lpNorm (fun x : ℝ ↦
        ‖(jacobiSymmetricPolyComplex n).derivative.derivative.eval (x : ℂ)‖ *
          (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p (volume.restrict (Icc (-1 : ℝ) 1))) =
        (fun n : ℕ ↦ (∫ x in (-1 : ℝ)..1,
          (|(jacobiSymmetricPoly n).derivative.derivative.eval x| *
            (1 - x ^ 2) ^ ((p.toReal - 1) / (2 * p.toReal))) ^ p.toReal) ^
          (1 / p.toReal)) := funext fun n ↦ by
      conv_lhs => enter [2]; rw [(ENNReal.ofReal_toReal hp_top).symm]
      rw [lpNorm_Icc_ofReal_eq_rpow (cont_jacobiComplex_secondDeriv_weight
        (div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) zero_le_two) n) hr_pos]
      congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simp [Real.norm_eq_abs, hexp,
        norm_eval_derivative_derivative_jacobiSymmetricPolyComplex_ofReal,
        abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hx.1, hx.2] : 0 ≤ 1 - x ^ 2) _)]
    rw [heq,
      show 2 - p.toReal⁻¹ = 2 * (p.toReal - 1 / 2) * (1 / p.toReal) by field_simp [hr_pos.ne']]
    exact isTheta_rpow_of_isTheta_natCast
      (isTheta_integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_weighted hr)
      (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
        Real.rpow_nonneg (mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)) _)

/-- Order-sharpness of the second-derivative reverse Markov–Nikol'skii inequality on
`jacobiSymmetricPolyComplex n` for $1 \le p \le \infty$ and $1 < q \le \infty$:
$\|Q_n''(x)(1 - x^2)^{(1 - 1/p)/2}\|_{L^p[-1, 1]} / \|Q_n\|_{L^q[-1, 1]} =
\Theta\bigl((\sqrt{2n})^{2 - 1/p + 1/q}\bigr)$. -/
theorem isTheta_lpNorm_second_derivative_jacobiSymmetricPolyComplex_div {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 < q) :
    (fun n : ℕ ↦
        lpNorm (fun x : ℝ ↦
            ‖(jacobiSymmetricPolyComplex n).derivative.derivative.eval (x : ℂ)‖ *
              (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p
          (volume.restrict (Icc (-1 : ℝ) 1)) /
        lpNorm (fun x : ℝ ↦ (jacobiSymmetricPolyComplex n).eval (x : ℂ)) q
          (volume.restrict (Icc (-1 : ℝ) 1))) =Θ[atTop]
      (fun n : ℕ ↦ (√(2 * (n : ℝ))) ^ (2 - p.toReal⁻¹ + q.toReal⁻¹)) := by
  have hdiv := (isTheta_lpNorm_second_derivative_jacobiSymmetricPolyComplex hp).div
    (isTheta_lpNorm_jacobiSymmetricPolyComplex (zero_lt_one.trans hq).ne')
  refine hdiv.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_pos : 0 < √(2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
  rw [← Real.rpow_sub hsqrt_pos, sub_neg_eq_add]

end Papers.arxiv_2405_19158
