module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "On the non-local problem for Boussinesq type fractional equation",
   arXiv:2404.11486 (v1), https://arxiv.org/abs/2404.11486. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2404_11486.MittagLefflerBounds
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Popov--Sedletskiy Real-Axis Non-Vanishing Threshold Analysis

Formalizes the Popov--Sedletskiy threshold analysis for the two-parameter Mittag-Leffler function
$E_{\alpha, \beta}$ with $\alpha \in (1, 2)$ in `arXiv:2404.11486v1`, proved in Lean with standard
axioms: counterexamples to decreasing-function and complex-plane zero-freeness readings, together
with the strictly increasing real-axis positivity and non-vanishing threshold
$\alpha < f(\alpha) < \frac{3}{2}\alpha$.

## Main declarations

- `Papers.arxiv_2404_11486.not_exists_antitoneOn_between_self_and_three_halves`,
  `Papers.arxiv_2404_11486.not_exists_strictAntiOn_between_self_and_three_halves`: no
  non-increasing or strictly decreasing function $f$ on $(1, 2)$ satisfies
  $\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all $\alpha \in (1, 2)$.
- `Papers.arxiv_2404_11486.exists_complex_zero_mittagLeffler`: for every $\alpha \in (1, 2)$ and
  $\beta \in \mathbb{C}$, $E_{\alpha, \beta}(z)$ has at least one complex zero $z \in \mathbb{C}$.
- `Papers.arxiv_2404_11486.exists_strictMonoOn_real_mittagLeffler_pos`,
  `Papers.arxiv_2404_11486.exists_strictMonoOn_real_mittagLeffler_ne_zero`: existence of a
  strictly increasing threshold $f$ on $(1, 2)$ with $\alpha < f(\alpha) < \frac{3}{2}\alpha$ such
  that $E_{\alpha, \beta}(x) > 0$ (hence $E_{\alpha, \beta}(x) \ne 0$) for all $\beta > f(\alpha)$
  and $x \in \mathbb{R}$.

## Source correspondence

- `main.tex` (`arXiv:2404.11486v1`, Section 2):
  - `\label{theor}` (lines 246--250): `not_exists_antitoneOn_between_self_and_three_halves`,
    `not_exists_strictAntiOn_between_self_and_three_halves`, `exists_complex_zero_mittagLeffler`,
    `exists_strictMonoOn_real_mittagLeffler_pos`,
    `exists_strictMonoOn_real_mittagLeffler_ne_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2404_11486

/-! ### Monotonicity Counterexamples on $(1, 2)$ -/

/-- No antitone (non-increasing) function $f$ on $(1, 2)$ can satisfy
$\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all $\alpha \in (1, 2)$. -/
theorem not_exists_antitoneOn_between_self_and_three_halves :
    ¬ ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ioo 1 2) ∧
      ∀ α ∈ Set.Ioo (1 : ℝ) 2, α < f α ∧ f α < 3 / 2 * α := by
  rintro ⟨f, hanti, hbd⟩
  have h1 : (6 / 5 : ℝ) ∈ Set.Ioo 1 2 := by norm_num
  have h2 : (19 / 10 : ℝ) ∈ Set.Ioo 1 2 := by norm_num
  linarith [hanti h1 h2 (by norm_num), (hbd (6 / 5) h1).2, (hbd (19 / 10) h2).1]

/-- No strictly decreasing function $f$ on $(1, 2)$ can satisfy
$\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all $\alpha \in (1, 2)$. -/
theorem not_exists_strictAntiOn_between_self_and_three_halves :
    ¬ ∃ f : ℝ → ℝ, StrictAntiOn f (Set.Ioo 1 2) ∧
      ∀ α ∈ Set.Ioo (1 : ℝ) 2, α < f α ∧ f α < 3 / 2 * α :=
  fun ⟨f, hstrict, hbd⟩ ↦ not_exists_antitoneOn_between_self_and_three_halves
    ⟨f, hstrict.antitoneOn, hbd⟩

/-! ### Fractional Growth Order and Existence of Complex Zeros -/

private lemma exists_stirling_gamma_rpow_lb {α : ℝ} (hα₁ : 1 < α) (β : ℂ) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      1 ≤ c * (n : ℝ) ∧ (c * (n : ℝ)) ^ (α * (n : ℝ)) ≤ ‖Complex.Gamma ((α : ℂ) * n + β)‖ := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  let s : ℕ → ℂ := fun n ↦ (α : ℂ) * n + β
  let B : ℝ := |β.re - 1 / 2|
  let c : ℝ := (Real.exp ((α + 3) / α))⁻¹
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ c * (n : ℝ) ∧ (c * (n : ℝ)) ^ (α * (n : ℝ)) ≤ ‖Complex.Gamma (s n)‖ := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * B + 1) ^ 2),
      ((tendsto_natCast_atTop_atTop.const_mul_atTop' (sub_pos.mpr hα₁)).atTop_add
        (tendsto_const_nhds (x := β.re))).eventually_ge_atTop 0,
      (tendsto_natCast_atTop_atTop.const_mul_atTop' hc).eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := -(|β.re| + |β.im| * π + 2)))).eventually_ge_atTop 0]
      with n hn1 hnB hre_ge_n hcn htail
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hre_eq : (s n).re = α * (n : ℝ) + β.re := by simp [s]
    have hs_re_ge : (n : ℝ) ≤ (s n).re := by rw [hre_eq]; linarith
    have hs_pos : 0 < (s n).re := lt_of_lt_of_le zero_lt_one (hn_ge1.trans hs_re_ge)
    have hsn_ge_n : (n : ℝ) ≤ ‖s n‖ := hs_re_ge.trans (Complex.re_le_norm (s n))
    have harg : |(s n).arg| ≤ π - π / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_pos)]
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg (fun h ↦ by simp [h] at hs_pos)
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
    have herr : 2 / ‖s n‖ ≤ 2 :=
      div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith [hn_ge1.trans hsn_ge_n])
    have him_arg : |(s n).im * (s n).arg| ≤ |β.im| * π := by
      rw [show (s n).im = β.im by simp [s], abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    have hBlog : B * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hsq_ge : 2 * B + 1 ≤ Real.sqrt (n : ℝ) := by
        simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * B + 1)] using Real.sqrt_le_sqrt hnB
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n)),
          Real.log_sqrt (by positivity : (0 : ℝ) ≤ n)]
      have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hB_le : B ≤ Real.sqrt (n : ℝ) / 2 := by linarith
      calc B * Real.log (n : ℝ) ≤ B * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ ≤ (Real.sqrt (n : ℝ) / 2) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hB_le (by positivity)
        _ = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by ring
        _ = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsub : α * (n : ℝ) - B ≤ (s n).re - 1 / 2 := by
      rw [hre_eq]; dsimp only [B]
      linarith [neg_abs_le (β.re - 1 / 2)]
    have hpos_coef : 0 ≤ (s n).re - 1 / 2 := by linarith
    have hmain_log : (α * (n : ℝ) - B) * Real.log (n : ℝ) ≤
        ((s n).re - 1 / 2) * Real.log ‖s n‖ :=
      (mul_le_mul_of_nonneg_right hsub (Real.log_nonneg hn_ge1)).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hsn_ge_n) hpos_coef)
    have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
      div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
    have hlhs : α * (n : ℝ) * Real.log (c * (n : ℝ)) =
        α * (n : ℝ) * Real.log (n : ℝ) - (α + 3) * (n : ℝ) := by
      dsimp only [c]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp]
      field_simp [hα₀.ne']; ring
    have hlogG : α * (n : ℝ) * Real.log (c * (n : ℝ)) ≤ Real.log ‖Complex.Gamma (s n)‖ := by
      rw [hlhs]
      linarith [(abs_le.mp hst).1, (abs_le.mp him_arg).2, le_abs_self β.re, hre_eq]
    refine ⟨hn1, hcn, ?_⟩
    rw [← Real.exp_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_pos)),
      Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨c, max N₀ 1, hc, le_max_right _ _, fun n hn ↦
    ⟨(hN₀ n ((le_max_left _ _).trans hn)).2.1, (hN₀ n ((le_max_left _ _).trans hn)).2.2⟩⟩

private lemma orderLE_mittagLeffler_inv {α : ℝ} (hα₁ : 1 < α) (β : ℂ) :
    TauCeti.OrderLE (Complex.mittagLeffler (α : ℂ) β) (1 / α) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα₀
  obtain ⟨c, N₀, hc, hN₀_ge1, hst⟩ := exists_stirling_gamma_rpow_lb hα₁ β
  let s : ℕ → ℂ := fun n ↦ (α : ℂ) * n + β
  have hsplit : Complex.mittagLeffler (α : ℂ) β = fun z ↦
      (∑ n ∈ Finset.range N₀, z ^ n / Complex.Gamma (s n)) +
        ∑' k : ℕ, z ^ (k + N₀) / Complex.Gamma (s (k + N₀)) := by
    ext z; rw [Complex.mittagLeffler_def]
    exact ((Complex.summable_norm_mittagLeffler_term hα_re β z).of_norm.sum_add_tsum_nat_add
      N₀).symm
  rw [hsplit]
  refine TauCeti.OrderLE.add (TauCeti.OrderLE.sum fun n _ ↦ ?_) ?_
  · rw [TauCeti.orderLE_def]; intro A' hA'; simp_rw [div_eq_inv_mul]
    exact (((Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ n) _).const_mul_left
      (Complex.Gamma (s n))⁻¹).trans (Asymptotics.isBigO_of_le _ fun z ↦ by simp [norm_pow])).trans
      (TauCeti.isBigO_norm_pow_exp_norm_rpow n (lt_trans (by positivity) hA'))
  · rw [TauCeti.orderLE_def]; intro A' hA'
    let Cexp : ℝ := (α + 1) * ((2 / c) * (2 : ℝ) ^ (1 / α)) + 4
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans
      (TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) Cexp hA')
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz1
    have hz1' : 1 ≤ ‖z‖ := hz1
    let X : ℝ := (2 / c) * (‖z‖ + 1) ^ (1 / α)
    have hX_pos : 0 < X := by dsimp only [X]; positivity
    let M : ℕ := Nat.ceil X + 1
    let a : ℕ → ℝ := fun k ↦ ‖z‖ ^ (k + N₀) / ‖Complex.Gamma (s (k + N₀))‖
    have ha_sum : Summable a :=
      (Complex.summable_pow_div_norm_Gamma hα_re β (norm_nonneg z)).comp_injective
        (add_left_injective N₀)
    have htail_norm : ‖∑' k : ℕ, z ^ (k + N₀) / Complex.Gamma (s (k + N₀))‖ ≤
        (∑ k ∈ Finset.range M, a k) + ∑' j : ℕ, a (j + M) := by
      rw [ha_sum.sum_add_tsum_nat_add M]
      exact (norm_tsum_le_tsum_norm (ha_sum.congr fun k ↦ by simp [a, norm_pow])).trans
        (le_of_eq (tsum_congr fun k ↦ by simp [a, norm_pow]))
    have hmid_term : ∀ k ∈ Finset.range M, a k ≤ Real.exp (α * X) := by
      intro k _
      let n : ℕ := k + N₀
      have hn_ge : N₀ ≤ n := Nat.le_add_left N₀ k
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hN₀_ge1.trans hn_ge)
      have hz_le : ‖z‖ ≤ (c * X) ^ α := by
        have h1 : (c * X / 2) ^ α = ‖z‖ + 1 := by
          dsimp only [X]
          rw [show c * (2 / c * (‖z‖ + 1) ^ (1 / α)) / 2 = (‖z‖ + 1) ^ (1 / α) by
              field_simp [hc.ne'],
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one]
        have hcX_le : c * X / 2 ≤ c * X := by linarith [mul_pos hc hX_pos]
        linarith [Real.rpow_le_rpow (by positivity) hcX_le hα₀.le]
      have hzn : ‖z‖ ^ n ≤ (c * X) ^ (α * (n : ℝ)) :=
        (pow_le_pow_left₀ (norm_nonneg z) hz_le n).trans_eq
          (by rw [← Real.rpow_natCast ((c * X) ^ α), ← Real.rpow_mul (by positivity)])
      have hG_lb := (hst n hn_ge).2
      have hdiv_le : a k ≤ (X / (n : ℝ)) ^ (α * (n : ℝ)) := by
        dsimp only [a]; change ‖z‖ ^ n / ‖Complex.Gamma (s n)‖ ≤ _
        calc ‖z‖ ^ n / ‖Complex.Gamma (s n)‖
            ≤ (c * X) ^ (α * (n : ℝ)) / (c * (n : ℝ)) ^ (α * (n : ℝ)) := by gcongr
          _ = (X / (n : ℝ)) ^ (α * (n : ℝ)) := by
              rw [← Real.div_rpow (by positivity) (by positivity)]; congr 1; field_simp [hc.ne']
      have h1 : X / (n : ℝ) ≤ Real.exp (X / (n : ℝ)) :=
        (by linarith : X / (n : ℝ) ≤ X / (n : ℝ) + 1).trans (Real.add_one_le_exp _)
      refine hdiv_le.trans ((Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans ?_)
      rw [← Real.exp_mul, show X / (n : ℝ) * (α * (n : ℝ)) = α * X by field_simp [hn_pos.ne']]
    have hmid_sum : ∑ k ∈ Finset.range M, a k ≤ (M : ℝ) * Real.exp (α * X) :=
      (Finset.sum_le_sum hmid_term).trans (by simp)
    have hfar_term : ∀ j : ℕ, a (j + M) ≤ (1 / 2 : ℝ) ^ j := by
      intro j
      let n : ℕ := j + M + N₀
      have hn_ge : N₀ ≤ n := Nat.le_add_left N₀ (j + M)
      have hnX : X ≤ (n : ℝ) := (Nat.le_ceil X).trans
        (by dsimp only [n, M]; exact_mod_cast (by omega : Nat.ceil X ≤ j + (Nat.ceil X + 1) + N₀))
      have hcn_ge : 2 * (‖z‖ + 1) ^ (1 / α) ≤ c * (n : ℝ) := by
        have hcx : c * X = 2 * (‖z‖ + 1) ^ (1 / α) := by dsimp only [X]; field_simp [hc.ne']
        nlinarith
      have hpow_ge : 2 * (‖z‖ + 1) ≤ (c * (n : ℝ)) ^ α := by
        have h1 := Real.rpow_le_rpow (by positivity) hcn_ge hα₀.le
        rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hα₀.ne', Real.rpow_one] at h1
        have h2α : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₁.le
        nlinarith [norm_nonneg z]
      have hden_le : (2 * (‖z‖ + 1)) ^ n ≤ ‖Complex.Gamma (s n)‖ := by
        refine (pow_le_pow_left₀ (by positivity) hpow_ge n).trans ?_
        rw [← Real.rpow_natCast ((c * (n : ℝ)) ^ α), ← Real.rpow_mul (by positivity)]
        exact (hst n hn_ge).2
      have hnum_le : ‖z‖ ^ n ≤ (‖z‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg z) (by linarith) n
      dsimp only [a]; change ‖z‖ ^ n / ‖Complex.Gamma (s n)‖ ≤ _
      calc ‖z‖ ^ n / ‖Complex.Gamma (s n)‖
          ≤ (‖z‖ + 1) ^ n / (2 * (‖z‖ + 1)) ^ n := by gcongr
        _ = (1 / 2 : ℝ) ^ n := by
            rw [← div_pow]; congr 1; field_simp [(by positivity : ‖z‖ + 1 ≠ 0)]
        _ ≤ (1 / 2 : ℝ) ^ j :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [n]; omega)
    have hfar_sum : ∑' j : ℕ, a (j + M) ≤ 2 :=
      ((ha_sum.comp_injective (add_left_injective M)).tsum_le_tsum hfar_term
        summable_geometric_two).trans tsum_geometric_two.le
    have hM_le_exp : (M : ℝ) ≤ Real.exp (X + 2) := by
      have hM_lt : (M : ℝ) ≤ X + 2 := by
        dsimp only [M]; push_cast; linarith [Nat.ceil_lt_add_one hX_pos.le]
      exact hM_lt.trans ((by linarith : X + 2 ≤ (X + 2) + 1).trans (Real.add_one_le_exp (X + 2)))
    have hz_add_le : ‖z‖ + 1 ≤ 2 * ‖z‖ := by linarith
    have hX_le : X ≤ ((2 / c) * (2 : ℝ) ^ (1 / α)) * ‖z‖ ^ (1 / α) := by
      dsimp only [X]
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hz_add_le
        (by positivity)) (by positivity)).trans_eq ?_
      rw [Real.mul_rpow zero_le_two (norm_nonneg z)]; ring
    have h1_le_pow : 1 ≤ ‖z‖ ^ (1 / α) := Real.one_le_rpow hz1' (by positivity)
    have hsum_bd : (M : ℝ) * Real.exp (α * X) + 2 ≤ Real.exp ((α + 1) * X + 4) := by
      have hmul_exp : (M : ℝ) * Real.exp (α * X) ≤ Real.exp ((α + 1) * X + 2) :=
        (mul_le_mul_of_nonneg_right hM_le_exp (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring)
      have hαX_pos : 0 < (α + 1) * X := by positivity
      have h2_le : (2 : ℝ) ≤ Real.exp ((α + 1) * X + 2) :=
        (by linarith : (2 : ℝ) ≤ ((α + 1) * X + 2) + 1).trans (Real.add_one_le_exp _)
      have he2 : (2 : ℝ) * Real.exp ((α + 1) * X + 2) ≤ Real.exp ((α + 1) * X + 4) :=
        (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2] : (2 : ℝ) ≤ Real.exp 2)
          (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      linarith
    have hexp_mono : Real.exp ((α + 1) * X + 4) ≤ Real.exp (Cexp * ‖z‖ ^ (1 / α)) := by
      refine Real.exp_le_exp.mpr ?_
      have hαX := mul_le_mul_of_nonneg_left hX_le (by positivity : 0 ≤ α + 1)
      dsimp only [Cexp]; nlinarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    linarith

/-- For every $\alpha \in (1, 2)$ and every $\beta \in \mathbb{C}$, the complex two-parameter
Mittag-Leffler function $E_{\alpha, \beta}(z)$ has at least one complex zero $z \in \mathbb{C}$. -/
theorem exists_complex_zero_mittagLeffler {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (β : ℂ) :
    ∃ z : ℂ, Complex.mittagLeffler (α : ℂ) β z = 0 := by
  by_contra hno; push Not at hno
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα₀
  let g : ℂ → ℂ := Complex.mittagLeffler (α : ℂ) β
  obtain ⟨H, hH_on, heq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ
    (Complex.differentiable_mittagLeffler hα_re β).differentiableOn
    (by simpa only [Set.mem_image, Set.mem_univ, true_and, not_exists] using hno)
  have hH : Differentiable ℂ H := differentiableOn_univ.mp hH_on
  have hexp_eq : (fun z ↦ Complex.exp (H z)) = g := funext fun z ↦ heq (Set.mem_univ z)
  let p : ℝ := (1 / α + 1) / 2
  have hinv_lt : 1 / α < 1 := (div_lt_one hα₀).mpr hα₁
  have hH_bigO : H =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ p) := by
    refine hH.isBigO_of_cexp_isBigO (by dsimp only [p]; positivity) ?_
    rw [hexp_eq]; exact (orderLE_mittagLeffler_inv hα₁ β).isBigO (by dsimp only [p]; linarith)
  have hr_real : (fun r : ℝ ↦ r ^ p) =o[atTop] (fun r : ℝ ↦ r ^ (1 : ℕ)) := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
      exact False.elim (hr.ne' (by simpa using hz))
    · refine (tendsto_rpow_neg_atTop (by dsimp only [p]; linarith : 0 < 1 - p)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [pow_one, eq_div_iff hr.ne',
        show r ^ (-(1 - p)) * r = r ^ (-(1 - p)) * r ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hr]
      congr 1; ring
  have hr : (fun z : ℂ ↦ ‖z‖ ^ p) =o[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (1 : ℕ)) :=
    ((hr_real.comp_tendsto
      (tendsto_norm_cobounded_atTop :
        Tendsto (fun z : ℂ ↦ ‖z‖) (Bornology.cobounded ℂ) atTop)).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans_isBigO (Asymptotics.isBigO_of_le _ fun z ↦ by simp)
  obtain ⟨P, hP_deg, hP_eq⟩ :=
    hH.exists_eq_polynomial_eval_of_isLittleO_pow (n := 0) (hH_bigO.trans_isLittleO hr)
  have hg_const : ∀ z : ℂ, g z = g 0 := fun z ↦ by
    have hHc : H z = H 0 := by
      rw [hP_eq, Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP_deg)]; simp
    rw [← congrFun hexp_eq z, ← congrFun hexp_eq 0, hHc]
  let r₀ : ℝ := (π * α / 2 + π) / 2
  have hr₂ : r₀ < min π (π * α) :=
    lt_min (by dsimp only [r₀]; nlinarith [Real.pi_pos])
      (by dsimp only [r₀]; nlinarith [Real.pi_pos])
  obtain ⟨C, _, hsec⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα₀ β
    (by dsimp only [r₀]; nlinarith [Real.pi_pos]) hr₂
  have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr (hno 0)
  let ξ : ℝ := 2 * C / ‖g 0‖ + 1
  have hξ_pos : 0 < ξ := by positivity
  have hbd := hsec ((-ξ : ℝ) : ℂ) (by
    rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hξ_pos), abs_of_pos Real.pi_pos]
    exact (lt_of_lt_of_le hr₂ (min_le_left _ _)).le)
  change ‖g ((-ξ : ℝ) : ℂ)‖ ≤ _ at hbd
  rw [hg_const, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hξ_pos,
    le_div_iff₀ (by positivity)] at hbd
  have hmul : ‖g 0‖ * (2 * C / ‖g 0‖) = 2 * C := mul_div_cancel₀ _ hg0_pos.ne'
  dsimp only [ξ] at hbd; nlinarith

/-! ### Joint Continuity, Uniform Negative-Axis Decay, and Real-Axis Threshold -/

private lemma monotoneOn_Gamma_Ici_two : MonotoneOn Real.Gamma (Set.Ici 2) := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hge1 : ∀ v : ℝ, 2 ≤ v → 1 ≤ Real.Gamma v := fun v hv ↦ by
    rcases hv.eq_or_lt with rfl | hlt
    · rw [hG2]
    · have hv1 : 0 < v - 1 := by linarith
      have hc := Real.convexOn_Gamma.2 (mem_Ioi.mpr zero_lt_one)
        (mem_Ioi.mpr (by linarith : (0 : ℝ) < v)) (div_nonneg (by linarith : 0 ≤ v - 2) hv1.le)
        (div_nonneg zero_le_one hv1.le) (by field_simp [hv1.ne']; ring)
      simp only [smul_eq_mul, Real.Gamma_one, mul_one] at hc
      rw [show (v - 2) / (v - 1) + 1 / (v - 1) * v = 2 by field_simp [hv1.ne']; ring, hG2] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hv1.le
      have hrhs : (v - 1) * ((v - 2) / (v - 1) + 1 / (v - 1) * Real.Gamma v) =
          (v - 2) + Real.Gamma v := by field_simp [hv1.ne']
      linarith
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hu2 : 2 ≤ u := mem_Ici.mp hu
    have hv1 : 0 < v - 1 := by linarith
    have hc := Real.convexOn_Gamma.2 (mem_Ioi.mpr zero_lt_one)
      (mem_Ioi.mpr (by linarith : (0 : ℝ) < v))
      (div_nonneg (by linarith : 0 ≤ v - u) hv1.le)
      (div_nonneg (by linarith : 0 ≤ u - 1) hv1.le)
      (by field_simp [hv1.ne']; ring)
    simp only [smul_eq_mul, Real.Gamma_one, mul_one] at hc
    rw [show (v - u) / (v - 1) + (u - 1) / (v - 1) * v = u by field_simp [hv1.ne']; ring] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hv1.le
    have hrhs : (v - 1) * ((v - u) / (v - 1) + (u - 1) / (v - 1) * Real.Gamma v) =
        (v - u) + (u - 1) * Real.Gamma v := by field_simp [hv1.ne']
    nlinarith [hge1 v (mem_Ici.mp hv)]

private lemma continuous_inv_Gamma_real : Continuous (fun y : ℝ ↦ (Real.Gamma y)⁻¹) := by
  have heq : (fun y : ℝ ↦ (Real.Gamma y)⁻¹) = fun y : ℝ ↦ ((Complex.Gamma (y : ℂ))⁻¹).re := by
    ext y; rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)

private lemma continuousOn_mittagLeffler_box {a b M R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.mittagLeffler p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ (Set.Icc (-M) M ×ˢ Set.Icc (-R) R)) := by
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ (Set.Icc (-M) M ×ˢ Set.Icc (-R) R)
  let term : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n p ↦ p.2.2 ^ n * (Real.Gamma (p.1 * (n : ℝ) + p.2.1))⁻¹
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n ↦
    (continuous_snd.comp continuous_snd |>.pow n).mul
      (continuous_inv_Gamma_real.comp
        ((continuous_fst.mul continuous_const).add (continuous_fst.comp continuous_snd)))
  let N₁ : ℕ := Nat.ceil ((M + 2) / a) + 1
  have hhead : ContinuousOn (fun p ↦ ∑ n ∈ Finset.range N₁, term n p) K :=
    continuousOn_finsetSum _ fun n _ ↦ (hterm_cont n).continuousOn
  have htail : ContinuousOn (fun p ↦ ∑' k : ℕ, term (k + N₁) p) K := by
    refine continuousOn_tsum (fun k ↦ (hterm_cont (k + N₁)).continuousOn)
      (u := fun k : ℕ ↦ R ^ (k + N₁) / Real.Gamma (a * ((k + N₁ : ℕ) : ℝ) + -M))
      ((Real.hasSum_mittagLeffler ha (-M) R).summable.comp_injective (add_left_injective N₁))
      fun k p hp ↦ ?_
    let n : ℕ := k + N₁
    have han : 2 ≤ a * (n : ℝ) - M := by
      have hn_ge : ((M + 2) / a) ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (by dsimp only [n, N₁]; exact_mod_cast (by omega : Nat.ceil ((M + 2) / a) ≤
          k + (Nat.ceil ((M + 2) / a) + 1)))
      have hmul := mul_le_mul_of_nonneg_left hn_ge ha.le
      rw [mul_div_cancel₀ _ ha.ne'] at hmul; linarith
    have hp_ge : a * (n : ℝ) - M ≤ p.1 * (n : ℝ) + p.2.1 := by
      nlinarith [hp.1.1, hp.2.1.1, Nat.cast_nonneg (α := ℝ) n]
    have hG_lo : 0 < Real.Gamma (a * (n : ℝ) - M) := Real.Gamma_pos_of_pos (by linarith)
    have hG_le : Real.Gamma (a * (n : ℝ) - M) ≤ Real.Gamma (p.1 * (n : ℝ) + p.2.1) :=
      monotoneOn_Gamma_Ici_two han (han.trans hp_ge) hp_ge
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hG_lo hG_le)), ← div_eq_mul_inv,
      show a * (n : ℝ) + -M = a * (n : ℝ) - M by ring]
    exact div_le_div₀ (pow_nonneg hR n)
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hp.2.2.1, hp.2.2.2⟩) n) hG_lo hG_le
  refine (hhead.add htail).congr fun p hp ↦ ?_
  have hsum := Real.hasSum_mittagLeffler (lt_of_lt_of_le ha hp.1.1) p.2.1 p.2.2
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N₁]
  simp only [term, div_eq_mul_inv, Pi.add_apply]

private lemma integrableOn_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi 0) := by
  have hzero : Tendsto (fun u : ℝ ↦ (M + 1) * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M + 1)).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hbot : Tendsto (fun u : ℝ ↦ κ * Real.exp u + (M + 1) * u) atTop atBot := by
    refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop
      (by simpa using tendsto_const_nhds.add hzero)).congr fun u ↦ ?_
    field_simp [(Real.exp_pos u).ne']
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hbot.eventually_le_atBot 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left (0 : ℝ) R)]
  refine ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).union ?_
  refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (max 0 R)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
  exact Real.exp_le_exp.mpr (by linarith [hR u ((le_max_right 0 R).trans (mem_Ioi.mp hu).le)])

private lemma exists_uniform_neg_decay_Icc {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C > 0, ∀ α ∈ Set.Icc a b, ∀ μ ∈ Set.Icc (0 : ℝ) 3, ∀ ξ : ℝ, 0 ≤ ξ →
      |Real.mittagLeffler α μ (-ξ)| ≤ C / (1 + ξ) := by
  have ha₀ : 0 < a := lt_trans zero_lt_one ha
  have hb₀ : 0 < b := lt_of_lt_of_le ha₀ hab
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (continuousOn_mittagLeffler_box (a := a) (b := b) (M := 3) ha₀ zero_le_one)
  let φ : ℝ := (π / 2 + π / b) / 2
  have hpi_b : π / 2 < π / b := by rw [div_lt_div_iff₀ zero_lt_two hb₀]; nlinarith [Real.pi_pos]
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith
  have hφ₂ : φ < π := by
    have : π / b < π := (div_lt_iff₀ hb₀).mpr (by nlinarith [Real.pi_pos])
    dsimp only [φ]; linarith
  have hbφ_pi : b * φ < π := by
    rw [mul_comm, ← lt_div_iff₀ hb₀]; dsimp only [φ]; linarith
  let c₀ : ℝ := (1 + Real.cos (b * φ)) / 2
  have hc₀_pos : 0 < c₀ := by
    have hlt := Real.strictAntiOn_cos ⟨(mul_pos hb₀ (by linarith [Real.pi_pos])).le, hbφ_pi.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hbφ_pi
    rw [Real.cos_pi] at hlt; dsimp only [c₀]; linarith
  have hc₀_le1 : c₀ ≤ 1 := by dsimp only [c₀]; linarith [Real.cos_le_one (b * φ)]
  have hray_int : IntegrableOn (fun u : ℝ ↦ Real.exp (Real.cos φ * Real.exp u + (1 + b) * u))
      (Set.Ioi 0) :=
    integrableOn_superexp_Ioi (Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)) (1 + b)
  let Iray : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (Real.cos φ * Real.exp u + (1 + b) * u)
  let Iarc : ℝ := 2 * φ * Real.exp 1
  let C₁ : ℝ := (2 * π * Real.sqrt c₀)⁻¹ * (2 * Iray + Iarc)
  let C : ℝ := max (2 * max M₀ 1) (max C₁ 1)
  refine ⟨C, lt_of_lt_of_le zero_lt_one ((le_max_right C₁ 1).trans (le_max_right _ _)),
    fun α hα μ hμ ξ hξ ↦ ?_⟩
  have hα₀ : 0 < α := lt_of_lt_of_le ha₀ hα.1
  rcases le_or_gt ξ 1 with hξ1 | hξ1
  · have hval := hM₀ (α, μ, -ξ) ⟨hα, ⟨by linarith [hμ.1], hμ.2⟩, ⟨by linarith, by linarith⟩⟩
    rw [Real.norm_eq_abs] at hval
    have hle2 : max M₀ 1 ≤ (2 * max M₀ 1) / (1 + ξ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [le_trans zero_le_one (le_max_right M₀ 1)]
    exact ((hval.trans (le_max_left _ _)).trans hle2).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hαφ_pi : α * φ < π :=
      (mul_le_mul_of_nonneg_right hα.2 (by linarith [Real.pi_pos])).trans_lt hbφ_pi
    have hz_arg : α * φ < |(((-ξ : ℝ) : ℂ)).arg| := by
      rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (lt_trans zero_lt_one hξ1)),
        abs_of_pos Real.pi_pos]
      exact hαφ_pi
    have hrep := Complex.mittagLeffler_eq_hankelLogPolarIntegral hα₀ hφ₁ hφ₂ hαφ_pi (μ : ℂ)
      (Or.inr hz_arg)
    let m : ℝ := Real.sqrt c₀ * (1 + ξ)
    have hm : 0 < m := mul_pos (Real.sqrt_pos.mpr hc₀_pos) (by linarith)
    have hden_lb : ∀ w : ℂ, 0 ≤ w.re → |w.im| ≤ φ →
        m ≤ ‖Complex.exp ((α : ℂ) * w) - ((-ξ : ℝ) : ℂ)‖ := by
      intro w hw_re hw_im
      let Rw : ℝ := Real.exp (α * w.re)
      let ψ : ℝ := α * w.im
      have hRw_ge1 : 1 ≤ Rw := Real.one_le_exp (mul_nonneg hα₀.le hw_re)
      have hψ_le : |ψ| ≤ b * φ := by
        dsimp only [ψ]; rw [abs_mul, abs_of_pos hα₀]
        exact mul_le_mul hα.2 hw_im (abs_nonneg _) hb₀.le
      have hcos_ψ : 2 * c₀ - 1 ≤ Real.cos ψ := by
        rw [← Real.cos_abs ψ, show 2 * c₀ - 1 = Real.cos (b * φ) by dsimp only [c₀]; ring]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hbφ_pi.le hψ_le
      have hsplit : (α : ℂ) * w = ((α * w.re : ℝ) : ℂ) + ((ψ : ℝ) : ℂ) * Complex.I := by
        dsimp only [ψ]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      have hre_exp : (Complex.exp ((α : ℂ) * w)).re = Rw * Real.cos ψ := by
        rw [hsplit, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
          Complex.exp_ofReal_mul_I_re]; dsimp only [Rw]; ring
      have him_exp : (Complex.exp ((α : ℂ) * w)).im = Rw * Real.sin ψ := by
        rw [hsplit, Complex.exp_add, Complex.mul_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
          Complex.exp_ofReal_mul_I_im]; dsimp only [Rw]; ring
      have hsq : m * m ≤
          ‖Complex.exp ((α : ℂ) * w) - ((-ξ : ℝ) : ℂ)‖ *
            ‖Complex.exp ((α : ℂ) * w) - ((-ξ : ℝ) : ℂ)‖ := by
        simp_rw [← sq]; dsimp only [m]
        rw [mul_pow, Real.sq_sqrt hc₀_pos.le, Complex.sq_norm, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, hre_exp, him_exp, Complex.ofReal_re, Complex.ofReal_im,
          show (Rw * Real.cos ψ - -ξ) * (Rw * Real.cos ψ - -ξ) +
              (Rw * Real.sin ψ - 0) * (Rw * Real.sin ψ - 0) =
            Rw ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) + 2 * Rw * ξ * Real.cos ψ + ξ ^ 2 by ring,
          Real.cos_sq_add_sin_sq, mul_one]
        have hq1 : c₀ * (Rw + ξ) ^ 2 + (1 - c₀) * (Rw - ξ) ^ 2 =
            Rw ^ 2 + 2 * Rw * ξ * (2 * c₀ - 1) + ξ ^ 2 := by ring
        have hq2 : 2 * Rw * ξ * (2 * c₀ - 1) ≤ 2 * Rw * ξ * Real.cos ψ :=
          mul_le_mul_of_nonneg_left hcos_ψ (by positivity)
        have h1 : c₀ * (1 + ξ) ^ 2 ≤ c₀ * (Rw + ξ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hc₀_pos.le
        linarith [mul_nonneg (sub_nonneg.mpr hc₀_le1) (sq_nonneg (Rw - ξ))]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq
    let K_fn : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - (μ : ℂ)) * w) /
        (Complex.exp ((α : ℂ) * w) - ((-ξ : ℝ) : ℂ))
    have hray_bd : ∀ σ : ℝ, σ = φ ∨ σ = -φ →
        ‖∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤ Iray / m := by
      intro σ hσ
      have hσ_abs : |σ| ≤ φ := by
        rcases hσ with rfl | rfl <;> simp [abs_of_pos (by linarith [Real.pi_pos] : 0 < φ)]
      have hcos_σ : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
      have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
          ‖K_fn ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
            Real.exp (Real.cos φ * Real.exp u + (1 + b) * u) / m := by
        intro u hu
        dsimp only [K_fn]; rw [norm_div, Complex.norm_exp]
        refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) hm
          (hden_lb _ (by simpa using (mem_Ioi.mp hu).le) (by simpa using hσ_abs))
        have hre : (Complex.exp ((u : ℂ) + (σ : ℂ) * Complex.I) +
            (1 + (α : ℂ) - (μ : ℂ)) * ((u : ℂ) + (σ : ℂ) * Complex.I)).re =
            Real.exp u * Real.cos σ + (1 + α - μ) * u := by
          rw [Complex.add_re, Complex.exp_add]
          simp [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
            Complex.exp_ofReal_mul_I_re]
        rw [hre, hcos_σ]; nlinarith [hα.2, hμ.1, (mem_Ioi.mp hu).le]
      have hγ : Continuous (fun u : ℝ ↦ (u : ℂ) + (σ : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hcont : ContinuousOn (fun u : ℝ ↦ K_fn ((u : ℂ) + (σ : ℂ) * Complex.I)) (Set.Ioi 0) :=
        (Complex.continuous_exp.comp ((Complex.continuous_exp.comp hγ).add
          (continuous_const.mul hγ))).continuousOn.div
          ((Complex.continuous_exp.comp (continuous_const.mul hγ)).sub
            continuous_const).continuousOn fun u hu ↦
          norm_pos_iff.mp (lt_of_lt_of_le hm
            (hden_lb _ (by simpa using (mem_Ioi.mp hu).le) (by simpa using hσ_abs)))
      have hint : IntegrableOn (fun u : ℝ ↦ K_fn ((u : ℂ) + (σ : ℂ) * Complex.I)) (Set.Ioi 0) :=
        (hray_int.div_const m).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono hpt)
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hint.norm (hray_int.div_const m) measurableSet_Ioi hpt).trans
          (integral_div m _).le)
    have harc_bd : ‖Complex.I * ∫ θ in -φ..φ, K_fn ((0 : ℝ) + (θ : ℂ) * Complex.I)‖ ≤
        Iarc / m := by
      have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -φ) (b := φ)
        (C := Real.exp 1 / m) (f := fun θ : ℝ ↦ K_fn ((0 : ℝ) + (θ : ℂ) * Complex.I)) fun θ hθ ↦ ?_
      · rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hbd
        exact hbd.trans (le_of_eq (by dsimp only [Iarc]; ring))
      · rw [Set.uIoc_of_le (by linarith)] at hθ
        dsimp only [K_fn]; rw [norm_div, Complex.norm_exp]
        refine div_le_div₀ (Real.exp_pos 1).le (Real.exp_le_exp.mpr ?_) hm
          (hden_lb _ (by simp) (by simpa using abs_le.mpr ⟨hθ.1.le, hθ.2⟩))
        have hre : (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 + (α : ℂ) - (μ : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)).re = Real.cos θ := by
          simp [Complex.exp_ofReal_mul_I_re]
        rw [hre]; exact Real.cos_le_one θ
    rw [show |Real.mittagLeffler α μ (-ξ)| =
          ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) ((-ξ : ℝ) : ℂ)‖ by
          rw [← Complex.ofReal_mittagLeffler, Complex.norm_real, Real.norm_eq_abs],
      hrep, Complex.hankelLogPolarIntegral_def, norm_mul, norm_inv,
      show ‖(2 : ℂ) * (π : ℂ) * Complex.I‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
    have hpos_ray := hray_bd φ (Or.inl rfl)
    have hneg_ray : ‖∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) - (φ : ℂ) * Complex.I)‖ ≤ Iray / m := by
      simpa [sub_eq_add_neg] using hray_bd (-φ) (Or.inr rfl)
    have htri : ‖(∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) + (φ : ℂ) * Complex.I)) -
          (∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) - (φ : ℂ) * Complex.I)) +
          Complex.I * ∫ θ in -φ..φ, K_fn ((0 : ℝ) + (θ : ℂ) * Complex.I)‖ ≤
        (2 * Iray + Iarc) / m := by
      have h1 := norm_add_le
        ((∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) + (φ : ℂ) * Complex.I)) -
          (∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) - (φ : ℂ) * Complex.I)))
        (Complex.I * ∫ θ in -φ..φ, K_fn ((0 : ℝ) + (θ : ℂ) * Complex.I))
      have h2 := norm_sub_le
        (∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) + (φ : ℂ) * Complex.I))
        (∫ u in Set.Ioi (0 : ℝ), K_fn ((u : ℂ) - (φ : ℂ) * Complex.I))
      rw [add_div, two_mul, add_div]; linarith
    have hstep := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (2 * π)⁻¹)
    rw [show (2 * π)⁻¹ * ((2 * Iray + Iarc) / m) = C₁ / (1 + ξ) by
      dsimp only [C₁, m]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hc₀_pos).ne', (by linarith : 1 + ξ ≠ 0)]]
      at hstep
    exact hstep.trans (div_le_div_of_nonneg_right
      ((le_max_left C₁ 1).trans (le_max_right _ _)) (by linarith))

private lemma exists_eps_pos_Icc {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ ε > 0, ε < a / 4 ∧ ∀ α ∈ Set.Icc a b, ∀ β ≥ 3 / 2 * α - ε, ∀ x : ℝ,
      0 < Real.mittagLeffler α β x := by
  have ha₀ : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨C, _, hdec⟩ := exists_uniform_neg_decay_Icc ha hab hb
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : a / 4 ≤ 1)) continuous_inv_Gamma_real.continuousOn
  let cΓ : ℝ := (Real.Gamma u₀)⁻¹
  have hcΓ_pos : 0 < cΓ := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith [hu₀_mem.1]))
  let R : ℝ := 2 * C / cΓ + 1
  have hR_pos : 0 < R := by positivity
  let map₀ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, 3 / 2 * q.1, -q.2)
  have hmap₀_c : Continuous map₀ := by dsimp only [map₀]; fun_prop
  have hΦ₀_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.mittagLeffler q.1 (3 / 2 * q.1) (-q.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) R) :=
    (continuousOn_mittagLeffler_box (a := a) (b := b) (M := 3) (R := R) ha₀
      hR_pos.le).comp hmap₀_c.continuousOn fun q hq ↦ by
        dsimp only [map₀]
        exact ⟨hq.1, ⟨by linarith [hq.1.1], by linarith [hq.1.2, hb]⟩,
          ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (Set.Nonempty.prod (Set.nonempty_Icc.mpr hab) (Set.nonempty_Icc.mpr hR_pos.le)) hΦ₀_cont
  let m₀ : ℝ := Real.mittagLeffler q₀.1 (3 / 2 * q₀.1) (-q₀.2)
  have hm₀_pos : 0 < m₀ := mittagLeffler_pos_of_ge_three_halves_mul
    (lt_of_lt_of_le ha₀ hq₀_mem.1.1) (lt_of_le_of_lt hq₀_mem.1.2 hb) le_rfl (-q₀.2)
  let K₁ : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ (Set.Icc (0 : ℝ) (a / 4) ×ˢ Set.Icc (0 : ℝ) R)
  let map₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, 3 / 2 * q.1 - q.2.1, -q.2.2)
  have hmap₁_c : Continuous map₁ := by dsimp only [map₁]; fun_prop
  let Φ : ℝ × ℝ × ℝ → ℝ := fun q ↦ Real.mittagLeffler q.1 (3 / 2 * q.1 - q.2.1) (-q.2.2)
  have hΦ_cont : ContinuousOn Φ K₁ :=
    (continuousOn_mittagLeffler_box (a := a) (b := b) (M := 3) (R := R) ha₀
      hR_pos.le).comp hmap₁_c.continuousOn fun q hq ↦ by
        dsimp only [map₁]
        exact ⟨hq.1, ⟨by linarith [hq.1.1, hq.2.1.2], by linarith [hq.1.2, hq.2.1.1, hb]⟩,
          ⟨by linarith [hq.2.2.2], by linarith [hq.2.2.1]⟩⟩
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      hΦ_cont) (m₀ / 2) (half_pos hm₀_pos)
  let ε : ℝ := min (δ₀ / 2) (a / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hδ₀) (by positivity)
  have hε_lt : ε < a / 4 := (min_le_right (δ₀ / 2) (a / 8)).trans_lt (by linarith)
  refine ⟨ε, hε_pos, hε_lt, fun α hα β hβ x ↦ ?_⟩
  have hα₀ : 0 < α := lt_of_lt_of_le ha₀ hα.1
  have hα₂ : α < 2 := lt_of_le_of_lt hα.2 hb
  rcases le_or_gt (3 / 2 * α) β with hge | hlt_32
  · exact mittagLeffler_pos_of_ge_three_halves_mul hα₀ hα₂ hge x
  · by_cases hx : 0 ≤ x
    · exact Real.mittagLeffler_pos hα₀ (by linarith [hε_lt, hα.1]) hx
    · push Not at hx
      let ξ : ℝ := -x
      have hξ_pos : 0 < ξ := neg_pos.mpr hx
      rw [show x = -ξ by ring]
      rcases le_or_gt ξ R with hξR | hξR
      · let δ : ℝ := 3 / 2 * α - β
        have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
        have hδ_le : δ ≤ ε := by dsimp only [δ]; linarith
        have hdist : dist (α, δ, ξ) (α, (0 : ℝ), ξ) < δ₀ := by
          rw [show dist (α, δ, ξ) (α, (0 : ℝ), ξ) = |δ| by simp [Prod.dist_eq],
            abs_of_nonneg hδ_nn]
          exact hδ_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
        have hclose := huc (α, δ, ξ) ⟨hα, ⟨hδ_nn, hδ_le.trans hε_lt.le⟩, ⟨hξ_pos.le, hξR⟩⟩
          (α, 0, ξ) ⟨hα, ⟨le_rfl, by positivity⟩, ⟨hξ_pos.le, hξR⟩⟩ hdist
        rw [Real.dist_eq] at hclose
        have hbase_lb : m₀ ≤ Φ (α, 0, ξ) := by
          dsimp only [Φ]; rw [sub_zero]; exact hq₀_min (mk_mem_prod hα ⟨hξ_pos.le, hξR⟩)
        rw [← show Φ (α, δ, ξ) = Real.mittagLeffler α β (-ξ) by dsimp only [Φ, δ]; congr 2; ring]
        linarith [(abs_lt.mp hclose).1]
      · have hβα_mem : β - α ∈ Set.Icc (a / 4) 1 :=
          ⟨by linarith [hε_lt, hα.1], by linarith [hα.2]⟩
        have hcΓ_le : cΓ ≤ (Real.Gamma (β - α))⁻¹ := hu₀_min hβα_mem
        have hdec_lt : |Real.mittagLeffler α (β - α) (-ξ)| < cΓ := by
          refine (hdec α hα (β - α) ⟨by linarith [hβα_mem.1], by linarith [hβα_mem.2]⟩
            ξ hξ_pos.le).trans_lt ((div_lt_iff₀ (by linarith)).mpr ?_)
          have hmul : cΓ * (2 * C / cΓ) = 2 * C := mul_div_cancel₀ _ hcΓ_pos.ne'
          dsimp only [R] at hξR; nlinarith
        have hshift := Real.mul_mittagLeffler_add_left hα₀ (β - α) (-ξ)
        rw [show α + (β - α) = β by ring] at hshift
        have hprod_neg : (-ξ) * Real.mittagLeffler α β (-ξ) < 0 := by
          rw [hshift]; linarith [le_abs_self (Real.mittagLeffler α (β - α) (-ξ))]
        nlinarith

/-- **Popov--Sedletskiy real-axis positivity threshold**: there exists a strictly increasing
function $f : \mathbb{R} \to \mathbb{R}$ on $(1, 2)$ satisfying
$\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all $\alpha \in (1, 2)$ such that for every
$\alpha \in (1, 2)$, every $\beta > f(\alpha)$, and every $x \in \mathbb{R}$,
$E_{\alpha, \beta}(x) > 0$. -/
theorem exists_strictMonoOn_real_mittagLeffler_pos :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Set.Ioo 1 2) ∧
      (∀ α ∈ Set.Ioo (1 : ℝ) 2, α < f α ∧ f α < 3 / 2 * α) ∧
      ∀ α ∈ Set.Ioo (1 : ℝ) 2, ∀ β : ℝ, f α < β → ∀ x : ℝ, 0 < Real.mittagLeffler α β x := by
  let S : ℝ → Set ℝ := fun α ↦
    {μ ∈ Set.Icc (5 / 4 * α) (3 / 2 * α) | ∀ β ≥ μ, ∀ x : ℝ, 0 < Real.mittagLeffler α β x}
  let g : ℝ → ℝ := fun α ↦ sInf (S α)
  have hS_bdd : ∀ α : ℝ, BddBelow (S α) := fun α ↦ ⟨5 / 4 * α, fun _ hμ ↦ hμ.1.1⟩
  have hS_top : ∀ α ∈ Set.Ioo (1 : ℝ) 2, 3 / 2 * α ∈ S α := fun α hα ↦
    ⟨⟨by linarith [hα.1], le_rfl⟩, fun β hβ x ↦
      mittagLeffler_pos_of_ge_three_halves_mul (lt_trans zero_lt_one hα.1) hα.2 hβ x⟩
  have hg_le : ∀ α ∈ Set.Ioo (1 : ℝ) 2, g α ≤ 3 / 2 * α := fun α hα ↦
    csInf_le (hS_bdd α) (hS_top α hα)
  let G : ℝ → ℝ := fun α ↦ sSup (g '' Set.Ioc 1 α)
  have hG_bdd : ∀ α ∈ Set.Ioo (1 : ℝ) 2, BddAbove (g '' Set.Ioc 1 α) := by
    intro α hα; refine ⟨3, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    exact (hg_le t ⟨ht.1, lt_of_le_of_lt ht.2 hα.2⟩).trans (by linarith [ht.2, hα.2])
  have hG_mono : MonotoneOn G (Set.Ioo 1 2) := fun α₁ hα₁ α₂ hα₂ h12 ↦
    csSup_le_csSup (hG_bdd α₂ hα₂) ((Set.nonempty_Ioc.mpr hα₁.1).image g)
      (Set.image_mono (Set.Ioc_subset_Ioc_right h12))
  have hG_lt : ∀ α ∈ Set.Ioo (1 : ℝ) 2, G α < 3 / 2 * α := by
    intro α hα
    let a : ℝ := (1 + α) / 2
    obtain ⟨ε, hε, hε_a4, hpos_Icc⟩ :=
      exists_eps_pos_Icc (a := a) (b := α) (by dsimp only [a]; linarith [hα.1])
        (by dsimp only [a]; linarith [hα.1]) hα.2
    refine (csSup_le ((Set.nonempty_Ioc.mpr hα.1).image g) ?_).trans_lt
      (max_lt (by dsimp only [a]; linarith [hα.1] : 3 / 2 * a < 3 / 2 * α)
        (by linarith : 3 / 2 * α - ε < 3 / 2 * α))
    rintro _ ⟨t, ht, rfl⟩
    have ht_mem : t ∈ Set.Ioo (1 : ℝ) 2 := ⟨ht.1, lt_of_le_of_lt ht.2 hα.2⟩
    rcases le_or_gt t a with hta | hat
    · exact ((hg_le t ht_mem).trans (by linarith)).trans (le_max_left _ _)
    · exact ((csInf_le (hS_bdd t) ⟨⟨by linarith, by linarith⟩,
        fun β hβ x ↦ hpos_Icc t ⟨hat.le, ht.2⟩ β hβ x⟩).trans (by linarith [ht.2])).trans
        (le_max_right _ _)
  let f : ℝ → ℝ := fun α ↦ (max (G α) (5 / 4 * α) + 3 / 2 * α) / 2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro α₁ hα₁ α₂ hα₂ hlt
    have hm1 : max (G α₁) (5 / 4 * α₁) ≤ max (G α₂) (5 / 4 * α₂) :=
      max_le_max (hG_mono hα₁ hα₂ hlt.le) (by linarith)
    dsimp only [f]; linarith
  · intro α hα
    have hlt : max (G α) (5 / 4 * α) < 3 / 2 * α := max_lt (hG_lt α hα) (by linarith [hα.1])
    have hle : 5 / 4 * α ≤ max (G α) (5 / 4 * α) := le_max_right (G α) (5 / 4 * α)
    dsimp only [f]; exact ⟨by linarith [hα.1], by linarith⟩
  · intro α hα β hβ x
    have hg_le_G : g α ≤ G α :=
      le_csSup (hG_bdd α hα) (Set.mem_image_of_mem g ⟨hα.1, le_rfl⟩)
    have hlt : max (G α) (5 / 4 * α) < 3 / 2 * α := max_lt (hG_lt α hα) (by linarith [hα.1])
    have hle : G α ≤ max (G α) (5 / 4 * α) := le_max_left (G α) (5 / 4 * α)
    obtain ⟨μ, hμS, hμβ⟩ := exists_lt_of_csInf_lt ⟨3 / 2 * α, hS_top α hα⟩
      ((by dsimp only [f]; linarith : g α < f α).trans hβ)
    exact hμS.2 β hμβ.le x

/-- **Popov--Sedletskiy real-axis non-vanishing threshold**: there exists a strictly increasing
function $f : \mathbb{R} \to \mathbb{R}$ on $(1, 2)$ satisfying
$\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all $\alpha \in (1, 2)$ such that for every
$\alpha \in (1, 2)$, every $\beta > f(\alpha)$, and every $x \in \mathbb{R}$,
$E_{\alpha, \beta}(x) \ne 0$. -/
theorem exists_strictMonoOn_real_mittagLeffler_ne_zero :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Set.Ioo 1 2) ∧
      (∀ α ∈ Set.Ioo (1 : ℝ) 2, α < f α ∧ f α < 3 / 2 * α) ∧
      ∀ α ∈ Set.Ioo (1 : ℝ) 2, ∀ β : ℝ, f α < β → ∀ x : ℝ, Real.mittagLeffler α β x ≠ 0 := by
  obtain ⟨f, hmono, hbd, hpos⟩ := exists_strictMonoOn_real_mittagLeffler_pos
  exact ⟨f, hmono, hbd, fun α hα β hβ x ↦ (hpos α hα β hβ x).ne'⟩

end Papers.arxiv_2404_11486
