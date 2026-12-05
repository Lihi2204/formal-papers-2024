module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytic and Calculus Bounds for Belief Propagation

This file establishes the deterministic real-analytic, Taylor, and finite-product calculus bounds
underlying the belief propagation contraction and noisy-channel sensitivity arguments of
`arXiv:2404.00768v1`.

## Main declarations

* `Papers.arxiv_2404_00768.abs_inv_one_add_sub_le_rpow`: elementary Hölder-type calculus bound
  `|(1 / (1 + x)) - (1 / (1 + y))| ≤ (1 / p) * |x ^ p - y ^ p|` for `0 < p < 1` and `x, y ≥ 0`,
  together with specializations at `p = 1 / 2` and `p = 1 / 4`.
* `Papers.arxiv_2404_00768.bpSqrtRatio` and `Papers.arxiv_2404_00768.bpFourthRootRatio`:
  the square-root and fourth-root belief propagation likelihood-ratio factors
  `√((1 - ε x) / (1 + ε x))` and `((1 - ε x) / (1 + ε x)) ^ (1 / 4)`, with antitonicity and
  worst-case sign-alignment product inequalities.
* `Papers.arxiv_2404_00768.exists_bpSqrtRatio_quadratic_upper` and
  `Papers.arxiv_2404_00768.bpSqrtRatio_one_le_quadratic`: quadratic and exponential upper
  bounds `√((1 - x) / (1 + x)) ≤ 1 - x + 3 x^2 / 5 ≤ exp(-x + 3 x^2 / 5)` for `|x| ≤ 1 / 6`.
* `Papers.arxiv_2404_00768.exists_deriv_bpSqrtRatio_shift_le`,
  `Papers.arxiv_2404_00768.abs_bpSqrtRatio_sub_le_small`, and
  `Papers.arxiv_2404_00768.abs_bpSqrtRatio_sub_le_large`: derivative and Lipschitz bounds on
  `bpSqrtRatio` in both the small-`ε` and large-`ε` regimes, plus linear Taylor remainder estimates
  for `bpFourthRootRatio` and finite-product telescoping bounds.
* `Papers.arxiv_2404_00768.largeEpsNu` and
  `Papers.arxiv_2404_00768.exists_bpSqrtRatio_large_eps_bound`: deterministic two-point
  contraction estimate for `bpSqrtRatio` across `ε ∈ [ε_star, 1)`.
* `Papers.arxiv_2404_00768.abs_bayes_posterior_sub_le` and
  `Papers.arxiv_2404_00768.abs_bayes_bias_sub_le`: Bayes posterior and bias stability under
  multiplicative likelihood perturbations.

## Source correspondence

* `\label{claim:small-1}` (`main.tex:755-758`, proof `2008-2012`): `abs_inv_one_add_sub_le_rpow`.
* `\label{eq:polyrize}` (`main.tex:838-841`): `abs_two_div_one_add_sub_le_sqrt` and
  `abs_two_div_one_add_sub_le_fourth_root`.
* `\label{eq:monotone}` (`main.tex:850-855`, `1407-1410`): `antitoneOn_bpSqrtRatio`,
  `abs_prod_bpSqrtRatio_sub_le_max`, and `abs_prod_bpSqrtRatio_sub_le_max_trunc`.
* `\label{eq:MVT}` (`main.tex:947-949`, `1455-1461`): `abs_prod_sub_prod_le_sum_erase` and
  `abs_bpSqrtRatio_sub_le_large`.
* `\label{claim:small-3}` (`main.tex:956-958`, proof `2020-2028`):
  `exists_bpSqrtRatio_quadratic_upper`, `bpSqrtRatio_one_le_quadratic`, and
  `bpSqrtRatio_one_le_exp_quadratic`.
* `\label{claim:small-4}` (`main.tex:960-963`, proof `2030-2034`):
  `exists_deriv_bpSqrtRatio_shift_le` and `abs_bpSqrtRatio_sub_le_small`.
* `\label{lem:term-der}` (`main.tex:1398-1402`, proof `2110-2144`, deterministic step):
  `largeEpsNu`, `bpSqrtRatio_large_eps_term_le`, and `exists_bpSqrtRatio_large_eps_bound`.
* `\label{eq:psi-bound}` (`main.tex:1817-1821`): `one_sub_two_mul_le_pow_div_and_le_exp`,
  `abs_bayes_posterior_sub_le`, and `abs_bayes_bias_sub_le`.

## Formalization Notes

* In `\label{claim:small-4}` (`main.tex:960-963`), the statement writes
  `\varepsilon < \varepsilon^*` with `\varepsilon \ge 0` implicit;
  `exists_deriv_bpSqrtRatio_shift_le` includes `0 ≤ ε` explicitly.
* In the proof of `\label{lem:term-der}` (`main.tex:2129-2135`), the intermediate bound on
  `f(1 - \tau \eta^{1/4} - |\xi|)` scales as `\eta^{1/8}` as `\eta = (1 - \varepsilon)/2 \to 0`
  rather than `\eta^{1/4}`; the exact quantity remains strictly bounded below `1` by
  `1 - 5 \varepsilon_*^2 / 24` across `\varepsilon \in [\varepsilon_*, 1)` and bounded above by
  `2 \eta^{1/8}`, as proved in `bpSqrtRatio_large_eps_term_le`.
-/

public section

namespace Papers.arxiv_2404_00768

/-! ### 1. Fractional-power comparison for `(1 + x)⁻¹` -/

private lemma inv_one_add_sq_le_rpow_sub_one {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ht : 0 < t) :
    1 / (1 + t) ^ 2 ≤ t ^ (p - 1) := by
  rcases le_total t 1 with ht1 | ht1
  · have h1 : (1 : ℝ) ≤ t ^ (p - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith : p - 1 ≤ 0)
    have h2 : 1 / (1 + t) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact h2.trans h1
  · have h1 : 1 / (1 + t) ^ 2 ≤ t ^ (-2 : ℝ) := by
      have hdiv : 1 / (1 + t) ^ 2 ≤ 1 / t ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hrpow : t ^ (-2 : ℝ) = 1 / t ^ 2 := by rw [one_div, Real.rpow_neg ht.le]; norm_cast
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

private lemma inv_one_add_sub_le_rpow_of_le {p x y : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    1 / (1 + x) - 1 / (1 + y) ≤ (1 / p) * (y ^ p - x ^ p) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t ↦ (1 / p) * t ^ p + 1 / (1 + t)
    let g' : ℝ → ℝ := fun t ↦ t ^ (p - 1) - 1 / (1 + t) ^ 2
    have hcont : ContinuousOn g (Set.Icc x y) := by
      refine ContinuousOn.add
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ .inr hp₀.le)) ?_
      exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by linarith [hx.trans ht.1]
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hx ht.1
      have hd1 : HasDerivAt (fun s ↦ (1 / p) * s ^ p) (t ^ (p - 1)) t := by
        refine ((Real.hasDerivAt_rpow_const (.inl ht_pos.ne')).const_mul (1 / p)).congr_deriv ?_
        field_simp [hp₀.ne']
      have hd2 : HasDerivAt (fun s ↦ 1 / (1 + s)) (-(1 / (1 + t) ^ 2)) t := by
        have hden : HasDerivAt (fun s ↦ 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (zero_add 1)
        refine ((hasDerivAt_const t (1 : ℝ)).div hden (by linarith)).congr_deriv ?_
        ring
      refine (hd1.add hd2).congr_deriv ?_
      dsimp only [g']
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hderiv
    have hg'_nonneg : 0 ≤ g' c :=
      sub_nonneg.mpr (inv_one_add_sq_le_rpow_sub_one hp₀ hp₁ (lt_of_le_of_lt hx hc.1))
    have hdiff : 0 ≤ g y - g x := by
      have hdiv : 0 ≤ (g y - g x) / (y - x) := hslope ▸ hg'_nonneg
      have hmul := mul_nonneg hdiv (sub_pos.mpr hlt).le
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    dsimp only [g] at hdiff
    linarith

/-- For `0 < p < 1` and nonnegative reals `x, y`, the difference of `(1 + x)⁻¹` and `(1 + y)⁻¹`
is bounded by `(1 / p) * |x ^ p - y ^ p|`. -/
theorem abs_inv_one_add_sub_le_rpow {p x y : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |1 / (1 + x) - 1 / (1 + y)| ≤ (1 / p) * |x ^ p - y ^ p| := by
  rcases le_total x y with hxy | hyx
  · have h1 : 0 ≤ 1 / (1 + x) - 1 / (1 + y) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    have h2 : 0 ≤ y ^ p - x ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hp₀.le)
    rw [abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg h2]
    exact inv_one_add_sub_le_rpow_of_le hp₀ hp₁ hx hxy
  · have h1 : 0 ≤ 1 / (1 + y) - 1 / (1 + x) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    have h2 : 0 ≤ x ^ p - y ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow hy hyx hp₀.le)
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonneg h2]
    exact inv_one_add_sub_le_rpow_of_le hp₀ hp₁ hy hyx

/-- Specialization of the fractional-power comparison at `p = 1 / 2` for the belief propagation
rational map `x ↦ 2 / (1 + x) - 1`. -/
theorem abs_two_div_one_add_sub_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(2 / (1 + x) - 1) - (2 / (1 + y) - 1)| ≤ 4 * |Real.sqrt x - Real.sqrt y| := by
  have hrew : (2 / (1 + x) - 1) - (2 / (1 + y) - 1) = 2 * (1 / (1 + x) - 1 / (1 + y)) := by ring
  have hbase := abs_inv_one_add_sub_le_rpow (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hx hy
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow]
  linarith

/-- Specialization of the fractional-power comparison at `p = 1 / 4` for the belief propagation
rational map `x ↦ 2 / (1 + x) - 1`. -/
theorem abs_two_div_one_add_sub_le_fourth_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(2 / (1 + x) - 1) - (2 / (1 + y) - 1)| ≤ 8 * |x ^ (1 / 4 : ℝ) - y ^ (1 / 4 : ℝ)| := by
  have hrew : (2 / (1 + x) - 1) - (2 / (1 + y) - 1) = 2 * (1 / (1 + x) - 1 / (1 + y)) := by ring
  have hbase := abs_inv_one_add_sub_le_rpow (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hx hy
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-! ### 2. Belief propagation ratio-root functions and monotonicity -/

/-- Square-root likelihood-ratio factor `√((1 - ε * x) / (1 + ε * x))` appearing in belief
propagation tree recursion bounds. -/
noncomputable def bpSqrtRatio (ε x : ℝ) : ℝ :=
  Real.sqrt ((1 - ε * x) / (1 + ε * x))

lemma bpSqrtRatio_def (ε x : ℝ) :
    bpSqrtRatio ε x = Real.sqrt ((1 - ε * x) / (1 + ε * x)) := by rfl

/-- `bpSqrtRatio ε x` is nonnegative for all `ε, x : ℝ`. -/
theorem bpSqrtRatio_nonneg (ε x : ℝ) : 0 ≤ bpSqrtRatio ε x :=
  Real.sqrt_nonneg _

@[simp]
lemma bpSqrtRatio_zero_right (ε : ℝ) : bpSqrtRatio ε 0 = 1 := by
  simp [bpSqrtRatio]

@[simp]
lemma bpSqrtRatio_zero_left (x : ℝ) : bpSqrtRatio 0 x = 1 := by
  simp [bpSqrtRatio]

/-- Square of `bpSqrtRatio ε x` on its natural domain `-1 < ε * x ≤ 1`. -/
theorem sq_bpSqrtRatio {ε x : ℝ} (hlo : -1 < ε * x) (hhi : ε * x ≤ 1) :
    bpSqrtRatio ε x ^ 2 = (1 - ε * x) / (1 + ε * x) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

/-- Finite product of `bpSqrtRatio ε` equals the square root of the finite product of likelihood
ratios whenever `-1 < ε * x i ≤ 1` for all indices. -/
theorem prod_bpSqrtRatio_eq_sqrt_prod {ι : Type*} (s : Finset ι) (ε : ℝ) {x : ι → ℝ}
    (hlo : ∀ i ∈ s, -1 < ε * x i) (hhi : ∀ i ∈ s, ε * x i ≤ 1) :
    ∏ i ∈ s, bpSqrtRatio ε (x i) = Real.sqrt (∏ i ∈ s, (1 - ε * x i) / (1 + ε * x i)) := by
  symm
  refine Real.sqrt_prod s fun i hi ↦ div_nonneg ?_ ?_
  · linarith [hhi i hi]
  · linarith [hlo i hi]

/-- Fourth-root likelihood-ratio factor `((1 - ε * x) / (1 + ε * x)) ^ (1 / 4)` used in
second-moment contraction arguments for belief propagation. -/
noncomputable def bpFourthRootRatio (ε x : ℝ) : ℝ :=
  ((1 - ε * x) / (1 + ε * x)) ^ (1 / 4 : ℝ)

lemma bpFourthRootRatio_def (ε x : ℝ) :
    bpFourthRootRatio ε x = ((1 - ε * x) / (1 + ε * x)) ^ (1 / 4 : ℝ) := by rfl

/-- `bpFourthRootRatio ε x` is nonnegative on `-1 < ε * x ≤ 1`. -/
theorem bpFourthRootRatio_nonneg {ε x : ℝ} (hlo : -1 < ε * x) (hhi : ε * x ≤ 1) :
    0 ≤ bpFourthRootRatio ε x :=
  Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _

@[simp]
lemma bpFourthRootRatio_zero_right (ε : ℝ) : bpFourthRootRatio ε 0 = 1 := by
  simp [bpFourthRootRatio]

@[simp]
lemma bpFourthRootRatio_zero_left (x : ℝ) : bpFourthRootRatio 0 x = 1 := by
  simp [bpFourthRootRatio]

/-- Squaring `bpFourthRootRatio ε x` recovers `bpSqrtRatio ε x` when `-1 < ε * x ≤ 1`. -/
theorem sq_bpFourthRootRatio {ε x : ℝ} (hlo : -1 < ε * x) (hhi : ε * x ≤ 1) :
    bpFourthRootRatio ε x ^ 2 = bpSqrtRatio ε x := by
  have hr : 0 ≤ (1 - ε * x) / (1 + ε * x) := div_nonneg (by linarith) (by linarith)
  rw [bpFourthRootRatio_def, bpSqrtRatio_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hr]
  norm_num

/-- Finite product of `bpFourthRootRatio ε` equals the fourth root of the finite product of
likelihood ratios whenever `-1 < ε * x i ≤ 1` for all indices. -/
theorem prod_bpFourthRootRatio_eq_rpow_prod {ι : Type*} (s : Finset ι) (ε : ℝ) {x : ι → ℝ}
    (hlo : ∀ i ∈ s, -1 < ε * x i) (hhi : ∀ i ∈ s, ε * x i ≤ 1) :
    ∏ i ∈ s, bpFourthRootRatio ε (x i) =
      (∏ i ∈ s, (1 - ε * x i) / (1 + ε * x i)) ^ (1 / 4 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hlo i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hhi i (Finset.mem_insert_of_mem hi)),
      bpFourthRootRatio_def, ← Real.mul_rpow]
    · exact div_nonneg (by linarith [hhi a (Finset.mem_insert_self a s)])
        (by linarith [hlo a (Finset.mem_insert_self a s)])
    · refine Finset.prod_nonneg fun i hi ↦ div_nonneg ?_ ?_
      · linarith [hhi i (Finset.mem_insert_of_mem hi)]
      · linarith [hlo i (Finset.mem_insert_of_mem hi)]

/-- For `0 ≤ ε`, `bpSqrtRatio ε` is antitone on `{x | -1 < ε * x ∧ ε * x ≤ 1}`. -/
theorem antitoneOn_bpSqrtRatio {ε : ℝ} (hε : 0 ≤ ε) :
    AntitoneOn (bpSqrtRatio ε) {x : ℝ | -1 < ε * x ∧ ε * x ≤ 1} := by
  intro x hx y hy hxy
  rw [bpSqrtRatio_def, bpSqrtRatio_def]
  apply Real.sqrt_le_sqrt
  have hεxy : ε * x ≤ ε * y := mul_le_mul_of_nonneg_left hxy hε
  rw [div_le_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
  nlinarith

private lemma abs_sub_le_max_of_Icc {a z lo hi : ℝ} (hlo : lo ≤ z) (hhi : z ≤ hi) :
    |a - z| ≤ max |a - hi| |a - lo| := by
  rcases le_total z a with hza | haz
  · calc
      |a - z| = a - z := abs_of_nonneg (sub_nonneg.mpr hza)
      _ ≤ a - lo := by linarith
      _ ≤ |a - lo| := le_abs_self _
      _ ≤ max |a - hi| |a - lo| := le_max_right _ _
  · calc
      |a - z| = z - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr haz)]
      _ ≤ hi - a := by linarith
      _ ≤ |a - hi| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ max |a - hi| |a - lo| := le_max_left _ _

/-- Pointwise coordinate bracketing `y_lo i ≤ z i ≤ y_hi i` inside `{t | -1 < ε * t ≤ 1}` bounds
`|(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (z i))|` by the maximum deviation at the two
extreme configurations `y_lo` and `y_hi`. -/
theorem abs_prod_bpSqrtRatio_sub_le_max_of_le {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 ≤ ε)
    {x z y_lo y_hi : ι → ℝ} (hlo_z : ∀ i, y_lo i ≤ z i) (hz_hi : ∀ i, z i ≤ y_hi i)
    (hdom_lo : ∀ i, -1 < ε * y_lo i) (hdom_hi : ∀ i, ε * y_hi i ≤ 1) :
    |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (z i))| ≤
      max |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (y_lo i))|
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (y_hi i))| := by
  have hanti := antitoneOn_bpSqrtRatio hε
  have hmem_lo : ∀ i, y_lo i ∈ {t : ℝ | -1 < ε * t ∧ ε * t ≤ 1} := fun i ↦
    ⟨hdom_lo i, (mul_le_mul_of_nonneg_left ((hlo_z i).trans (hz_hi i)) hε).trans (hdom_hi i)⟩
  have hmem_z : ∀ i, z i ∈ {t : ℝ | -1 < ε * t ∧ ε * t ≤ 1} := fun i ↦
    ⟨lt_of_lt_of_le (hdom_lo i) (mul_le_mul_of_nonneg_left (hlo_z i) hε),
      (mul_le_mul_of_nonneg_left (hz_hi i) hε).trans (hdom_hi i)⟩
  have hmem_hi : ∀ i, y_hi i ∈ {t : ℝ | -1 < ε * t ∧ ε * t ≤ 1} := fun i ↦
    ⟨lt_of_lt_of_le (hdom_lo i)
      (mul_le_mul_of_nonneg_left ((hlo_z i).trans (hz_hi i)) hε), hdom_hi i⟩
  have hprod_lo : ∏ i, bpSqrtRatio ε (y_hi i) ≤ ∏ i, bpSqrtRatio ε (z i) :=
    Finset.prod_le_prod₀ (fun i _ ↦ bpSqrtRatio_nonneg _ _)
      fun i _ ↦ hanti (hmem_z i) (hmem_hi i) (hz_hi i)
  have hprod_hi : ∏ i, bpSqrtRatio ε (z i) ≤ ∏ i, bpSqrtRatio ε (y_lo i) :=
    Finset.prod_le_prod₀ (fun i _ ↦ bpSqrtRatio_nonneg _ _)
      fun i _ ↦ hanti (hmem_lo i) (hmem_z i) (hlo_z i)
  exact abs_sub_le_max_of_Icc hprod_lo hprod_hi

/-- Worst-case sign-alignment bound for `bpSqrtRatio`: setting `y_lo i = x i - |x i - z i|` and
`y_hi i = x i + |x i - z i|` controls the product deviation at `z` by the maximum of the two
sign-aligned deviations. -/
theorem abs_prod_bpSqrtRatio_sub_le_max {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 ≤ ε)
    {x z : ι → ℝ} (hdom_lo : ∀ i, -1 < ε * (x i - |x i - z i|))
    (hdom_hi : ∀ i, ε * (x i + |x i - z i|) ≤ 1) :
    |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (z i))| ≤
      max |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (x i - |x i - z i|))|
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (x i + |x i - z i|))| := by
  refine abs_prod_bpSqrtRatio_sub_le_max_of_le hε ?_ ?_ hdom_lo hdom_hi
  · intro i
    linarith [le_abs_self (x i - z i)]
  · intro i
    have : z i - x i ≤ |x i - z i| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

/-- Truncated worst-case sign-alignment bound on `[-1, 1]` for `0 ≤ ε < 1`, using
`max (-1) (x i - |x i - z i|)` and `min 1 (x i + |x i - z i|)` to stay away from the singularity
`-ε⁻¹`. -/
theorem abs_prod_bpSqrtRatio_sub_le_max_trunc {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {x z : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) :
    |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (z i))| ≤
      max |(∏ i, bpSqrtRatio ε (x i)) -
            (∏ i, bpSqrtRatio ε (max (-1) (x i - |x i - z i|)))|
        |(∏ i, bpSqrtRatio ε (x i)) -
            (∏ i, bpSqrtRatio ε (min 1 (x i + |x i - z i|)))| := by
  let _ := hx
  refine abs_prod_bpSqrtRatio_sub_le_max_of_le hε₀ ?_ ?_ ?_ ?_
  · intro i
    exact max_le (hz i).1 (by linarith [le_abs_self (x i - z i)])
  · intro i
    refine le_min (hz i).2 ?_
    have : z i - x i ≤ |x i - z i| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · intro i
    have h1 : (-1 : ℝ) ≤ max (-1) (x i - |x i - z i|) := le_max_left _ _
    have h2 : -ε ≤ ε * max (-1) (x i - |x i - z i|) := by
      have := mul_le_mul_of_nonneg_left h1 hε₀
      linarith
    linarith
  · intro i
    have h1 : min 1 (x i + |x i - z i|) ≤ 1 := min_le_left _ _
    have h2 : ε * min 1 (x i + |x i - z i|) ≤ ε := by
      have := mul_le_mul_of_nonneg_left h1 hε₀
      linarith
    linarith

/-! ### 3. Quadratic and exponential upper bounds on `bpSqrtRatio` -/

/-- Explicit quadratic upper bound `√((1 - x) / (1 + x)) ≤ 1 - x + 3 * x ^ 2 / 5` valid for all
`|x| ≤ 1 / 6`. -/
theorem bpSqrtRatio_one_le_quadratic {x : ℝ} (hx : |x| ≤ 1 / 6) :
    Real.sqrt ((1 - x) / (1 + x)) ≤ 1 - x + 3 * x ^ 2 / 5 := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have hpos_den : 0 < 1 + x := by linarith
  have hnonneg_rhs : 0 ≤ 1 - x + 3 * x ^ 2 / 5 := by nlinarith [sq_nonneg x]
  rw [Real.sqrt_le_iff]
  refine ⟨hnonneg_rhs, ?_⟩
  rw [div_le_iff₀ hpos_den]
  have hsq : x ^ 2 ≤ 1 / 36 := by nlinarith
  have hcub : 0 ≤ (9 / 25 * x + 3 / 50) * x ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg x)
  have hpoly : 0 ≤ (1 + x) * (1 - x + 3 * x ^ 2 / 5) ^ 2 - (1 - x) := by
    have hexp : (1 + x) * (1 - x + 3 * x ^ 2 / 5) ^ 2 - (1 - x) =
        x ^ 2 * (1 / 5 + x - 21 / 25 * x ^ 2 + 9 / 25 * x ^ 3) := by ring
    rw [hexp]
    refine mul_nonneg (sq_nonneg x) ?_
    nlinarith
  linarith

/-- Exponential quadratic upper bound `√((1 - x) / (1 + x)) ≤ exp(-x + 3 * x ^ 2 / 5)` for
`|x| ≤ 1 / 6`. -/
theorem bpSqrtRatio_one_le_exp_quadratic {x : ℝ} (hx : |x| ≤ 1 / 6) :
    Real.sqrt ((1 - x) / (1 + x)) ≤ Real.exp (-x + 3 * x ^ 2 / 5) := by
  refine (bpSqrtRatio_one_le_quadratic hx).trans ?_
  have hexp := Real.add_one_le_exp (-x + 3 * x ^ 2 / 5)
  linarith

/-- Scaled exponential quadratic upper bound on `bpSqrtRatio ε x` whenever `|ε * x| ≤ 1 / 6`. -/
theorem bpSqrtRatio_le_exp_quadratic {ε x : ℝ} (hεx : |ε * x| ≤ 1 / 6) :
    bpSqrtRatio ε x ≤ Real.exp (-(ε * x) + 3 * (ε * x) ^ 2 / 5) :=
  bpSqrtRatio_one_le_exp_quadratic hεx

/-- There exists `c > 0` such that `|√((1 - x) / (1 + x))| ≤ 1 - x + 3 * x ^ 2 / 5` for all
`|x| ≤ c`. -/
theorem exists_bpSqrtRatio_quadratic_upper :
    ∃ c > 0, ∀ x : ℝ, |x| ≤ c →
      |Real.sqrt ((1 - x) / (1 + x))| ≤ 1 - x + 3 * x ^ 2 / 5 := by
  refine ⟨1 / 6, by norm_num, fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact bpSqrtRatio_one_le_quadratic hx

/-! ### 4. Derivative and small-`ε` Lipschitz estimates for `bpSqrtRatio` -/

private lemma hasDerivAt_ratio (ε x : ℝ) (hden : 1 + ε * x ≠ 0) :
    HasDerivAt (fun y ↦ (1 - ε * y) / (1 + ε * y)) (-2 * ε / (1 + ε * x) ^ 2) x := by
  have hmul : HasDerivAt (fun y ↦ ε * y) ε x := by
    simpa using (hasDerivAt_id x).const_mul ε
  have hnum : HasDerivAt (fun y ↦ 1 - ε * y) (-ε) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hmul).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun y ↦ 1 + ε * y) ε x :=
    ((hasDerivAt_const x (1 : ℝ)).add hmul).congr_deriv (by ring)
  exact (hnum.div hden_d hden).congr_deriv (by ring)

private lemma hasDerivAt_linear_ratio (ε a x : ℝ) (hden : 1 + ε * (x + a) ≠ 0) :
    HasDerivAt (fun y ↦ (1 - ε * (y + a)) / (1 + ε * (y + a)))
      (-2 * ε / (1 + ε * (x + a)) ^ 2) x := by
  have hlin : HasDerivAt (fun y ↦ y + a) 1 x := (hasDerivAt_id x).add_const a
  have hnum : HasDerivAt (fun y ↦ 1 - ε * (y + a)) (-ε) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hlin.const_mul ε)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun y ↦ 1 + ε * (y + a)) ε x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hlin.const_mul ε)).congr_deriv (by ring)
  exact (hnum.div hden_d hden).congr_deriv (by ring)

/-- Derivative of `bpSqrtRatio ε` on the open interval `{x | -1 < ε * x ∧ ε * x < 1}`. -/
theorem hasDerivAt_bpSqrtRatio {ε x : ℝ} (hlo : -1 < ε * x) (hhi : ε * x < 1) :
    HasDerivAt (bpSqrtRatio ε)
      (-ε / (Real.sqrt ((1 - ε * x) / (1 + ε * x)) * (1 + ε * x) ^ 2)) x := by
  have hpos_num : 0 < 1 - ε * x := by linarith
  have hpos_den : 0 < 1 + ε * x := by linarith
  have hrat_pos : 0 < (1 - ε * x) / (1 + ε * x) := div_pos hpos_num hpos_den
  have hrat_d := hasDerivAt_ratio ε x hpos_den.ne'
  refine (hrat_d.sqrt hrat_pos.ne').congr_deriv ?_
  field_simp [hpos_den.ne', (Real.sqrt_pos.mpr hrat_pos).ne']

private lemma sqrt_div_mul_sq_ge_of_abs_le {t b : ℝ} (hb1 : b < 1) (ht : |t| ≤ b) :
    (1 - b) ^ 2 ≤ Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2 := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  have h1 : 0 < 1 - b := by linarith
  have hpos_p : 0 < 1 + t := by linarith
  have hnonneg_m : 0 ≤ 1 - t := by linarith
  have h2 : (1 + t) ^ 2 = Real.sqrt ((1 + t) ^ 4) := by
    have : (1 + t) ^ 4 = ((1 + t) ^ 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [h2, ← Real.sqrt_mul (div_nonneg hnonneg_m hpos_p.le)]
  have hsimp : (1 - t) / (1 + t) * (1 + t) ^ 4 = (1 - t) * (1 + t) ^ 3 := by
    field_simp [hpos_p.ne']
  rw [hsimp, Real.le_sqrt (by positivity) (by positivity)]
  have hm : 1 - b ≤ 1 - t := by linarith
  have hp : 1 - b ≤ 1 + t := by linarith
  have hp3 : (1 - b) ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ h1.le hp 3
  calc
    ((1 - b) ^ 2) ^ 2 = (1 - b) * (1 - b) ^ 3 := by ring
    _ ≤ (1 - t) * (1 + t) ^ 3 := mul_le_mul hm hp3 (by positivity) hnonneg_m

/-- Uniform derivative bound on `y ↦ √((1 - ε * (y + a)) / (1 + ε * (y + a)))` for `x, a ∈ [-2, 2]`
and sufficiently small `0 ≤ ε < ε_star`. -/
theorem exists_deriv_bpSqrtRatio_shift_le :
    ∃ ε_star > 0, ∃ κ > 0, ∀ ε, 0 ≤ ε → ε < ε_star →
      ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ a ∈ Set.Icc (-2 : ℝ) 2,
        |deriv (fun y ↦ Real.sqrt ((1 - ε * (y + a)) / (1 + ε * (y + a)))) x| ≤ κ := by
  refine ⟨1 / 8, by norm_num, 1 / 2, by norm_num, fun ε hε₀ hε₁ x hx a ha ↦ ?_⟩
  have hxa : |x + a| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1, ha.1], by linarith [hx.2, ha.2]⟩
  have ht : |ε * (x + a)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hε₀]
    nlinarith
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  have hpos_num : 0 < 1 - ε * (x + a) := by linarith
  have hpos_den : 0 < 1 + ε * (x + a) := by linarith
  have hrat_pos : 0 < (1 - ε * (x + a)) / (1 + ε * (x + a)) := div_pos hpos_num hpos_den
  have hrat_d := hasDerivAt_linear_ratio ε a x hpos_den.ne'
  have hd : HasDerivAt (fun y ↦ Real.sqrt ((1 - ε * (y + a)) / (1 + ε * (y + a))))
      (-ε / (Real.sqrt ((1 - ε * (x + a)) / (1 + ε * (x + a))) * (1 + ε * (x + a)) ^ 2)) x := by
    refine (hrat_d.sqrt hrat_pos.ne').congr_deriv ?_
    field_simp [hpos_den.ne', (Real.sqrt_pos.mpr hrat_pos).ne']
  rw [hd.deriv, abs_div, abs_neg, abs_of_nonneg hε₀]
  have hden_ge : 1 / 4 ≤
      Real.sqrt ((1 - ε * (x + a)) / (1 + ε * (x + a))) * (1 + ε * (x + a)) ^ 2 := by
    have := sqrt_div_mul_sq_ge_of_abs_le (b := 1 / 2) (by norm_num) ht
    linarith
  rw [abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

/-- Explicit Lipschitz estimate `|bpSqrtRatio ε u - bpSqrtRatio ε v| ≤ 3 * ε * |u - v|` on
`[-3, 3]` for all `0 ≤ ε ≤ 1 / 8`. -/
theorem abs_bpSqrtRatio_sub_le_small {ε u v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-3 : ℝ) 3) (hv : v ∈ Set.Icc (-3 : ℝ) 3) :
    |bpSqrtRatio ε u - bpSqrtRatio ε v| ≤ 3 * ε * |u - v| := by
  let f' : ℝ → ℝ := fun x ↦
    -ε / (Real.sqrt ((1 - ε * x) / (1 + ε * x)) * (1 + ε * x) ^ 2)
  have hderiv : ∀ x ∈ Set.Icc (-3 : ℝ) 3,
      HasDerivWithinAt (bpSqrtRatio ε) (f' x) (Set.Icc (-3 : ℝ) 3) x := by
    intro x hx
    have ht : |ε * x| ≤ 3 / 8 := by
      rw [abs_mul, abs_of_nonneg hε₀]
      have hx_abs : |x| ≤ 3 := abs_le.mpr hx
      nlinarith
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
    exact (hasDerivAt_bpSqrtRatio (by linarith) (by linarith)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ‖f' x‖ ≤ 3 * ε := by
    intro x hx
    have ht : |ε * x| ≤ 3 / 8 := by
      rw [abs_mul, abs_of_nonneg hε₀]
      have hx_abs : |x| ≤ 3 := abs_le.mpr hx
      nlinarith
    have hden_ge : 1 / 3 ≤ Real.sqrt ((1 - ε * x) / (1 + ε * x)) * (1 + ε * x) ^ 2 := by
      have := sqrt_div_mul_sq_ge_of_abs_le (b := 3 / 8) (by norm_num) ht
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hε₀, abs_of_nonneg (by linarith),
      div_le_iff₀ (by linarith)]
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (-3 : ℝ) 3) hv hu
  simpa only [Real.norm_eq_abs] using hmvt

/-! ### 5. Finite-product telescoping, large-`ε` Lipschitz, and fourth-root Taylor bounds -/

/-- Finite-product telescoping inequality over an arbitrary `Finset`: for nonnegative factors
`a, b : ι → ℝ`, the difference of products is bounded by summing coordinate errors weighted by
products of coordinatewise maxima over the remaining indices. -/
theorem abs_finset_prod_sub_le_sum_erase {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤
      ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hbk : 0 ≤ b k := hb k (Finset.mem_insert_self k s)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk,
      Finset.erase_insert hk]
    have hsplit : a k * (∏ i ∈ s, a i) - b k * (∏ i ∈ s, b i) =
        (a k - b k) * (∏ i ∈ s, a i) + b k * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) := by ring
    have hprod_a_nonneg : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg ha_s
    have hprod_a_le : ∏ i ∈ s, a i ≤ ∏ j ∈ s, max (a j) (b j) :=
      Finset.prod_le_prod₀ ha_s fun j _ ↦ le_max_left _ _
    have term1_le : |(a k - b k) * (∏ i ∈ s, a i)| ≤
        |a k - b k| * ∏ j ∈ s, max (a j) (b j) := by
      rw [abs_mul, abs_of_nonneg hprod_a_nonneg]
      exact mul_le_mul_of_nonneg_left hprod_a_le (abs_nonneg _)
    have term2_le : |b k * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| ≤
        ∑ i ∈ s, |a i - b i| * ∏ j ∈ (insert k s).erase i, max (a j) (b j) := by
      rw [abs_mul, abs_of_nonneg hbk]
      calc
        b k * |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)|
            ≤ max (a k) (b k) *
              ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j) :=
          mul_le_mul (le_max_right _ _) (ih ha_s hb_s) (abs_nonneg _)
            (hbk.trans (le_max_right _ _))
        _ = ∑ i ∈ s, |a i - b i| *
              (max (a k) (b k) * ∏ j ∈ s.erase i, max (a j) (b j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ s, |a i - b i| *
              ∏ j ∈ (insert k s).erase i, max (a j) (b j) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
          have hk_not_mem : k ∉ s.erase i := fun h ↦ hk (Finset.mem_of_mem_erase h)
          rw [Finset.erase_insert_of_ne hki, Finset.prod_insert hk_not_mem]
    calc
      |a k * (∏ i ∈ s, a i) - b k * (∏ i ∈ s, b i)|
          = |(a k - b k) * (∏ i ∈ s, a i) + b k * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| := by
        rw [hsplit]
      _ ≤ |(a k - b k) * (∏ i ∈ s, a i)| + |b k * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| :=
        abs_add_le _ _
      _ ≤ |a k - b k| * (∏ j ∈ s, max (a j) (b j)) +
          ∑ i ∈ s, |a i - b i| * ∏ j ∈ (insert k s).erase i, max (a j) (b j) :=
        add_le_add term1_le term2_le

/-- Finite-product telescoping inequality over a `Fintype`: for nonnegative factors `a, b : ι → ℝ`,
`|(∏ i, a i) - (∏ i, b i)| ≤ ∑ i, |a i - b i| * ∏ j ∈ Finset.univ.erase i, max (a j) (b j)`. -/
theorem abs_prod_sub_prod_le_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |(∏ i, a i) - (∏ i, b i)| ≤
      ∑ i : ι, |a i - b i| * ∏ j ∈ Finset.univ.erase i, max (a j) (b j) :=
  abs_finset_prod_sub_le_sum_erase Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hb i)

/-- Large-`ε` Lipschitz estimate on `[-1, 1]`: for `0 < ε < 1` and `u, v ∈ [-1, 1]`,
`|bpSqrtRatio ε u - bpSqrtRatio ε v| ≤ (1 / (1 - ε) ^ (3 / 2)) * |u - v|`. -/
theorem abs_bpSqrtRatio_sub_le_large {ε u v : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |bpSqrtRatio ε u - bpSqrtRatio ε v| ≤ (1 / (1 - ε) ^ (3 / 2 : ℝ)) * |u - v| := by
  have h1m : 0 < 1 - ε := by linarith
  let f' : ℝ → ℝ := fun x ↦
    -ε / (Real.sqrt ((1 - ε * x) / (1 + ε * x)) * (1 + ε * x) ^ 2)
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (bpSqrtRatio ε) (f' x) (Set.Icc (-1 : ℝ) 1) x := by
    intro x hx
    have hlo : -ε ≤ ε * x := by
      have := mul_le_mul_of_nonneg_left hx.1 hε₀.le
      linarith
    have hhi : ε * x ≤ ε := by
      have := mul_le_mul_of_nonneg_left hx.2 hε₀.le
      linarith
    exact (hasDerivAt_bpSqrtRatio (by linarith) (by linarith)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f' x‖ ≤ 1 / (1 - ε) ^ (3 / 2 : ℝ) := by
    intro x hx
    set t := ε * x
    have ht_lo : -ε ≤ t := by
      have := mul_le_mul_of_nonneg_left hx.1 hε₀.le
      linarith
    have ht_hi : t ≤ ε := by
      have := mul_le_mul_of_nonneg_left hx.2 hε₀.le
      linarith
    have hpos_p : 0 < 1 + t := by linarith
    have hpos_m : 0 < 1 - t := by linarith
    have hcub : (1 - ε) ^ 3 ≤ (1 - t) * (1 + t) ^ 3 := by
      rcases le_total t 0 with ht0 | ht0
      · have hm : 1 ≤ 1 - t := by linarith
        have hp : (1 - ε) ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ h1m.le (by linarith) 3
        calc
          (1 - ε) ^ 3 = 1 * (1 - ε) ^ 3 := (one_mul _).symm
          _ ≤ (1 - t) * (1 + t) ^ 3 := mul_le_mul hm hp (by positivity) hpos_m.le
      · have hle1 : 1 - ε ≤ 1 := by linarith
        have hsq1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
        have hp : 1 ≤ (1 + t) ^ 3 := by
          have : (1 : ℝ) ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ zero_le_one (by linarith) 3
          simpa using this
        calc
          (1 - ε) ^ 3 = (1 - ε) * (1 - ε) ^ 2 := by ring
          _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hsq1 h1m.le
          _ = 1 - ε := mul_one _
          _ ≤ (1 - t) * 1 := by linarith
          _ ≤ (1 - t) * (1 + t) ^ 3 := mul_le_mul_of_nonneg_left hp hpos_m.le
    have hden_eq : Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2 =
        Real.sqrt ((1 - t) * (1 + t) ^ 3) := by
      have h4 : (1 + t) ^ 2 = Real.sqrt ((1 + t) ^ 4) := by
        have : (1 + t) ^ 4 = ((1 + t) ^ 2) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by positivity)]
      rw [h4, ← Real.sqrt_mul (div_nonneg hpos_m.le hpos_p.le)]
      congr 1
      field_simp [hpos_p.ne']
    have hrpow_eq : (1 - ε) ^ (3 / 2 : ℝ) = Real.sqrt ((1 - ε) ^ 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1m.le]
      norm_num
    have hden_ge : (1 - ε) ^ (3 / 2 : ℝ) ≤
        Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2 := by
      rw [hden_eq, hrpow_eq]
      exact Real.sqrt_le_sqrt hcub
    have hrpow_pos : 0 < (1 - ε) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h1m _
    have hden_pos : 0 < Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2 :=
      lt_of_lt_of_le hrpow_pos hden_ge
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hε₀.le, abs_of_pos hden_pos]
    calc
      ε / (Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2)
          ≤ 1 / (Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2) :=
        div_le_div_of_nonneg_right hε₁.le hden_pos.le
      _ ≤ 1 / (1 - ε) ^ (3 / 2 : ℝ) := one_div_le_one_div_of_le hrpow_pos hden_ge
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (-1 : ℝ) 1) hv hu
  simpa only [Real.norm_eq_abs] using hmvt

private lemma hasDerivAt_bpFourthRootRatio {ε x : ℝ} (hlo : -1 < ε * x) (hhi : ε * x < 1) :
    HasDerivAt (bpFourthRootRatio ε)
      (-(ε / 2) / ((1 - ε * x) ^ (3 / 4 : ℝ) * (1 + ε * x) ^ (5 / 4 : ℝ))) x := by
  set t := ε * x
  have hpos_m : 0 < 1 - t := by linarith
  have hpos_p : 0 < 1 + t := by linarith
  have hrat_pos : 0 < (1 - t) / (1 + t) := div_pos hpos_m hpos_p
  have hrat_d := hasDerivAt_ratio ε x hpos_p.ne'
  refine (hrat_d.rpow_const (p := (1 / 4 : ℝ)) (.inl hrat_pos.ne')).congr_deriv ?_
  have hexp : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
  rw [hexp, Real.div_rpow hpos_m.le hpos_p.le, Real.rpow_neg hpos_m.le,
    Real.rpow_neg hpos_p.le]
  have hp2 : (1 + t) ^ 2 = (1 + t) ^ (3 / 4 : ℝ) * (1 + t) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hpos_p]
    norm_num
  have hm_ne : (1 - t) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos_m _).ne'
  have hp3_ne : (1 + t) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos_p _).ne'
  have hp5_ne : (1 + t) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos_p _).ne'
  rw [hp2]
  field_simp [hm_ne, hp3_ne, hp5_ne]
  ring

/-- Linear Taylor remainder bound for `bpFourthRootRatio ε` around `0`: for `0 ≤ ε ≤ 1 / 8` and
`u, v ∈ [-1, 1]`, the difference `bpFourthRootRatio ε u - bpFourthRootRatio ε v` deviates from
`-(ε / 2) * (u - v)` by at most `4 * ε ^ 2 * |u - v|`. -/
theorem abs_bpFourthRootRatio_sub_linear_le {ε u v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |(bpFourthRootRatio ε u - bpFourthRootRatio ε v) - (-(ε / 2) * (u - v))| ≤
      4 * ε ^ 2 * |u - v| := by
  let h : ℝ → ℝ := fun x ↦ bpFourthRootRatio ε x + (ε / 2) * x
  let h' : ℝ → ℝ := fun x ↦
    (ε / 2) * (1 - 1 / ((1 - ε * x) ^ (3 / 4 : ℝ) * (1 + ε * x) ^ (5 / 4 : ℝ)))
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt h (h' x) (Set.Icc (-1 : ℝ) 1) x := by
    intro x hx
    have ht : |ε * x| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg hε₀]
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx
      nlinarith
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
    have hd1 := hasDerivAt_bpFourthRootRatio (ε := ε) (x := x) (by linarith) (by linarith)
    have hd2 : HasDerivAt (fun y ↦ (ε / 2) * y) (ε / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (ε / 2)
    refine (hd1.add hd2).hasDerivWithinAt.congr_deriv ?_
    dsimp only [h']
    ring
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖h' x‖ ≤ 4 * ε ^ 2 := by
    intro x hx
    set t := ε * x
    have ht : |t| ≤ ε := by
      rw [abs_mul, abs_of_nonneg hε₀]
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx
      nlinarith
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
    have h1m : 0 < 1 - ε := by linarith
    have h1p : 0 < 1 + ε := by linarith
    have hpos_m : 0 < 1 - t := by linarith
    have hpos_p : 0 < 1 + t := by linarith
    set Q := (1 - t) ^ (3 / 4 : ℝ) * (1 + t) ^ (5 / 4 : ℝ)
    have hQ_pos : 0 < Q := mul_pos (Real.rpow_pos_of_pos hpos_m _) (Real.rpow_pos_of_pos hpos_p _)
    have hQ_lo : (1 - ε) ^ 2 ≤ Q := by
      have hm : (1 - ε) ^ (3 / 4 : ℝ) ≤ (1 - t) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow h1m.le (by linarith) (by norm_num)
      have hp : (1 - ε) ^ (5 / 4 : ℝ) ≤ (1 + t) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow h1m.le (by linarith) (by norm_num)
      calc
        (1 - ε) ^ 2 = (1 - ε) ^ (3 / 4 : ℝ) * (1 - ε) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add h1m]
          norm_num
        _ ≤ Q := mul_le_mul hm hp (by positivity) (by positivity)
    have hQ_hi : Q ≤ (1 + ε) ^ 2 := by
      have hm : (1 - t) ^ (3 / 4 : ℝ) ≤ (1 + ε) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hpos_m.le (by linarith) (by norm_num)
      have hp : (1 + t) ^ (5 / 4 : ℝ) ≤ (1 + ε) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow hpos_p.le (by linarith) (by norm_num)
      calc
        Q ≤ (1 + ε) ^ (3 / 4 : ℝ) * (1 + ε) ^ (5 / 4 : ℝ) :=
          mul_le_mul hm hp (by positivity) (by positivity)
        _ = (1 + ε) ^ 2 := by
          rw [← Real.rpow_add h1p]
          norm_num
    have hinv_hi : 1 / Q ≤ 1 + 8 * ε := by
      have h1 : 1 / Q ≤ 1 / (1 - ε) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos h1m) hQ_lo
      have h2 : 1 / (1 - ε) ^ 2 ≤ 1 + 8 * ε := by
        rw [div_le_iff₀ (sq_pos_of_pos h1m)]
        have : (1 + 8 * ε) * (1 - ε) ^ 2 - 1 = ε * (6 - 15 * ε + 8 * ε ^ 2) := by ring
        nlinarith [sq_nonneg ε]
      exact h1.trans h2
    have hinv_lo : 1 - 8 * ε ≤ 1 / Q := by
      have h1 : 1 / (1 + ε) ^ 2 ≤ 1 / Q :=
        one_div_le_one_div_of_le hQ_pos hQ_hi
      have h2 : 1 - 8 * ε ≤ 1 / (1 + ε) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1p)]
        have : 1 - (1 - 8 * ε) * (1 + ε) ^ 2 = ε * (6 + 15 * ε + 8 * ε ^ 2) := by ring
        nlinarith [sq_nonneg ε]
      exact h2.trans h1
    have habs : |1 - 1 / Q| ≤ 8 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    dsimp only [h']
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
    calc
      (ε / 2) * |1 - 1 / Q| ≤ (ε / 2) * (8 * ε) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 4 * ε ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (-1 : ℝ) 1) hv hu
  have hrew : h u - h v =
      (bpFourthRootRatio ε u - bpFourthRootRatio ε v) - (-(ε / 2) * (u - v)) := by
    dsimp only [h]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew] at hmvt
  exact hmvt

/-- Lipschitz bound `|bpFourthRootRatio ε u - bpFourthRootRatio ε v| ≤ ε * |u - v|` on `[-1, 1]`
for `0 ≤ ε ≤ 1 / 8`. -/
theorem abs_bpFourthRootRatio_sub_le {ε u v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |bpFourthRootRatio ε u - bpFourthRootRatio ε v| ≤ ε * |u - v| := by
  have htaylor := abs_bpFourthRootRatio_sub_linear_le hε₀ hε₁ hu hv
  have hlin : |-(ε / 2) * (u - v)| = (ε / 2) * |u - v| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc
    |bpFourthRootRatio ε u - bpFourthRootRatio ε v|
        = |((bpFourthRootRatio ε u - bpFourthRootRatio ε v) - (-(ε / 2) * (u - v))) +
            (-(ε / 2) * (u - v))| := by ring_nf
    _ ≤ |(bpFourthRootRatio ε u - bpFourthRootRatio ε v) - (-(ε / 2) * (u - v))| +
          |-(ε / 2) * (u - v)| := abs_add_le _ _
    _ ≤ 4 * ε ^ 2 * |u - v| + (ε / 2) * |u - v| := by linarith [htaylor, hlin]
    _ = (4 * ε ^ 2 + ε / 2) * |u - v| := by ring
    _ ≤ ε * |u - v| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith

/-- Uniform deviation from `1` for `bpFourthRootRatio`: for `0 ≤ ε ≤ 1 / 8` and `u ∈ [-1, 1]`,
`|bpFourthRootRatio ε u - 1| ≤ ε`. -/
theorem abs_bpFourthRootRatio_sub_one_le {ε u : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |bpFourthRootRatio ε u - 1| ≤ ε := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub := abs_bpFourthRootRatio_sub_le hε₀ hε₁ hu h0
  rw [bpFourthRootRatio_zero_right, sub_zero] at hsub
  have hu_abs : |u| ≤ 1 := abs_le.mpr hu
  calc
    |bpFourthRootRatio ε u - 1| ≤ ε * |u| := hsub
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hu_abs hε₀
    _ = ε := mul_one _

/-! ### 6. Deterministic two-point contraction core for large `ε` -/

/-- Threshold scale `ν(ε, ε_star) = (ε_star ^ 2 * (1 - ε) ^ (1 / 4)) / (8 * 2 ^ (1 / 4))` used to
truncate small perturbations in the large-`ε` contraction regime. -/
noncomputable def largeEpsNu (ε ε_star : ℝ) : ℝ :=
  (ε_star ^ 2 * (1 - ε) ^ (1 / 4 : ℝ)) / (8 * (2 : ℝ) ^ (1 / 4 : ℝ))

lemma largeEpsNu_def (ε ε_star : ℝ) :
    largeEpsNu ε ε_star =
      (ε_star ^ 2 * (1 - ε) ^ (1 / 4 : ℝ)) / (8 * (2 : ℝ) ^ (1 / 4 : ℝ)) := by rfl

/-- `largeEpsNu ε ε_star` is strictly positive when `0 < ε_star` and `ε < 1`. -/
theorem largeEpsNu_pos {ε ε_star : ℝ} (hεs : 0 < ε_star) (hε : ε < 1) :
    0 < largeEpsNu ε ε_star := by
  rw [largeEpsNu_def]
  have h1 : 0 < 1 - ε := by linarith
  positivity

/-- Rewriting `largeEpsNu ε ε_star` in terms of `η = (1 - ε) / 2` and `τ = ε_star ^ 2 / 8`. -/
theorem largeEpsNu_eq_mul_rpow {ε ε_star : ℝ} (hε : ε ≤ 1) :
    largeEpsNu ε ε_star = (ε_star ^ 2 / 8) * ((1 - ε) / 2) ^ (1 / 4 : ℝ) := by
  have h1 : 0 ≤ 1 - ε := by linarith
  rw [largeEpsNu_def, Real.div_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma rpow_three_fourths_le_three_fifths {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 2) :
    η ^ (3 / 4 : ℝ) ≤ 3 / 5 := by
  have hpow4 : (η ^ (3 / 4 : ℝ)) ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη₀]
    have hexp : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact (pow_le_pow_left₀ hη₀ hη₁ 3).trans (by norm_num)
  by_contra! hgt
  linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)]

private lemma rpow_three_eighths_le_four_fifths {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 2) :
    η ^ (3 / 8 : ℝ) ≤ 4 / 5 := by
  have hpow8 : (η ^ (3 / 8 : ℝ)) ^ 8 ≤ (4 / 5 : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη₀]
    have hexp : (3 / 8 : ℝ) * (8 : ℕ) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact (pow_le_pow_left₀ hη₀ hη₁ 3).trans (by norm_num)
  by_contra! hgt
  linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 8 ≠ 0)]

private lemma bpSqrtRatio_term1_sq_le {ε_star ε : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ico ε_star 1) :
    let η := (1 - ε) / 2
    let τ := ε_star ^ 2 / 8
    let ν := largeEpsNu ε ε_star
    let α := 1 - τ * η ^ (3 / 4 : ℝ) - η
    (bpSqrtRatio ε (1 - 2 * ν) * max 0 α) ^ 2 ≤ η * (1 - η) + 4 / 3 * (ε * ν) := by
  dsimp only
  set η := (1 - ε) / 2
  set τ := ε_star ^ 2 / 8
  set ν := largeEpsNu ε ε_star
  set α := 1 - τ * η ^ (3 / 4 : ℝ) - η
  have hε₀ : 0 < ε := lt_of_lt_of_le hεs.1 hε.1
  have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
  have hη_half : η < 1 / 2 := by dsimp [η]; linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hτ_pos : 0 < τ := div_pos (sq_pos_of_pos hεs.1) (by norm_num)
  have hτ_lt : τ < 1 / 8 := by
    dsimp [τ]
    have : ε_star ^ 2 < 1 := by nlinarith [hεs.1, hεs.2]
    linarith
  have hν_eq : ν = τ * η ^ (1 / 4 : ℝ) := largeEpsNu_eq_mul_rpow hε.2.le
  have hη14_pos : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη_pos _
  have hη14_lt1 : η ^ (1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one hη_pos.le (by linarith) (by norm_num)
  have hη34_pos : 0 < η ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hη_pos _
  have hν_pos : 0 < ν := by rw [hν_eq]; exact mul_pos hτ_pos hη14_pos
  have hν_le : ν ≤ 1 / 8 := by
    rw [hν_eq]
    calc
      τ * η ^ (1 / 4 : ℝ) ≤ (1 / 8) * 1 :=
        mul_le_mul hτ_lt.le hη14_lt1.le hη14_pos.le (by norm_num)
      _ = 1 / 8 := mul_one _
  have hεν_pos : 0 < ε * ν := mul_pos hε₀ hν_pos
  have hεν_le : ε * ν ≤ 1 / 8 := by
    calc
      ε * ν ≤ 1 * (1 / 8) := mul_le_mul hε.2.le hν_le hν_pos.le zero_le_one
      _ = 1 / 8 := one_mul _
  have hτ34_nonneg : 0 ≤ τ * η ^ (3 / 4 : ℝ) := mul_nonneg hτ_pos.le hη34_pos.le
  have hα_le : max 0 α ≤ 1 - η := max_le h1mη_pos.le (by dsimp [α]; linarith)
  have hden1_ge : 3 / 4 * (1 - η) ≤ 1 - η - ε * ν := by linarith
  have hden1_pos : 0 < 1 - η - ε * ν := by linarith
  have hle_m : bpSqrtRatio ε (1 - 2 * ν) * max 0 α ≤ bpSqrtRatio ε (1 - 2 * ν) * (1 - η) :=
    mul_le_mul_of_nonneg_left hα_le (bpSqrtRatio_nonneg _ _)
  have hsq_m : (bpSqrtRatio ε (1 - 2 * ν) * max 0 α) ^ 2 ≤
      (bpSqrtRatio ε (1 - 2 * ν) * (1 - η)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (bpSqrtRatio_nonneg _ _) (le_max_left 0 α)) hle_m 2
  have hrat_eq : (1 - ε * (1 - 2 * ν)) / (1 + ε * (1 - 2 * ν)) =
      (η + ε * ν) / (1 - η - ε * ν) := by
    have h1 : 1 - ε * (1 - 2 * ν) = 2 * (η + ε * ν) := by dsimp [η]; ring
    have h2 : 1 + ε * (1 - 2 * ν) = 2 * (1 - η - ε * ν) := by dsimp [η]; ring
    rw [h1, h2, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hsq_val : (bpSqrtRatio ε (1 - 2 * ν) * (1 - η)) ^ 2 =
      η * (1 - η) + ε * ν * (1 - η) / (1 - η - ε * ν) := by
    rw [mul_pow, bpSqrtRatio_def, hrat_eq,
      Real.sq_sqrt (div_nonneg (by linarith) hden1_pos.le)]
    field_simp [hden1_pos.ne']
    ring
  have hfrac_le : ε * ν * (1 - η) / (1 - η - ε * ν) ≤ 4 / 3 * (ε * ν) := by
    rw [div_le_iff₀ hden1_pos]
    nlinarith
  linarith

private lemma bpSqrtRatio_term2_eq {ε τ : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) :
    let η := (1 - ε) / 2
    bpSqrtRatio ε (-1) * (τ * η ^ (3 / 4 : ℝ) + η) =
      Real.sqrt (η * (1 - η)) + τ * η ^ (1 / 4 : ℝ) * Real.sqrt (1 - η) := by
  dsimp only
  set η := (1 - ε) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h1mη_pos : 0 < 1 - η := by dsimp [η]; linarith
  have hrat_m1 : (1 - ε * (-1)) / (1 + ε * (-1)) = (1 - η) / η := by
    have h1 : 1 - ε * (-1) = 2 * (1 - η) := by dsimp [η]; ring
    have h2 : 1 + ε * (-1) = 2 * η := by dsimp [η]; ring
    rw [h1, h2, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hη_split : η ^ (3 / 4 : ℝ) = η ^ (1 / 4 : ℝ) * Real.sqrt η := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη_pos]
    norm_num
  have hη_sq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_pos.le).symm
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  rw [bpSqrtRatio_def, hrat_m1, Real.sqrt_div h1mη_pos.le, hη_split, Real.sqrt_mul hη_pos.le]
  conv_lhs => rhs; rhs; rw [hη_sq]
  field_simp [hsqrt_pos.ne']
  ring

/-- Quantitative deterministic contraction bound for `ε_star ∈ (0, 1)` and `ε ∈ [ε_star, 1)`:
with `η = (1 - ε) / 2`, `τ = ε_star ^ 2 / 8`, and `α = 1 - τ * η ^ (3 / 4) - η`, the two-point
upper bound on `bpSqrtRatio` is at most `min (1 - 5 * ε_star ^ 2 / 24) (2 * η ^ (1 / 8))`. -/
theorem bpSqrtRatio_large_eps_term_le {ε_star ε : ℝ}
    (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ico ε_star 1) :
    let η := (1 - ε) / 2
    let τ := ε_star ^ 2 / 8
    let α := 1 - τ * η ^ (3 / 4 : ℝ) - η
    bpSqrtRatio ε (1 - 2 * largeEpsNu ε ε_star) * max 0 α +
        bpSqrtRatio ε (-1) * (τ * η ^ (3 / 4 : ℝ) + η) ≤
      min (1 - 5 * ε_star ^ 2 / 24) (2 * η ^ (1 / 8 : ℝ)) := by
  dsimp only
  have hterm1_sq := bpSqrtRatio_term1_sq_le hεs hε
  have hterm2_eq := bpSqrtRatio_term2_eq (τ := ε_star ^ 2 / 8) (lt_of_lt_of_le hεs.1 hε.1) hε.2
  dsimp only at hterm1_sq hterm2_eq
  set η := (1 - ε) / 2
  set τ := ε_star ^ 2 / 8
  set ν := largeEpsNu ε ε_star
  set α := 1 - τ * η ^ (3 / 4 : ℝ) - η
  have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
  have hη_half : η < 1 / 2 := by dsimp [η]; linarith [lt_of_lt_of_le hεs.1 hε.1]
  have hτ_pos : 0 < τ := div_pos (sq_pos_of_pos hεs.1) (by norm_num)
  have hτ_lt : τ < 1 / 8 := by
    dsimp [τ]
    have : ε_star ^ 2 < 1 := by nlinarith [hεs.1, hεs.2]
    linarith
  have hν_eq : ν = τ * η ^ (1 / 4 : ℝ) := largeEpsNu_eq_mul_rpow hε.2.le
  have hη14_pos : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη_pos _
  have hη14_lt1 : η ^ (1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one hη_pos.le (by linarith) (by norm_num)
  have hsqrt1 : Real.sqrt (1 - η) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  refine le_min ?_ ?_
  · have hη_prod : η * (1 - η) ≤ 1 / 4 - ε_star ^ 2 / 4 := by
      have hid : η * (1 - η) = (1 - ε ^ 2) / 4 := by dsimp [η]; ring
      have hε_sq : ε_star ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hεs.1.le hε.1 2
      linarith
    have hterm1_le : bpSqrtRatio ε (1 - 2 * ν) * max 0 α ≤ 1 / 2 - ε_star ^ 2 / 12 := by
      have hεν_bound : 4 / 3 * (ε * ν) ≤ ε_star ^ 2 / 6 := by
        have h1 : ε * (τ * η ^ (1 / 4 : ℝ)) ≤ 1 * (τ * 1) :=
          mul_le_mul hε.2.le (mul_le_mul_of_nonneg_left hη14_lt1.le hτ_pos.le)
            (mul_nonneg hτ_pos.le hη14_pos.le) zero_le_one
        rw [hν_eq]
        dsimp [τ] at h1 ⊢
        linarith
      have hrhs_pos : 0 ≤ 1 / 2 - ε_star ^ 2 / 12 := by nlinarith [hεs.1, hεs.2]
      have hsq_cmp : (bpSqrtRatio ε (1 - 2 * ν) * max 0 α) ^ 2 ≤
          (1 / 2 - ε_star ^ 2 / 12) ^ 2 := by
        calc
          (bpSqrtRatio ε (1 - 2 * ν) * max 0 α) ^ 2
              ≤ η * (1 - η) + 4 / 3 * (ε * ν) := hterm1_sq
          _ ≤ (1 / 4 - ε_star ^ 2 / 4) + ε_star ^ 2 / 6 := add_le_add hη_prod hεν_bound
          _ ≤ (1 / 2 - ε_star ^ 2 / 12) ^ 2 := by nlinarith [sq_nonneg (ε_star ^ 2)]
      exact le_of_sq_le_sq hsq_cmp hrhs_pos
    have hterm2_le :
        bpSqrtRatio ε (-1) * (τ * η ^ (3 / 4 : ℝ) + η) ≤ 1 / 2 - ε_star ^ 2 / 8 := by
      have hs1 : Real.sqrt (η * (1 - η)) ≤ 1 / 2 - ε_star ^ 2 / 4 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by nlinarith [hεs.1, hεs.2], ?_⟩
        exact hη_prod.trans (by nlinarith [sq_nonneg (ε_star ^ 2)])
      have hs2 : τ * η ^ (1 / 4 : ℝ) * Real.sqrt (1 - η) ≤ ε_star ^ 2 / 8 := by
        calc
          τ * η ^ (1 / 4 : ℝ) * Real.sqrt (1 - η)
              = τ * (η ^ (1 / 4 : ℝ) * Real.sqrt (1 - η)) := by ring
          _ ≤ τ * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul hη14_lt1.le hsqrt1 (Real.sqrt_nonneg _) zero_le_one) hτ_pos.le
          _ = ε_star ^ 2 / 8 := by dsimp [τ]; ring
      rw [hterm2_eq]
      linarith
    linarith
  · have hη18_pos : 0 < η ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hη_pos _
    have hterm1_le : bpSqrtRatio ε (1 - 2 * ν) * max 0 α ≤ η ^ (1 / 8 : ℝ) := by
      have hη_bound : η * (1 - η) ≤ 3 / 5 * η ^ (1 / 4 : ℝ) := by
        have hsplit : η = η ^ (3 / 4 : ℝ) * η ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hη_pos]
          norm_num
        have h35 := rpow_three_fourths_le_three_fifths hη_pos.le hη_half.le
        calc
          η * (1 - η) ≤ η * 1 := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          _ = η := mul_one _
          _ = η ^ (3 / 4 : ℝ) * η ^ (1 / 4 : ℝ) := hsplit
          _ ≤ 3 / 5 * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h35 hη14_pos.le
      have hν_bound : 4 / 3 * (ε * ν) ≤ 1 / 6 * η ^ (1 / 4 : ℝ) := by
        have hετ : ε * τ ≤ 1 * (1 / 8) :=
          mul_le_mul hε.2.le hτ_lt.le hτ_pos.le zero_le_one
        have hmul : (ε * τ) * η ^ (1 / 4 : ℝ) ≤ (1 / 8) * η ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hη14_pos.le
        rw [hν_eq, ← mul_assoc]
        linarith
      have hsq_eta : (η ^ (1 / 8 : ℝ)) ^ 2 = η ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le]
        norm_num
      have hsq_cmp : (bpSqrtRatio ε (1 - 2 * ν) * max 0 α) ^ 2 ≤ (η ^ (1 / 8 : ℝ)) ^ 2 := by
        rw [hsq_eta]
        linarith
      exact le_of_sq_le_sq hsq_cmp hη18_pos.le
    have hterm2_le : bpSqrtRatio ε (-1) * (τ * η ^ (3 / 4 : ℝ) + η) ≤ η ^ (1 / 8 : ℝ) := by
      rw [hterm2_eq]
      have hs1 : Real.sqrt (η * (1 - η)) ≤ 4 / 5 * η ^ (1 / 8 : ℝ) := by
        have h1 : Real.sqrt (η * (1 - η)) ≤ Real.sqrt η :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_right hη_pos.le (by linarith))
        have h2 : Real.sqrt η = η ^ (3 / 8 : ℝ) * η ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη_pos]
          norm_num
        have h45 := rpow_three_eighths_le_four_fifths hη_pos.le hη_half.le
        calc
          Real.sqrt (η * (1 - η)) ≤ Real.sqrt η := h1
          _ = η ^ (3 / 8 : ℝ) * η ^ (1 / 8 : ℝ) := h2
          _ ≤ 4 / 5 * η ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right h45 hη18_pos.le
      have hs2 : τ * η ^ (1 / 4 : ℝ) * Real.sqrt (1 - η) ≤ 1 / 8 * η ^ (1 / 8 : ℝ) := by
        have h14_le_18 : η ^ (1 / 4 : ℝ) ≤ η ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hη_pos (by linarith) (by norm_num)
        have hm1 : τ * η ^ (1 / 4 : ℝ) ≤ (1 / 8) * η ^ (1 / 8 : ℝ) :=
          mul_le_mul hτ_lt.le h14_le_18 hη14_pos.le (by norm_num)
        calc
          τ * η ^ (1 / 4 : ℝ) * Real.sqrt (1 - η)
              ≤ (1 / 8 * η ^ (1 / 8 : ℝ)) * 1 :=
            mul_le_mul hm1 hsqrt1 (Real.sqrt_nonneg _) (by positivity)
          _ = 1 / 8 * η ^ (1 / 8 : ℝ) := mul_one _
      linarith
    linarith

/-- Existential form of the deterministic large-`ε` contraction bound: for every
`ε_star ∈ (0, 1)`, there exists `lam_star ∈ (0, 1)` uniformly bounding the two-point `bpSqrtRatio`
combination alongside `2 * η ^ (1 / 8)` for all `ε ∈ [ε_star, 1)`. -/
theorem exists_bpSqrtRatio_large_eps_bound {ε_star : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ lam_star ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ico ε_star 1,
      let η := (1 - ε) / 2
      let τ := ε_star ^ 2 / 8
      let α := 1 - τ * η ^ (3 / 4 : ℝ) - η
      bpSqrtRatio ε (1 - 2 * largeEpsNu ε ε_star) * max 0 α +
          bpSqrtRatio ε (-1) * (τ * η ^ (3 / 4 : ℝ) + η) ≤
        min lam_star (2 * η ^ (1 / 8 : ℝ)) := by
  refine ⟨1 - 5 * ε_star ^ 2 / 24, ⟨?_, ?_⟩, fun ε hε ↦ bpSqrtRatio_large_eps_term_le hεs hε⟩
  · have : ε_star ^ 2 < 1 := by nlinarith [hεs.1, hεs.2]
    linarith
  · have : 0 < ε_star ^ 2 := sq_pos_of_pos hεs.1
    linarith

/-! ### 7. Deterministic Bayes likelihood-ratio sensitivity bounds -/

/-- Elementary two-sided bounds `1 - 2 * ψ * c ≤ ((1 - ψ) / (1 + ψ)) ^ c` and
`((1 + ψ) / (1 - ψ)) ^ c ≤ exp(4 * ψ * c)` for `0 ≤ ψ ≤ 1 / 2` and `c : ℕ`. -/
theorem one_sub_two_mul_le_pow_div_and_le_exp {ψ : ℝ} (hψ₀ : 0 ≤ ψ) (hψ₁ : ψ ≤ 1 / 2)
    (c : ℕ) :
    1 - 2 * ψ * (c : ℝ) ≤ ((1 - ψ) / (1 + ψ)) ^ c ∧
      ((1 + ψ) / (1 - ψ)) ^ c ≤ Real.exp (4 * ψ * (c : ℝ)) := by
  refine ⟨?_, ?_⟩
  · induction c with
    | zero => simp
    | succ k ih =>
      push_cast
      have hpos : 0 ≤ ((1 - ψ) / (1 + ψ)) ^ (k + 1) := by
        refine pow_nonneg (div_nonneg ?_ ?_) _ <;> linarith
      rcases lt_or_ge (1 - 2 * ψ * ((k : ℝ) + 1)) 0 with hneg | hnonneg
      · exact hneg.le.trans hpos
      · have hk_nonneg : 0 ≤ 1 - 2 * ψ * (k : ℝ) := by linarith
        have hstep : 1 - 2 * ψ ≤ (1 - ψ) / (1 + ψ) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [sq_nonneg ψ]
        have h1m2 : 0 ≤ 1 - 2 * ψ := by linarith
        rw [pow_succ]
        calc
          1 - 2 * ψ * ((k : ℝ) + 1)
              ≤ (1 - 2 * ψ * (k : ℝ)) * (1 - 2 * ψ) := by nlinarith [sq_nonneg ψ]
          _ ≤ ((1 - ψ) / (1 + ψ)) ^ k * ((1 - ψ) / (1 + ψ)) :=
            mul_le_mul ih hstep h1m2 (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  · have hbase : (1 + ψ) / (1 - ψ) ≤ Real.exp (4 * ψ) := by
      have h1 : (1 + ψ) / (1 - ψ) ≤ 1 + 4 * ψ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ψ]
      exact h1.trans (by linarith [Real.add_one_le_exp (4 * ψ)])
    calc
      ((1 + ψ) / (1 - ψ)) ^ c ≤ Real.exp (4 * ψ) ^ c :=
        pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hbase c
      _ = Real.exp (4 * ψ * (c : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.exp_mul]

private lemma ratio_pow_sub_one_div_add_one_le {ψ : ℝ} (hψ₀ : 0 ≤ ψ) (hψ₁ : ψ < 1) (c : ℕ) :
    (((1 + ψ) / (1 - ψ)) ^ c - 1) / (((1 + ψ) / (1 - ψ)) ^ c + 1) ≤ (c : ℝ) * ψ := by
  set r := (1 + ψ) / (1 - ψ)
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    rw [one_le_div (by linarith)]
    linarith
  induction c with
  | zero => simp
  | succ k ih =>
    push_cast
    set A := r ^ k
    have hA_ge : 1 ≤ A := one_le_pow₀ hr_ge
    have h1m : 0 < 1 - ψ := by linarith
    have hden_pos : 0 < A + 1 + (A - 1) * ψ := by nlinarith
    have hrew : (r ^ (k + 1) - 1) / (r ^ (k + 1) + 1) =
        (A - 1 + (A + 1) * ψ) / (A + 1 + (A - 1) * ψ) := by
      have hrk : r ^ (k + 1) = A * ((1 + ψ) / (1 - ψ)) := pow_succ r k
      rw [hrk]
      field_simp [h1m.ne', hden_pos.ne']
      ring
    rw [hrew]
    have hnum_nonneg : 0 ≤ A - 1 + (A + 1) * ψ := by nlinarith
    have hden_ge : A + 1 ≤ A + 1 + (A - 1) * ψ := by nlinarith
    calc
      (A - 1 + (A + 1) * ψ) / (A + 1 + (A - 1) * ψ)
          ≤ (A - 1 + (A + 1) * ψ) / (A + 1) :=
        div_le_div_of_nonneg_left hnum_nonneg (by linarith) hden_ge
      _ = (A - 1) / (A + 1) + ψ := by
        field_simp [(by linarith : A + 1 ≠ 0)]
      _ ≤ (k : ℝ) * ψ + ψ := by linarith [ih]
      _ = ((k : ℝ) + 1) * ψ := by ring

private lemma bayes_posterior_sub_le_of_ratio {p_pos p_neg q_pos q_neg R : ℝ}
    (hp_pos : 0 < p_pos) (hp_neg : 0 < p_neg) (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hR : 1 ≤ R) (hq_hi : q_pos ≤ R * p_pos) (hp_hi : p_neg ≤ R * q_neg) :
    q_pos / (q_pos + q_neg) - p_pos / (p_pos + p_neg) ≤ (R - 1) / (R + 1) := by
  have hR_pos : 0 < R := by linarith
  have h1 : q_pos / (q_pos + q_neg) ≤ (R ^ 2 * p_pos) / (R ^ 2 * p_pos + p_neg) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : q_pos * p_neg ≤ (R * p_pos) * (R * q_neg) :=
      mul_le_mul hq_hi hp_hi hp_neg.le (by positivity)
    linarith [show (R * p_pos) * (R * q_neg) = R ^ 2 * p_pos * q_neg by ring]
  have h2 : (R ^ 2 * p_pos) / (R ^ 2 * p_pos + p_neg) - p_pos / (p_pos + p_neg) ≤
      (R - 1) / (R + 1) := by
    have hd1 : 0 < R ^ 2 * p_pos + p_neg := by positivity
    have hd2 : 0 < p_pos + p_neg := by positivity
    have hd3 : 0 < R + 1 := by positivity
    rw [div_sub_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
    have hid : (R - 1) * ((R ^ 2 * p_pos + p_neg) * (p_pos + p_neg)) -
        (R ^ 2 * p_pos * (p_pos + p_neg) - (R ^ 2 * p_pos + p_neg) * p_pos) * (R + 1) =
        (R - 1) * (R * p_pos - p_neg) ^ 2 := by ring
    have hnonneg : 0 ≤ (R - 1) * (R * p_pos - p_neg) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  linarith

/-- Sharp linear sensitivity bound `|q_pos / (q_pos + q_neg) - p_pos / (p_pos + p_neg)| ≤ c * ψ`
whenever positive likelihood weights `q_pos, q_neg` and `p_pos, p_neg` differ multiplicatively by
at most `((1 + ψ) / (1 - ψ)) ^ c`. -/
theorem abs_bayes_posterior_sub_le_mul {p_pos p_neg q_pos q_neg ψ : ℝ} {c : ℕ}
    (hp_pos : 0 < p_pos) (hp_neg : 0 < p_neg) (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hψ₀ : 0 ≤ ψ) (hψ₁ : ψ < 1)
    (hq_pos_lo : ((1 - ψ) / (1 + ψ)) ^ c * p_pos ≤ q_pos)
    (hq_pos_hi : q_pos ≤ ((1 + ψ) / (1 - ψ)) ^ c * p_pos)
    (hq_neg_lo : ((1 - ψ) / (1 + ψ)) ^ c * p_neg ≤ q_neg)
    (hq_neg_hi : q_neg ≤ ((1 + ψ) / (1 - ψ)) ^ c * p_neg) :
    |q_pos / (q_pos + q_neg) - p_pos / (p_pos + p_neg)| ≤ (c : ℝ) * ψ := by
  set R := ((1 + ψ) / (1 - ψ)) ^ c
  have h1p : 0 < 1 + ψ := by linarith
  have h1m : 0 < 1 - ψ := by linarith
  have hR_ge : 1 ≤ R := by
    refine one_le_pow₀ ?_
    rw [one_le_div h1m]
    linarith
  have hinv_mul : ((1 - ψ) / (1 + ψ)) ^ c * R = 1 := by
    dsimp [R]
    rw [← mul_pow]
    have : (1 - ψ) / (1 + ψ) * ((1 + ψ) / (1 - ψ)) = 1 := by field_simp [h1p.ne', h1m.ne']
    rw [this, one_pow]
  have hp_pos_hi : p_pos ≤ R * q_pos := by
    have := mul_le_mul_of_nonneg_left hq_pos_lo (by linarith : 0 ≤ R)
    nlinarith [hinv_mul]
  have hp_neg_hi : p_neg ≤ R * q_neg := by
    have := mul_le_mul_of_nonneg_left hq_neg_lo (by linarith : 0 ≤ R)
    nlinarith [hinv_mul]
  have hupper :=
    bayes_posterior_sub_le_of_ratio hp_pos hp_neg hq_pos hq_neg hR_ge hq_pos_hi hp_neg_hi
  have hlower :=
    bayes_posterior_sub_le_of_ratio hq_pos hq_neg hp_pos hp_neg hR_ge hp_pos_hi hq_neg_hi
  have habs : |q_pos / (q_pos + q_neg) - p_pos / (p_pos + p_neg)| ≤ (R - 1) / (R + 1) :=
    abs_le.mpr ⟨by linarith, hupper⟩
  exact habs.trans (ratio_pow_sub_one_div_add_one_le hψ₀ hψ₁ c)

/-- Under `ψ ≤ δ / (16 * c)` and `0 < ψ ≤ 1 / 2`, multiplicative likelihood perturbations of order
`((1 ± ψ) / (1 ∓ ψ)) ^ c` change the posterior probability `p_pos / (p_pos + p_neg)` by at most
`δ / 4`. -/
theorem abs_bayes_posterior_sub_le {p_pos p_neg q_pos q_neg ψ δ : ℝ} {c : ℕ}
    (hp_pos : 0 < p_pos) (hp_neg : 0 < p_neg) (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 2) (hc : 0 < c) (hδ : 0 < δ)
    (hψδ : ψ ≤ δ / (16 * (c : ℝ)))
    (hq_pos_lo : ((1 - ψ) / (1 + ψ)) ^ c * p_pos ≤ q_pos)
    (hq_pos_hi : q_pos ≤ ((1 + ψ) / (1 - ψ)) ^ c * p_pos)
    (hq_neg_lo : ((1 - ψ) / (1 + ψ)) ^ c * p_neg ≤ q_neg)
    (hq_neg_hi : q_neg ≤ ((1 + ψ) / (1 - ψ)) ^ c * p_neg) :
    |q_pos / (q_pos + q_neg) - p_pos / (p_pos + p_neg)| ≤ δ / 4 := by
  have hmul := abs_bayes_posterior_sub_le_mul hp_pos hp_neg hq_pos hq_neg hψ₀.le (by linarith)
    hq_pos_lo hq_pos_hi hq_neg_lo hq_neg_hi
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcψ : (c : ℝ) * ψ ≤ δ / 16 := by
    calc
      (c : ℝ) * ψ ≤ (c : ℝ) * (δ / (16 * (c : ℝ))) :=
        mul_le_mul_of_nonneg_left hψδ hc_pos.le
      _ = δ / 16 := by field_simp [hc_pos.ne']
  linarith

/-- Under `ψ ≤ δ / (16 * c)` and `0 < ψ ≤ 1 / 2`, multiplicative likelihood perturbations of order
`((1 ± ψ) / (1 ∓ ψ)) ^ c` change the posterior bias `(p_pos - p_neg) / (p_pos + p_neg)` by at most
`δ / 2`. -/
theorem abs_bayes_bias_sub_le {p_pos p_neg q_pos q_neg ψ δ : ℝ} {c : ℕ}
    (hp_pos : 0 < p_pos) (hp_neg : 0 < p_neg) (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 2) (hc : 0 < c) (hδ : 0 < δ)
    (hψδ : ψ ≤ δ / (16 * (c : ℝ)))
    (hq_pos_lo : ((1 - ψ) / (1 + ψ)) ^ c * p_pos ≤ q_pos)
    (hq_pos_hi : q_pos ≤ ((1 + ψ) / (1 - ψ)) ^ c * p_pos)
    (hq_neg_lo : ((1 - ψ) / (1 + ψ)) ^ c * p_neg ≤ q_neg)
    (hq_neg_hi : q_neg ≤ ((1 + ψ) / (1 - ψ)) ^ c * p_neg) :
    |(q_pos - q_neg) / (q_pos + q_neg) - (p_pos - p_neg) / (p_pos + p_neg)| ≤ δ / 2 := by
  have hpost := abs_bayes_posterior_sub_le hp_pos hp_neg hq_pos hq_neg hψ₀ hψ₁ hc hδ hψδ
    hq_pos_lo hq_pos_hi hq_neg_lo hq_neg_hi
  have hrew : (q_pos - q_neg) / (q_pos + q_neg) - (p_pos - p_neg) / (p_pos + p_neg) =
      2 * (q_pos / (q_pos + q_neg) - p_pos / (p_pos + p_neg)) := by
    have hq_ne : q_pos + q_neg ≠ 0 := (add_pos hq_pos hq_neg).ne'
    have hp_ne : p_pos + p_neg ≠ 0 := (add_pos hp_pos hp_neg).ne'
    field_simp [hq_ne, hp_ne]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

end Papers.arxiv_2404_00768
