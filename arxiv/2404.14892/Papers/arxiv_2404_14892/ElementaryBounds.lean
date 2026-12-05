module

public import Papers.arxiv_2404_14892.Defs

/-!
# Elementary Caputo Fractional Integral Bounds (Section 2, Theorems 1 and 2)

Formalizes Theorems 1 and 2 from Section 2 of M. Emin Özdemir,
*Some Integral Inequalities via Caputo and Liouville Fractional Integral Operators for $m$-convex
functions* (`arXiv:2404.14892v1`, lines 281–396), together with their statement discrepancies and
smooth counterexamples on the paper's intended domain:

- **Theorem 1 (`\label{d5}`, lines 281–331)**:
  - Replacing the non-real factor $(-1)^\alpha$ and the conflated Caputo operators on the second
    pair of integrals by the actual Riemann–Liouville fractional integrals
    $(I_{a^+}^{\alpha - n + 2} f^{(n)})(x)$ and $(I_{b^-}^{\alpha - n + 2} f^{(n)})(x)$ produced by
    integrating $(x - t)^{\alpha - n + 1} f^{(n)}(t)$ and $(t - x)^{\alpha - n + 1} f^{(n)}(t)$, we
    prove both the non-strict (`theorem1_repaired_le`) and strict (`theorem1_repaired_strict`)
    bounds.
  - At the right endpoint $x = b$ where $({}^C D_{b^-}^{n, \alpha} f)(b) = 0$ (so the $(-1)^\alpha$
    term vanishes under every scalar replacement), `theorem1_counterexample` refutes `\eqref{d5}`
    using $f(t) = t$ on $[1, 5]$ with $\alpha = 1/2, n = 1, x = 5$ (LHS $= 4 > 3 =$ RHS).
- **Theorem 2 (`\label{d0}`, lines 333–396)**:
  - Line 362 multiplies by $f^{(n)}(t)$ (requiring $f^{(n)}(t) \ge 1$ on $[a, b]$ rather than merely
    $f^{(n)}(t) > 0$), lines 378–385 duplicate the integral without compensating the prefactor, and
    line 392 identifies $\int_a^x (x - t)^{n - \alpha} f^{(n)}(t)\,\mathrm{d}t$ with
    $\Gamma(n - \alpha + 1) ({}^C D_{a^+}^{n, \alpha} f)(x)$ instead of
    $\Gamma(n - \alpha + 1) (I_{a^+}^{n - \alpha + 1} f^{(n)})(x) =
     \Gamma(n - \alpha + 1) ({}^C D_{a^+}^{n, \alpha - 1} f)(x)$.
  - `theorem2_counterexample` refutes `\eqref{d0}` even when $f^{(n)} \equiv 1 \ge 1$ using
    $f(t) = t$ on $[1, 5]$ with $\alpha = 1/2, n = 1, x = 5$ (LHS $= 16/3 > 1 =$ RHS), while
    `theorem2_f_deriv_lt_one_counterexample` shows that $0 < f^{(n)} < 1$ ($f(t) = t/4$ on $[1, 5]$)
    violates even the order-shifted bound.
  - `theorem2_repaired` and `theorem2_repaired_caputo_shifted` prove the sharp repaired inequality
    under $f^{(n)}(t) \ge 1$ on $[a, b]$.

## Main declarations

- `Papers.arxiv_2404_14892.theorem1_repaired_le`,
  `Papers.arxiv_2404_14892.theorem1_repaired_strict`,
  `Papers.arxiv_2404_14892.theorem1_counterexample`
- `Papers.arxiv_2404_14892.theorem2_repaired`,
  `Papers.arxiv_2404_14892.theorem2_repaired_caputo_shifted`,
  `Papers.arxiv_2404_14892.theorem2_counterexample`,
  `Papers.arxiv_2404_14892.theorem2_f_deriv_lt_one_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2404.14892v1`), Section 2:
  - Theorem 1, Eq. `\label{d5}` (lines 281–331): `theorem1_repaired_le`,
    `theorem1_repaired_strict`, `theorem1_counterexample`.
  - Theorem 2, Eq. `\label{d0}` (lines 333–396): `theorem2_repaired`,
    `theorem2_repaired_caputo_shifted`, `theorem2_counterexample`,
    `theorem2_f_deriv_lt_one_counterexample`.

## Formalization Notes

- Theorem 1 (`\label{d5}`, lines 287–294): conflation of $(I^{\alpha - n + 2} f^{(n)})(x)$ with
  $({}^C D^{n, \alpha} f)(x)$ and ill-typed $(-1)^\alpha$; refuted at $x = b$ (independent of
  $(-1)^\alpha$) by `theorem1_counterexample` and repaired in `theorem1_repaired_le` and
  `theorem1_repaired_strict`.
- Theorem 2 (`\label{d0}`, lines 343–348): conflation of $(I^{n - \alpha + 1} f^{(n)})(x) =
  ({}^C D^{n, \alpha - 1} f)(x)$ with $({}^C D^{n, \alpha} f)(x)$, missing factor of $2$, and
  $f^{(n)} \ge 1$ vs $f^{(n)} > 0$; refuted by `theorem2_counterexample` and
  `theorem2_f_deriv_lt_one_counterexample`, and repaired in `theorem2_repaired` and
  `theorem2_repaired_caputo_shifted`.
-/

@[expose] public section

open Filter MeasureTheory Set
open Papers.arxiv_2404_14892

/-! ### 1. Pointwise Reciprocal AM–GM Lemma and Theorem 1 -/

section Theorem1

/-- Pointwise reciprocal AM–GM inequality: for $u > 0$ and any $\beta \in \mathbb{R}$,
$2 \le u^\beta + u^{-\beta}$. -/
private lemma Papers.arxiv_2404_14892.two_le_rpow_add_rpow_neg {u : ℝ} (hu : 0 < u) (β : ℝ) :
    2 ≤ u ^ β + u ^ (-β) := by
  have hpos : 0 < u ^ β := Real.rpow_pos_of_pos hu β
  rw [Real.rpow_neg hu.le β]
  have hsq : 0 ≤ (u ^ β - 1) ^ 2 := sq_nonneg _
  have hdiv : 2 ≤ ((u ^ β) ^ 2 + 1) / u ^ β := (le_div_iff₀ hpos).mpr (by linarith)
  rwa [show ((u ^ β) ^ 2 + 1) / u ^ β = u ^ β + (u ^ β)⁻¹ by field_simp [hpos.ne']] at hdiv

/-- Strict pointwise reciprocal AM–GM inequality: for $u > 0$, $u \neq 1$, and $\beta \neq 0$,
$2 < u^\beta + u^{-\beta}$. -/
private lemma Papers.arxiv_2404_14892.two_lt_rpow_add_rpow_neg {u β : ℝ}
    (hu : 0 < u) (hu1 : u ≠ 1) (hβ : β ≠ 0) :
    2 < u ^ β + u ^ (-β) := by
  have hpos : 0 < u ^ β := Real.rpow_pos_of_pos hu β
  have hne1 : u ^ β ≠ 1 := by
    intro heq
    rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · rcases lt_trichotomy β 0 with hβlt | rfl | hβgt
      · linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu hlt hβlt]
      · exact hβ rfl
      · linarith [Real.rpow_lt_one hu.le hlt hβgt]
    · exact hu1 rfl
    · rcases lt_trichotomy β 0 with hβlt | rfl | hβgt
      · linarith [Real.rpow_lt_one_of_one_lt_of_neg hgt hβlt]
      · exact hβ rfl
      · linarith [Real.one_lt_rpow hgt hβgt]
  rw [Real.rpow_neg hu.le β]
  have hsq : 0 < (u ^ β - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
  have hdiv : 2 < ((u ^ β) ^ 2 + 1) / u ^ β := (lt_div_iff₀ hpos).mpr (by linarith)
  rwa [show ((u ^ β) ^ 2 + 1) / u ^ β = u ^ β + (u ^ β)⁻¹ by field_simp [hpos.ne']] at hdiv

/-- **Repaired Theorem 1 (Non-Strict Form)** (`arXiv:2404.14892v1`, Theorem 1,
lines 281–331): let $a \le x \le b$, $\alpha > 0$ with $\alpha \notin \mathbb{N}_{>0}$, and
$n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor + 1$. If $f^{(n)}$ is continuous and
nonnegative on $[a, b]$ (in particular whenever $f \in AC^n[a, b]$ with $f^{(n)} \ge 0$), then
$$\int_a^b f^{(n)}(t)\,\mathrm{d}t \le
  \frac{1}{2} \Bigl(
    \Gamma(n - \alpha)\bigl[({}^C D_{a^+}^{n, \alpha} f)(x) +
      (-1)^n ({}^C D_{b^-}^{n, \alpha} f)(x)\bigr] +
    \Gamma(\alpha - n + 2)\bigl[(I_{a^+}^{\alpha - n + 2} f^{(n)})(x) +
      (I_{b^-}^{\alpha - n + 2} f^{(n)})(x)\bigr]
  \Bigr).$$ -/
theorem Papers.arxiv_2404_14892.theorem1_repaired_le
    {α a b x : ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hα : 0 < α) (hnot_int : ∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ))
    (hcont : ContinuousOn (iteratedDeriv (caputoOrderNat α) f) (Icc a b))
    (hnn : ∀ t ∈ Icc a b, 0 ≤ iteratedDeriv (caputoOrderNat α) f t) :
    let n := caputoOrderNat α
    (∫ t in a..b, iteratedDeriv n f t) ≤
      (Real.Gamma ((n : ℝ) - α) *
          (caputoDerivOrder n α a f x + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f x) +
        Real.Gamma (α - (n : ℝ) + 2) *
          (riemannLiouvilleIntegral (α - (n : ℝ) + 2) a (iteratedDeriv n f) x +
            riemannLiouvilleIntegralRight (α - (n : ℝ) + 2) b (iteratedDeriv n f) x)) / 2 := by
  intro n
  have hgap : (n : ℝ) - α ∈ Ioo (0 : ℝ) 1 := caputoOrderNat_sub_mem_Ioo hα hnot_int
  have hαn : α < (n : ℝ) := by linarith [hgap.1]
  have h2pos : 0 < α - (n : ℝ) + 2 := by linarith [hgap.2]
  have hG2 : Real.Gamma (α - (n : ℝ) + 2) ≠ 0 := (Real.Gamma_pos_of_pos h2pos).ne'
  have hcont_ax : ContinuousOn (iteratedDeriv n f) (Icc a x) :=
    hcont.mono (Icc_subset_Icc_right hxb)
  have hcont_xb : ContinuousOn (iteratedDeriv n f) (Icc x b) :=
    hcont.mono (Icc_subset_Icc_left hax)
  have hint_fn_ax : IntervalIntegrable (iteratedDeriv n f) volume a x :=
    hcont_ax.intervalIntegrable_of_Icc hax
  have hint_fn_xb : IntervalIntegrable (iteratedDeriv n f) volume x b :=
    hcont_xb.intervalIntegrable_of_Icc hxb
  have hint_l1 : IntervalIntegrable
      (fun t : ℝ ↦ (x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) volume a x := by
    have hp : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ ((n : ℝ) - α - 1)) volume a x := by
      simpa [sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith [hgap.1] : -1 < (n : ℝ) - α - 1)
          (a := 0) (b := x - a)).comp_sub_left x).symm
    exact hp.mul_continuousOn (by rwa [uIcc_of_le hax])
  have hint_l2 : IntervalIntegrable
      (fun t : ℝ ↦ (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) volume a x :=
    hint_fn_ax.continuousOn_mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith [hgap.2]))
  have hint_r1 : IntervalIntegrable
      (fun t : ℝ ↦ (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) volume x b := by
    have hp : IntervalIntegrable (fun t : ℝ ↦ (t - x) ^ ((n : ℝ) - α - 1)) volume x b := by
      simpa [sub_self, sub_add_cancel] using
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hgap.1] : -1 < (n : ℝ) - α - 1)
          (a := 0) (b := b - x)).comp_sub_right x
    exact hp.mul_continuousOn (by rwa [uIcc_of_le hxb])
  have hint_r2 : IntervalIntegrable
      (fun t : ℝ ↦ (t - x) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) volume x b :=
    hint_fn_xb.continuousOn_mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by linarith [hgap.2]))
  have hle_left : 2 * (∫ t in a..x, iteratedDeriv n f t) ≤
      (∫ t in a..x, (x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) +
        (∫ t in a..x, (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_l1 hint_l2]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hax (hint_fn_ax.const_mul 2)
      (hint_l1.add hint_l2) fun t ht ↦ ?_
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have ham := two_le_rpow_add_rpow_neg hxt ((n : ℝ) - α - 1)
    rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
    have hft : 0 ≤ iteratedDeriv n f t := hnn t ⟨ht.1.le, ht.2.le.trans hxb⟩
    calc 2 * iteratedDeriv n f t
        ≤ ((x - t) ^ ((n : ℝ) - α - 1) + (x - t) ^ (α - (n : ℝ) + 1)) *
            iteratedDeriv n f t := mul_le_mul_of_nonneg_right ham hft
      _ = _ := add_mul _ _ _
  have hle_right : 2 * (∫ t in x..b, iteratedDeriv n f t) ≤
      (∫ t in x..b, (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) +
        (∫ t in x..b, (t - x) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_r1 hint_r2]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hxb (hint_fn_xb.const_mul 2)
      (hint_r1.add hint_r2) fun t ht ↦ ?_
    have htx : 0 < t - x := sub_pos.mpr ht.1
    have ham := two_le_rpow_add_rpow_neg htx ((n : ℝ) - α - 1)
    rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
    have hft : 0 ≤ iteratedDeriv n f t := hnn t ⟨hax.trans ht.1.le, ht.2.le⟩
    calc 2 * iteratedDeriv n f t
        ≤ ((t - x) ^ ((n : ℝ) - α - 1) + (t - x) ^ (α - (n : ℝ) + 1)) *
            iteratedDeriv n f t := mul_le_mul_of_nonneg_right ham hft
      _ = _ := add_mul _ _ _
  have hrl_l : Real.Gamma (α - (n : ℝ) + 2) *
      riemannLiouvilleIntegral (α - (n : ℝ) + 2) a (iteratedDeriv n f) x =
      ∫ t in a..x, (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t := by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hax, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, show α - (n : ℝ) + 2 - 1 = α - (n : ℝ) + 1 by ring]
    field_simp [hG2]
  have hrl_r : Real.Gamma (α - (n : ℝ) + 2) *
      riemannLiouvilleIntegralRight (α - (n : ℝ) + 2) b (iteratedDeriv n f) x =
      ∫ t in x..b, (t - x) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t := by
    rw [riemannLiouvilleIntegralRight_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, show α - (n : ℝ) + 2 - 1 = α - (n : ℝ) + 1 by ring]
    field_simp [hG2]
  have hcap_l := gamma_mul_caputoDerivOrder_eq_intervalIntegral hαn hax f
  have hcap_r := gamma_mul_caputoDerivRightOrder_eq_intervalIntegral hαn hxb f
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_fn_ax hint_fn_xb
  linarith

/-- **Repaired Theorem 1 (Strict Form)** (`arXiv:2404.14892v1`, lines 303–315): when $a < b$ and
$f^{(n)} > 0$ strictly on $[a, b]$, the inequality in `theorem1_repaired_le` is strict. -/
theorem Papers.arxiv_2404_14892.theorem1_repaired_strict
    {α a b x : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (hα : 0 < α)
    (hnot_int : ∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ))
    (hcont : ContinuousOn (iteratedDeriv (caputoOrderNat α) f) (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < iteratedDeriv (caputoOrderNat α) f t) :
    let n := caputoOrderNat α
    (∫ t in a..b, iteratedDeriv n f t) <
      (Real.Gamma ((n : ℝ) - α) *
          (caputoDerivOrder n α a f x + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f x) +
        Real.Gamma (α - (n : ℝ) + 2) *
          (riemannLiouvilleIntegral (α - (n : ℝ) + 2) a (iteratedDeriv n f) x +
            riemannLiouvilleIntegralRight (α - (n : ℝ) + 2) b (iteratedDeriv n f) x)) / 2 := by
  intro n
  have hgap : (n : ℝ) - α ∈ Ioo (0 : ℝ) 1 := caputoOrderNat_sub_mem_Ioo hα hnot_int
  have hβ_ne : (n : ℝ) - α - 1 ≠ 0 := by linarith [hgap.2]
  have hαn : α < (n : ℝ) := by linarith [hgap.1]
  have h2pos : 0 < α - (n : ℝ) + 2 := by linarith [hgap.2]
  have hG2 : Real.Gamma (α - (n : ℝ) + 2) ≠ 0 := (Real.Gamma_pos_of_pos h2pos).ne'
  have hcont_ax : ContinuousOn (iteratedDeriv n f) (Icc a x) :=
    hcont.mono (Icc_subset_Icc_right hxb)
  have hcont_xb : ContinuousOn (iteratedDeriv n f) (Icc x b) :=
    hcont.mono (Icc_subset_Icc_left hax)
  have hint_fn_ax : IntervalIntegrable (iteratedDeriv n f) volume a x :=
    hcont_ax.intervalIntegrable_of_Icc hax
  have hint_fn_xb : IntervalIntegrable (iteratedDeriv n f) volume x b :=
    hcont_xb.intervalIntegrable_of_Icc hxb
  have hint_l1 : IntervalIntegrable
      (fun t : ℝ ↦ (x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) volume a x := by
    have hp : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ ((n : ℝ) - α - 1)) volume a x := by
      simpa [sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith [hgap.1] : -1 < (n : ℝ) - α - 1)
          (a := 0) (b := x - a)).comp_sub_left x).symm
    exact hp.mul_continuousOn (by rwa [uIcc_of_le hax])
  have hint_l2 : IntervalIntegrable
      (fun t : ℝ ↦ (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) volume a x :=
    hint_fn_ax.continuousOn_mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith [hgap.2]))
  have hint_r1 : IntervalIntegrable
      (fun t : ℝ ↦ (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) volume x b := by
    have hp : IntervalIntegrable (fun t : ℝ ↦ (t - x) ^ ((n : ℝ) - α - 1)) volume x b := by
      simpa [sub_self, sub_add_cancel] using
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hgap.1] : -1 < (n : ℝ) - α - 1)
          (a := 0) (b := b - x)).comp_sub_right x
    exact hp.mul_continuousOn (by rwa [uIcc_of_le hxb])
  have hint_r2 : IntervalIntegrable
      (fun t : ℝ ↦ (t - x) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) volume x b :=
    hint_fn_xb.continuousOn_mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by linarith [hgap.2]))
  have hrl_l : Real.Gamma (α - (n : ℝ) + 2) *
      riemannLiouvilleIntegral (α - (n : ℝ) + 2) a (iteratedDeriv n f) x =
      ∫ t in a..x, (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t := by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hax, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, show α - (n : ℝ) + 2 - 1 = α - (n : ℝ) + 1 by ring]
    field_simp [hG2]
  have hrl_r : Real.Gamma (α - (n : ℝ) + 2) *
      riemannLiouvilleIntegralRight (α - (n : ℝ) + 2) b (iteratedDeriv n f) x =
      ∫ t in x..b, (t - x) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t := by
    rw [riemannLiouvilleIntegralRight_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, show α - (n : ℝ) + 2 - 1 = α - (n : ℝ) + 1 by ring]
    field_simp [hG2]
  have hcap_l := gamma_mul_caputoDerivOrder_eq_intervalIntegral hαn hax f
  have hcap_r := gamma_mul_caputoDerivRightOrder_eq_intervalIntegral hαn hxb f
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_fn_ax hint_fn_xb
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · have hl_zero : (∫ t in a..a, iteratedDeriv n f t) = 0 := intervalIntegral.integral_same
    have hl1_zero : (∫ t in a..a, (a - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) = 0 :=
      intervalIntegral.integral_same
    have hl2_zero : (∫ t in a..a, (a - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) = 0 :=
      intervalIntegral.integral_same
    have hdiff_int : IntervalIntegrable
        (fun t : ℝ ↦ ((t - a) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (t - a) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t) volume a b :=
      (hint_r1.add hint_r2).sub (hint_fn_xb.const_mul 2)
    let c : ℝ := a + min ((b - a) / 4) (1 / 4)
    let d : ℝ := a + min ((b - a) / 2) (1 / 2)
    have hcd : c < d := by
      dsimp [c, d]
      linarith [min_lt_min (by linarith : (b - a) / 4 < (b - a) / 2)
        (by norm_num : (1 : ℝ) / 4 < 1 / 2)]
    have hac : a < c := by
      dsimp [c]
      linarith [lt_min (by linarith : 0 < (b - a) / 4) (by norm_num : (0 : ℝ) < 1 / 4)]
    have hdb : d < b := by dsimp [d]; linarith [min_le_left ((b - a) / 2) (1 / 2)]
    have hd_lt1 : d - a < 1 := by dsimp [d]; linarith [min_le_right ((b - a) / 2) (1 / 2)]
    have hpos_cd : 0 < ∫ t in c..d,
        (((t - a) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (t - a) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hdiff_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hab.le]; exact ⟨hac.le, (hcd.trans hdb).le⟩)
          (by rw [uIcc_of_le hab.le]; exact ⟨(hac.trans hcd).le, hdb.le⟩)))
        (fun t ht ↦ ?_) hcd
      have hta : 0 < t - a := by linarith [ht.1]
      have hta1 : t - a ≠ 1 := by linarith [ht.2]
      have ham := two_lt_rpow_add_rpow_neg hta hta1 hβ_ne
      rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
      have hft : 0 < iteratedDeriv n f t :=
        hpos t ⟨(hac.trans ht.1).le, (ht.2.trans hdb).le⟩
      nlinarith
    have hmono : (∫ t in c..d,
        (((t - a) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (t - a) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t)) ≤
        ∫ t in a..b,
          (((t - a) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
            (t - a) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
            2 * iteratedDeriv n f t) := by
      refine intervalIntegral.integral_mono_interval hac.le hcd.le hdb.le ?_ hdiff_int
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [Pi.zero_apply]
      have hta : 0 < t - a := sub_pos.mpr ht.1
      have ham := two_le_rpow_add_rpow_neg hta ((n : ℝ) - α - 1)
      rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
      have hft : 0 ≤ iteratedDeriv n f t := (hpos t ⟨ht.1.le, ht.2⟩).le
      nlinarith
    have hpos_ab : 0 < ∫ t in a..b,
        (((t - a) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (t - a) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t) := hpos_cd.trans_le hmono
    rw [intervalIntegral.integral_sub (hint_r1.add hint_r2) (hint_fn_xb.const_mul 2),
      intervalIntegral.integral_add hint_r1 hint_r2,
      intervalIntegral.integral_const_mul] at hpos_ab
    linarith
  · have hle_right : 2 * (∫ t in x..b, iteratedDeriv n f t) ≤
        (∫ t in x..b, (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t) +
          (∫ t in x..b, (t - x) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_r1 hint_r2]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hxb (hint_fn_xb.const_mul 2)
        (hint_r1.add hint_r2) fun t ht ↦ ?_
      have htx : 0 < t - x := sub_pos.mpr ht.1
      have ham := two_le_rpow_add_rpow_neg htx ((n : ℝ) - α - 1)
      rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
      have hft : 0 ≤ iteratedDeriv n f t := (hpos t ⟨hax.trans ht.1.le, ht.2.le⟩).le
      nlinarith
    have hdiff_int : IntervalIntegrable
        (fun t : ℝ ↦ ((x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t) volume a x :=
      (hint_l1.add hint_l2).sub (hint_fn_ax.const_mul 2)
    let c : ℝ := x - min ((x - a) / 2) (1 / 2)
    let d : ℝ := x - min ((x - a) / 4) (1 / 4)
    have hcd : c < d := by
      dsimp [c, d]
      linarith [min_lt_min (by linarith : (x - a) / 4 < (x - a) / 2)
        (by norm_num : (1 : ℝ) / 4 < 1 / 2)]
    have hac : a < c := by dsimp [c]; linarith [min_le_left ((x - a) / 2) (1 / 2)]
    have hdx : d < x := by
      dsimp [d]
      linarith [lt_min (by linarith : 0 < (x - a) / 4) (by norm_num : (0 : ℝ) < 1 / 4)]
    have hc_lt1 : x - c < 1 := by dsimp [c]; linarith [min_le_right ((x - a) / 2) (1 / 2)]
    have hpos_cd : 0 < ∫ t in c..d,
        (((x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hdiff_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hax]; exact ⟨hac.le, (hcd.trans hdx).le⟩)
          (by rw [uIcc_of_le hax]; exact ⟨(hac.trans hcd).le, hdx.le⟩)))
        (fun t ht ↦ ?_) hcd
      have hxt : 0 < x - t := by linarith [ht.2]
      have hxt1 : x - t ≠ 1 := by linarith [ht.1]
      have ham := two_lt_rpow_add_rpow_neg hxt hxt1 hβ_ne
      rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
      have hft : 0 < iteratedDeriv n f t :=
        hpos t ⟨(hac.trans ht.1).le, (ht.2.trans hdx).le.trans hxb⟩
      nlinarith
    have hmono : (∫ t in c..d,
        (((x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t)) ≤
        ∫ t in a..x,
          (((x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
            (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
            2 * iteratedDeriv n f t) := by
      refine intervalIntegral.integral_mono_interval hac.le hcd.le hdx.le ?_ hdiff_int
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne x] with t htx ht
      rw [Pi.zero_apply]
      have hxt : 0 < x - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htx)
      have ham := two_le_rpow_add_rpow_neg hxt ((n : ℝ) - α - 1)
      rw [show -((n : ℝ) - α - 1) = α - (n : ℝ) + 1 by ring] at ham
      have hft : 0 ≤ iteratedDeriv n f t := (hpos t ⟨ht.1.le, ht.2.trans hxb⟩).le
      nlinarith
    have hpos_ax : 0 < ∫ t in a..x,
        (((x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t +
          (x - t) ^ (α - (n : ℝ) + 1) * iteratedDeriv n f t) -
          2 * iteratedDeriv n f t) := hpos_cd.trans_le hmono
    rw [intervalIntegral.integral_sub (hint_l1.add hint_l2) (hint_fn_ax.const_mul 2),
      intervalIntegral.integral_add hint_l1 hint_l2,
      intervalIntegral.integral_const_mul] at hpos_ax
    linarith

private lemma Papers.arxiv_2404_14892.caputoOrderNat_one_half :
    caputoOrderNat (1 / 2 : ℝ) = 1 := by
  rw [caputoOrderNat_def]
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  omega

/-- **Counterexample to Theorem 1 as stated** (`arXiv:2404.14892v1`, Eq. `\label{d5}`, lines
287–294): take $f(t) = t$ on $[a, b] = [1, 5]$ with $\alpha = 1/2$,
$n = \lfloor \alpha \rfloor + 1 = 1$, and $x = 5 = b$. Every standing and local hypothesis of
Theorem 1 holds ($0 < a < x \le b$, $\alpha > 0$, $\alpha \notin \mathbb{N}_{>0}$,
$f \in AC^1[1, 5]$, and $f^{(1)}(t) = 1 > 0$ on $[1, 5]$), and $({}^C D_{5^-}^{1, 1/2} f)(5) = 0$,
so the ill-typed $(-1)^\alpha$ term vanishes for *every* real scalar replacement $c \in \mathbb{R}$.
Yet $\int_1^5 f'(t)\,\mathrm{d}t = 4$, whereas the right-hand side of `\eqref{d5}` evaluates to
$3 < 4$. -/
theorem Papers.arxiv_2404_14892.theorem1_counterexample :
    let f : ℝ → ℝ := id
    let α : ℝ := 1 / 2
    let n : ℕ := caputoOrderNat α
    let a : ℝ := 1
    let b : ℝ := 5
    let x : ℝ := 5
    0 < a ∧ a < x ∧ x ≤ b ∧ 0 < α ∧ (∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ)) ∧
      AbsolutelyContinuousIteratedDeriv n f a b ∧
      (∀ t ∈ Icc a b, 0 < iteratedDeriv n f t) ∧
      caputoDerivRightOrder n α b f x = 0 ∧
      ∀ c : ℝ,
        ¬ ((∫ t in a..b, iteratedDeriv n f t) ≤
          (Real.Gamma ((n : ℝ) - α) *
              (caputoDerivOrder n α a f x + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f x) +
            Real.Gamma (α - (n : ℝ) + 2) *
              (caputoDerivOrder n α a f x + c * caputoDerivRightOrder n α b f x)) / 2) := by
  dsimp only
  rw [caputoOrderNat_one_half]
  have hnot_int : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hac : AbsolutelyContinuousIteratedDeriv 1 (id : ℝ → ℝ) 1 5 :=
    contDiff_id.absolutelyContinuousIteratedDeriv 1 5
  have hder1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ 1 := by
    ext t; simp [iteratedDeriv_one]
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, hnot_int, hac,
    fun t _ ↦ by rw [hder1]; norm_num, caputoDerivRightOrder_same 1 (1 / 2) 5 id, fun c ↦ ?_⟩
  rw [caputoDerivRightOrder_same, mul_zero, mul_zero, add_zero]
  have hlhs : (∫ t in (1 : ℝ)..5, iteratedDeriv 1 (id : ℝ → ℝ) t) = 4 := by
    rw [hder1]; norm_num
  have hcap_val : Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2) *
      caputoDerivOrder 1 (1 / 2) 1 (id : ℝ → ℝ) 5 = 4 := by
    rw [gamma_mul_caputoDerivOrder_eq_intervalIntegral (by norm_num) (by norm_num) id, hder1]
    have hcongr : EqOn (fun t : ℝ ↦ (5 - t) ^ (((1 : ℕ) : ℝ) - 1 / 2 - 1) * (1 : ℝ))
        (fun t : ℝ ↦ ((-1 : ℝ) * t + 5) ^ (-(1 / 2 : ℝ))) (uIcc 1 5) := by
      intro t _; dsimp only; norm_num; ring_nf
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        (by norm_num : (-1 : ℝ) ≠ 0) 5]
    norm_num [smul_eq_mul]
    rw [intervalIntegral.integral_symm 0 4, integral_rpow (Or.inl (by norm_num))]
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul two_pos.le]
      norm_num
    norm_num [h4]
  have hG_three_halves : Real.Gamma ((1 / 2 : ℝ) - ((1 : ℕ) : ℝ) + 2) =
      (1 / 2 : ℝ) * Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2) := by
    rw [show (1 / 2 : ℝ) - ((1 : ℕ) : ℝ) + 2 = (1 / 2 : ℝ) + 1 by norm_num,
      show ((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [hlhs, hG_three_halves, mul_assoc, hcap_val]
  norm_num

end Theorem1

/-! ### 2. Theorem 2: Sharp Repaired Bound and Counterexamples -/

section Theorem2

/-- **Repaired Theorem 2 (Riemann–Liouville Form)** (`arXiv:2404.14892v1`, Theorem 2,
lines 333–396): let $a \le x \le b$, $\alpha \in \mathbb{R}$, and
$n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor_+ + 1$. If $f^{(n)}$ is continuous on
$[a, b]$ and satisfies $f^{(n)}(t) \ge 1$ for all $t \in [a, b]$ (matching the multiplication step
at line 362), then
$$\int_a^b \sqrt{|x - t|^{2(n - \alpha)}}\,\mathrm{d}t \le
  \Gamma(n - \alpha + 1)\Bigl[
    (I_{a^+}^{n - \alpha + 1} f^{(n)})(x) + (I_{b^-}^{n - \alpha + 1} f^{(n)})(x)
  \Bigr],$$
and furthermore the left-hand side evaluates explicitly to
$\frac{(x - a)^{n - \alpha + 1} + (b - x)^{n - \alpha + 1}}{n - \alpha + 1}$. -/
theorem Papers.arxiv_2404_14892.theorem2_repaired
    {α a b x : ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hcont : ContinuousOn (iteratedDeriv (caputoOrderNat α) f) (Icc a b))
    (hge1 : ∀ t ∈ Icc a b, 1 ≤ iteratedDeriv (caputoOrderNat α) f t) :
    let n := caputoOrderNat α
    (∫ t in a..b, Real.sqrt (|x - t| ^ (2 * ((n : ℝ) - α)))) =
        ((x - a) ^ ((n : ℝ) - α + 1) + (b - x) ^ ((n : ℝ) - α + 1)) /
          ((n : ℝ) - α + 1) ∧
      (∫ t in a..b, Real.sqrt (|x - t| ^ (2 * ((n : ℝ) - α)))) ≤
        Real.Gamma ((n : ℝ) - α + 1) *
          (riemannLiouvilleIntegral ((n : ℝ) - α + 1) a (iteratedDeriv n f) x +
            riemannLiouvilleIntegralRight ((n : ℝ) - α + 1) b (iteratedDeriv n f) x) := by
  intro n
  set γ : ℝ := (n : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr (lt_caputoOrderNat α)
  have hG1 : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt_eq : ∀ t : ℝ, Real.sqrt (|x - t| ^ (2 * γ)) = |x - t| ^ γ := fun t ↦ by
    rw [mul_comm 2 γ, Real.rpow_mul (abs_nonneg _), Real.rpow_two,
      Real.sqrt_sq (Real.rpow_nonneg (abs_nonneg _) γ)]
  simp_rw [hsqrt_eq]
  have hint_abs_ax : IntervalIntegrable (fun t : ℝ ↦ |x - t| ^ γ) volume a x :=
    ((continuous_const.sub continuous_id').abs.rpow_const fun _ ↦ Or.inr hγ.le).intervalIntegrable
      a x
  have hint_abs_xb : IntervalIntegrable (fun t : ℝ ↦ |x - t| ^ γ) volume x b :=
    ((continuous_const.sub continuous_id').abs.rpow_const fun _ ↦ Or.inr hγ.le).intervalIntegrable
      x b
  have hl_eval : (∫ t in a..x, |x - t| ^ γ) = (x - a) ^ (γ + 1) / (γ + 1) := by
    have hcongr : EqOn (fun t : ℝ ↦ |x - t| ^ γ)
        (fun t : ℝ ↦ ((-1 : ℝ) * t + x) ^ γ) (uIcc a x) := by
      rw [uIcc_of_le hax]
      intro t ht; dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2), show x - t = (-1) * t + x by ring]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ γ) (by norm_num : (-1 : ℝ) ≠ 0) x]
    norm_num [smul_eq_mul]
    rw [show -a + x = x - a by ring, intervalIntegral.integral_symm 0 (x - a),
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
    ring
  have hr_eval : (∫ t in x..b, |x - t| ^ γ) = (b - x) ^ (γ + 1) / (γ + 1) := by
    have hcongr : EqOn (fun t : ℝ ↦ |x - t| ^ γ)
        (fun t : ℝ ↦ ((1 : ℝ) * t + (-x)) ^ γ) (uIcc x b) := by
      rw [uIcc_of_le hxb]
      intro t ht; dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1), show t - x = 1 * t + (-x) by ring]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ γ) one_ne_zero (-x)]
    norm_num [smul_eq_mul]
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show b + -x = b - x by ring]
  have hlhs_val : (∫ t in a..b, |x - t| ^ γ) =
      ((x - a) ^ (γ + 1) + (b - x) ^ (γ + 1)) / (γ + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_abs_ax hint_abs_xb,
      hl_eval, hr_eval, add_div]
  refine ⟨hlhs_val, ?_⟩
  have hint_fl : IntervalIntegrable
      (fun t : ℝ ↦ (x - t) ^ γ * iteratedDeriv n f t) volume a x :=
    ((hcont.mono (Icc_subset_Icc_right hxb)).intervalIntegrable_of_Icc hax).continuousOn_mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le)
  have hint_fr : IntervalIntegrable
      (fun t : ℝ ↦ (t - x) ^ γ * iteratedDeriv n f t) volume x b :=
    ((hcont.mono (Icc_subset_Icc_left hax)).intervalIntegrable_of_Icc hxb).continuousOn_mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hγ.le)
  have hle_l : (∫ t in a..x, |x - t| ^ γ) ≤
      ∫ t in a..x, (x - t) ^ γ * iteratedDeriv n f t := by
    refine intervalIntegral.integral_mono_on hax hint_abs_ax hint_fl fun t ht ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact le_mul_of_one_le_right (Real.rpow_nonneg (sub_nonneg.mpr ht.2) γ)
      (hge1 t ⟨ht.1, ht.2.trans hxb⟩)
  have hle_r : (∫ t in x..b, |x - t| ^ γ) ≤
      ∫ t in x..b, (t - x) ^ γ * iteratedDeriv n f t := by
    refine intervalIntegral.integral_mono_on hxb hint_abs_xb hint_fr fun t ht ↦ ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact le_mul_of_one_le_right (Real.rpow_nonneg (sub_nonneg.mpr ht.1) γ)
      (hge1 t ⟨hax.trans ht.1, ht.2⟩)
  have hrl_l : Real.Gamma (γ + 1) *
      riemannLiouvilleIntegral (γ + 1) a (iteratedDeriv n f) x =
      ∫ t in a..x, (x - t) ^ γ * iteratedDeriv n f t := by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hax, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, add_sub_cancel_right]
    field_simp [hG1]
  have hrl_r : Real.Gamma (γ + 1) *
      riemannLiouvilleIntegralRight (γ + 1) b (iteratedDeriv n f) x =
      ∫ t in x..b, (t - x) ^ γ * iteratedDeriv n f t := by
    rw [riemannLiouvilleIntegralRight_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, add_sub_cancel_right]
    field_simp [hG1]
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_abs_ax hint_abs_xb
  linarith

/-- **Repaired Theorem 2 (Shifted-Order Caputo Form)**: under the hypotheses of `theorem2_repaired`,
since $(I_{a^+}^{n - \alpha + 1} f^{(n)})(x) = ({}^C D_{a^+}^{n, \alpha - 1} f)(x)$ and
$(I_{b^-}^{n - \alpha + 1} f^{(n)})(x) = (-1)^n ({}^C D_{b^-}^{n, \alpha - 1} f)(x)$, we have
$$\int_a^b \sqrt{|x - t|^{2(n - \alpha)}}\,\mathrm{d}t \le
  \Gamma(n - \alpha + 1)\Bigl[
    ({}^C D_{a^+}^{n, \alpha - 1} f)(x) + (-1)^n ({}^C D_{b^-}^{n, \alpha - 1} f)(x)
  \Bigr].$$ -/
theorem Papers.arxiv_2404_14892.theorem2_repaired_caputo_shifted
    {α a b x : ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hcont : ContinuousOn (iteratedDeriv (caputoOrderNat α) f) (Icc a b))
    (hge1 : ∀ t ∈ Icc a b, 1 ≤ iteratedDeriv (caputoOrderNat α) f t) :
    let n := caputoOrderNat α
    (∫ t in a..b, Real.sqrt (|x - t| ^ (2 * ((n : ℝ) - α)))) ≤
      Real.Gamma ((n : ℝ) - α + 1) *
        (caputoDerivOrder n (α - 1) a f x +
          (-1 : ℝ) ^ n * caputoDerivRightOrder n (α - 1) b f x) := by
  intro n
  have hrep := (theorem2_repaired hax hxb hcont hge1).2
  rw [caputoDerivOrder_eq_riemannLiouvilleIntegral_iteratedDeriv,
    neg_one_pow_mul_caputoDerivRightOrder,
    show (n : ℝ) - (α - 1) = (n : ℝ) - α + 1 by ring]
  exact hrep

/-- **Counterexample to Theorem 2 as stated** (`arXiv:2404.14892v1`, Eq. `\label{d0}`, lines
343–348): take $f(t) = t$ on $[a, b] = [1, 5]$ with $\alpha = 1/2$,
$n = \lfloor \alpha \rfloor + 1 = 1$, and $x = 5 = b$. Every hypothesis of Theorem 2 holds (indeed
$f'(t) = 1 \ge 1 > 0$ on $[1, 5]$), yet the left-hand side of `\eqref{d0}` equals $16/3$, whereas
the right-hand side equals $1 < 16/3$. -/
theorem Papers.arxiv_2404_14892.theorem2_counterexample :
    let f : ℝ → ℝ := id
    let α : ℝ := 1 / 2
    let n : ℕ := caputoOrderNat α
    let a : ℝ := 1
    let b : ℝ := 5
    let x : ℝ := 5
    0 < a ∧ a ≤ x ∧ x ≤ b ∧ 0 < α ∧ (∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ)) ∧
      AbsolutelyContinuousIteratedDeriv n f a b ∧
      (∀ t ∈ Icc a b, 1 ≤ iteratedDeriv n f t) ∧
      ¬ ((∫ t in a..b, Real.sqrt (|x - t| ^ (2 * ((n : ℝ) - α)))) ≤
        Real.Gamma ((n : ℝ) - α + 1) *
          (caputoDerivOrder n α a f x + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f x) / 2) := by
  dsimp only
  have hn : caputoOrderNat (1 / 2 : ℝ) = 1 := caputoOrderNat_one_half
  rw [hn]
  have hnot_int : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hac : AbsolutelyContinuousIteratedDeriv 1 (id : ℝ → ℝ) 1 5 :=
    contDiff_id.absolutelyContinuousIteratedDeriv 1 5
  have hder1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ 1 := by
    ext t; simp [iteratedDeriv_one]
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, hnot_int, hac,
    fun t _ ↦ by rw [hder1], ?_⟩
  have h4_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul two_pos.le]
    norm_num
  have h4_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul two_pos.le]
    norm_num
  have hlhs := (theorem2_repaired (a := 1) (b := 5) (x := 5) (α := 1 / 2) (f := id)
    (by norm_num) le_rfl
    (by rw [hn, hder1]; exact continuousOn_const)
    (fun t _ ↦ by rw [hn, hder1])).1
  rw [hn] at hlhs
  rw [hlhs, caputoDerivRightOrder_same, mul_zero, add_zero]
  have hcap_val : Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2) *
      caputoDerivOrder 1 (1 / 2) 1 (id : ℝ → ℝ) 5 = 4 := by
    rw [gamma_mul_caputoDerivOrder_eq_intervalIntegral (by norm_num) (by norm_num) id, hder1]
    have hcongr : EqOn (fun t : ℝ ↦ (5 - t) ^ (((1 : ℕ) : ℝ) - 1 / 2 - 1) * (1 : ℝ))
        (fun t : ℝ ↦ ((-1 : ℝ) * t + 5) ^ (-(1 / 2 : ℝ))) (uIcc 1 5) := by
      intro t _; dsimp only; norm_num; ring_nf
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        (by norm_num : (-1 : ℝ) ≠ 0) 5]
    norm_num [smul_eq_mul]
    rw [intervalIntegral.integral_symm 0 4, integral_rpow (Or.inl (by norm_num))]
    norm_num [h4_half]
  have hG_three_halves : Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) =
      (1 / 2 : ℝ) * Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2) := by
    rw [show ((1 : ℕ) : ℝ) - 1 / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
      show ((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [hG_three_halves, mul_assoc, hcap_val]
  norm_num [h4_three_halves]

/-- **Sharpness of $f^{(n)} \ge 1$ in Repaired Theorem 2**: for $f(t) = t / 4$ on $[1, 5]$ with
$\alpha = 1/2, n = 1, x = 5$, we have $f'(t) = 1/4 > 0$ (satisfying the paper's stated
$f^{(n)} > 0$), yet even the order-shifted right-hand side of `theorem2_repaired` equals
$(1/4) \cdot (16/3) = 4/3 < 16/3 =$ LHS. -/
theorem Papers.arxiv_2404_14892.theorem2_f_deriv_lt_one_counterexample :
    let f : ℝ → ℝ := fun t ↦ t / 4
    let n : ℕ := caputoOrderNat (1 / 2)
    (∀ t ∈ Icc (1 : ℝ) 5, 0 < iteratedDeriv n f t) ∧
      ¬ ((∫ t in (1 : ℝ)..5, Real.sqrt (|5 - t| ^ (2 * ((n : ℝ) - 1 / 2)))) ≤
        Real.Gamma ((n : ℝ) - 1 / 2 + 1) *
          (riemannLiouvilleIntegral ((n : ℝ) - 1 / 2 + 1) 1 (iteratedDeriv n f) 5 +
            riemannLiouvilleIntegralRight ((n : ℝ) - 1 / 2 + 1) 5 (iteratedDeriv n f) 5)) := by
  dsimp only
  have hn : caputoOrderNat (1 / 2 : ℝ) = 1 := caputoOrderNat_one_half
  rw [hn]
  have hder1 : iteratedDeriv 1 (fun t : ℝ ↦ t / 4) = fun _ ↦ (1 / 4 : ℝ) := by
    ext t
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) t := (hasDerivAt_id t).div_const 4
    exact hd.deriv
  refine ⟨fun t _ ↦ by rw [hder1]; norm_num, ?_⟩
  have hlhs := (theorem2_repaired (a := 1) (b := 5) (x := 5) (α := 1 / 2) (f := id)
    (by norm_num) le_rfl
    (by rw [hn]; simp only [iteratedDeriv_one, deriv_id']; exact continuousOn_const)
    (fun t _ ↦ by rw [hn]; simp only [iteratedDeriv_one, deriv_id', le_refl])).1
  rw [hn] at hlhs
  have h4_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul two_pos.le]
    norm_num
  rw [hlhs, hder1, riemannLiouvilleIntegralRight_same, add_zero]
  have hG : Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hrl : Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) *
      riemannLiouvilleIntegral (((1 : ℕ) : ℝ) - 1 / 2 + 1) 1 (fun _ : ℝ ↦ (1 / 4 : ℝ)) 5 =
      4 / 3 := by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 5),
      ← intervalIntegral.integral_const_mul]
    have hcongr : EqOn
        (fun t : ℝ ↦ Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) *
          (((5 - t) ^ (((1 : ℕ) : ℝ) - 1 / 2 + 1 - 1) /
            Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1)) • (1 / 4 : ℝ)))
        (fun t : ℝ ↦ (1 / 4 : ℝ) * ((-1 : ℝ) * t + 5) ^ ((1 : ℝ) / 2)) (uIcc 1 5) := by
      intro t _; dsimp only; rw [smul_eq_mul]
      field_simp [hG]; norm_num; ring_nf
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2))
        (by norm_num : (-1 : ℝ) ≠ 0) 5]
    norm_num [smul_eq_mul]
    rw [intervalIntegral.integral_symm 0 4, integral_rpow (Or.inl (by norm_num))]
    norm_num [h4_three_halves]
  rw [hrl]
  norm_num [h4_three_halves]

end Theorem2
