module

public import Papers.arxiv_2404_14892.Defs

import PaperLib.Analysis.Convex.HarmonicConvex
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Caputo Trapezoid Bounds for $m$-Convex Functions (Section 2, Theorems 3–4 & Corollaries 1–2)

Formalizes Theorems 3 and 4, Corollaries 1 and 2, and Remark 1 from
Section 2 of M. Emin Özdemir, *Some Integral Inequalities via Caputo and Liouville Fractional
Integral Operators for $m$-convex functions* (`arXiv:2404.14892v1`, lines 398–591):

- **Theorem 3 (`\label{d4}`, lines 398–462)**:
  - Correcting the display misprints $\Gamma(\alpha - n + 1)$ (for $\Gamma(n - \alpha + 1)$ at
    line 428) and $f^n(b)$ (for $f^{(n)}(b)$) and using $[a, b/m]$-type domain membership
    $a \in s, b / m \in s$ for `MConvexOn m s |f^{(n+1)}|`, `theorem3_sharp` proves the sharp
    trapezoid bound
    $$\left|\frac{f^{(n)}(a) + f^{(n)}(b)}{2} -
        \frac{\Gamma(n - \alpha + 1)}{2(b - a)^{n - \alpha}}
          \left[({}^C D_{a^+}^{n, \alpha} f)(b) + (-1)^n ({}^C D_{b^-}^{n, \alpha} f)(a)\right]
      \right|
      \le \frac{b - a}{4(n - \alpha + 1)}
        \left(|f^{(n+1)}(a)| + m \left|f^{(n+1)}\!\left(\frac{b}{m}\right)\right|\right),$$
    while `theorem3_paper_bound` deduces the paper's looser prefactor
    $\frac{b - a}{2}\left(\frac{1}{2(n - \alpha + 1)} + \frac{1}{2(n - \alpha + 2)}\right)$ (arising
    from a minor miscalculation of $\int_0^{1/2} t(1 - 2t)^{n - \alpha}\,\mathrm{d}t +
    \int_{1/2}^1 t(2t - 1)^{n - \alpha}\,\mathrm{d}t$ at lines 450–455).
  - `theorem3_gamma_typo_counterexample` refutes the literal $\Gamma(\alpha - n + 1)$ display at
    line 407 using $f(t) = t$ on $[0, 1]$ with $\alpha = 1/2, n = 1, m = 1$.
- **Corollary 1 (lines 463–478)**:
  - At $\alpha = 0, n = 1, m = 1$, $({}^C D_{a^+}^{1, 0} f)(b) + (-1)^1 ({}^C D_{b^-}^{1, 0} f)(a) =
    2(f(b) - f(a))$, so the Caputo trapezoid functional equals
    $\frac{f'(a) + f'(b)}{2} - \frac{f(b) - f(a)}{b - a}$. We prove both the sharp $\frac{b - a}{8}$
    bound (`corollary1_repaired_sharp`) and the paper's $\frac{b - a}{4}$ bound
    (`corollary1_repaired`), and refute the literal $\alpha = 0$ display in
    `corollary1_literal_counterexample`.
- **Theorem 4 (`\label{d-1}`, lines 480–552)**:
  - `theorem4_caputo_trapezoid_holder` proves `\eqref{d-1}` verbatim via Hölder's inequality on
    $[0, 1]$ and modified $m$-convexity of $|f^{(n+1)}|^q$.
- **Corollary 2 & Remark 1 (lines 554–591)**:
  - `corollary2_repaired_holder` and `corollary2_repaired_relaxed` prove both repaired $\alpha = 0,
    n = 1, m = 1$ bounds for $\left|\frac{f'(a) + f'(b)}{2} - \frac{f(b) - f(a)}{b - a}\right|$,
    `corollary2_literal_counterexample` refutes the literal display, and
    `remark1_corollary1_le_corollary2` proves Remark 1 comparing the Corollary 1 and Corollary 2
    upper bounds.

## Main declarations

- `Papers.arxiv_2404_14892.holderConjugate_of_div_sub_one`,
  `Papers.arxiv_2404_14892.unit_interval_holder_le`
- `Papers.arxiv_2404_14892.theorem3_sharp`, `Papers.arxiv_2404_14892.theorem3_paper_bound`,
  `Papers.arxiv_2404_14892.theorem3_gamma_typo_counterexample`
- `Papers.arxiv_2404_14892.corollary1_repaired_sharp`,
  `Papers.arxiv_2404_14892.corollary1_repaired`,
  `Papers.arxiv_2404_14892.corollary1_literal_counterexample`
- `Papers.arxiv_2404_14892.theorem4_caputo_trapezoid_holder`
- `Papers.arxiv_2404_14892.corollary2_repaired_holder`,
  `Papers.arxiv_2404_14892.corollary2_repaired_relaxed`,
  `Papers.arxiv_2404_14892.corollary2_literal_counterexample`,
  `Papers.arxiv_2404_14892.remark1_corollary1_le_corollary2`

## Source correspondence

- `main.tex` (`arXiv:2404.14892v1`), Section 2:
  - Theorem 3, Eq. `\label{d4}` (lines 398–462): `theorem3_sharp`, `theorem3_paper_bound`,
    `theorem3_gamma_typo_counterexample`.
  - Corollary 1 (lines 463–478): `corollary1_repaired_sharp`, `corollary1_repaired`,
    `corollary1_literal_counterexample`.
  - Theorem 4, Eq. `\label{d-1}` (lines 480–552): `theorem4_caputo_trapezoid_holder`.
  - Corollary 2 (lines 554–586): `corollary2_repaired_holder`, `corollary2_repaired_relaxed`,
    `corollary2_literal_counterexample`.
  - Remark 1 (lines 588–591): `remark1_corollary1_le_corollary2`.

## Formalization Notes

- Theorem 3 (`\label{d4}`, line 407): $\Gamma(\alpha - n + 1)$ is printed in place of
  $\Gamma(n - \alpha + 1)$ (cf. line 428); refuted by `theorem3_gamma_typo_counterexample` and
  repaired in `theorem3_sharp` and `theorem3_paper_bound`.
- Corollaries 1 and 2 (lines 463–478, 554–586): substituting $\alpha = 0, n = 1$ into Lemma 1
  leaves $f'(a) + f'(b)$ and $\frac{f(b) - f(a)}{b - a}$ rather than
  $\frac{f(a) + f(b)}{2} - \frac{f(b) + (-1)^n f(a)}{2(b - a)}$; refuted by
  `corollary1_literal_counterexample` and `corollary2_literal_counterexample`, and repaired in
  `corollary1_repaired_sharp`, `corollary1_repaired`, `corollary2_repaired_holder`, and
  `corollary2_repaired_relaxed`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open Papers.arxiv_2404_14892

/-! ### 1. Reusable Unit-Interval Hölder Inequality via Young's Inequality -/

section HolderUnitInterval

/-- Conjugate-exponent relation from $q > 1$ and $p = \frac{q}{q - 1}$. -/
theorem Papers.arxiv_2404_14892.holderConjugate_of_div_sub_one {p q : ℝ}
    (hq : 1 < q) (hp : p = q / (q - 1)) :
    p.HolderConjugate q := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 1 < p := by rw [hp, one_lt_div hq1]; linarith
  rw [Real.holderConjugate_iff]
  refine ⟨hp1, ?_⟩
  rw [hp]
  field_simp [hq1.ne', ( zero_lt_one.trans hq ).ne']
  ring

/-- **Hölder's inequality for interval integrals on $[0, 1]$** (`arXiv:2404.14892v1`, lines
224–235): if $p, q$ are Hölder-conjugate real exponents and $u, v \ge 0$ on $[0, 1]$ have
interval-integrable powers $u^p$ and $v^q$ on $[0, 1]$ with $u v$ interval-integrable on $[0, 1]$,
then
$$\int_0^1 u(t) v(t)\,\mathrm{d}t \le
  \left(\int_0^1 u(t)^p\,\mathrm{d}t\right)^{1/p}
  \left(\int_0^1 v(t)^q\,\mathrm{d}t\right)^{1/q}.$$ -/
theorem Papers.arxiv_2404_14892.unit_interval_holder_le
    {p q : ℝ} (hpq : p.HolderConjugate q) {u v : ℝ → ℝ}
    (hu_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u t)
    (hv_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t)
    (huv_int : IntervalIntegrable (fun t ↦ u t * v t) volume 0 1)
    (hup_int : IntervalIntegrable (fun t ↦ u t ^ p) volume 0 1)
    (hvq_int : IntervalIntegrable (fun t ↦ v t ^ q) volume 0 1) :
    (∫ t in (0 : ℝ)..1, u t * v t) ≤
      (∫ t in (0 : ℝ)..1, u t ^ p) ^ (1 / p) * (∫ t in (0 : ℝ)..1, v t ^ q) ^ (1 / q) := by
  set A : ℝ := ∫ t in (0 : ℝ)..1, u t ^ p
  set B : ℝ := ∫ t in (0 : ℝ)..1, v t ^ q
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    Real.rpow_nonneg (hu_nn t ht) p
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    Real.rpow_nonneg (hv_nn t ht) q
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (∫ t in (0 : ℝ)..1, u t * v t) ≤ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q) := by
    intro ε hε
    set a : ℝ := (A + ε) ^ (1 / p)
    set b : ℝ := (B + ε) ^ (1 / q)
    have hAe_pos : 0 < A + ε := by linarith
    have hBe_pos : 0 < B + ε := by linarith
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hAe_pos _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hBe_pos _
    have hap : a ^ p = A + ε := by
      dsimp [a]
      rw [← Real.rpow_mul hAe_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hbq : b ^ q = B + ε := by
      dsimp [b]
      rw [← Real.rpow_mul hBe_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        u t * v t / (a * b) ≤ u t ^ p / (p * (A + ε)) + v t ^ q / (q * (B + ε)) := by
      intro t ht
      have hy := Real.young_inequality_of_nonneg
        (div_nonneg (hu_nn t ht) ha_pos.le) (div_nonneg (hv_nn t ht) hb_pos.le) hpq
      rw [Real.div_rpow (hu_nn t ht) ha_pos.le, Real.div_rpow (hv_nn t ht) hb_pos.le,
        hap, hbq] at hy
      calc u t * v t / (a * b)
          = (u t / a) * (v t / b) := by ring
        _ ≤ (u t ^ p / (A + ε)) / p + (v t ^ q / (B + ε)) / q := hy
        _ = u t ^ p / (p * (A + ε)) + v t ^ q / (q * (B + ε)) := by
          rw [div_div, div_div, mul_comm (A + ε) p, mul_comm (B + ε) q]
    have hint_lhs : IntervalIntegrable (fun t ↦ u t * v t / (a * b)) volume 0 1 := by
      simpa [div_eq_mul_inv] using huv_int.mul_const (a * b)⁻¹
    have hint_r1 : IntervalIntegrable (fun t ↦ u t ^ p / (p * (A + ε))) volume 0 1 := by
      simpa [div_eq_mul_inv] using hup_int.mul_const (p * (A + ε))⁻¹
    have hint_r2 : IntervalIntegrable (fun t ↦ v t ^ q / (q * (B + ε))) volume 0 1 := by
      simpa [div_eq_mul_inv] using hvq_int.mul_const (q * (B + ε))⁻¹
    have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_lhs
      (hint_r1.add hint_r2) hpt
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint_r1 hint_r2,
      intervalIntegral.integral_div, intervalIntegral.integral_div] at hint_le
    have hr1 : A / (p * (A + ε)) ≤ 1 / p := by
      rw [div_le_div_iff₀ (mul_pos hp_pos hAe_pos) hp_pos]
      nlinarith
    have hr2 : B / (q * (B + ε)) ≤ 1 / q := by
      rw [div_le_div_iff₀ (mul_pos hq_pos hBe_pos) hq_pos]
      nlinarith
    have hsum1 : 1 / p + 1 / q = 1 := by
      simpa only [one_div] using hpq.inv_add_inv_eq_one
    have hdiv_one : (∫ t in (0 : ℝ)..1, u t * v t) / (a * b) ≤ 1 := by linarith
    exact (div_le_one (mul_pos ha_pos hb_pos)).mp hdiv_one
  -- Pass to the limit ε → 0⁺ by continuity of `(A + ε)^(1/p) * (B + ε)^(1/q)` at `ε = 0`.
  have hcont : ContinuousAt (fun ε : ℝ ↦ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q)) 0 := by
    refine ContinuousAt.mul ?_ ?_
    · exact ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inr (one_div_pos.mpr hp_pos)))
    · exact ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inr (one_div_pos.mpr hq_pos)))
  have htend : Tendsto (fun n : ℕ ↦ (A + 1 / ((n : ℝ) + 1)) ^ (1 / p) *
      (B + 1 / ((n : ℝ) + 1)) ^ (1 / q)) atTop (nhds (A ^ (1 / p) * B ^ (1 / q))) := by
    have h0 : (A + 0) ^ (1 / p) * (B + 0) ^ (1 / q) = A ^ (1 / p) * B ^ (1 / q) := by simp
    rw [← h0]
    exact hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    h_eps (1 / ((n : ℝ) + 1)) (by positivity))

end HolderUnitInterval

/-! ### 2. Theorem 3 and Corollary 1 -/

section Theorem3AndCorollary1

/-- **Repaired Theorem 3 (Sharp Form)** (`arXiv:2404.14892v1`, Theorem 3, lines
398–462): let $a < b$, $\alpha \ge 0$,
$n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor + 1$, and $m \in (0, 1]$. Suppose
$f^{(n)}$ is differentiable on $[a, b]$, $f^{(n+1)}$ is interval-integrable on $[a, b]$, and
$z \mapsto |f^{(n+1)}(z)|$ is $m$-convex on $s \subseteq \mathbb{R}$ with $a \in s$ and
$b / m \in s$. Then
$$\left|\frac{f^{(n)}(a) + f^{(n)}(b)}{2} -
    \frac{\Gamma(n - \alpha + 1)}{2(b - a)^{n - \alpha}}
      \left[({}^C D_{a^+}^{n, \alpha} f)(b) + (-1)^n ({}^C D_{b^-}^{n, \alpha} f)(a)\right]\right|
  \le \frac{b - a}{4(n - \alpha + 1)}
    \left(|f^{(n+1)}(a)| + m \left|f^{(n+1)}\!\left(\frac{b}{m}\right)\right|\right).$$ -/
theorem Papers.arxiv_2404_14892.theorem3_sharp
    {α a b m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : 0 ≤ α) (hm : m ∈ Ioc (0 : ℝ) 1)
    (ha_mem : a ∈ s) (hbm_mem : b / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat α) f) z)
    (hint : IntervalIntegrable (iteratedDeriv (caputoOrderNat α + 1) f) volume a b)
    (hmconv : MConvexOn m s (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z|)) :
    let n := caputoOrderNat α
    |(iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
        Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
          (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a)| ≤
      (b - a) / (4 * ((n : ℝ) - α + 1)) *
        (|iteratedDeriv (n + 1) f a| + m * |iteratedDeriv (n + 1) f (b / m)|) := by
  intro n
  have hgap : (n : ℝ) - α ∈ Ioc (0 : ℝ) 1 := caputoOrderNat_sub_mem_Ioc hα
  have hαn : α < (n : ℝ) := by linarith [hgap.1]
  have hlen : 0 < b - a := sub_pos.mpr hab
  rw [lemma1_caputo_trapezoid_identity hab hαn hdiff hint, abs_mul,
    abs_of_pos (half_pos hlen)]
  have hint_aff : IntervalIntegrable
      (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) =
        fun t ↦ iteratedDeriv (n + 1) f ((a - b) * t + b) := by
      ext t; congr 1; ring
    rw [hlin]
    have h1 := (hint.symm.comp_add_right b).comp_mul_left (c := a - b)
    simpa [sub_self, div_self (by linarith : a - b ≠ 0)] using h1
  have hint_ker : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
        iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) volume 0 1 := by
    refine hint_aff.continuousOn_mul ?_
    exact ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hgap.1.le).sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hgap.1.le)
  have hint_abs_ker := intervalIntegrable_abs_one_sub_two_mul_rpow (by linarith [hgap.1] :
    -1 < (n : ℝ) - α)
  have hint_rhs1 : IntervalIntegrable
      (fun t : ℝ ↦ |iteratedDeriv (n + 1) f a| * (t * |1 - 2 * t| ^ ((n : ℝ) - α)))
      volume 0 1 :=
    (hint_abs_ker.continuousOn_mul continuousOn_id).const_mul _
  have hint_rhs2 : IntervalIntegrable
      (fun t : ℝ ↦ (m * |iteratedDeriv (n + 1) f (b / m)|) *
        ((1 - t) * |1 - 2 * t| ^ ((n : ℝ) - α))) volume 0 1 :=
    (hint_abs_ker.continuousOn_mul (continuousOn_const.sub continuousOn_id)).const_mul _
  have habs_int : |∫ t in (0 : ℝ)..1,
      ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
        iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ≤
      ∫ t in (0 : ℝ)..1,
        (|iteratedDeriv (n + 1) f a| * (t * |1 - 2 * t| ^ ((n : ℝ) - α)) +
          (m * |iteratedDeriv (n + 1) f (b / m)|) *
            ((1 - t) * |1 - 2 * t| ^ ((n : ℝ) - α))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one hint_ker.abs
      (hint_rhs1.add hint_rhs2) fun t ht ↦ ?_
    rw [abs_mul]
    have hk := PaperLib.abs_one_sub_rpow_sub_rpow_le hgap.1 hgap.2 ht
    have hm_pt := hmconv.modified_abs_iteratedDeriv_le hm.1 ha_mem hbm_mem ht
    have hprod := mul_le_mul hk hm_pt (abs_nonneg _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    calc |(1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)| *
            |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)|
        ≤ |1 - 2 * t| ^ ((n : ℝ) - α) *
            (t * |iteratedDeriv (n + 1) f a| +
              m * (1 - t) * |iteratedDeriv (n + 1) f (b / m)|) := hprod
      _ = |iteratedDeriv (n + 1) f a| * (t * |1 - 2 * t| ^ ((n : ℝ) - α)) +
            (m * |iteratedDeriv (n + 1) f (b / m)|) *
              ((1 - t) * |1 - 2 * t| ^ ((n : ℝ) - α)) := by ring
  rw [intervalIntegral.integral_add hint_rhs1 hint_rhs2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_mul_abs_one_sub_two_mul_rpow (by linarith [hgap.1]),
    integral_one_sub_mul_abs_one_sub_two_mul_rpow (by linarith [hgap.1])] at habs_int
  have hmul := mul_le_mul_of_nonneg_left habs_int (half_pos hlen).le
  refine hmul.trans_eq ?_
  field_simp [show (n : ℝ) - α + 1 ≠ 0 by linarith [hgap.1]]
  ring

/-- **Repaired Theorem 3 (Paper's Stated Upper Bound)** (`arXiv:2404.14892v1`, Eq. `\label{d4}`,
lines 406–413, with $\Gamma(n - \alpha + 1)$ restored from line 428): under the hypotheses of
`theorem3_sharp`, the looser prefactor
$\frac{b - a}{2}\left(\frac{1}{2(n - \alpha + 1)} + \frac{1}{2(n - \alpha + 2)}\right)$ stated in
`\eqref{d4}` also holds. -/
theorem Papers.arxiv_2404_14892.theorem3_paper_bound
    {α a b m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : 0 ≤ α) (hm : m ∈ Ioc (0 : ℝ) 1)
    (ha_mem : a ∈ s) (hbm_mem : b / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat α) f) z)
    (hint : IntervalIntegrable (iteratedDeriv (caputoOrderNat α + 1) f) volume a b)
    (hmconv : MConvexOn m s (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z|)) :
    let n := caputoOrderNat α
    |(iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
        Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
          (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a)| ≤
      (b - a) / 2 *
        (1 / (2 * ((n : ℝ) - α + 1)) + 1 / (2 * ((n : ℝ) - α + 2))) *
        (|iteratedDeriv (n + 1) f a| + m * |iteratedDeriv (n + 1) f (b / m)|) := by
  intro n
  have hsharp := theorem3_sharp hab hα hm ha_mem hbm_mem hdiff hint hmconv
  refine hsharp.trans ?_
  have hgap : 0 < (n : ℝ) - α := (caputoOrderNat_sub_mem_Ioc hα).1
  have hlen : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hsum_nn : 0 ≤ |iteratedDeriv (n + 1) f a| + m * |iteratedDeriv (n + 1) f (b / m)| :=
    add_nonneg (abs_nonneg _) (mul_nonneg hm.1.le (abs_nonneg _))
  have hextra : 0 ≤ 1 / (2 * ((n : ℝ) - α + 2)) := by positivity
  have hcoef : (b - a) / (4 * ((n : ℝ) - α + 1)) ≤
      (b - a) / 2 * (1 / (2 * ((n : ℝ) - α + 1)) + 1 / (2 * ((n : ℝ) - α + 2))) := by
    have heq : (b - a) / (4 * ((n : ℝ) - α + 1)) =
        (b - a) / 2 * (1 / (2 * ((n : ℝ) - α + 1))) := by
      field_simp [show (n : ℝ) - α + 1 ≠ 0 by linarith]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hextra) (by linarith)
  exact mul_le_mul_of_nonneg_right hcoef hsum_nn

/-- **Counterexample to the $\Gamma(\alpha - n + 1)$ misprint in Theorem 3** (`arXiv:2404.14892v1`,
line 407): take $f(t) = t$ on $[a, b] = [0, 1]$ with $\alpha = 1/2$, $n = 1$, and $m = 1$. Then
$|f''(t)| = 0$ is $1$-convex on $[0, \infty)$ and the right-hand side of `\eqref{d4}` is $0$,
whereas the literal left-hand side with $\Gamma(\alpha - n + 1) = \Gamma(1/2)$ in place of
$\Gamma(n - \alpha + 1) = \Gamma(3/2) = \frac{1}{2}\Gamma(1/2)$ evaluates to $1 \neq 0$. -/
theorem Papers.arxiv_2404_14892.theorem3_gamma_typo_counterexample :
    let f : ℝ → ℝ := id
    let α : ℝ := 1 / 2
    let n : ℕ := caputoOrderNat α
    let a : ℝ := 0
    let b : ℝ := 1
    let m : ℝ := 1
    a < b ∧ 0 < α ∧ (∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ)) ∧ m ∈ Ioc (0 : ℝ) 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      MConvexOn m (Ici 0) (fun z ↦ |iteratedDeriv (n + 1) f z|) ∧
      ¬ (|(iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
          Real.Gamma (α - (n : ℝ) + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
            (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a)| ≤
        (b - a) / 2 *
          (1 / (2 * ((n : ℝ) - α + 1)) + 1 / (2 * ((n : ℝ) - α + 2))) *
          (|iteratedDeriv (n + 1) f a| + m * |iteratedDeriv (n + 1) f (b / m)|)) := by
  dsimp only
  have hn : caputoOrderNat (1 / 2 : ℝ) = 1 := by
    rw [caputoOrderNat_def]
    have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    omega
  rw [hn]
  have hnot_int : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hder1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ 1 := by
    ext t; simp [iteratedDeriv_one]
  have hder2 : iteratedDeriv 2 (id : ℝ → ℝ) = fun _ ↦ 0 := by
    ext t; rw [iteratedDeriv_succ, hder1]; simp
  have hmconv : MConvexOn 1 (Ici 0) (fun z ↦ |iteratedDeriv 2 (id : ℝ → ℝ) z|) := by
    rw [hder2, mConvexOn_one_iff_convexOn]
    simpa only [abs_zero] using convexOn_const (0 : ℝ) (convex_Ici 0)
  refine ⟨by norm_num, by norm_num, hnot_int, ⟨by norm_num, le_rfl⟩, contDiff_id, hmconv, ?_⟩
  rw [hder1, hder2]
  have hG_half : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hcap_l : Real.Gamma (1 / 2 : ℝ) * caputoDerivOrder 1 (1 / 2) 0 (id : ℝ → ℝ) 1 = 2 := by
    have h := gamma_mul_caputoDerivOrder_eq_intervalIntegral
      (n := 1) (α := 1 / 2) (a := 0) (x := 1) (by norm_num) zero_le_one id
    rw [show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num, hder1] at h
    rw [h]
    have hcongr : EqOn (fun t : ℝ ↦ (1 - t) ^ ((1 / 2 : ℝ) - 1) * (1 : ℝ))
        (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (uIcc 0 1) := by
      intro t _; dsimp only; norm_num
    rw [intervalIntegral.integral_congr hcongr, integral_one_sub_rpow (by norm_num)]
    norm_num
  have hcap_r : (-1 : ℝ) ^ 1 * Real.Gamma (1 / 2 : ℝ) *
      caputoDerivRightOrder 1 (1 / 2) 1 (id : ℝ → ℝ) 0 = 2 := by
    have h := gamma_mul_caputoDerivRightOrder_eq_intervalIntegral
      (n := 1) (α := 1 / 2) (b := 1) (x := 0) (by norm_num) zero_le_one id
    rw [show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num, hder1] at h
    rw [h]
    have hcongr : EqOn (fun t : ℝ ↦ (t - 0) ^ ((1 / 2 : ℝ) - 1) * (1 : ℝ))
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (uIcc 0 1) := by
      intro t _; dsimp only; norm_num
    rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hsum : Real.Gamma ((1 / 2 : ℝ) - ((1 : ℕ) : ℝ) + 1) *
      (caputoDerivOrder 1 (1 / 2) 0 id 1 +
        (-1 : ℝ) ^ 1 * caputoDerivRightOrder 1 (1 / 2) 1 id 0) = 4 := by
    rw [show (1 / 2 : ℝ) - ((1 : ℕ) : ℝ) + 1 = 1 / 2 by norm_num, mul_add]
    linarith
  have hrew : Real.Gamma ((1 / 2 : ℝ) - ((1 : ℕ) : ℝ) + 1) /
      (2 * ((1 : ℝ) - 0) ^ (((1 : ℕ) : ℝ) - 1 / 2)) *
      (caputoDerivOrder 1 (1 / 2) 0 id 1 +
        (-1 : ℝ) ^ 1 * caputoDerivRightOrder 1 (1 / 2) 1 id 0) = 2 := by
    have h1 : ((1 : ℝ) - 0) ^ (((1 : ℕ) : ℝ) - 1 / 2) = 1 := by norm_num
    rw [h1, mul_one, div_mul_eq_mul_div, hsum]
    norm_num
  rw [hrew]
  norm_num

/-- **Repaired Corollary 1 (Sharp Classical Trapezoid Inequality)** (`arXiv:2404.14892v1`,
Corollary 1, lines 463–478): specializing `theorem3_sharp` to $\alpha = 0$ ($n = 1$) and $m = 1$,
if $f$ is absolutely continuous on $[a, b]$ ($a < b$), $f'$ is differentiable on $[a, b]$, $f''$ is
interval-integrable on $[a, b]$, and $|f''|$ is convex on $[a, b]$, then
$$\left|\frac{f'(a) + f'(b)}{2} - \frac{f(b) - f(a)}{b - a}\right| \le
  \frac{b - a}{8} \left(|f''(a)| + |f''(b)|\right).$$ -/
theorem Papers.arxiv_2404_14892.corollary1_repaired_sharp
    {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (deriv f) z)
    (hint : IntervalIntegrable (iteratedDeriv 2 f) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv 2 f z|)) :
    |(deriv f a + deriv f b) / 2 - (f b - f a) / (b - a)| ≤
      (b - a) / 8 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) := by
  have hmconv : MConvexOn 1 (Icc a b) (fun z ↦ |iteratedDeriv (caputoOrderNat 0 + 1) f z|) := by
    rw [caputoOrderNat_zero, mConvexOn_one_iff_convexOn]
    exact hconv
  have hdiff' : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat 0) f) z := by
    rw [caputoOrderNat_zero, iteratedDeriv_one]
    exact hdiff
  have hint' : IntervalIntegrable (iteratedDeriv (caputoOrderNat 0 + 1) f) volume a b := by
    rwa [caputoOrderNat_zero]
  have h := theorem3_sharp (α := 0) (m := 1) (s := Icc a b) hab le_rfl ⟨zero_lt_one, le_rfl⟩
    ⟨le_rfl, hab.le⟩ ⟨by simpa using hab.le, by simp⟩ hdiff' hint' hmconv
  dsimp only at h
  rw [caputoOrderNat_zero] at h
  rw [caputoDerivOrder_one_zero_eq_sub hab.le hac,
    caputoDerivRightOrder_one_zero_eq_sub hab.le hac,
    iteratedDeriv_one, div_one, one_mul] at h
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hlhs : (deriv f a + deriv f b) / 2 -
      Real.Gamma (((1 : ℕ) : ℝ) - 0 + 1) / (2 * (b - a) ^ (((1 : ℕ) : ℝ) - 0)) *
        (f b - f a + (-1 : ℝ) ^ 1 * (f a - f b)) =
      (deriv f a + deriv f b) / 2 - (f b - f a) / (b - a) := by
    rw [show ((1 : ℕ) : ℝ) - 0 + 1 = (2 : ℝ) by norm_num, Real.Gamma_two,
      show ((1 : ℕ) : ℝ) - 0 = (1 : ℝ) by norm_num, Real.rpow_one]
    field_simp [hlen]
    ring
  have hrhs : (b - a) / (4 * (((1 : ℕ) : ℝ) - 0 + 1)) *
      (|iteratedDeriv (1 + 1) f a| + |iteratedDeriv (1 + 1) f b|) =
      (b - a) / 8 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) := by
    norm_num
  rwa [hlhs, hrhs] at h

/-- **Repaired Corollary 1 (Paper's $\frac{b - a}{4}$ Factor)** (`arXiv:2404.14892v1`, lines
471–477): under the hypotheses of `corollary1_repaired_sharp`, the looser factor $\frac{b - a}{4}$
printed on the right-hand side of Corollary 1 also holds. -/
theorem Papers.arxiv_2404_14892.corollary1_repaired
    {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (deriv f) z)
    (hint : IntervalIntegrable (iteratedDeriv 2 f) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv 2 f z|)) :
    |(deriv f a + deriv f b) / 2 - (f b - f a) / (b - a)| ≤
      (b - a) / 4 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) := by
  refine (corollary1_repaired_sharp hab hac hdiff hint hconv).trans ?_
  have hlen : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hsum : 0 ≤ |iteratedDeriv 2 f a| + |iteratedDeriv 2 f b| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- **Counterexample to Corollary 1 as literally printed** (`arXiv:2404.14892v1`, lines 471–477):
for $f(t) = t + 2$ on $[a, b] = [0, 2]$ ($f'' \equiv 0$, convex on $[0, \infty)$), the right-hand
side $\frac{b - a}{4}(|f''(a)| + |f''(b)|)$ is $0$, whereas the literal left-hand side
$\left|\frac{f(a) + f(b)}{2} - \frac{f(b) + (-1)^n f(a)}{2(b - a)}\right|$ evaluates to $9/4 > 0$
for $n = 1$ (and sits at $3/2 > 0$ even for $n = 2$). -/
theorem Papers.arxiv_2404_14892.corollary1_literal_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + 2
    let a : ℝ := 0
    let b : ℝ := 2
    a < b ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv 2 f z|) ∧
      ¬ (|(f a + f b) / 2 - (f b + (-1 : ℝ) ^ 1 * f a) / (2 * (b - a))| ≤
        (b - a) / 4 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|)) ∧
      ¬ (|(f a + f b) / 2 - (f b + (-1 : ℝ) ^ 2 * f a) / (2 * (b - a))| ≤
        (b - a) / 4 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|)) := by
  dsimp only
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + 2) := contDiff_id.add contDiff_const
  have hder2 : iteratedDeriv 2 (fun t : ℝ ↦ t + 2) = fun _ ↦ 0 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦ s + 2) = fun _ ↦ 1 := by
      ext s
      exact ((hasDerivAt_id s).add_const (2 : ℝ)).deriv
    rw [hd1]; simp
  refine ⟨by norm_num, hcd, ?_, ?_, ?_⟩
  · rw [hder2]
    simpa only [abs_zero] using convexOn_const (0 : ℝ) (convex_Icc 0 2)
  · rw [hder2]; norm_num
  · rw [hder2]; norm_num

end Theorem3AndCorollary1

/-! ### 3. Theorem 4, Corollary 2, and Remark 1 -/

section Theorem4AndCorollary2

/-- **Theorem 4 (Caputo Trapezoid Bound via Hölder's Inequality)** (`arXiv:2404.14892v1`,
Theorem 4, lines 480–552): let $a < b$, $\alpha \ge 0$,
$n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor + 1$, $q > 1$,
$p = \frac{q}{q - 1}$, and $m \in (0, 1]$. Suppose $f^{(n)}$ is differentiable on $[a, b]$,
$f^{(n+1)}$ is interval-integrable on $[a, b]$, $|f^{(n+1)}|^q$ is interval-integrable on $[a, b]$,
and $z \mapsto |f^{(n+1)}(z)|^q$ is $m$-convex on $s \subseteq \mathbb{R}$ with $a \in s$ and
$b / m \in s$. Then
$$\left|\frac{f^{(n)}(a) + f^{(n)}(b)}{2} -
    \frac{\Gamma(n - \alpha + 1)}{2(b - a)^{n - \alpha}}
      \left[({}^C D_{a^+}^{n, \alpha} f)(b) + (-1)^n ({}^C D_{b^-}^{n, \alpha} f)(a)\right]\right|$$
$$\le \frac{b - a}{2^{1 + 1/q}} \frac{1}{(p(n - \alpha) + 1)^{1/p}}
    \left(|f^{(n+1)}(a)|^q + m \left|f^{(n+1)}\!\left(\frac{b}{m}\right)\right|^q\right)^{1/q}.$$ -/
theorem Papers.arxiv_2404_14892.theorem4_caputo_trapezoid_holder
    {α a b p q m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : 0 ≤ α) (hq : 1 < q) (hp : p = q / (q - 1)) (hm : m ∈ Ioc (0 : ℝ) 1)
    (ha_mem : a ∈ s) (hbm_mem : b / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat α) f) z)
    (hint : IntervalIntegrable (iteratedDeriv (caputoOrderNat α + 1) f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q)
      volume a b)
    (hmconv : MConvexOn m s (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q)) :
    let n := caputoOrderNat α
    |(iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
        Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
          (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a)| ≤
      (b - a) / (2 : ℝ) ^ (1 + 1 / q) *
        (1 / (p * ((n : ℝ) - α) + 1) ^ (1 / p)) *
        (|iteratedDeriv (n + 1) f a| ^ q +
          m * |iteratedDeriv (n + 1) f (b / m)| ^ q) ^ (1 / q) := by
  intro n
  have hpq : p.HolderConjugate q := holderConjugate_of_div_sub_one hq hp
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hgap : (n : ℝ) - α ∈ Ioc (0 : ℝ) 1 := caputoOrderNat_sub_mem_Ioc hα
  have hαn : α < (n : ℝ) := by linarith [hgap.1]
  have hlen : 0 < b - a := sub_pos.mpr hab
  rw [lemma1_caputo_trapezoid_identity hab hαn hdiff hint, abs_mul,
    abs_of_pos (half_pos hlen)]
  have hint_aff : IntervalIntegrable
      (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) =
        fun t ↦ iteratedDeriv (n + 1) f ((a - b) * t + b) := by
      ext t; congr 1; ring
    rw [hlin]
    have h1 := (hint.symm.comp_add_right b).comp_mul_left (c := a - b)
    simpa [sub_self, div_self (by linarith : a - b ≠ 0)] using h1
  have hint_aff_q : IntervalIntegrable
      (fun t : ℝ ↦ |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ^ q) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ^ q) =
        fun t ↦ |iteratedDeriv (n + 1) f ((a - b) * t + b)| ^ q := by
      ext t; congr 1; congr 1; congr 1; ring
    rw [hlin]
    have h1 := (hint_q.symm.comp_add_right b).comp_mul_left (c := a - b)
    simpa [sub_self, div_self (by linarith : a - b ≠ 0)] using h1
  have hint_ker : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
        iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) volume 0 1 := by
    refine hint_aff.continuousOn_mul ?_
    exact ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hgap.1.le).sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hgap.1.le)
  have hint_prod : IntervalIntegrable
      (fun t : ℝ ↦ |1 - 2 * t| ^ ((n : ℝ) - α) *
        |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)|) volume 0 1 :=
    hint_aff.abs.continuousOn_mul
      (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).abs).rpow_const
        fun _ _ ↦ Or.inr hgap.1.le)
  have hstep1 : |∫ t in (0 : ℝ)..1,
      ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
        iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ≤
      ∫ t in (0 : ℝ)..1,
        |1 - 2 * t| ^ ((n : ℝ) - α) * |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one hint_ker.abs hint_prod fun t ht ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (PaperLib.abs_one_sub_rpow_sub_rpow_le hgap.1 hgap.2 ht)
      (abs_nonneg _)
  have hup_eq : (fun t : ℝ ↦ (|1 - 2 * t| ^ ((n : ℝ) - α)) ^ p) =
      fun t ↦ |1 - 2 * t| ^ (p * ((n : ℝ) - α)) := by
    ext t
    rw [← Real.rpow_mul (abs_nonneg _), mul_comm ((n : ℝ) - α) p]
  have hint_up : IntervalIntegrable (fun t : ℝ ↦ (|1 - 2 * t| ^ ((n : ℝ) - α)) ^ p)
      volume 0 1 := by
    rw [hup_eq]
    exact intervalIntegrable_abs_one_sub_two_mul_rpow (by nlinarith [hgap.1])
  have hholder := unit_interval_holder_le hpq
    (fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun t _ ↦ abs_nonneg _) hint_prod hint_up hint_aff_q
  have hup_val : (∫ t in (0 : ℝ)..1, (|1 - 2 * t| ^ ((n : ℝ) - α)) ^ p) ^ (1 / p) =
      1 / (p * ((n : ℝ) - α) + 1) ^ (1 / p) := by
    rw [hup_eq, integral_abs_one_sub_two_mul_rpow (by nlinarith [hgap.1]),
      Real.div_rpow zero_le_one (by nlinarith [hgap.1]), Real.one_rpow]
  have hint_lin_rhs : IntervalIntegrable
      (fun t : ℝ ↦ t * |iteratedDeriv (n + 1) f a| ^ q +
        m * (1 - t) * |iteratedDeriv (n + 1) f (b / m)| ^ q) volume 0 1 :=
    ((continuous_id'.mul continuous_const).add
      ((continuous_const.mul (continuous_const.sub continuous_id')).mul
        continuous_const)).intervalIntegrable 0 1
  have hvq_le : (∫ t in (0 : ℝ)..1, |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ^ q) ≤
      (|iteratedDeriv (n + 1) f a| ^ q +
        m * |iteratedDeriv (n + 1) f (b / m)| ^ q) / 2 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_aff_q hint_lin_rhs
      fun t ht ↦ hmconv.modified_abs_iteratedDeriv_rpow_le hm.1 ha_mem hbm_mem ht
    have hlin_val : (∫ t in (0 : ℝ)..1,
        (t * |iteratedDeriv (n + 1) f a| ^ q +
           m * (1 - t) * |iteratedDeriv (n + 1) f (b / m)| ^ q)) =
        (|iteratedDeriv (n + 1) f a| ^ q +
          m * |iteratedDeriv (n + 1) f (b / m)| ^ q) / 2 := by
      have hi_a : IntervalIntegrable (fun t : ℝ ↦ t * |iteratedDeriv (n + 1) f a| ^ q)
          volume 0 1 := (continuous_id'.mul continuous_const).intervalIntegrable 0 1
      have hi_b : IntervalIntegrable
          (fun t : ℝ ↦ m * (1 - t) * |iteratedDeriv (n + 1) f (b / m)| ^ q) volume 0 1 :=
        ((continuous_const.mul (continuous_const.sub continuous_id')).mul
          continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi_a hi_b]
      have ht_int : (∫ t in (0 : ℝ)..1, t * |iteratedDeriv (n + 1) f a| ^ q) =
          |iteratedDeriv (n + 1) f a| ^ q / 2 := by
        rw [intervalIntegral.integral_mul_const]
        have h1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
          have heq_id : (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 := by ext t; rw [pow_one]
          rw [heq_id, integral_pow 1]
          norm_num
        rw [h1]; ring
      have h1t_int : (∫ t in (0 : ℝ)..1, m * (1 - t) * |iteratedDeriv (n + 1) f (b / m)| ^ q) =
          m * |iteratedDeriv (n + 1) f (b / m)| ^ q / 2 := by
        have hrew : (fun t : ℝ ↦ m * (1 - t) * |iteratedDeriv (n + 1) f (b / m)| ^ q) =
            fun t ↦ (m * |iteratedDeriv (n + 1) f (b / m)| ^ q) * (1 - t) ^ (1 : ℝ) := by
          ext t; rw [Real.rpow_one]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_one_sub_rpow (by norm_num)]
        ring
      rw [ht_int, h1t_int, add_div]
    exact hmono.trans_eq hlin_val
  have hvq_nn : 0 ≤ ∫ t in (0 : ℝ)..1, |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ^ q :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hvq_rpow_le :
      (∫ t in (0 : ℝ)..1, |iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ^ q) ^ (1 / q) ≤
        ((|iteratedDeriv (n + 1) f a| ^ q +
          m * |iteratedDeriv (n + 1) f (b / m)| ^ q) / 2) ^ (1 / q) :=
    Real.rpow_le_rpow hvq_nn hvq_le (one_div_nonneg.mpr hq_pos.le)
  have hcomb : |∫ t in (0 : ℝ)..1,
      ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
        iteratedDeriv (n + 1) f (t * a + (1 - t) * b)| ≤
      (1 / (p * ((n : ℝ) - α) + 1) ^ (1 / p)) *
        ((|iteratedDeriv (n + 1) f a| ^ q +
          m * |iteratedDeriv (n + 1) f (b / m)| ^ q) / 2) ^ (1 / q) := by
    refine hstep1.trans (hholder.trans ?_)
    rw [hup_val]
    exact mul_le_mul_of_nonneg_left hvq_rpow_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hcomb (half_pos hlen).le
  refine hmul.trans_eq ?_
  have hsum_nn : 0 ≤ |iteratedDeriv (n + 1) f a| ^ q +
      m * |iteratedDeriv (n + 1) f (b / m)| ^ q :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
      (mul_nonneg hm.1.le (Real.rpow_nonneg (abs_nonneg _) q))
  rw [Real.div_rpow hsum_nn two_pos.le, Real.rpow_add two_pos, Real.rpow_one]
  ring

/-- **Repaired Corollary 2 (Hölder Classical Trapezoid Bound)** (`arXiv:2404.14892v1`, Corollary 2,
lines 555–563): specializing `theorem4_caputo_trapezoid_holder` to $\alpha = 0$ ($n = 1$) and
$m = 1$, if $a < b$, $q > 1$, $p = \frac{q}{q - 1}$, $f$ is absolutely continuous on $[a, b]$,
$f'$ is differentiable on $[a, b]$, $f''$ and $|f''|^q$ are interval-integrable on $[a, b]$, and
$|f''|^q$ is convex on $[a, b]$, then
$$\left|\frac{f'(a) + f'(b)}{2} - \frac{f(b) - f(a)}{b - a}\right| \le
  \frac{b - a}{2^{1 + 1/q}} \frac{1}{(p + 1)^{1/p}}
    \left(|f''(a)|^q + |f''(b)|^q\right)^{1/q}.$$ -/
theorem Papers.arxiv_2404_14892.corollary2_repaired_holder
    {a b p q : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hq : 1 < q) (hp : p = q / (q - 1))
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (deriv f) z)
    (hint : IntervalIntegrable (iteratedDeriv 2 f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv 2 f z| ^ q) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv 2 f z| ^ q)) :
    |(deriv f a + deriv f b) / 2 - (f b - f a) / (b - a)| ≤
      (b - a) / (2 : ℝ) ^ (1 + 1 / q) * (1 / (p + 1) ^ (1 / p)) *
        (|iteratedDeriv 2 f a| ^ q + |iteratedDeriv 2 f b| ^ q) ^ (1 / q) := by
  have hmconv : MConvexOn 1 (Icc a b)
      (fun z ↦ |iteratedDeriv (caputoOrderNat 0 + 1) f z| ^ q) := by
    rw [caputoOrderNat_zero, mConvexOn_one_iff_convexOn]
    exact hconv
  have hdiff' : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat 0) f) z := by
    rw [caputoOrderNat_zero, iteratedDeriv_one]
    exact hdiff
  have hint' : IntervalIntegrable (iteratedDeriv (caputoOrderNat 0 + 1) f) volume a b := by
    rwa [caputoOrderNat_zero]
  have hint_q' : IntervalIntegrable (fun z ↦ |iteratedDeriv (caputoOrderNat 0 + 1) f z| ^ q)
      volume a b := by
    rwa [caputoOrderNat_zero]
  have h := theorem4_caputo_trapezoid_holder (α := 0) (m := 1) (s := Icc a b) hab le_rfl hq hp
    ⟨zero_lt_one, le_rfl⟩ ⟨le_rfl, hab.le⟩ ⟨by simpa using hab.le, by simp⟩
    hdiff' hint' hint_q' hmconv
  dsimp only at h
  rw [caputoOrderNat_zero] at h
  rw [caputoDerivOrder_one_zero_eq_sub hab.le hac,
    caputoDerivRightOrder_one_zero_eq_sub hab.le hac,
    iteratedDeriv_one, div_one, one_mul] at h
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hlhs : (deriv f a + deriv f b) / 2 -
      Real.Gamma (((1 : ℕ) : ℝ) - 0 + 1) / (2 * (b - a) ^ (((1 : ℕ) : ℝ) - 0)) *
        (f b - f a + (-1 : ℝ) ^ 1 * (f a - f b)) =
      (deriv f a + deriv f b) / 2 - (f b - f a) / (b - a) := by
    rw [show ((1 : ℕ) : ℝ) - 0 + 1 = (2 : ℝ) by norm_num, Real.Gamma_two,
      show ((1 : ℕ) : ℝ) - 0 = (1 : ℝ) by norm_num, Real.rpow_one]
    field_simp [hlen]
    ring
  have hrhs : (b - a) / (2 : ℝ) ^ (1 + 1 / q) *
      (1 / (p * (((1 : ℕ) : ℝ) - 0) + 1) ^ (1 / p)) *
      (|iteratedDeriv (1 + 1) f a| ^ q + |iteratedDeriv (1 + 1) f b| ^ q) ^ (1 / q) =
      (b - a) / (2 : ℝ) ^ (1 + 1 / q) * (1 / (p + 1) ^ (1 / p)) *
        (|iteratedDeriv 2 f a| ^ q + |iteratedDeriv 2 f b| ^ q) ^ (1 / q) := by
    norm_num
  rwa [hlhs, hrhs] at h

/-- **Repaired Corollary 2 (Subadditive Relaxation)** (`arXiv:2404.14892v1`, lines 564–586): under
the hypotheses of `corollary2_repaired_holder`, subadditivity of $u \mapsto u^{1/q}$
(`Real.rpow_add_le_add_rpow` for $0 < 1 / q < 1$) together with $(p + 1)^{-1/p} \le 1$ and
$2^{-(1 + 1/q)} \le 1/2$ yields
$$\left|\frac{f'(a) + f'(b)}{2} - \frac{f(b) - f(a)}{b - a}\right| \le
  \frac{b - a}{2} \left(|f''(a)| + |f''(b)|\right).$$ -/
theorem Papers.arxiv_2404_14892.corollary2_repaired_relaxed
    {a b p q : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hq : 1 < q) (hp : p = q / (q - 1))
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (deriv f) z)
    (hint : IntervalIntegrable (iteratedDeriv 2 f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv 2 f z| ^ q) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv 2 f z| ^ q)) :
    |(deriv f a + deriv f b) / 2 - (f b - f a) / (b - a)| ≤
      (b - a) / 2 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) := by
  have hhol := corollary2_repaired_holder hab hq hp hac hdiff hint hint_q hconv
  refine hhol.trans ?_
  have hpq : p.HolderConjugate q := holderConjugate_of_div_sub_one hq hp
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hlen : 0 < b - a := sub_pos.mpr hab
  have h1q_pos : (0 : ℝ) < 1 / q := one_div_pos.mpr hq_pos
  have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + 1 / q) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (1 : ℝ) ≤ 1 + 1 / q)
  have hfac1 : (b - a) / (2 : ℝ) ^ (1 + 1 / q) ≤ (b - a) / 2 :=
    div_le_div_of_nonneg_left hlen.le two_pos h2_ge
  have hp1_ge : (1 : ℝ) ≤ (p + 1) ^ (1 / p) :=
    Real.one_le_rpow (by linarith) (one_div_nonneg.mpr hp_pos.le)
  have hfac2 : 1 / (p + 1) ^ (1 / p) ≤ 1 := (div_le_one (by positivity)).mpr hp1_ge
  have hsub : (|iteratedDeriv 2 f a| ^ q + |iteratedDeriv 2 f b| ^ q) ^ (1 / q) ≤
      |iteratedDeriv 2 f a| + |iteratedDeriv 2 f b| := by
    have h1q_le : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq.le
    have h := Real.rpow_add_le_add_rpow
      (Real.rpow_nonneg (abs_nonneg (iteratedDeriv 2 f a)) q)
      (Real.rpow_nonneg (abs_nonneg (iteratedDeriv 2 f b)) q)
      h1q_pos.le h1q_le
    rwa [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one] at h
  have h12 : (b - a) / (2 : ℝ) ^ (1 + 1 / q) * (1 / (p + 1) ^ (1 / p)) ≤ (b - a) / 2 := by
    calc (b - a) / (2 : ℝ) ^ (1 + 1 / q) * (1 / (p + 1) ^ (1 / p))
        ≤ (b - a) / 2 * 1 := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      _ = (b - a) / 2 := mul_one _
  exact mul_le_mul h12 hsub (by positivity) (by positivity)

/-- **Counterexample to Corollary 2 as literally printed** (`arXiv:2404.14892v1`, lines 557–562 and
582–586): for $f(t) = t + 2$ on $[a, b] = [0, 2]$ with $q = 2, p = 2$, $|f''|^2 \equiv 0$ is convex
on $[0, 2]$ and both literal right-hand sides vanish, whereas the literal left-hand side equals
$9/4 > 0$ for $n = 1$ (and $3/2 > 0$ for $n = 2$). -/
theorem Papers.arxiv_2404_14892.corollary2_literal_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + 2
    let a : ℝ := 0
    let b : ℝ := 2
    let q : ℝ := 2
    let p : ℝ := 2
    a < b ∧ 1 < q ∧ p = q / (q - 1) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv 2 f z| ^ q) ∧
      ¬ (|(f a + f b) / 2 - (f b + (-1 : ℝ) ^ 1 * f a) / (2 * (b - a))| ≤
        (b - a) / (2 : ℝ) ^ (1 + 1 / q) * (1 / (p + 1) ^ (1 / p)) *
          (|iteratedDeriv 2 f a| ^ q + |iteratedDeriv 2 f b| ^ q) ^ (1 / q)) ∧
      ¬ (|(f a + f b) / 2 - (f b + (-1 : ℝ) ^ 1 * f a) / (2 * (b - a))| ≤
        (b - a) / 2 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|)) := by
  dsimp only
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + 2) := contDiff_id.add contDiff_const
  have hder2 : iteratedDeriv 2 (fun t : ℝ ↦ t + 2) = fun _ ↦ 0 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦ s + 2) = fun _ ↦ 1 := by
      ext s
      exact ((hasDerivAt_id s).add_const (2 : ℝ)).deriv
    rw [hd1]; simp
  refine ⟨by norm_num, by norm_num, by norm_num, hcd, ?_, ?_, ?_⟩
  · rw [hder2]
    have h0 : (fun _ : ℝ ↦ |(0 : ℝ)| ^ (2 : ℝ)) = fun _ ↦ 0 := by ext; norm_num
    rw [h0]
    exact convexOn_const (0 : ℝ) (convex_Icc 0 2)
  · rw [hder2]; norm_num
  · rw [hder2]; norm_num

/-- **Remark 1 (Comparison of Corollary 1 and Corollary 2 Upper Bounds)** (`arXiv:2404.14892v1`,
Remark 1, lines 588–591): for $a \le b$, the sharp Corollary 1 bound, the paper's $\frac{b - a}{4}$
Corollary 1 bound, and the $\frac{b - a}{2}$ Corollary 2 bound satisfy
$$\frac{b - a}{8}\left(|f''(a)| + |f''(b)|\right) \le
  \frac{b - a}{4}\left(|f''(a)| + |f''(b)|\right) \le
  \frac{b - a}{2}\left(|f''(a)| + |f''(b)|\right).$$ -/
theorem Papers.arxiv_2404_14892.remark1_corollary1_le_corollary2
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (b - a) / 8 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) ≤
        (b - a) / 4 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) ∧
      (b - a) / 4 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) ≤
        (b - a) / 2 * (|iteratedDeriv 2 f a| + |iteratedDeriv 2 f b|) := by
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsum : 0 ≤ |iteratedDeriv 2 f a| + |iteratedDeriv 2 f b| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact ⟨by nlinarith, by nlinarith⟩

end Theorem4AndCorollary2
