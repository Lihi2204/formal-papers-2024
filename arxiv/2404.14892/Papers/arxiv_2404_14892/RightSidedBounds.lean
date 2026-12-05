module

public import Papers.arxiv_2404_14892.ElementaryBounds
public import Papers.arxiv_2404_14892.TrapezoidBounds

import Mathlib.Analysis.Convex.Mul

/-!
# Right-Sided Caputo Fractional Bounds and Joint Intended-Domain Witness (Section 2, Theorems 5–6)

Formalizes Theorems 5 and 6, Corollaries 3 and 4, their statement
discrepancies and counterexamples, and a joint intended-domain non-vacuity witness simultaneously
inhabiting all main theorems of Section 2 from M. Emin Özdemir, *Some Integral Inequalities via
Caputo and Liouville Fractional Integral Operators for $m$-convex functions*
(`arXiv:2404.14892v1`, lines 593–736):

- **Theorem 5 (`\label{d-2}`, lines 593–630) & Corollary 3 (lines 632–642)**:
  - Lines 602–604 and 616–622 write $f(x)$ and $f(y/m)$ instead of $f^{(n+1)}(x)$ and
    $f^{(n+1)}(y/m)$ when applying $m$-convexity to $f^{(n+1)}(tx + (1-t)y)$, and line 617 writes
    $\int_0^1 (1 - t)^{2(n - \alpha)}\,\mathrm{d}t$ instead of
    $\int_0^1 (1 - t)^{n - \alpha + 1}\,\mathrm{d}t = \frac{1}{n - \alpha + 2}$.
  - `theorem5_repaired_sharp` proves the sharp $(n - \alpha + 2)^{-1}$ bound in both the
    $\mathrm{B}(2, n - \alpha + 1)$ and $\frac{n - \alpha}{n - \alpha + 2}\mathrm{B}(2, n - \alpha)$
    forms; `theorem5_repaired_paper_factor` deduces the $(n - \alpha + 1)^{-1}$ form when
    $f^{(n+1)}(y / m) \ge 0$; and `theorem5_literal_counterexample` refutes `\eqref{d-2}` as
    literally printed using $f(t) = t^2 - 10$.
  - `corollary3_repaired_sharp`, `corollary3_repaired_paper_factor`, and
    `corollary3_literal_counterexample` cover Corollary 3 ($x = a, y = b, m = 1$).
- **Theorem 6 (`\label{d-3}`, lines 645–715) & Corollary 4 (lines 717–735)**:
  - `theorem6_sharp` proves the sharp power-mean / Hölder bound with $\frac{1}{n - \alpha + 2}$ for
    every $\alpha < n$.
  - When $n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor + 1$ ($\alpha \ge 0$), we
    have $n - \alpha \in (0, 1]$, so $\frac{1}{n - \alpha + 2} \le \frac{1}{2(n - \alpha) + 1}$ and
    `theorem6_caputo_right_power_mean` proves `\eqref{d-3}` verbatim. Conversely,
    `theorem6_missing_ceiling_counterexample` proves that omitting the standing ceiling relation
    $n = \lfloor \alpha \rfloor + 1$ makes `\eqref{d-3}` false for $n = 4, \alpha = 1/2, q = 2,
    m = 1$ ($f(t) = t^6 / 720$ on $[0, 1]$).
  - `corollary4_repaired_sharp` and `corollary4_repaired` prove Corollary 4 with the corrected
    terminal basepoint $b^-$ in $({}^C D_{b^-}^{n, \alpha} f)(a)$, while
    `corollary4_unbound_y_counterexample` refutes the unbound $y^-$ misprint at line 722.
- **Joint intended-domain non-vacuity (`joint_nonvacuity_mConvex_caputo_witness`)**:
  - Exhibits the smooth quartic $f(t) = t^4 + t$ on $[a, b] = [1, 2]$ with strict Toader parameter
    $m = 1/2 \in (0, 1)$, fractional order $\alpha = 1/2 \notin \mathbb{N}_{>0}$, ceiling
    $n = \lfloor \alpha \rfloor + 1 = 1$, interior point $x = 3/2 \in (1, 2)$, and conjugate
    exponents $q = 2, p = 2$, simultaneously satisfying all hypotheses and conclusions of
    Theorems 1–6.

## Main declarations

- `Papers.arxiv_2404_14892.theorem5_repaired_sharp`,
  `Papers.arxiv_2404_14892.theorem5_repaired_paper_factor`,
  `Papers.arxiv_2404_14892.theorem5_literal_counterexample`
- `Papers.arxiv_2404_14892.corollary3_repaired_sharp`,
  `Papers.arxiv_2404_14892.corollary3_repaired_paper_factor`,
  `Papers.arxiv_2404_14892.corollary3_literal_counterexample`
- `Papers.arxiv_2404_14892.theorem6_sharp`,
  `Papers.arxiv_2404_14892.theorem6_caputo_right_power_mean`,
  `Papers.arxiv_2404_14892.theorem6_missing_ceiling_counterexample`
- `Papers.arxiv_2404_14892.corollary4_repaired_sharp`,
  `Papers.arxiv_2404_14892.corollary4_repaired`,
  `Papers.arxiv_2404_14892.corollary4_unbound_y_counterexample`
- `Papers.arxiv_2404_14892.joint_nonvacuity_mConvex_caputo_witness`

## Source correspondence

- `main.tex` (`arXiv:2404.14892v1`), Section 2:
  - Theorem 5, Eq. `\label{d-2}` (lines 593–630): `theorem5_repaired_sharp`,
    `theorem5_repaired_paper_factor`, `theorem5_literal_counterexample`.
  - Corollary 3 (lines 632–642): `corollary3_repaired_sharp`, `corollary3_repaired_paper_factor`,
    `corollary3_literal_counterexample`.
  - Theorem 6, Eq. `\label{d-3}` (lines 645–715): `theorem6_sharp`,
    `theorem6_caputo_right_power_mean`, `theorem6_missing_ceiling_counterexample`.
  - Corollary 4 (lines 717–735): `corollary4_repaired_sharp`, `corollary4_repaired`,
    `corollary4_unbound_y_counterexample`.

## Formalization Notes

- Theorem 5 (`\label{d-2}`, lines 602–604) and Corollary 3 (lines 638–640): $f$ is printed in place
  of $f^{(n+1)}$ on the right-hand side and $(1 - t)(1 - t)^{n - \alpha}$ is written as
  $(1 - t)^{2(n - \alpha)}$ then integrated to $(n - \alpha + 1)^{-1}$ instead of
  $(n - \alpha + 2)^{-1}$; refuted by `theorem5_literal_counterexample` and
  `corollary3_literal_counterexample`, and repaired in `theorem5_repaired_sharp`,
  `theorem5_repaired_paper_factor`, `corollary3_repaired_sharp`, and
  `corollary3_repaired_paper_factor`.
- Theorem 6 (`\label{d-3}`, lines 645–667): `\eqref{d-3}` holds verbatim under the standing ceiling
  relation $n = \lfloor \alpha \rfloor + 1$ (`theorem6_caputo_right_power_mean`), whereas omitting
  $n = \lfloor \alpha \rfloor + 1$ allows $n - \alpha > 1$ for which `\eqref{d-3}` fails
  (`theorem6_missing_ceiling_counterexample`); `theorem6_sharp` gives the sharp
  $(n - \alpha + 2)^{-1}$ bound for all $\alpha < n$.
- Corollary 4 (line 722): $C_{D_{y^-}^\alpha} f(a)$ is printed with unbound $y^-$ instead of
  $C_{D_{b^-}^\alpha} f(a)$; refuted by `corollary4_unbound_y_counterexample` and repaired in
  `corollary4_repaired_sharp` and `corollary4_repaired`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open Papers.arxiv_2404_14892

/-! ### 1. Theorem 5 and Corollary 3 -/

section Theorem5AndCorollary3

/-- **Repaired Theorem 5 (Sharp Right-Sided Caputo Bound)** (`arXiv:2404.14892v1`, Theorem 5,
lines 593–630): let $a \le x < y \le b$, $\alpha < n$, and $m \in (0, 1]$. Suppose
$f^{(n)}$ is differentiable on $[a, b]$, $f^{(n+1)}$ is interval-integrable on $[a, b]$, and
$f^{(n+1)}$ is $m$-convex on $s \subseteq \mathbb{R}$ with $x \in s$ and $y / m \in s$. Then
$$\frac{f^{(n)}(y)}{y - x} -
    \frac{(-1)^n \Gamma(n - \alpha + 1)}{(y - x)^{n - \alpha + 1}} ({}^C D_{y^-}^{n, \alpha} f)(x)
  \le f^{(n+1)}(x) \frac{n - \alpha}{n - \alpha + 2} \mathrm{B}(2, n - \alpha) +
    m f^{(n+1)}\!\left(\frac{y}{m}\right) \frac{1}{n - \alpha + 2},$$
and $\frac{n - \alpha}{n - \alpha + 2} \mathrm{B}(2, n - \alpha) = \mathrm{B}(2, n - \alpha + 1) =
\frac{1}{(n - \alpha + 1)(n - \alpha + 2)}$. -/
theorem Papers.arxiv_2404_14892.theorem5_repaired_sharp
    {n : ℕ} {α a b x y m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hα : α < (n : ℝ)) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hx_mem : x ∈ s) (hym_mem : y / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b)
    (hmconv : MConvexOn m s (iteratedDeriv (n + 1) f)) :
    iteratedDeriv n f y / (y - x) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α y f x ≤
      iteratedDeriv (n + 1) f x *
          (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
        m * iteratedDeriv (n + 1) f (y / m) * (1 / ((n : ℝ) - α + 2)) := by
  set γ : ℝ := (n : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα
  rw [lemma2_caputo_right_identity hax hxy hyb hα hdiff hint]
  have hint_xy : IntervalIntegrable (iteratedDeriv (n + 1) f) volume x y :=
    hint.mono_set (by
      rw [uIcc_of_le hxy.le, uIcc_of_le (hax.trans (hxy.le.trans hyb))]
      exact Icc_subset_Icc hax hyb)
  have hint_aff : IntervalIntegrable
      (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) =
        fun t ↦ iteratedDeriv (n + 1) f ((x - y) * t + y) := by
      ext t; congr 1; ring
    rw [hlin]
    have h1 := (hint_xy.symm.comp_add_right y).comp_mul_left (c := x - y)
    simpa [sub_self, div_self (by linarith : x - y ≠ 0)] using h1
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) volume 0 1 :=
    hint_aff.continuousOn_mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le)
  have hint_r1 : IntervalIntegrable
      (fun t : ℝ ↦ iteratedDeriv (n + 1) f x * (t * (1 - t) ^ γ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul
      (continuousOn_id.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le))
  have hint_r2 : IntervalIntegrable
      (fun t : ℝ ↦ (m * iteratedDeriv (n + 1) f (y / m)) * (1 - t) ^ (γ + 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith))
  have hmono : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) ≤
      ∫ t in (0 : ℝ)..1,
        (iteratedDeriv (n + 1) f x * (t * (1 - t) ^ γ) +
          (m * iteratedDeriv (n + 1) f (y / m)) * (1 - t) ^ (γ + 1)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
      (hint_r1.add hint_r2) fun t ht ↦ ?_
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hm_pt := hmconv.modified_apply_le hm.1 hx_mem hym_mem ht
    have hprod := mul_le_mul_of_nonneg_left hm_pt (Real.rpow_nonneg h1t γ)
    calc (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)
        ≤ (1 - t) ^ γ *
            (t * iteratedDeriv (n + 1) f x + m * (1 - t) * iteratedDeriv (n + 1) f (y / m)) := hprod
      _ = iteratedDeriv (n + 1) f x * (t * (1 - t) ^ γ) +
            (m * iteratedDeriv (n + 1) f (y / m)) * ((1 - t) ^ γ * (1 - t) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = iteratedDeriv (n + 1) f x * (t * (1 - t) ^ γ) +
            (m * iteratedDeriv (n + 1) f (y / m)) * (1 - t) ^ (γ + 1) := by
          rw [← Real.rpow_add' h1t (by linarith)]
  rw [intervalIntegral.integral_add hint_r1 hint_r2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    (integral_mul_one_sub_rpow (by linarith : -1 < γ)).1,
    beta_two_add_one_right hγ,
    integral_one_sub_rpow (by linarith : -1 < γ + 1)] at hmono
  simpa [γ, add_assoc, one_add_one_eq_two] using hmono

/-- **Repaired Theorem 5 (Paper's $(n - \alpha + 1)^{-1}$ Factor under Nonnegativity)**: if in
addition $f^{(n+1)}(y / m) \ge 0$, then since $(n - \alpha + 2)^{-1} \le (n - \alpha + 1)^{-1}$,
the bound with $(n - \alpha + 1)^{-1}$ on the second term (replacing $f$ by $f^{(n+1)}$ in
`\eqref{d-2}`) also holds. -/
theorem Papers.arxiv_2404_14892.theorem5_repaired_paper_factor
    {n : ℕ} {α a b x y m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hα : α < (n : ℝ)) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hx_mem : x ∈ s) (hym_mem : y / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b)
    (hmconv : MConvexOn m s (iteratedDeriv (n + 1) f))
    (hnn : 0 ≤ iteratedDeriv (n + 1) f (y / m)) :
    iteratedDeriv n f y / (y - x) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α y f x ≤
      iteratedDeriv (n + 1) f x *
          (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
        m * iteratedDeriv (n + 1) f (y / m) * (1 / ((n : ℝ) - α + 1)) := by
  refine (theorem5_repaired_sharp hax hxy hyb hα hm hx_mem hym_mem hdiff hint hmconv).trans ?_
  have hγ : 0 < (n : ℝ) - α := sub_pos.mpr hα
  have hdiv : 1 / ((n : ℝ) - α + 2) ≤ 1 / ((n : ℝ) - α + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hmul : m * iteratedDeriv (n + 1) f (y / m) * (1 / ((n : ℝ) - α + 2)) ≤
      m * iteratedDeriv (n + 1) f (y / m) * (1 / ((n : ℝ) - α + 1)) :=
    mul_le_mul_of_nonneg_left hdiv (mul_nonneg hm.1.le hnn)
  linarith

/-- **Counterexample to Theorem 5 as literally printed** (`arXiv:2404.14892v1`, Eq. `\label{d-2}`,
lines 600–604): take $f(t) = t^2 - 10$ on $[a, b] = [0, 1]$ with $x = 0, y = 1, \alpha = 1/2,
n = \lfloor \alpha \rfloor + 1 = 1$, and $m = 1$. Every hypothesis of Theorem 5 holds ($f^{(2)}(t) =
2$ is constant and hence $1$-convex on $[0, 1]$), and the left-hand side of `\eqref{d-2}` equals
$\int_0^1 (1 - t)^{1/2} \cdot 2\,\mathrm{d}t = 4/3 > 0$, whereas the literal right-hand side using
$f(0) = -10 < 0$ and $f(1) = -9 < 0$ is strictly negative. -/
theorem Papers.arxiv_2404_14892.theorem5_literal_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 10
    let α : ℝ := 1 / 2
    let n : ℕ := caputoOrderNat α
    let a : ℝ := 0
    let b : ℝ := 1
    let x : ℝ := 0
    let y : ℝ := 1
    let m : ℝ := 1
    a ≤ x ∧ x < y ∧ y ≤ b ∧ 0 < α ∧ (∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ)) ∧ m ∈ Ioc (0 : ℝ) 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      MConvexOn m (Icc x y) (iteratedDeriv (n + 1) f) ∧
      ¬ (iteratedDeriv n f y / (y - x) -
          (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
            caputoDerivRightOrder n α y f x ≤
        f x * (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
          m * f (y / m) * (1 / ((n : ℝ) - α + 1))) := by
  dsimp only
  have hn : caputoOrderNat (1 / 2 : ℝ) = 1 := by
    rw [caputoOrderNat_def]
    have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    omega
  rw [hn]
  have hnot_int : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t ^ 2 - 10) :=
    (contDiff_id.pow 2).sub contDiff_const
  have hder1 : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2 - 10) = fun t ↦ 2 * t := by
    ext t
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 10) (2 * t ^ 1 - 0) t :=
      (hasDerivAt_pow 2 t).sub (hasDerivAt_const t (10 : ℝ))
    rw [hd.deriv]; ring
  have hder2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 - 10) = fun _ ↦ 2 := by
    ext t
    rw [iteratedDeriv_succ, hder1]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    rw [hd.deriv]; ring
  have hmconv : MConvexOn 1 (Icc 0 1) (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 - 10)) := by
    rw [hder2, mConvexOn_one_iff_convexOn]
    exact convexOn_const 2 (convex_Icc 0 1)
  refine ⟨le_rfl, zero_lt_one, le_rfl, by norm_num, hnot_int, ⟨zero_lt_one, le_rfl⟩, hcd,
    hmconv, ?_⟩
  have hdiff1 : ∀ z ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2 - 10)) z := fun z _ ↦ by
    rw [hder1]; exact (differentiableAt_id.const_mul 2)
  have hint2 : IntervalIntegrable (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 - 10)) volume 0 1 := by
    rw [hder2]; exact continuous_const.intervalIntegrable 0 1
  rw [lemma2_caputo_right_identity le_rfl zero_lt_one le_rfl (by norm_num) hdiff1 hint2, hder2]
  have hlhs : (∫ t in (0 : ℝ)..1, (1 - t) ^ (((1 : ℕ) : ℝ) - 1 / 2) * (2 : ℝ)) = 4 / 3 := by
    rw [intervalIntegral.integral_mul_const, show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      integral_one_sub_rpow (by norm_num)]
    norm_num
  rw [hlhs]
  have hb_pos : 0 < beta 2 (((1 : ℕ) : ℝ) - 1 / 2) :=
    ProbabilityTheory.beta_pos two_pos (by norm_num)
  intro hle
  have hrhs_neg : ((0 : ℝ) ^ 2 - 10) *
        ((((1 : ℕ) : ℝ) - 1 / 2) / (((1 : ℕ) : ℝ) - 1 / 2 + 2) *
          beta 2 (((1 : ℕ) : ℝ) - 1 / 2)) +
      1 * ((1 / 1 : ℝ) ^ 2 - 10) * (1 / (((1 : ℕ) : ℝ) - 1 / 2 + 1)) < 0 := by
    norm_num at hb_pos ⊢
    linarith
  linarith

/-- **Repaired Corollary 3 (Sharp Form)** (`arXiv:2404.14892v1`, Corollary 3, lines 632–642):
specializing `theorem5_repaired_sharp` to $x = a, y = b, m = 1$, if $a < b$, $\alpha < n$,
$f^{(n)}$ is differentiable on $[a, b]$, $f^{(n+1)}$ is interval-integrable on $[a, b]$, and
$f^{(n+1)}$ is convex on $[a, b]$, then
$$\frac{f^{(n)}(b)}{b - a} -
    \frac{(-1)^n \Gamma(n - \alpha + 1)}{(b - a)^{n - \alpha + 1}} ({}^C D_{b^-}^{n, \alpha} f)(a)
  \le f^{(n+1)}(a) \frac{n - \alpha}{n - \alpha + 2} \mathrm{B}(2, n - \alpha) +
    f^{(n+1)}(b) \frac{1}{n - \alpha + 2}.$$ -/
theorem Papers.arxiv_2404_14892.corollary3_repaired_sharp
    {n : ℕ} {α a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : α < (n : ℝ))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv (n + 1) f)) :
    iteratedDeriv n f b / (b - a) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α b f a ≤
      iteratedDeriv (n + 1) f a *
          (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
        iteratedDeriv (n + 1) f b * (1 / ((n : ℝ) - α + 2)) := by
  have hmconv : MConvexOn 1 (Icc a b) (iteratedDeriv (n + 1) f) :=
    mConvexOn_one_iff_convexOn.mpr hconv
  have h := theorem5_repaired_sharp (s := Icc a b) le_rfl hab le_rfl hα ⟨zero_lt_one, le_rfl⟩
    ⟨le_rfl, hab.le⟩ ⟨by simpa using hab.le, by simp⟩ hdiff hint hmconv
  simpa only [one_mul, div_one] using h

/-- **Repaired Corollary 3 (Paper's $(n - \alpha + 1)^{-1}$ Factor under Nonnegativity)**: when
$f^{(n+1)}(b) \ge 0$, the looser $(n - \alpha + 1)^{-1}$ factor on the second term also holds. -/
theorem Papers.arxiv_2404_14892.corollary3_repaired_paper_factor
    {n : ℕ} {α a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : α < (n : ℝ))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv (n + 1) f))
    (hnn : 0 ≤ iteratedDeriv (n + 1) f b) :
    iteratedDeriv n f b / (b - a) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α b f a ≤
      iteratedDeriv (n + 1) f a *
          (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
        iteratedDeriv (n + 1) f b * (1 / ((n : ℝ) - α + 1)) := by
  have hmconv : MConvexOn 1 (Icc a b) (iteratedDeriv (n + 1) f) :=
    mConvexOn_one_iff_convexOn.mpr hconv
  have h := theorem5_repaired_paper_factor (s := Icc a b) le_rfl hab le_rfl hα
    ⟨zero_lt_one, le_rfl⟩ ⟨le_rfl, hab.le⟩ ⟨by simpa using hab.le, by simp⟩ hdiff hint hmconv
    (by simpa only [div_one] using hnn)
  simpa only [one_mul, div_one] using h

/-- **Counterexample to Corollary 3 as literally printed** (`arXiv:2404.14892v1`, lines 635–641):
specializing `theorem5_literal_counterexample` to $[a, b] = [0, 1]$, $f(t) = t^2 - 10$, $\alpha =
1/2$, $n = 1$ refutes Corollary 3 with $f(a), f(b)$ in place of $f^{(n+1)}(a), f^{(n+1)}(b)$. -/
theorem Papers.arxiv_2404_14892.corollary3_literal_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 10
    let α : ℝ := 1 / 2
    let n : ℕ := caputoOrderNat α
    let a : ℝ := 0
    let b : ℝ := 1
    a < b ∧ 0 < α ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ConvexOn ℝ (Icc a b) (iteratedDeriv (n + 1) f) ∧
      ¬ (iteratedDeriv n f b / (b - a) -
          (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
            caputoDerivRightOrder n α b f a ≤
        f a * (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
          f b * (1 / ((n : ℝ) - α + 1))) := by
  dsimp only
  obtain ⟨_, h01, _, hα, _, _, hcd, hmconv, hnot⟩ := theorem5_literal_counterexample
  rw [mConvexOn_one_iff_convexOn] at hmconv
  refine ⟨h01, hα, hcd, hmconv, ?_⟩
  simpa only [one_mul, div_one] using hnot

end Theorem5AndCorollary3

/-! ### 2. Theorem 6 and Corollary 4 -/

section Theorem6AndCorollary4

/-- **Sharp Theorem 6 (for Arbitrary $\alpha < n$)** (`arXiv:2404.14892v1`, Theorem 6, lines
645–715): let $a \le x < y \le b$, $\alpha < n$, $q > 1$, $p = \frac{q}{q - 1}$, and
$m \in (0, 1]$. Suppose $f^{(n)}$ is differentiable on $[a, b]$, $f^{(n+1)}$ and $|f^{(n+1)}|^q$
are interval-integrable on $[a, b]$, and $z \mapsto |f^{(n+1)}(z)|^q$ is $m$-convex on
$s \subseteq \mathbb{R}$ with $x \in s$ and $y / m \in s$. Splitting the weight
$(1 - t)^{n - \alpha} = (1 - t)^{(n - \alpha)/p} (1 - t)^{(n - \alpha)/q}$ and applying Hölder's
inequality yields the sharp bound
$$\left|\frac{f^{(n)}(y)}{y - x} -
    \frac{(-1)^n \Gamma(n - \alpha + 1)}{(y - x)^{n - \alpha + 1}}
      ({}^C D_{y^-}^{n, \alpha} f)(x)\right|$$
$$\le \frac{1}{(n - \alpha + 1)^{1/p}}
    \left(|f^{(n+1)}(x)|^q \mathrm{B}(2, n - \alpha + 1) +
      m \left|f^{(n+1)}\!\left(\frac{y}{m}\right)\right|^q \frac{1}{n - \alpha + 2}\right)^{1/q}.$$
-/
theorem Papers.arxiv_2404_14892.theorem6_sharp
    {n : ℕ} {α a b x y p q m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hα : α < (n : ℝ))
    (hq : 1 < q) (hp : p = q / (q - 1)) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hx_mem : x ∈ s) (hym_mem : y / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) volume a b)
    (hmconv : MConvexOn m s (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q)) :
    |iteratedDeriv n f y / (y - x) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α y f x| ≤
      (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
        (|iteratedDeriv (n + 1) f x| ^ q * beta 2 ((n : ℝ) - α + 1) +
          m * |iteratedDeriv (n + 1) f (y / m)| ^ q *
            (1 / ((n : ℝ) - α + 2))) ^ (1 / q) := by
  set γ : ℝ := (n : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα
  have hpq : p.HolderConjugate q := holderConjugate_of_div_sub_one hq hp
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  rw [lemma2_caputo_right_identity hax hxy hyb hα hdiff hint]
  have hint_xy : IntervalIntegrable (iteratedDeriv (n + 1) f) volume x y :=
    hint.mono_set (by
      rw [uIcc_of_le hxy.le, uIcc_of_le (hax.trans (hxy.le.trans hyb))]
      exact Icc_subset_Icc hax hyb)
  have hint_xy_q : IntervalIntegrable (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) volume x y :=
    hint_q.mono_set (by
      rw [uIcc_of_le hxy.le, uIcc_of_le (hax.trans (hxy.le.trans hyb))]
      exact Icc_subset_Icc hax hyb)
  have hint_aff : IntervalIntegrable
      (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) =
        fun t ↦ iteratedDeriv (n + 1) f ((x - y) * t + y) := by
      ext t; congr 1; ring
    rw [hlin]
    have h1 := (hint_xy.symm.comp_add_right y).comp_mul_left (c := x - y)
    simpa [sub_self, div_self (by linarith : x - y ≠ 0)] using h1
  have hint_aff_q : IntervalIntegrable
      (fun t : ℝ ↦ |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q) =
        fun t ↦ |iteratedDeriv (n + 1) f ((x - y) * t + y)| ^ q := by
      ext t; congr 1; congr 1; congr 1; ring
    rw [hlin]
    have h1 := (hint_xy_q.symm.comp_add_right y).comp_mul_left (c := x - y)
    simpa [sub_self, div_self (by linarith : x - y ≠ 0)] using h1
  let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (γ / p)
  let v : ℝ → ℝ := fun t ↦ (1 - t) ^ (γ / q) * |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)|
  have huv_eq : EqOn (fun t : ℝ ↦ |(1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)|)
      (fun t ↦ u t * v t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp [u, v]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hexp : γ / p + γ / q = γ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hpq.inv_add_inv_eq_one, mul_one]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t γ), ← mul_assoc,
      ← Real.rpow_add' h1t (by rw [hexp]; exact hγ.ne'), hexp]
  have huv_int : IntervalIntegrable (fun t ↦ u t * v t) volume 0 1 := by
    have hbase : IntervalIntegrable
        (fun t : ℝ ↦ |(1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)|) volume 0 1 :=
      (hint_aff.continuousOn_mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le)).abs
    exact hbase.congr fun t ht ↦ huv_eq (uIoc_subset_uIcc ht)
  have hup_eq : EqOn (fun t ↦ u t ^ p) (fun t ↦ (1 - t) ^ γ) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp [u]
    rw [← Real.rpow_mul (sub_nonneg.mpr ht.2), div_mul_cancel₀ γ hp_pos.ne']
  have hvq_eq : EqOn (fun t ↦ v t ^ q)
      (fun t ↦ (1 - t) ^ γ * |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp [v]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [Real.mul_rpow (Real.rpow_nonneg h1t _) (abs_nonneg _),
      ← Real.rpow_mul h1t, div_mul_cancel₀ γ hq_pos.ne']
  have hup_int : IntervalIntegrable (fun t ↦ u t ^ p) volume 0 1 := by
    have hbase : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ γ) volume 0 1 :=
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr hγ.le).intervalIntegrable
    exact hbase.congr fun t ht ↦ (hup_eq (uIoc_subset_uIcc ht)).symm
  have hvq_base_int : IntervalIntegrable
      (fun t ↦ (1 - t) ^ γ * |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q) volume 0 1 :=
    hint_aff_q.continuousOn_mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le)
  have hvq_int : IntervalIntegrable (fun t ↦ v t ^ q) volume 0 1 :=
    hvq_base_int.congr fun t ht ↦ (hvq_eq (uIoc_subset_uIcc ht)).symm
  have hstep1 : |∫ t in (0 : ℝ)..1,
      (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ≤
      ∫ t in (0 : ℝ)..1, u t * v t := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_eq ?_
    exact intervalIntegral.integral_congr huv_eq
  have hholder := unit_interval_holder_le hpq
    (fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) (abs_nonneg _))
    huv_int hup_int hvq_int
  have hup_val : (∫ t in (0 : ℝ)..1, u t ^ p) ^ (1 / p) = 1 / (γ + 1) ^ (1 / p) := by
    rw [intervalIntegral.integral_congr hup_eq, integral_one_sub_rpow (by linarith),
      Real.div_rpow zero_le_one (by linarith), Real.one_rpow]
  have hint_r1 : IntervalIntegrable
      (fun t : ℝ ↦ |iteratedDeriv (n + 1) f x| ^ q * (t * (1 - t) ^ γ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul
      (continuousOn_id.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le))
  have hint_r2 : IntervalIntegrable
      (fun t : ℝ ↦ (m * |iteratedDeriv (n + 1) f (y / m)| ^ q) * (1 - t) ^ (γ + 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith))
  have hvq_le : (∫ t in (0 : ℝ)..1, v t ^ q) ≤
      |iteratedDeriv (n + 1) f x| ^ q * beta 2 (γ + 1) +
        m * |iteratedDeriv (n + 1) f (y / m)| ^ q * (1 / (γ + 2)) := by
    rw [intervalIntegral.integral_congr hvq_eq]
    have hmono : (∫ t in (0 : ℝ)..1,
        (1 - t) ^ γ * |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q) ≤
        ∫ t in (0 : ℝ)..1,
          (|iteratedDeriv (n + 1) f x| ^ q * (t * (1 - t) ^ γ) +
            (m * |iteratedDeriv (n + 1) f (y / m)| ^ q) * (1 - t) ^ (γ + 1)) := by
      refine intervalIntegral.integral_mono_on zero_le_one hvq_base_int
        (hint_r1.add hint_r2) fun t ht ↦ ?_
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hm_pt := hmconv.modified_abs_iteratedDeriv_rpow_le hm.1 hx_mem hym_mem ht
      have hprod := mul_le_mul_of_nonneg_left hm_pt (Real.rpow_nonneg h1t γ)
      calc (1 - t) ^ γ * |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q
          ≤ (1 - t) ^ γ *
              (t * |iteratedDeriv (n + 1) f x| ^ q +
                m * (1 - t) * |iteratedDeriv (n + 1) f (y / m)| ^ q) := hprod
        _ = |iteratedDeriv (n + 1) f x| ^ q * (t * (1 - t) ^ γ) +
              (m * |iteratedDeriv (n + 1) f (y / m)| ^ q) *
                ((1 - t) ^ γ * (1 - t) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = |iteratedDeriv (n + 1) f x| ^ q * (t * (1 - t) ^ γ) +
              (m * |iteratedDeriv (n + 1) f (y / m)| ^ q) * (1 - t) ^ (γ + 1) := by
            rw [← Real.rpow_add' h1t (by linarith)]
    rw [intervalIntegral.integral_add hint_r1 hint_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (integral_mul_one_sub_rpow (by linarith : -1 < γ)).1,
      integral_one_sub_rpow (by linarith : -1 < γ + 1)] at hmono
    simpa only [add_assoc, one_add_one_eq_two] using hmono
  have hvq_nn : 0 ≤ ∫ t in (0 : ℝ)..1, v t ^ q :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) (abs_nonneg _)) q
  have hvq_rpow_le := Real.rpow_le_rpow hvq_nn hvq_le (one_div_nonneg.mpr hq_pos.le)
  refine hstep1.trans (hholder.trans ?_)
  rw [hup_val]
  exact mul_le_mul_of_nonneg_left hvq_rpow_le (by positivity)

/-- **Theorem 6 (Caputo Power-Mean Bound with Standing Ceiling $n = \lfloor \alpha \rfloor + 1$)**
(`arXiv:2404.14892v1`, Theorem 6, lines 645–667): when $\alpha \ge 0$ and
$n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor + 1$, we have $n - \alpha \in (0, 1]$,
so $2(n - \alpha) + 1 \le n - \alpha + 2$, hence $\frac{1}{n - \alpha + 2} \le
\frac{1}{2(n - \alpha) + 1}$, and the paper's displayed inequality `\eqref{d-3}` holds verbatim. -/
theorem Papers.arxiv_2404_14892.theorem6_caputo_right_power_mean
    {α a b x y p q m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hα : 0 ≤ α)
    (hq : 1 < q) (hp : p = q / (q - 1)) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hx_mem : x ∈ s) (hym_mem : y / m ∈ s)
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat α) f) z)
    (hint : IntervalIntegrable (iteratedDeriv (caputoOrderNat α + 1) f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q)
      volume a b)
    (hmconv : MConvexOn m s (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q)) :
    let n := caputoOrderNat α
    |iteratedDeriv n f y / (y - x) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α y f x| ≤
      (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
        (|iteratedDeriv (n + 1) f x| ^ q * beta 2 ((n : ℝ) - α + 1) +
          m * |iteratedDeriv (n + 1) f (y / m)| ^ q *
            (1 / (2 * ((n : ℝ) - α) + 1))) ^ (1 / q) := by
  intro n
  have hgap : (n : ℝ) - α ∈ Ioc (0 : ℝ) 1 := caputoOrderNat_sub_mem_Ioc hα
  have hsharp := theorem6_sharp hax hxy hyb (lt_caputoOrderNat α) hq hp hm
    hx_mem hym_mem hdiff hint hint_q hmconv
  refine hsharp.trans ?_
  have hp_pos : 0 < p := (holderConjugate_of_div_sub_one hq hp).pos
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hdiv_le : 1 / ((n : ℝ) - α + 2) ≤ 1 / (2 * ((n : ℝ) - α) + 1) :=
    one_div_le_one_div_of_le (by linarith [hgap.1]) (by linarith [hgap.2])
  have hinner_nn : 0 ≤ |iteratedDeriv (n + 1) f x| ^ q * beta 2 ((n : ℝ) - α + 1) +
      m * |iteratedDeriv (n + 1) f (y / m)| ^ q * (1 / ((n : ℝ) - α + 2)) := by
    have hb_pos : 0 < beta 2 ((n : ℝ) - α + 1) :=
      ProbabilityTheory.beta_pos two_pos (by linarith [hgap.1])
    have hd_pos : 0 < (n : ℝ) - α + 2 := by linarith [hgap.1]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q) hb_pos.le)
      (mul_nonneg (mul_nonneg hm.1.le (Real.rpow_nonneg (abs_nonneg _) q))
        (one_div_nonneg.mpr hd_pos.le))
  have hinner_le :
      |iteratedDeriv (n + 1) f x| ^ q * beta 2 ((n : ℝ) - α + 1) +
        m * |iteratedDeriv (n + 1) f (y / m)| ^ q * (1 / ((n : ℝ) - α + 2)) ≤
      |iteratedDeriv (n + 1) f x| ^ q * beta 2 ((n : ℝ) - α + 1) +
        m * |iteratedDeriv (n + 1) f (y / m)| ^ q * (1 / (2 * ((n : ℝ) - α) + 1)) := by
    have hm_nn : 0 ≤ m * |iteratedDeriv (n + 1) f (y / m)| ^ q :=
      mul_nonneg hm.1.le (Real.rpow_nonneg (abs_nonneg _) q)
    linarith [mul_le_mul_of_nonneg_left hdiv_le hm_nn]
  have hpref_nn : 0 ≤ 1 / ((n : ℝ) - α + 1) ^ (1 / p) :=
    one_div_nonneg.mpr (Real.rpow_nonneg (by linarith [hgap.1]) _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hinner_nn hinner_le (one_div_nonneg.mpr hq_pos.le)) hpref_nn

/-- **Sharpness of $n = \lfloor \alpha \rfloor + 1$ in Theorem 6**: if
$n = \lfloor \alpha \rfloor + 1$ is omitted so that $n - \alpha > 1$ is allowed (as literally
printed in Theorem 6, lines 645–650), then `\eqref{d-3}` can fail. Specifically, take $n = 4$,
$\alpha = 1/2$ ($n - \alpha = 7/2 > 1$), $q = 2, p = 2, m = 1$, $[a, b] = [x, y] = [0, 1]$, and
$f(t) = t^6 / 720$ (so $f^{(5)}(t) = t$ and $|f^{(5)}(t)|^2 = t^2$, which is convex on $[0, 1]$).
Then the left-hand side of `\eqref{d-3}` equals $\int_0^1 (1 - t)^{9/2}\,\mathrm{d}t = 2/11$,
whereas the right-hand side of `\eqref{d-3}` equals $(9/2)^{-1/2} \cdot 8^{-1/2} = 1/6 < 2/11$. -/
theorem Papers.arxiv_2404_14892.theorem6_missing_ceiling_counterexample :
    ∃ (n : ℕ) (α a b x y p q m : ℝ) (f : ℝ → ℝ),
      0 < α ∧ α < (n : ℝ) ∧ a ≤ x ∧ x < y ∧ y ≤ b ∧
      1 < q ∧ p = q / (q - 1) ∧ m ∈ Ioc (0 : ℝ) 1 ∧
      (∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z) ∧
      IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b ∧
      IntervalIntegrable (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) volume a b ∧
      MConvexOn m (Icc x y) (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) ∧
      ¬ (|iteratedDeriv n f y / (y - x) -
            (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
              caputoDerivRightOrder n α y f x| ≤
          (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
            (|iteratedDeriv (n + 1) f x| ^ q * beta 2 ((n : ℝ) - α + 1) +
              m * |iteratedDeriv (n + 1) f (y / m)| ^ q *
                (1 / (2 * ((n : ℝ) - α) + 1))) ^ (1 / q)) := by
  have hder5 : iteratedDeriv 5 (fun t : ℝ ↦ t ^ 6 / 720) = id := by
    ext t
    have hdiv : (fun s : ℝ ↦ s ^ 6 / 720) = (720 : ℝ)⁻¹ • fun s : ℝ ↦ s ^ 6 := by
      ext s; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hdiv, iteratedDeriv_const_smul_field, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]; ring
  have hdiff4 : ∀ z ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv 4 (fun t : ℝ ↦ t ^ 6 / 720)) z := fun z _ ↦ by
    have hcd : ContDiff ℝ (1 + 4 : ℕ) (fun t : ℝ ↦ t ^ 6 / 720) :=
      ((contDiff_id.pow 6).div_const 720)
    rw [iteratedDeriv_eq_iterate]
    exact (hcd.iterate_deriv' 1 4).differentiable one_ne_zero z
  have hint5 : IntervalIntegrable (iteratedDeriv 5 (fun t : ℝ ↦ t ^ 6 / 720)) volume 0 1 := by
    rw [hder5]; exact continuous_id'.intervalIntegrable 0 1
  refine ⟨4, 1 / 2, 0, 1, 0, 1, 2, 2, 1, fun t ↦ t ^ 6 / 720,
    by norm_num, by norm_num, le_rfl, zero_lt_one, le_rfl,
    by norm_num, by norm_num, ⟨zero_lt_one, le_rfl⟩, hdiff4, hint5, ?_, ?_, ?_⟩
  · rw [hder5]
    exact (continuous_id'.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 0 1
  · rw [hder5, mConvexOn_one_iff_convexOn]
    have hsq : (fun z : ℝ ↦ |id z| ^ (2 : ℝ)) = fun z : ℝ ↦ z ^ 2 := by
      ext z; simp [sq_abs]
    rw [hsq]
    exact (convexOn_pow 2).subset (Icc_subset_Ici_self) (convex_Icc 0 1)
  · rw [lemma2_caputo_right_identity le_rfl zero_lt_one le_rfl (by norm_num) hdiff4 hint5, hder5]
    have hlhs : (∫ t in (0 : ℝ)..1,
        (1 - t) ^ (((4 : ℕ) : ℝ) - 1 / 2) * id (t * 0 + (1 - t) * 1)) = 2 / 11 := by
      have hcongr : EqOn
          (fun t : ℝ ↦ (1 - t) ^ (((4 : ℕ) : ℝ) - 1 / 2) * id (t * 0 + (1 - t) * 1))
          (fun t : ℝ ↦ (1 - t) ^ ((9 : ℝ) / 2)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        intro t ht
        dsimp only [id_eq]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        rw [mul_zero, zero_add, mul_one,
          show ((4 : ℕ) : ℝ) - 1 / 2 = (7 : ℝ) / 2 by norm_num,
          show (9 : ℝ) / 2 = 7 / 2 + 1 by norm_num,
          Real.rpow_add' h1t (by norm_num), Real.rpow_one]
      rw [intervalIntegral.integral_congr hcongr, integral_one_sub_rpow (by norm_num)]
      norm_num
    rw [hlhs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 11)]
    have hrhs : (1 / (((4 : ℕ) : ℝ) - 1 / 2 + 1) ^ (1 / (2 : ℝ))) *
        (|id (0 : ℝ)| ^ (2 : ℝ) * beta 2 (((4 : ℕ) : ℝ) - 1 / 2 + 1) +
          1 * |id ((1 : ℝ) / 1)| ^ (2 : ℝ) *
            (1 / (2 * (((4 : ℕ) : ℝ) - 1 / 2) + 1))) ^ (1 / (2 : ℝ)) = 1 / 6 := by
      simp only [id_eq, abs_zero]
      rw [Real.zero_rpow (by norm_num), zero_mul, zero_add]
      have hsimpl : (1 / (((4 : ℕ) : ℝ) - 1 / 2 + 1) ^ (1 / (2 : ℝ))) *
          (1 * |(1 : ℝ) / 1| ^ (2 : ℝ) *
            (1 / (2 * (((4 : ℕ) : ℝ) - 1 / 2) + 1))) ^ (1 / (2 : ℝ)) =
          (1 / (9 / 2 : ℝ) ^ (1 / (2 : ℝ))) * (1 / 8 : ℝ) ^ (1 / (2 : ℝ)) := by
        congr 2 <;> norm_num
      rw [hsimpl]
      have h92 : (1 : ℝ) / (9 / 2 : ℝ) ^ (1 / (2 : ℝ)) = (2 / 9 : ℝ) ^ (1 / (2 : ℝ)) := by
        rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
        field_simp
      rw [h92, ← Real.mul_rpow (by norm_num) (by norm_num),
        show (2 / 9 : ℝ) * (1 / 8) = (1 / 6 : ℝ) ^ 2 by norm_num,
        ← Real.rpow_natCast (1 / 6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hrhs]
    norm_num

/-- **Repaired Corollary 4 (Sharp Form)** (`arXiv:2404.14892v1`, Corollary 4, lines 717–732, with
$b^-$ restored from line 718): specializing `theorem6_sharp` to $x = a, y = b, m = 1$, for
$a < b$, $\alpha < n$, $q > 1$, and $p = \frac{q}{q - 1}$, if $f^{(n)}$ is differentiable on
$[a, b]$, $f^{(n+1)}$ and $|f^{(n+1)}|^q$ are interval-integrable on $[a, b]$, and $|f^{(n+1)}|^q$
is convex on $[a, b]$, then
$$\left|\frac{f^{(n)}(b)}{b - a} -
    \frac{(-1)^n \Gamma(n - \alpha + 1)}{(b - a)^{n - \alpha + 1}}
      ({}^C D_{b^-}^{n, \alpha} f)(a)\right|$$
$$\le \frac{1}{(n - \alpha + 1)^{1/p}}
    \left(|f^{(n+1)}(a)|^q \mathrm{B}(2, n - \alpha + 1) +
      |f^{(n+1)}(b)|^q \frac{1}{n - \alpha + 2}\right)^{1/q}.$$ -/
theorem Papers.arxiv_2404_14892.corollary4_repaired_sharp
    {n : ℕ} {α a b p q : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : α < (n : ℝ)) (hq : 1 < q) (hp : p = q / (q - 1))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q)) :
    |iteratedDeriv n f b / (b - a) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α b f a| ≤
      (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
        (|iteratedDeriv (n + 1) f a| ^ q * beta 2 ((n : ℝ) - α + 1) +
          |iteratedDeriv (n + 1) f b| ^ q * (1 / ((n : ℝ) - α + 2))) ^ (1 / q) := by
  have hmconv : MConvexOn 1 (Icc a b) (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) :=
    mConvexOn_one_iff_convexOn.mpr hconv
  have h := theorem6_sharp (s := Icc a b) le_rfl hab le_rfl hα hq hp ⟨zero_lt_one, le_rfl⟩
    ⟨le_rfl, hab.le⟩ ⟨by simpa using hab.le, by simp⟩ hdiff hint hint_q hmconv
  simpa only [one_mul, div_one] using h

/-- **Repaired Corollary 4 (Paper's $(2(n - \alpha) + 1)^{-1}$ Bound under
$n = \lfloor \alpha \rfloor + 1$)**: when $\alpha \ge 0$ and
$n = \mathrm{caputoOrderNat}(\alpha) = \lfloor \alpha \rfloor + 1$, replacing the unbound $y^-$
misprint at line 722 by $b^-$ yields the displayed Corollary 4 bound verbatim. -/
theorem Papers.arxiv_2404_14892.corollary4_repaired
    {α a b p q : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : 0 ≤ α) (hq : 1 < q) (hp : p = q / (q - 1))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat α) f) z)
    (hint : IntervalIntegrable (iteratedDeriv (caputoOrderNat α + 1) f) volume a b)
    (hint_q : IntervalIntegrable (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q)
      volume a b)
    (hconv : ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q)) :
    let n := caputoOrderNat α
    |iteratedDeriv n f b / (b - a) -
        (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
          caputoDerivRightOrder n α b f a| ≤
      (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
        (|iteratedDeriv (n + 1) f a| ^ q * beta 2 ((n : ℝ) - α + 1) +
          |iteratedDeriv (n + 1) f b| ^ q * (1 / (2 * ((n : ℝ) - α) + 1))) ^ (1 / q) := by
  intro n
  have hmconv : MConvexOn 1 (Icc a b)
      (fun z ↦ |iteratedDeriv (caputoOrderNat α + 1) f z| ^ q) :=
    mConvexOn_one_iff_convexOn.mpr hconv
  have h := theorem6_caputo_right_power_mean (s := Icc a b) le_rfl hab le_rfl hα hq hp
    ⟨zero_lt_one, le_rfl⟩ ⟨le_rfl, hab.le⟩ ⟨by simpa using hab.le, by simp⟩
    hdiff hint hint_q hmconv
  simpa only [one_mul, div_one] using h

/-- **Counterexample to the unbound $y^-$ misprint in Corollary 4** (`arXiv:2404.14892v1`, line
722): for $f(t) = t$ on $[a, b] = [0, 2]$ with $\alpha = 1/2, n = 1, q = 2, p = 2$, and $y = 1 \in
(a, b)$, we have $|f''|^2 \equiv 0$ (convex on $[0, 2]$) so the right-hand side of Corollary 4 is
$0$, whereas the literal left-hand side with $({}^C D_{y^-}^{1, 1/2} f)(a)$ in place of
$({}^C D_{b^-}^{1, 1/2} f)(a)$ equals $\frac{1}{2} - \frac{1}{2\sqrt{2}} > 0$. -/
theorem Papers.arxiv_2404_14892.corollary4_unbound_y_counterexample :
    let f : ℝ → ℝ := id
    let α : ℝ := 1 / 2
    let n : ℕ := caputoOrderNat α
    let a : ℝ := 0
    let b : ℝ := 2
    let y : ℝ := 1
    let q : ℝ := 2
    let p : ℝ := 2
    a < y ∧ y < b ∧ 0 < α ∧ 1 < q ∧ p = q / (q - 1) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ConvexOn ℝ (Icc a b) (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) ∧
      ¬ (|iteratedDeriv n f b / (b - a) -
            (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
              caputoDerivRightOrder n α y f a| ≤
          (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
            (|iteratedDeriv (n + 1) f a| ^ q * beta 2 ((n : ℝ) - α + 1) +
              |iteratedDeriv (n + 1) f b| ^ q * (1 / (2 * ((n : ℝ) - α) + 1))) ^ (1 / q)) := by
  dsimp only
  have hn : caputoOrderNat (1 / 2 : ℝ) = 1 := by
    rw [caputoOrderNat_def]
    have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    omega
  rw [hn]
  have hder1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ 1 := by
    ext t; simp [iteratedDeriv_one]
  have hder2 : iteratedDeriv 2 (id : ℝ → ℝ) = fun _ ↦ 0 := by
    ext t; rw [iteratedDeriv_succ, hder1]; simp
  refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, contDiff_id, ?_, ?_⟩
  · rw [hder2]
    have h0 : (fun _ : ℝ ↦ |(0 : ℝ)| ^ (2 : ℝ)) = fun _ ↦ 0 := by ext; norm_num
    rw [h0]
    exact convexOn_const 0 (convex_Icc 0 2)
  · rw [hder1, hder2]
    have hcap_y : (-1 : ℝ) ^ 1 * Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2) *
        caputoDerivRightOrder 1 (1 / 2) 1 (id : ℝ → ℝ) 0 = 2 := by
      rw [gamma_mul_caputoDerivRightOrder_eq_intervalIntegral (by norm_num) zero_le_one id, hder1]
      have hcongr : EqOn (fun t : ℝ ↦ (t - 0) ^ (((1 : ℕ) : ℝ) - 1 / 2 - 1) * (1 : ℝ))
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (uIcc 0 1) := by
        intro t _; dsimp only; norm_num
      rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inl (by norm_num))]
      norm_num
    have hG : Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) =
        (1 / 2 : ℝ) * Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2) := by
      rw [show ((1 : ℕ) : ℝ) - 1 / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
        show ((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hterm : (-1 : ℝ) ^ 1 * Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) /
        ((2 : ℝ) - 0) ^ (((1 : ℕ) : ℝ) - 1 / 2 + 1) *
        caputoDerivRightOrder 1 (1 / 2) 1 id 0 =
        1 / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      have hnum : (-1 : ℝ) ^ 1 * Real.Gamma (((1 : ℕ) : ℝ) - 1 / 2 + 1) *
          caputoDerivRightOrder 1 (1 / 2) 1 id 0 = 1 := by
        rw [hG]; linarith [hcap_y]
      rw [div_mul_eq_mul_div, hnum, show ((2 : ℝ) - 0) = 2 by norm_num,
        show ((1 : ℕ) : ℝ) - 1 / 2 + 1 = (3 : ℝ) / 2 by norm_num]
    rw [hterm]
    have hgt2 : (2 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 : ℝ) < 3 / 2)
    have hlt_half : 1 / (2 : ℝ) ^ ((3 : ℝ) / 2) < 1 / 2 :=
      one_div_lt_one_div_of_lt two_pos hgt2
    have hrhs0 : (1 / (((1 : ℕ) : ℝ) - 1 / 2 + 1) ^ (1 / (2 : ℝ))) *
        (|(0 : ℝ)| ^ (2 : ℝ) * beta 2 (((1 : ℕ) : ℝ) - 1 / 2 + 1) +
          |(0 : ℝ)| ^ (2 : ℝ) * (1 / (2 * (((1 : ℕ) : ℝ) - 1 / 2) + 1))) ^ (1 / (2 : ℝ)) = 0 := by
      norm_num
    rw [hrhs0]
    intro hle
    have habs0 : |(1 : ℝ) / (2 - 0) - 1 / (2 : ℝ) ^ ((3 : ℝ) / 2)| = 0 :=
      le_antisymm hle (abs_nonneg _)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp habs0)
    rw [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num] at heq
    linarith

end Theorem6AndCorollary4

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness Across Theorems 1–6 -/

section JointNonVacuity

/-- **Joint Intended-Domain Non-Vacuity Witness Across All Main Results**: for the smooth quartic
$f(t) = t^4 + t$ on $[a, b] = [1, 2]$ with strict Toader parameter $m = 1/2 \in (0, 1)$, non-integer
fractional order $\alpha = 1/2 \notin \mathbb{N}_{>0}$, ceiling
$n = \lfloor \alpha \rfloor + 1 = 1$, interior point $x_0 = 3/2 \in (a, b)$, sub-interval
$[x, y] = [1, 2]$, and conjugate exponents $q = 2, p = 2$, **all** standing and local hypotheses of
`theorem1_repaired_strict`, `theorem2_repaired`, `theorem3_sharp`,
`theorem4_caputo_trapezoid_holder`, `theorem5_repaired_sharp`, and
`theorem6_caputo_right_power_mean` hold simultaneously on $[0, \infty)$ with non-vanishing
derivatives ($f''(t) = 12 t^2 > 0$), instantiating all six inequalities at once. -/
theorem Papers.arxiv_2404_14892.joint_nonvacuity_mConvex_caputo_witness :
    ∃ (f : ℝ → ℝ) (α a b x₀ m p q : ℝ),
      let n := caputoOrderNat α
      0 < a ∧ a < x₀ ∧ x₀ < b ∧
      0 < α ∧ (∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ)) ∧
      m ∈ Ioo (0 : ℝ) 1 ∧ 1 < q ∧ p = q / (q - 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      AbsolutelyContinuousIteratedDeriv n f a b ∧
      (∀ t ∈ Icc a b, 1 ≤ iteratedDeriv n f t) ∧
      (∀ t ∈ Icc a b, 0 < iteratedDeriv (n + 1) f t) ∧
      MConvexOn m (Ici 0) (iteratedDeriv (n + 1) f) ∧
      MConvexOn m (Ici 0) (fun z ↦ |iteratedDeriv (n + 1) f z|) ∧
      MConvexOn m (Ici 0) (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q) ∧
      -- Theorem 1 (strict)
      ((∫ t in a..b, iteratedDeriv n f t) <
        (Real.Gamma ((n : ℝ) - α) *
            (caputoDerivOrder n α a f x₀ + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f x₀) +
          Real.Gamma (α - (n : ℝ) + 2) *
            (riemannLiouvilleIntegral (α - (n : ℝ) + 2) a (iteratedDeriv n f) x₀ +
              riemannLiouvilleIntegralRight (α - (n : ℝ) + 2) b (iteratedDeriv n f) x₀)) / 2) ∧
      -- Theorem 2
      ((∫ t in a..b, Real.sqrt (|x₀ - t| ^ (2 * ((n : ℝ) - α)))) ≤
        Real.Gamma ((n : ℝ) - α + 1) *
          (caputoDerivOrder n (α - 1) a f x₀ +
            (-1 : ℝ) ^ n * caputoDerivRightOrder n (α - 1) b f x₀)) ∧
      -- Theorem 3 (sharp)
      (|(iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
          Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
            (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a)| ≤
        (b - a) / (4 * ((n : ℝ) - α + 1)) *
          (|iteratedDeriv (n + 1) f a| + m * |iteratedDeriv (n + 1) f (b / m)|)) ∧
      -- Theorem 4
      (|(iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
          Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
            (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a)| ≤
        (b - a) / (2 : ℝ) ^ (1 + 1 / q) *
          (1 / (p * ((n : ℝ) - α) + 1) ^ (1 / p)) *
          (|iteratedDeriv (n + 1) f a| ^ q +
            m * |iteratedDeriv (n + 1) f (b / m)| ^ q) ^ (1 / q)) ∧
      -- Theorem 5 (sharp)
      (iteratedDeriv n f b / (b - a) -
          (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
            caputoDerivRightOrder n α b f a ≤
        iteratedDeriv (n + 1) f a *
            (((n : ℝ) - α) / ((n : ℝ) - α + 2) * beta 2 ((n : ℝ) - α)) +
          m * iteratedDeriv (n + 1) f (b / m) * (1 / ((n : ℝ) - α + 2))) ∧
      -- Theorem 6 (verbatim under n = ⌊α⌋ + 1)
      (|iteratedDeriv n f b / (b - a) -
          (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
            caputoDerivRightOrder n α b f a| ≤
        (1 / ((n : ℝ) - α + 1) ^ (1 / p)) *
          (|iteratedDeriv (n + 1) f a| ^ q * beta 2 ((n : ℝ) - α + 1) +
            m * |iteratedDeriv (n + 1) f (b / m)| ^ q *
              (1 / (2 * ((n : ℝ) - α) + 1))) ^ (1 / q)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 4 + t
  refine ⟨f, 1 / 2, 1, 2, 3 / 2, 1 / 2, 2, 2, ?_⟩
  dsimp only
  have hn : caputoOrderNat (1 / 2 : ℝ) = 1 := by
    rw [caputoOrderNat_def]
    have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    omega
  have hnot_int : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_id.pow 4).add contDiff_id
  have hac : AbsolutelyContinuousIteratedDeriv (caputoOrderNat (1 / 2)) f 1 2 :=
    (hcd.of_le (by simp)).absolutelyContinuousIteratedDeriv 1 2
  have hder1 : iteratedDeriv 1 f = fun t ↦ 4 * t ^ 3 + 1 := by
    ext t
    rw [iteratedDeriv_one]
    have hd : HasDerivAt f (4 * t ^ (4 - 1) + 1) t :=
      (hasDerivAt_pow 4 t).add (hasDerivAt_id t)
    exact hd.deriv
  have hder2 : iteratedDeriv 2 f = fun t ↦ 12 * t ^ 2 := by
    ext t
    rw [iteratedDeriv_succ, hder1]
    have hd : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 + 1) (4 * (3 * t ^ (3 - 1)) + 0) t :=
      ((hasDerivAt_pow 3 t).const_mul 4).add (hasDerivAt_const t (1 : ℝ))
    rw [hd.deriv]; ring
  have hge1 : ∀ t ∈ Icc (1 : ℝ) 2, 1 ≤ iteratedDeriv (caputoOrderNat (1 / 2)) f t := by
    rw [hn, hder1]
    intro t ht
    have ht0 : 0 ≤ t ^ 3 := pow_nonneg (zero_le_one.trans ht.1) 3
    dsimp only; linarith
  have hpos2 : ∀ t ∈ Icc (1 : ℝ) 2, 0 < iteratedDeriv (caputoOrderNat (1 / 2) + 1) f t := by
    rw [hn, hder2]
    intro t ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le ht.1)
    dsimp only; linarith
  have hm_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm_ioc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconv_d2 : ConvexOn ℝ (Ici 0) (fun z : ℝ ↦ 12 * z ^ 2) :=
    (convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 12)
  have hmconv_raw : MConvexOn (1 / 2) (Ici 0)
      (iteratedDeriv (caputoOrderNat (1 / 2) + 1) f) := by
    rw [hn, hder2]
    exact ConvexOn.mConvexOn_Ici_of_nonpos hm_mem hconv_d2 (by norm_num)
  have hmconv_abs : MConvexOn (1 / 2) (Ici 0)
      (fun z ↦ |iteratedDeriv (caputoOrderNat (1 / 2) + 1) f z|) := by
    rw [hn, hder2]
    have heq : (fun z : ℝ ↦ |12 * z ^ 2|) = fun z ↦ 12 * z ^ 2 := by
      ext z; exact abs_of_nonneg (by positivity)
    rw [heq]
    exact ConvexOn.mConvexOn_Ici_of_nonpos hm_mem hconv_d2 (by norm_num)
  have hmconv_q : MConvexOn (1 / 2) (Ici 0)
      (fun z ↦ |iteratedDeriv (caputoOrderNat (1 / 2) + 1) f z| ^ (2 : ℝ)) := by
    rw [hn, hder2]
    have heq : (fun z : ℝ ↦ |12 * z ^ 2| ^ (2 : ℝ)) = fun z ↦ (144 : ℝ) • z ^ 4 := by
      ext z
      rw [Real.rpow_two, sq_abs, smul_eq_mul]
      ring
    rw [heq]
    have hconv_d4 : ConvexOn ℝ (Ici 0) (fun z : ℝ ↦ (144 : ℝ) • z ^ 4) :=
      (convexOn_pow 4).smul (by norm_num : (0 : ℝ) ≤ 144)
    exact ConvexOn.mConvexOn_Ici_of_nonpos hm_mem hconv_d4 (by norm_num)
  have hcont_n : ContinuousOn (iteratedDeriv (caputoOrderNat (1 / 2)) f) (Icc 1 2) := by
    have hc := hac.continuousOn_iteratedDeriv
    rwa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hc
  have hdiff_n : ∀ z ∈ Icc (1 : ℝ) 2,
      DifferentiableAt ℝ (iteratedDeriv (caputoOrderNat (1 / 2)) f) z := fun z _ ↦ by
    rw [hn, hder1]
    exact ((differentiableAt_id.pow 3).const_mul 4).add (differentiableAt_const 1)
  have hint_succ : IntervalIntegrable (iteratedDeriv (caputoOrderNat (1 / 2) + 1) f) volume 1 2 :=
    hac.intervalIntegrable_succ
  have hint_q : IntervalIntegrable
      (fun z ↦ |iteratedDeriv (caputoOrderNat (1 / 2) + 1) f z| ^ (2 : ℝ)) volume 1 2 := by
    rw [hn, hder2]
    exact (((continuous_const.mul (continuous_id'.pow 2)).abs).rpow_const
      fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 1 2
  have ha_mem : (1 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  have hbm_mem : (2 : ℝ) / (1 / 2) ∈ Ici (0 : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hnot_int,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    hcd, hac, hge1, hpos2, hmconv_raw, hmconv_abs, hmconv_q,
    theorem1_repaired_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnot_int
      hcont_n (fun t ht ↦ lt_of_lt_of_le zero_lt_one (hge1 t ht)),
    theorem2_repaired_caputo_shifted (by norm_num) (by norm_num) hcont_n hge1,
    theorem3_sharp (s := Ici 0) (by norm_num) (by norm_num) hm_ioc
      ha_mem hbm_mem hdiff_n hint_succ hmconv_abs,
    theorem4_caputo_trapezoid_holder (s := Ici 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hm_ioc ha_mem hbm_mem hdiff_n hint_succ hint_q hmconv_q,
    theorem5_repaired_sharp (s := Ici 0) le_rfl (by norm_num) le_rfl (lt_caputoOrderNat (1 / 2))
      hm_ioc ha_mem hbm_mem hdiff_n hint_succ hmconv_raw,
    theorem6_caputo_right_power_mean (s := Ici 0) le_rfl (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) hm_ioc ha_mem hbm_mem hdiff_n hint_succ hint_q hmconv_q⟩

end JointNonVacuity
