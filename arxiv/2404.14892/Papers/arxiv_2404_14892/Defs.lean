module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import PaperLib.Analysis.Convex.HarmonicConvex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Toader $m$-Convexity and Caputo–Liouville Fractional Integral Identities

Foundational definitions, operator bridges, integration-by-parts identities, and unit-interval
kernel evaluations for Section 1 of M. Emin Özdemir, *Some Integral Inequalities via Caputo and
Liouville Fractional Integral Operators for $m$-convex functions* (`arXiv:2404.14892v1`):

- Toader's $m$-convexity predicate `MConvexOn` on arbitrary subsets of $\mathbb{R}$, its
  characterizations on $[0, b]$ and $[0, \infty)$, recovery of Euclidean convexity at $m = 1$,
  convex-cone properties, smooth non-convex benchmark ($f(x) = -x^2 - 10$ on $[0, 2]$ for
  $m = 1/2$), and the modified rescaled forms for $f$, $|f^{(n+1)}|$, and $|f^{(n+1)}|^q$;
- the non-integer ceiling order $n = \lfloor \alpha \rfloor + 1$ (`caputoOrderNat`) and
  higher-order absolute continuity `AbsolutelyContinuousIteratedDeriv` ($AC^n[a, b]$);
- left- and right-sided Caputo–Liouville operator bridges, the
  $\alpha = 0, n = 1$ boundary-value evaluation refuting the paper's coincidence claim
  $({}^C D_{a^+}^0 f)(x) = ({}^C D_{b^-}^0 f)(x) = f(x)$, and right- and left-sided integration-by-
  parts identities (Lemma 2 and the trapezoid identity Lemma 1, together with a counterexample to
  the unbound-$(x, y)$ misprint on the right-hand side of Lemma 1);
- reusable unit-interval Beta and symmetric $|1 - 2t|^\gamma$ kernel evaluations used across
  Section 2.

## Main declarations

- `Papers.arxiv_2404_14892.MConvexOn`, `Papers.arxiv_2404_14892.mConvexOn_Icc_zero_iff`,
  `Papers.arxiv_2404_14892.mConvexOn_one_iff_convexOn`,
  `Papers.arxiv_2404_14892.exists_mConvexOn_not_convexOn`,
  `Papers.arxiv_2404_14892.MConvexOn.modified_apply_le`,
  `Papers.arxiv_2404_14892.MConvexOn.modified_abs_iteratedDeriv_le`,
  `Papers.arxiv_2404_14892.MConvexOn.modified_abs_iteratedDeriv_rpow_le`
- `Papers.arxiv_2404_14892.caputoOrderNat`,
  `Papers.arxiv_2404_14892.AbsolutelyContinuousIteratedDeriv`
- `Papers.arxiv_2404_14892.caputoDerivOrder_eq_riemannLiouvilleIntegral_iteratedDeriv`,
  `Papers.arxiv_2404_14892.caputoDerivRightOrder_eq_riemannLiouvilleIntegralRight_iteratedDeriv`,
  `Papers.arxiv_2404_14892.caputoDerivOrder_eq_intervalIntegral`,
  `Papers.arxiv_2404_14892.caputoDerivRightOrder_eq_intervalIntegral`
- `Papers.arxiv_2404_14892.caputoDerivOrder_one_zero_eq_sub`,
  `Papers.arxiv_2404_14892.caputoDerivRightOrder_one_zero_eq_sub`,
  `Papers.arxiv_2404_14892.caputoDerivOrder_zero_counterexample`
- `Papers.arxiv_2404_14892.lemma2_caputo_right_identity`,
  `Papers.arxiv_2404_14892.lemma2_caputo_left_identity`,
  `Papers.arxiv_2404_14892.lemma1_caputo_trapezoid_identity`,
  `Papers.arxiv_2404_14892.lemma1_unbound_xy_counterexample`
- `Papers.arxiv_2404_14892.integral_abs_one_sub_two_mul_rpow`,
  `Papers.arxiv_2404_14892.integral_mul_abs_one_sub_two_mul_rpow`,
  `Papers.arxiv_2404_14892.integral_one_sub_mul_abs_one_sub_two_mul_rpow`

## Source correspondence

- `main.tex` (`arXiv:2404.14892v1`), Section 1:
  - Eq. `\label{d6}` (lines 113–121): `caputoDerivOrder_eq_riemannLiouvilleIntegral_iteratedDeriv`,
    `caputoDerivRightOrder_eq_riemannLiouvilleIntegralRight_iteratedDeriv`,
    `neg_one_pow_mul_caputoDerivRightOrder`.
  - Definition 1 & modified $m$-convexity (lines 141–177): `MConvexOn`, `mConvexOn_Icc_zero_iff`,
    `mConvexOn_one_iff_convexOn`, `MConvexOn.modified_apply_le`,
    `MConvexOn.modified_abs_iteratedDeriv_le`, `MConvexOn.modified_abs_iteratedDeriv_rpow_le`,
    `exists_mConvexOn_not_convexOn`.
  - Definition 2 & Eq. `\label{d3}` (lines 179–221): `caputoOrderNat`,
    `AbsolutelyContinuousIteratedDeriv`, `caputoDerivOrder_eq_intervalIntegral`,
    `caputoDerivRightOrder_eq_intervalIntegral`, `caputoDerivOrder_one_zero_eq_sub`,
    `caputoDerivRightOrder_one_zero_eq_sub`, `caputoDerivOrder_zero_counterexample`.
  - Lemma 1 (lines 240–257): `lemma1_caputo_trapezoid_identity`,
    `lemma1_unbound_xy_counterexample`.
  - Lemma 2 (lines 259–271): `lemma2_caputo_right_identity`, `lemma2_caputo_left_identity`.

## Formalization Notes

- At $\alpha = 0, n = 1$ (lines 128–129, 219–221), the left- and right-sided Caputo derivatives
  evaluate to $f(x) - f(a)$ ($x > a$) and $f(x) - f(b)$ ($x < b$) rather than $f(x)$; see
  `caputoDerivOrder_one_zero_eq_sub`, `caputoDerivRightOrder_one_zero_eq_sub`, and
  `caputoDerivOrder_zero_counterexample`.
- In Lemma 1 (lines 240–257), the right-hand side writes $f^{(n+1)}(t x + (1 - t) y)$ with unbound
  variables $x, y$ instead of $f^{(n+1)}(t a + (1 - t) b)$; see
  `lemma1_caputo_trapezoid_identity` and `lemma1_unbound_xy_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Toader $m$-Convexity and Modified Rescaled Inequalities -/

section MConvexity

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is *$m$-convex* on $s \subseteq \mathbb{R}$ (in the
sense of G. Toader, 1984) if for every $x, y \in s$ and $t \in [0, 1]$, the point
$t x + m (1 - t) y$ belongs to $s$ and satisfies
$f(t x + m (1 - t) y) \le t f(x) + m (1 - t) f(y)$. -/
def Papers.arxiv_2404_14892.MConvexOn (m : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    t * x + m * (1 - t) * y ∈ s) ∧
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    f (t * x + m * (1 - t) * y) ≤ t * f x + m * (1 - t) * f y

open Papers.arxiv_2404_14892

/-- Definitional unfolding of `MConvexOn`. -/
lemma Papers.arxiv_2404_14892.mConvexOn_def (m : ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    MConvexOn m s f =
      ((∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + m * (1 - t) * y ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (t * x + m * (1 - t) * y) ≤ t * f x + m * (1 - t) * f y) := rfl

@[simp, grind =]
theorem Papers.arxiv_2404_14892.mConvexOn_iff {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    MConvexOn m s f ↔
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * x + m * (1 - t) * y ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (t * x + m * (1 - t) * y) ≤ t * f x + m * (1 - t) * f y := Iff.rfl

/-- Pointwise $m$-convexity inequality extracted from `MConvexOn`. -/
theorem Papers.arxiv_2404_14892.MConvexOn.apply_le {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : MConvexOn m s f) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    f (t * x + m * (1 - t) * y) ≤ t * f x + m * (1 - t) * f y :=
  hf.2 hx hy ht

/-- Domain-closure property extracted from `MConvexOn`. -/
theorem Papers.arxiv_2404_14892.MConvexOn.comb_mem {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : MConvexOn m s f) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + m * (1 - t) * y ∈ s :=
  hf.1 hx hy ht

/-- On $[0, b]$ with $m \in [0, 1]$, $[0, b]$ is closed under
$(x, y, t) \mapsto t x + m (1 - t) y$, so `MConvexOn m (Icc 0 b) f` reduces to Toader's inequality
on $[0, b]$. -/
theorem Papers.arxiv_2404_14892.mConvexOn_Icc_zero_iff {m b : ℝ} {f : ℝ → ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) :
    MConvexOn m (Icc 0 b) f ↔
      ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, ∀ t ∈ Icc (0 : ℝ) 1,
        f (t * x + m * (1 - t) * y) ≤ t * f x + m * (1 - t) * f y := by
  rw [mConvexOn_iff]
  refine and_iff_right fun x hx y hy t ht ↦ ⟨?_, ?_⟩
  · exact add_nonneg (mul_nonneg ht.1 hx.1)
      (mul_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr ht.2)) hy.1)
  · have hmy : m * y ≤ b :=
      (mul_le_mul hm.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul b)
    have h1 : m * (1 - t) * y ≤ (1 - t) * b := by
      rw [show m * (1 - t) * y = (1 - t) * (m * y) by ring]
      exact mul_le_mul_of_nonneg_left hmy (sub_nonneg.mpr ht.2)
    have h2 : t * x ≤ t * b := mul_le_mul_of_nonneg_left hx.2 ht.1
    linarith

/-- On $[0, \infty)$ with $m \ge 0$, `MConvexOn m (Ici 0) f` reduces to the pointwise
inequality. -/
theorem Papers.arxiv_2404_14892.mConvexOn_Ici_zero_iff {m : ℝ} {f : ℝ → ℝ} (hm : 0 ≤ m) :
    MConvexOn m (Ici (0 : ℝ)) f ↔
      ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        f (t * x + m * (1 - t) * y) ≤ t * f x + m * (1 - t) * f y := by
  rw [mConvexOn_iff]
  refine and_iff_right fun x hx y hy t ht ↦ ?_
  exact add_nonneg (mul_nonneg ht.1 hx) (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr ht.2)) hy)

/-- At $m = 1$, Toader's $1$-convexity coincides with Euclidean convexity `ConvexOn ℝ s f`. -/
theorem Papers.arxiv_2404_14892.mConvexOn_one_iff_convexOn {s : Set ℝ} {f : ℝ → ℝ} :
    MConvexOn 1 s f ↔ ConvexOn ℝ s f := by
  rw [mConvexOn_iff]
  constructor
  · rintro ⟨hset, hineq⟩
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · have hb_eq : b = 1 - a := by linarith
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      simpa only [smul_eq_mul, hb_eq, one_mul] using hset hx hy ha_mem
    · have hb_eq : b = 1 - a := by linarith
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      simpa only [smul_eq_mul, hb_eq, one_mul] using hineq hx hy ha_mem
  · rintro ⟨hconv, hineq⟩
    refine ⟨fun x hx y hy t ht ↦ ?_, fun x hx y hy t ht ↦ ?_⟩
    · simpa only [smul_eq_mul, one_mul] using
        hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
    · simpa only [smul_eq_mul, one_mul] using
        hineq hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)

/-- `MConvexOn` is closed under pointwise addition. -/
theorem Papers.arxiv_2404_14892.MConvexOn.add {m : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : MConvexOn m s f) (hg : MConvexOn m s g) :
    MConvexOn m s (f + g) :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.add_apply]
    linarith [hf.2 hx hy ht, hg.2 hx hy ht]⟩

/-- `MConvexOn` is closed under nonnegative scalar multiplication. -/
theorem Papers.arxiv_2404_14892.MConvexOn.const_mul {m c : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hc : 0 ≤ c) (hf : MConvexOn m s f) :
    MConvexOn m s (fun x ↦ c * f x) :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ht) hc
    linarith⟩

/-- Any convex function $f$ on $[0, b]$ ($b \ge 0$) with $f(0) \le 0$ is $m$-convex on $[0, b]$ for
every $m \in [0, 1]$. -/
theorem Papers.arxiv_2404_14892.ConvexOn.mConvexOn_Icc_of_nonpos {m b : ℝ} {f : ℝ → ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hf : ConvexOn ℝ (Icc 0 b) f) (hf0 : f 0 ≤ 0) :
    MConvexOn m (Icc 0 b) f := by
  rw [mConvexOn_Icc_zero_iff hm]
  intro x hx y hy t ht
  have hmy : m * y ∈ Icc 0 b :=
    ⟨mul_nonneg hm.1 hy.1, (mul_le_mul hm.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul b)⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have h1 := hf.2 hx hmy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have h2 := hf.2 hy h0_mem hm.1 (sub_nonneg.mpr hm.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2
  have h3 : (1 - t) * f (m * y) ≤ (1 - t) * (m * f y + (1 - m) * f 0) :=
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht.2)
  have h4 : (1 - t) * (1 - m) * f 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hm.2)) hf0
  rw [show t * x + m * (1 - t) * y = t * x + (1 - t) * (m * y) by ring]
  linarith

/-- Any convex function $f$ on $[0, \infty)$ with $f(0) \le 0$ is $m$-convex on $[0, \infty)$ for
every $m \in [0, 1]$. -/
theorem Papers.arxiv_2404_14892.ConvexOn.mConvexOn_Ici_of_nonpos {m : ℝ} {f : ℝ → ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) (hf : ConvexOn ℝ (Ici 0) f) (hf0 : f 0 ≤ 0) :
    MConvexOn m (Ici 0) f := by
  rw [mConvexOn_Ici_zero_iff hm.1]
  intro x hx y hy t ht
  have hmy : m * y ∈ Ici (0 : ℝ) := mul_nonneg hm.1 hy
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have h1 := hf.2 hx hmy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have h2 := hf.2 hy h0_mem hm.1 (sub_nonneg.mpr hm.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2
  have h3 : (1 - t) * f (m * y) ≤ (1 - t) * (m * f y + (1 - m) * f 0) :=
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht.2)
  have h4 : (1 - t) * (1 - m) * f 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hm.2)) hf0
  rw [show t * x + m * (1 - t) * y = t * x + (1 - t) * (m * y) by ring]
  linarith

/-- Smooth strict separation of Toader $m$-convexity from Euclidean convexity: for $m = 1/2$, the
quadratic polynomial $f(x) = -x^2 - 10$ is $(1/2)$-convex on $[0, 2]$ (with $f \neq 0$) yet fails
`ConvexOn ℝ (Icc 0 2) f`. -/
theorem Papers.arxiv_2404_14892.exists_mConvexOn_not_convexOn :
    ∃ f : ℝ → ℝ, f ≠ 0 ∧ MConvexOn (1 / 2) (Icc 0 2) f ∧ ¬ ConvexOn ℝ (Icc 0 2) f := by
  refine ⟨fun x ↦ -x ^ 2 - 10, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · rw [mConvexOn_Icc_zero_iff ⟨by norm_num, by norm_num⟩]
    intro x hx y hy t ht
    have hdiff : t * (-x ^ 2 - 10) + (1 / 2) * (1 - t) * (-y ^ 2 - 10) -
        (-(t * x + (1 / 2) * (1 - t) * y) ^ 2 - 10) =
        (1 - t) * (5 - t * (x - y / 2) ^ 2 - y ^ 2 / 4) := by ring
    have hxy_lo : -1 ≤ x - y / 2 := by linarith [hx.1, hy.2]
    have hxy_hi : x - y / 2 ≤ 2 := by linarith [hx.2, hy.1]
    have hsq1 : (x - y / 2) ^ 2 ≤ 4 := by nlinarith
    have htsq : t * (x - y / 2) ^ 2 ≤ 4 := by
      nlinarith [ht.1, ht.2, sq_nonneg (x - y / 2)]
    have hsq2 : y ^ 2 / 4 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hpos : 0 ≤ (1 - t) * (5 - t * (x - y / 2) ^ 2 - y ^ 2 / 4) :=
      mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
    linarith
  · intro hconv
    have hmid := @hconv.2 0 (by norm_num) 2 (by norm_num) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at hmid

/-- **Modified $m$-convexity of $f$** (`arXiv:2404.14892v1`, lines 157–160): if $f$ is $m$-convex
on $s$, $m > 0$, $x \in s$, $y / m \in s$, and $t \in [0, 1]$, then
$f(t x + (1 - t) y) \le t f(x) + m (1 - t) f(y / m)$. -/
theorem Papers.arxiv_2404_14892.MConvexOn.modified_apply_le {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : MConvexOn m s f) (hm : 0 < m) {x y t : ℝ}
    (hx : x ∈ s) (hym : y / m ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    f (t * x + (1 - t) * y) ≤ t * f x + m * (1 - t) * f (y / m) := by
  have heq : t * x + (1 - t) * y = t * x + m * (1 - t) * (y / m) := by
    field_simp [hm.ne']
  rw [heq]
  exact hf.apply_le hx hym ht

/-- **Modified $m$-convexity of $|f^{(n+1)}|$** (`arXiv:2404.14892v1`, lines 163–169): if
$z \mapsto |f^{(n+1)}(z)|$ is $m$-convex on $s$, $m > 0$, $x \in s$, $y / m \in s$, and
$t \in [0, 1]$, then
$|f^{(n+1)}(t x + (1 - t) y)| \le t |f^{(n+1)}(x)| + m (1 - t) |f^{(n+1)}(y / m)|$. -/
theorem Papers.arxiv_2404_14892.MConvexOn.modified_abs_iteratedDeriv_le {m : ℝ} {s : Set ℝ}
    {f : ℝ → ℝ} {n : ℕ} (hf : MConvexOn m s (fun z ↦ |iteratedDeriv (n + 1) f z|))
    (hm : 0 < m) {x y t : ℝ} (hx : x ∈ s) (hym : y / m ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ≤
      t * |iteratedDeriv (n + 1) f x| + m * (1 - t) * |iteratedDeriv (n + 1) f (y / m)| :=
  hf.modified_apply_le hm hx hym ht

/-- **Modified $m$-convexity of $|f^{(n+1)}|^q$** (`arXiv:2404.14892v1`, lines 171–177): if
$z \mapsto |f^{(n+1)}(z)|^q$ is $m$-convex on $s$, $m > 0$, $x \in s$, $y / m \in s$, and
$t \in [0, 1]$, then
$|f^{(n+1)}(t x + (1 - t) y)|^q \le t |f^{(n+1)}(x)|^q + m (1 - t) |f^{(n+1)}(y / m)|^q$. -/
theorem Papers.arxiv_2404_14892.MConvexOn.modified_abs_iteratedDeriv_rpow_le {m q : ℝ}
    {s : Set ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hf : MConvexOn m s (fun z ↦ |iteratedDeriv (n + 1) f z| ^ q))
    (hm : 0 < m) {x y t : ℝ} (hx : x ∈ s) (hym : y / m ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv (n + 1) f (t * x + (1 - t) * y)| ^ q ≤
      t * |iteratedDeriv (n + 1) f x| ^ q +
        m * (1 - t) * |iteratedDeriv (n + 1) f (y / m)| ^ q :=
  hf.modified_apply_le hm hx hym ht

end MConvexity

/-! ### 2. Caputo Ceiling Order, Higher-Order Absolute Continuity, and Operator Bridges -/

section CaputoOperators

open Papers.arxiv_2404_14892

/-- Integer ceiling order $n = \lfloor \alpha \rfloor_+ + 1$ from Definition 2 of
`arXiv:2404.14892v1` for $\alpha \ge 0$ with $\alpha \notin \mathbb{N}_{>0}$. -/
noncomputable def Papers.arxiv_2404_14892.caputoOrderNat (α : ℝ) : ℕ :=
  ⌊α⌋₊ + 1

/-- Definitional unfolding of `caputoOrderNat`. -/
lemma Papers.arxiv_2404_14892.caputoOrderNat_def (α : ℝ) :
    caputoOrderNat α = ⌊α⌋₊ + 1 := rfl

@[simp]
theorem Papers.arxiv_2404_14892.caputoOrderNat_pos (α : ℝ) :
    1 ≤ caputoOrderNat α :=
  Nat.succ_le_succ (Nat.zero_le _)

@[simp, grind =]
theorem Papers.arxiv_2404_14892.caputoOrderNat_zero :
    caputoOrderNat 0 = 1 := by
  simp [caputoOrderNat_def]

/-- For every $\alpha \in \mathbb{R}$, $\alpha < \mathrm{caputoOrderNat}(\alpha)$, so
$n - \alpha > 0$. -/
theorem Papers.arxiv_2404_14892.lt_caputoOrderNat (α : ℝ) :
    α < (caputoOrderNat α : ℝ) := by
  rw [caputoOrderNat_def, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one α

/-- For $\alpha \ge 0$, the fractional remainder $n - \alpha$ with
$n = \mathrm{caputoOrderNat}(\alpha)$ lies in $(0, 1]$. -/
theorem Papers.arxiv_2404_14892.caputoOrderNat_sub_mem_Ioc {α : ℝ} (hα : 0 ≤ α) :
    (caputoOrderNat α : ℝ) - α ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨sub_pos.mpr (lt_caputoOrderNat α), ?_⟩
  rw [caputoOrderNat_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hα]

/-- When $\alpha > 0$ and $\alpha \notin \mathbb{N}_{>0}$, the fractional remainder
$n - \alpha = (\lfloor \alpha \rfloor + 1) - \alpha$ lies strictly in $(0, 1)$. -/
theorem Papers.arxiv_2404_14892.caputoOrderNat_sub_mem_Ioo {α : ℝ} (hα : 0 < α)
    (hnot_int : ∀ k : ℕ, 1 ≤ k → α ≠ (k : ℝ)) :
    (caputoOrderNat α : ℝ) - α ∈ Ioo (0 : ℝ) 1 := by
  have hmem := caputoOrderNat_sub_mem_Ioc hα.le
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  rw [caputoOrderNat_def, Nat.cast_add, Nat.cast_one] at heq
  have hα_eq : α = (⌊α⌋₊ : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos ⌊α⌋₊ with h0 | hpos
  · rw [h0, Nat.cast_zero] at hα_eq
    linarith
  · exact hnot_int ⌊α⌋₊ hpos hα_eq

/-- Higher-order absolute continuity $f \in AC^n[a, b]$ from Definition 2 of `arXiv:2404.14892v1`:
for $0 \le k < n$, $f^{(k)}$ is differentiable on `uIcc a b`, and the $n$-th iterated derivative
$f^{(n)}$ is absolutely continuous on `uIcc a b` (`AbsolutelyContinuousOnInterval`). -/
def Papers.arxiv_2404_14892.AbsolutelyContinuousIteratedDeriv
    (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ k < n, ∀ x ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv k f) x) ∧
    AbsolutelyContinuousOnInterval (iteratedDeriv n f) a b

/-- Definitional unfolding of `AbsolutelyContinuousIteratedDeriv`. -/
lemma Papers.arxiv_2404_14892.absolutelyContinuousIteratedDeriv_def
    (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    AbsolutelyContinuousIteratedDeriv n f a b =
      ((∀ k < n, ∀ x ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv k f) x) ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv n f) a b) := rfl

@[simp, grind =]
theorem Papers.arxiv_2404_14892.absolutelyContinuousIteratedDeriv_iff
    {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} :
    AbsolutelyContinuousIteratedDeriv n f a b ↔
      (∀ k < n, ∀ x ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv k f) x) ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv n f) a b := Iff.rfl

/-- Every smooth ($C^{n+1}$) function on $\mathbb{R}$ belongs to `AbsolutelyContinuousIteratedDeriv`
on $[a, b]$. -/
theorem Papers.arxiv_2404_14892.ContDiff.absolutelyContinuousIteratedDeriv
    {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a b : ℝ) :
    AbsolutelyContinuousIteratedDeriv n f a b := by
  refine ⟨fun k hk x _ ↦ ?_, ?_⟩
  · rw [iteratedDeriv_eq_iterate]
    have hfk : ContDiff ℝ (1 + k : ℕ) f :=
      hf.of_le (by exact_mod_cast (by omega : 1 + k ≤ n + 1))
    exact (hfk.iterate_deriv' 1 k).differentiable one_ne_zero x
  · rw [iteratedDeriv_eq_iterate]
    have hfn : ContDiff ℝ (1 + n : ℕ) f := by rwa [Nat.add_comm 1 n]
    exact (hfn.iterate_deriv' 1 n).contDiffOn.absolutelyContinuousOnInterval

/-- If $f$ satisfies `AbsolutelyContinuousIteratedDeriv n f a b`, then $f^{(n)}$ is continuous on
`uIcc a b`. -/
theorem Papers.arxiv_2404_14892.AbsolutelyContinuousIteratedDeriv.continuousOn_iteratedDeriv
    {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousIteratedDeriv n f a b) :
    ContinuousOn (iteratedDeriv n f) (uIcc a b) :=
  hf.2.continuousOn

/-- If $f$ satisfies `AbsolutelyContinuousIteratedDeriv n f a b`, then $f^{(n+1)}$ is
interval-integrable on `a..b`. -/
theorem Papers.arxiv_2404_14892.AbsolutelyContinuousIteratedDeriv.intervalIntegrable_succ
    {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousIteratedDeriv n f a b) :
    IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b := by
  rw [iteratedDeriv_succ]
  exact hf.2.intervalIntegrable_deriv

/-- **Left-sided Caputo–Liouville bridge** (`\label{d6}`, line 114 of `arXiv:2404.14892v1`):
$({}^C D_{a^+}^{n, \alpha} f)(x) = (I_{a^+}^{n - \alpha} f^{(n)})(x)$. -/
theorem Papers.arxiv_2404_14892.caputoDerivOrder_eq_riemannLiouvilleIntegral_iteratedDeriv
    (n : ℕ) (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    caputoDerivOrder n α a f x =
      riemannLiouvilleIntegral ((n : ℝ) - α) a (iteratedDeriv n f) x :=
  caputoDerivOrder_def n α a f x

/-- **Right-sided Caputo–Liouville bridge** (line 119 of `arXiv:2404.14892v1`):
$({}^C D_{b^-}^{n, \alpha} f)(x) = (-1)^n (I_{b^-}^{n - \alpha} f^{(n)})(x)$. -/
theorem
    Papers.arxiv_2404_14892.caputoDerivRightOrder_eq_riemannLiouvilleIntegralRight_iteratedDeriv
    (n : ℕ) (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    caputoDerivRightOrder n α b f x =
      (-1 : ℝ) ^ n * riemannLiouvilleIntegralRight ((n : ℝ) - α) b (iteratedDeriv n f) x := by
  rw [caputoDerivRightOrder_def, smul_eq_mul]

/-- Sign cancellation for the right-sided Caputo fractional derivative:
$(-1)^n ({}^C D_{b^-}^{n, \alpha} f)(x) = (I_{b^-}^{n - \alpha} f^{(n)})(x)$. -/
@[simp, grind =]
theorem Papers.arxiv_2404_14892.neg_one_pow_mul_caputoDerivRightOrder
    (n : ℕ) (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f x =
      riemannLiouvilleIntegralRight ((n : ℝ) - α) b (iteratedDeriv n f) x := by
  rw [caputoDerivRightOrder_eq_riemannLiouvilleIntegralRight_iteratedDeriv, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Interval-integral formula for the left-sided Caputo derivative** (`\label{d3}`, line 187 of
`arXiv:2404.14892v1`): for $a \le x$,
$({}^C D_{a^+}^{n, \alpha} f)(x) =
\frac{1}{\Gamma(n - \alpha)} \int_a^x (x - t)^{n - \alpha - 1} f^{(n)}(t)\,\mathrm{d}t$. -/
theorem Papers.arxiv_2404_14892.caputoDerivOrder_eq_intervalIntegral
    {n : ℕ} {α a x : ℝ} (hax : a ≤ x) (f : ℝ → ℝ) :
    caputoDerivOrder n α a f x =
      (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ t in a..x, (x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t := by
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- **Interval-integral formula for the right-sided Caputo derivative** (lines 194–196 of
`arXiv:2404.14892v1`): for $x \le b$,
$({}^C D_{b^-}^{n, \alpha} f)(x) =
\frac{(-1)^n}{\Gamma(n - \alpha)} \int_x^b (t - x)^{n - \alpha - 1} f^{(n)}(t)\,\mathrm{d}t$. -/
theorem Papers.arxiv_2404_14892.caputoDerivRightOrder_eq_intervalIntegral
    {n : ℕ} {α b x : ℝ} (hxb : x ≤ b) (f : ℝ → ℝ) :
    caputoDerivRightOrder n α b f x =
      (-1 : ℝ) ^ n / Real.Gamma ((n : ℝ) - α) *
        ∫ t in x..b, (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t := by
  rw [caputoDerivRightOrder_def, riemannLiouvilleIntegralRight_def, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxb,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Scaled form of the left-sided Caputo derivative for $\alpha < n$ and $a \le x$:
$\Gamma(n - \alpha) ({}^C D_{a^+}^{n, \alpha} f)(x) =
\int_a^x (x - t)^{n - \alpha - 1} f^{(n)}(t)\,\mathrm{d}t$. -/
theorem Papers.arxiv_2404_14892.gamma_mul_caputoDerivOrder_eq_intervalIntegral
    {n : ℕ} {α a x : ℝ} (hα : α < (n : ℝ)) (hax : a ≤ x) (f : ℝ → ℝ) :
    Real.Gamma ((n : ℝ) - α) * caputoDerivOrder n α a f x =
      ∫ t in a..x, (x - t) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t := by
  have hG : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [caputoDerivOrder_eq_intervalIntegral hax, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]

/-- Scaled form of the right-sided Caputo derivative for $\alpha < n$ and $x \le b$:
$(-1)^n \Gamma(n - \alpha) ({}^C D_{b^-}^{n, \alpha} f)(x) =
\int_x^b (t - x)^{n - \alpha - 1} f^{(n)}(t)\,\mathrm{d}t$. -/
theorem Papers.arxiv_2404_14892.gamma_mul_caputoDerivRightOrder_eq_intervalIntegral
    {n : ℕ} {α b x : ℝ} (hα : α < (n : ℝ)) (hxb : x ≤ b) (f : ℝ → ℝ) :
    (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α) * caputoDerivRightOrder n α b f x =
      ∫ t in x..b, (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f t := by
  have hG : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [mul_comm ((-1 : ℝ) ^ n), mul_assoc, neg_one_pow_mul_caputoDerivRightOrder,
    riemannLiouvilleIntegralRight_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hxb, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul]
  field_simp [hG]

/-- **Exact evaluation at $\alpha = 0, n = 1$ (left-sided)**: for $a \le x$ and $f$ absolutely
continuous on $[a, x]$, $({}^C D_{a^+}^{1, 0} f)(x) = f(x) - f(a)$ (subtracting the initial value
$f(a)$, rather than returning $f(x)$). -/
theorem Papers.arxiv_2404_14892.caputoDerivOrder_one_zero_eq_sub
    {a x : ℝ} {f : ℝ → ℝ} (hax : a ≤ x) (hf : AbsolutelyContinuousOnInterval f a x) :
    caputoDerivOrder 1 0 a f x = f x - f a := by
  rw [caputoDerivOrder_eq_intervalIntegral hax]
  norm_num [Real.Gamma_one, iteratedDeriv_one]
  exact hf.integral_deriv_eq_sub

/-- **Exact evaluation at $\alpha = 0, n = 1$ (right-sided)**: for $x \le b$ and $f$ absolutely
continuous on $[x, b]$, $({}^C D_{b^-}^{1, 0} f)(x) = f(x) - f(b)$ (subtracting the terminal value
$f(b)$, rather than returning $f(x)$). -/
theorem Papers.arxiv_2404_14892.caputoDerivRightOrder_one_zero_eq_sub
    {b x : ℝ} {f : ℝ → ℝ} (hxb : x ≤ b) (hf : AbsolutelyContinuousOnInterval f x b) :
    caputoDerivRightOrder 1 0 b f x = f x - f b := by
  rw [caputoDerivRightOrder_eq_intervalIntegral hxb]
  norm_num [Real.Gamma_one, iteratedDeriv_one]
  linarith [hf.integral_deriv_eq_sub]

/-- **Counterexample to the $\alpha = 0, n = 1$ remark** (`arXiv:2404.14892v1`, lines 128–129 and
219–221): for the smooth affine function $f(t) = t + 1$ on $[0, 2]$ at $x = 1 \in (0, 2)$ with
$n = 1, \alpha = 0$, $({}^C D_{0^+}^{1, 0} f)(1) = 1 \neq -1 = ({}^C D_{2^-}^{1, 0} f)(1)$ and
neither equals $f(1) = 2$. -/
theorem Papers.arxiv_2404_14892.caputoDerivOrder_zero_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + 1
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      caputoDerivOrder 1 0 0 f 1 = 1 ∧
      caputoDerivRightOrder 1 0 2 f 1 = -1 ∧
      f 1 = 2 ∧
      caputoDerivOrder 1 0 0 f 1 ≠ caputoDerivRightOrder 1 0 2 f 1 ∧
      caputoDerivOrder 1 0 0 f 1 ≠ f 1 ∧
      caputoDerivRightOrder 1 0 2 f 1 ≠ f 1 := by
  dsimp only
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + 1) := contDiff_id.add contDiff_const
  have hcd1 : ContDiff ℝ (1 : ℕ) (fun t : ℝ ↦ t + 1) :=
    hcd.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hac_l : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t + 1) 0 1 :=
    hcd1.contDiffOn.absolutelyContinuousOnInterval
  have hac_r : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t + 1) 1 2 :=
    hcd1.contDiffOn.absolutelyContinuousOnInterval
  have hl : caputoDerivOrder 1 0 0 (fun t : ℝ ↦ t + 1) 1 = 1 := by
    rw [caputoDerivOrder_one_zero_eq_sub zero_le_one hac_l]; norm_num
  have hr : caputoDerivRightOrder 1 0 2 (fun t : ℝ ↦ t + 1) 1 = -1 := by
    rw [caputoDerivRightOrder_one_zero_eq_sub (by norm_num) hac_r]; norm_num
  exact ⟨hcd, hl, hr, by norm_num, by linarith, by linarith, by linarith⟩

end CaputoOperators

/-! ### 3. Integration-by-Parts Identities (Lemmas 1 and 2) -/

section FundamentalLemmas

open Papers.arxiv_2404_14892

/-- Affine change of variables on $[0, 1]$ for right-sided Caputo kernels ($x < y$):
$\int_0^1 (1 - t)^{\gamma - 1} g(t x + (1 - t) y)\,\mathrm{d}t =
(y - x)^{-\gamma} \int_x^y (u - x)^{\gamma - 1} g(u)\,\mathrm{d}u$. -/
private lemma Papers.arxiv_2404_14892.integral_one_sub_rpow_comp_affine_right
    {x y γ : ℝ} (hxy : x < y) {g : ℝ → ℝ} :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * g (t * x + (1 - t) * y)) =
      (y - x) ^ (-γ) * ∫ u in x..y, (u - x) ^ (γ - 1) * g u := by
  have hlen : 0 < y - x := sub_pos.mpr hxy
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun u : ℝ ↦ (u - x) ^ (γ - 1) * g u) (a := (0 : ℝ)) (b := 1)
    (by linarith : x - y ≠ 0) y
  simp only [mul_zero, zero_add, smul_eq_mul] at hcomp
  rw [show (x - y) * 1 + y = x by ring, intervalIntegral.integral_symm x y] at hcomp
  have hrewrite : (∫ t in (0 : ℝ)..1,
      ((x - y) * t + y - x) ^ (γ - 1) * g ((x - y) * t + y)) =
      (y - x) ^ (γ - 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * g (t * x + (1 - t) * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [show (x - y) * t + y - x = (y - x) * (1 - t) by ring,
      show (x - y) * t + y = t * x + (1 - t) * y by ring,
      Real.mul_rpow hlen.le h1t]
    ring
  rw [hrewrite] at hcomp
  have hcomp' : (y - x) * (y - x) ^ (γ - 1) *
      (∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * g (t * x + (1 - t) * y)) =
      ∫ u in x..y, (u - x) ^ (γ - 1) * g u := by
    have h := congrArg (fun z ↦ (x - y) * z) hcomp
    change (x - y) * ((y - x) ^ (γ - 1) * _) = (x - y) * ((x - y)⁻¹ * -_) at h
    rw [← mul_assoc (x - y) (x - y)⁻¹, mul_inv_cancel₀ (by linarith : x - y ≠ 0), one_mul] at h
    linarith
  have hpow : (y - x) ^ (-γ) * ((y - x) * (y - x) ^ (γ - 1)) = 1 := by
    rw [← mul_assoc, ← Real.rpow_add_one hlen.ne' (-γ), ← Real.rpow_add hlen]
    norm_num
  calc (∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * g (t * x + (1 - t) * y))
      = (y - x) ^ (-γ) * ((y - x) * (y - x) ^ (γ - 1)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * g (t * x + (1 - t) * y) := by
        rw [hpow, one_mul]
    _ = (y - x) ^ (-γ) * ((y - x) * (y - x) ^ (γ - 1) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * g (t * x + (1 - t) * y)) := by ring
    _ = (y - x) ^ (-γ) * ∫ u in x..y, (u - x) ^ (γ - 1) * g u := by rw [hcomp']

/-- Affine change of variables on $[0, 1]$ for left-sided Caputo kernels ($x < y$):
$\int_0^1 t^{\gamma - 1} g(t x + (1 - t) y)\,\mathrm{d}t =
(y - x)^{-\gamma} \int_x^y (y - u)^{\gamma - 1} g(u)\,\mathrm{d}u$. -/
private lemma Papers.arxiv_2404_14892.integral_rpow_comp_affine_left
    {x y γ : ℝ} (hxy : x < y) {g : ℝ → ℝ} :
    (∫ t in (0 : ℝ)..1, t ^ (γ - 1) * g (t * x + (1 - t) * y)) =
      (y - x) ^ (-γ) * ∫ u in x..y, (y - u) ^ (γ - 1) * g u := by
  have hlen : 0 < y - x := sub_pos.mpr hxy
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun u : ℝ ↦ (y - u) ^ (γ - 1) * g u) (a := (0 : ℝ)) (b := 1)
    (by linarith : x - y ≠ 0) y
  simp only [mul_zero, zero_add, smul_eq_mul] at hcomp
  rw [show (x - y) * 1 + y = x by ring, intervalIntegral.integral_symm x y] at hcomp
  have hrewrite : (∫ t in (0 : ℝ)..1,
      (y - ((x - y) * t + y)) ^ (γ - 1) * g ((x - y) * t + y)) =
      (y - x) ^ (γ - 1) * ∫ t in (0 : ℝ)..1, t ^ (γ - 1) * g (t * x + (1 - t) * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    rw [show y - ((x - y) * t + y) = (y - x) * t by ring,
      show (x - y) * t + y = t * x + (1 - t) * y by ring,
      Real.mul_rpow hlen.le ht.1.le]
    ring
  rw [hrewrite] at hcomp
  have hcomp' : (y - x) * (y - x) ^ (γ - 1) *
      (∫ t in (0 : ℝ)..1, t ^ (γ - 1) * g (t * x + (1 - t) * y)) =
      ∫ u in x..y, (y - u) ^ (γ - 1) * g u := by
    have h := congrArg (fun z ↦ (x - y) * z) hcomp
    change (x - y) * ((y - x) ^ (γ - 1) * _) = (x - y) * ((x - y)⁻¹ * -_) at h
    rw [← mul_assoc (x - y) (x - y)⁻¹, mul_inv_cancel₀ (by linarith : x - y ≠ 0), one_mul] at h
    linarith
  have hpow : (y - x) ^ (-γ) * ((y - x) * (y - x) ^ (γ - 1)) = 1 := by
    rw [← mul_assoc, ← Real.rpow_add_one hlen.ne' (-γ), ← Real.rpow_add hlen]
    norm_num
  calc (∫ t in (0 : ℝ)..1, t ^ (γ - 1) * g (t * x + (1 - t) * y))
      = (y - x) ^ (-γ) * ((y - x) * (y - x) ^ (γ - 1)) *
          ∫ t in (0 : ℝ)..1, t ^ (γ - 1) * g (t * x + (1 - t) * y) := by
        rw [hpow, one_mul]
    _ = (y - x) ^ (-γ) * ((y - x) * (y - x) ^ (γ - 1) *
          ∫ t in (0 : ℝ)..1, t ^ (γ - 1) * g (t * x + (1 - t) * y)) := by ring
    _ = (y - x) ^ (-γ) * ∫ u in x..y, (y - u) ^ (γ - 1) * g u := by rw [hcomp']

/-- **Lemma 2 (Right-Sided Caputo Integration-by-Parts Identity)** (`arXiv:2404.14892v1`, Lemma 2,
lines 259–271, citing Özdemir et al. `[20]`): for $a \le x < y \le b$ and $\alpha < n$, if
$f^{(n)}$ is differentiable on $[a, b]$ and $f^{(n+1)}$ is integrable on $[a, b]$, then
$$\frac{f^{(n)}(y)}{y - x} -
  \frac{(-1)^n \Gamma(n - \alpha + 1)}{(y - x)^{n - \alpha + 1}} ({}^C D_{y^-}^{n, \alpha} f)(x)
  = \int_0^1 (1 - t)^{n - \alpha} f^{(n+1)}(t x + (1 - t) y)\,\mathrm{d}t.$$ -/
theorem Papers.arxiv_2404_14892.lemma2_caputo_right_identity
    {n : ℕ} {α a b x y : ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hα : α < (n : ℝ))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b) :
    iteratedDeriv n f y / (y - x) -
      (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
        caputoDerivRightOrder n α y f x =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by
  set γ : ℝ := (n : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα
  have hlen : 0 < y - x := sub_pos.mpr hxy
  have hmaps : MapsTo (fun t : ℝ ↦ t * x + (1 - t) * y) (Icc 0 1) (Icc a b) := fun t ht ↦
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hcont_fn : ContinuousOn (iteratedDeriv n f) (Icc a b) := fun z hz ↦
    (hdiff z hz).continuousAt.continuousWithinAt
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
  let Φ : ℝ → ℝ := fun t ↦ (1 - t) ^ γ * iteratedDeriv n f (t * x + (1 - t) * y)
  have hcont_Φ : ContinuousOn Φ (Icc 0 1) := by
    refine ContinuousOn.mul ?_ (hcont_fn.comp (by fun_prop) hmaps)
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le
  have hder_Φ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ
      (-γ * (1 - t) ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y) +
        (x - y) * ((1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y))) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ γ) (-γ * (1 - t) ^ (γ - 1)) t :=
      (hd_sub.rpow_const (Or.inl h1t)).congr_deriv (by ring)
    have hmem : t * x + (1 - t) * y ∈ Icc a b := hmaps ⟨ht.1.le, ht.2.le⟩
    have hd_fn : HasDerivAt (iteratedDeriv n f)
        (iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) (t * x + (1 - t) * y) := by
      rw [iteratedDeriv_succ]
      exact (hdiff _ hmem).hasDerivAt
    have hd_aff : HasDerivAt (fun s : ℝ ↦ s * x + (1 - s) * y) (x - y) t :=
      (((hasDerivAt_id t).mul_const x).add (hd_sub.mul_const y)).congr_deriv (by ring)
    have hcomp_fn : HasDerivAt (fun s : ℝ ↦ iteratedDeriv n f (s * x + (1 - s) * y))
        (iteratedDeriv (n + 1) f (t * x + (1 - t) * y) * (x - y)) t :=
      HasDerivAt.comp (h₂ := iteratedDeriv n f) (h := fun s : ℝ ↦ s * x + (1 - s) * y)
        t hd_fn hd_aff
    exact (hd1.mul hcomp_fn).congr_deriv (by ring)
  have hint_term1 : IntervalIntegrable
      (fun t : ℝ ↦ -γ * (1 - t) ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y))
      volume 0 1 := by
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (γ - 1)) volume 0 1 := by
      simpa [sub_zero, sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)
          (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
    have hcont_comp : ContinuousOn (fun t : ℝ ↦ iteratedDeriv n f (t * x + (1 - t) * y))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hcont_fn.comp (by fun_prop) hmaps
    exact ((hpow_int.mul_continuousOn hcont_comp).const_mul (-γ)).congr fun t _ ↦ by ring
  have hint_term2 : IntervalIntegrable
      (fun t : ℝ ↦ (x - y) * ((1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)))
      volume 0 1 := by
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ γ) (uIcc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le
    exact (hint_aff.continuousOn_mul hcont_pow).const_mul (x - y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_Φ hder_Φ
    (hint_term1.add hint_term2)
  have hΦ1 : Φ 1 = 0 := by simp [Φ, Real.zero_rpow hγ.ne']
  have hΦ0 : Φ 0 = iteratedDeriv n f y := by simp [Φ]
  rw [hΦ1, hΦ0, zero_sub, intervalIntegral.integral_add hint_term1 hint_term2] at hftc
  have ht1_eval : (∫ t in (0 : ℝ)..1,
      -γ * (1 - t) ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y)) =
      -((-1 : ℝ) ^ n * Real.Gamma (γ + 1) * (y - x) ^ (-γ) *
        caputoDerivRightOrder n α y f x) := by
    have hpull : (∫ t in (0 : ℝ)..1,
        -γ * (1 - t) ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y)) =
        -γ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y) := by
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul (-γ) _
    rw [hpull, integral_one_sub_rpow_comp_affine_right hxy,
      ← gamma_mul_caputoDerivRightOrder_eq_intervalIntegral hα hxy.le f,
      Real.Gamma_add_one hγ.ne']
    change -γ * ((y - x) ^ (-γ) * ((-1 : ℝ) ^ n * Real.Gamma γ * caputoDerivRightOrder n α y f x)) =
      -((-1 : ℝ) ^ n * (γ * Real.Gamma γ) * (y - x) ^ (-γ) * caputoDerivRightOrder n α y f x)
    ring
  have ht2_eval : (∫ t in (0 : ℝ)..1,
      (x - y) * ((1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y))) =
      (x - y) * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) :=
    intervalIntegral.integral_const_mul (x - y) _
  rw [ht1_eval, ht2_eval] at hftc
  have hrpow_div : (y - x) ^ (-γ) / (y - x) = ((y - x) ^ (γ + 1))⁻¹ := by
    rw [div_eq_mul_inv, Real.rpow_neg hlen.le, Real.rpow_add_one hlen.ne' γ, mul_inv_rev,
      mul_comm]
  have hdiv := congrArg (fun z ↦ -z / (y - x)) hftc
  have hclean1 : -(-((-1 : ℝ) ^ n * Real.Gamma (γ + 1) * (y - x) ^ (-γ) *
        caputoDerivRightOrder n α y f x) +
      (x - y) * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) / (y - x) =
      (-1 : ℝ) ^ n * Real.Gamma (γ + 1) / (y - x) ^ (γ + 1) *
        caputoDerivRightOrder n α y f x +
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by
    have hxy_div : -(x - y) / (y - x) = 1 := by
      rw [neg_sub, div_self hlen.ne']
    calc _ = (-1 : ℝ) ^ n * Real.Gamma (γ + 1) * ((y - x) ^ (-γ) / (y - x)) *
              caputoDerivRightOrder n α y f x +
            (-(x - y) / (y - x)) * ∫ t in (0 : ℝ)..1,
              (1 - t) ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by ring
      _ = _ := by rw [hrpow_div, hxy_div, one_mul, div_eq_mul_inv]
  change _ = -(-iteratedDeriv n f y) / (y - x) at hdiv
  rw [hclean1, neg_neg] at hdiv
  linarith

/-- **Left-Sided Companion to Lemma 2**: for $a \le x < y \le b$ and $\alpha < n$, if $f^{(n)}$ is
differentiable on $[a, b]$ and $f^{(n+1)}$ is integrable on $[a, b]$, then
$$\frac{f^{(n)}(x)}{y - x} -
  \frac{\Gamma(n - \alpha + 1)}{(y - x)^{n - \alpha + 1}} ({}^C D_{x^+}^{n, \alpha} f)(y)
  = -\int_0^1 t^{n - \alpha} f^{(n+1)}(t x + (1 - t) y)\,\mathrm{d}t.$$ -/
theorem Papers.arxiv_2404_14892.lemma2_caputo_left_identity
    {n : ℕ} {α a b x y : ℝ} {f : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hα : α < (n : ℝ))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b) :
    iteratedDeriv n f x / (y - x) -
      Real.Gamma ((n : ℝ) - α + 1) / (y - x) ^ ((n : ℝ) - α + 1) *
        caputoDerivOrder n α x f y =
      -∫ t in (0 : ℝ)..1,
        t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by
  set γ : ℝ := (n : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα
  have hlen : 0 < y - x := sub_pos.mpr hxy
  have hmaps : MapsTo (fun t : ℝ ↦ t * x + (1 - t) * y) (Icc 0 1) (Icc a b) := fun t ht ↦
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hcont_fn : ContinuousOn (iteratedDeriv n f) (Icc a b) := fun z hz ↦
    (hdiff z hz).continuousAt.continuousWithinAt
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
  let Ψ : ℝ → ℝ := fun t ↦ t ^ γ * iteratedDeriv n f (t * x + (1 - t) * y)
  have hcont_Ψ : ContinuousOn Ψ (Icc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.le).mul
      (hcont_fn.comp (by fun_prop) hmaps)
  have hder_Ψ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ
      (γ * t ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y) +
        (x - y) * (t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y))) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * t ^ (γ - 1)) t :=
      Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht.1.ne')
    have hmem : t * x + (1 - t) * y ∈ Icc a b := hmaps ⟨ht.1.le, ht.2.le⟩
    have hd_fn : HasDerivAt (iteratedDeriv n f)
        (iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) (t * x + (1 - t) * y) := by
      rw [iteratedDeriv_succ]
      exact (hdiff _ hmem).hasDerivAt
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_aff : HasDerivAt (fun s : ℝ ↦ s * x + (1 - s) * y) (x - y) t :=
      (((hasDerivAt_id t).mul_const x).add (hd_sub.mul_const y)).congr_deriv (by ring)
    have hcomp_fn : HasDerivAt (fun s : ℝ ↦ iteratedDeriv n f (s * x + (1 - s) * y))
        (iteratedDeriv (n + 1) f (t * x + (1 - t) * y) * (x - y)) t :=
      HasDerivAt.comp (h₂ := iteratedDeriv n f) (h := fun s : ℝ ↦ s * x + (1 - s) * y)
        t hd_fn hd_aff
    exact (hd1.mul hcomp_fn).congr_deriv (by ring)
  have hint_term1 : IntervalIntegrable
      (fun t : ℝ ↦ γ * t ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y))
      volume 0 1 := by
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (γ - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)
    have hcont_comp : ContinuousOn (fun t : ℝ ↦ iteratedDeriv n f (t * x + (1 - t) * y))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hcont_fn.comp (by fun_prop) hmaps
    exact ((hpow_int.mul_continuousOn hcont_comp).const_mul γ).congr fun t _ ↦ by ring
  have hint_term2 : IntervalIntegrable
      (fun t : ℝ ↦ (x - y) * (t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)))
      volume 0 1 := by
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ γ) (uIcc 0 1) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.le
    exact (hint_aff.continuousOn_mul hcont_pow).const_mul (x - y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_Ψ hder_Ψ
    (hint_term1.add hint_term2)
  have hΨ1 : Ψ 1 = iteratedDeriv n f x := by simp [Ψ]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, Real.zero_rpow hγ.ne']
  rw [hΨ1, hΨ0, sub_zero, intervalIntegral.integral_add hint_term1 hint_term2] at hftc
  have ht1_eval : (∫ t in (0 : ℝ)..1,
      γ * t ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y)) =
      Real.Gamma (γ + 1) * (y - x) ^ (-γ) * caputoDerivOrder n α x f y := by
    have hpull : (∫ t in (0 : ℝ)..1,
        γ * t ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y)) =
        γ * ∫ t in (0 : ℝ)..1, t ^ (γ - 1) * iteratedDeriv n f (t * x + (1 - t) * y) := by
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul γ _
    rw [hpull, integral_rpow_comp_affine_left hxy,
      ← gamma_mul_caputoDerivOrder_eq_intervalIntegral hα hxy.le f,
      Real.Gamma_add_one hγ.ne']
    change γ * ((y - x) ^ (-γ) * (Real.Gamma γ * caputoDerivOrder n α x f y)) =
      (γ * Real.Gamma γ) * (y - x) ^ (-γ) * caputoDerivOrder n α x f y
    ring
  have ht2_eval : (∫ t in (0 : ℝ)..1,
      (x - y) * (t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y))) =
      (x - y) * ∫ t in (0 : ℝ)..1,
        t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) :=
    intervalIntegral.integral_const_mul (x - y) _
  rw [ht1_eval, ht2_eval] at hftc
  have hrpow_div : (y - x) ^ (-γ) / (y - x) = ((y - x) ^ (γ + 1))⁻¹ := by
    rw [div_eq_mul_inv, Real.rpow_neg hlen.le, Real.rpow_add_one hlen.ne' γ, mul_inv_rev,
      mul_comm]
  have hdiv := congrArg (fun z ↦ z / (y - x)) hftc
  have hclean : (Real.Gamma (γ + 1) * (y - x) ^ (-γ) * caputoDerivOrder n α x f y +
      (x - y) * ∫ t in (0 : ℝ)..1,
        t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y)) / (y - x) =
      Real.Gamma (γ + 1) / (y - x) ^ (γ + 1) * caputoDerivOrder n α x f y -
      ∫ t in (0 : ℝ)..1,
        t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by
    have hxy_div : (x - y) / (y - x) = -1 := by
      rw [show x - y = -(y - x) by ring, neg_div, div_self hlen.ne']
    calc _ = Real.Gamma (γ + 1) * ((y - x) ^ (-γ) / (y - x)) * caputoDerivOrder n α x f y +
            ((x - y) / (y - x)) * ∫ t in (0 : ℝ)..1,
              t ^ γ * iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by ring
      _ = _ := by rw [hrpow_div, hxy_div, neg_one_mul, ← sub_eq_add_neg, div_eq_mul_inv]
  change _ = iteratedDeriv n f x / (y - x) at hdiv
  rw [hclean] at hdiv
  linarith

/-- **Lemma 1 (Caputo Trapezoid Identity of Farid–Naqvi–Javed)** (`arXiv:2404.14892v1`, Lemma 1,
lines 240–257, with right-hand side argument $t a + (1 - t) b$ matching `[10]` and line 440): for
$a < b$ and $\alpha < n$, if $f^{(n)}$ is differentiable on $[a, b]$ and $f^{(n+1)}$ is integrable
on $[a, b]$, then
$$\frac{f^{(n)}(a) + f^{(n)}(b)}{2} -
  \frac{\Gamma(n - \alpha + 1)}{2 (b - a)^{n - \alpha}}
    \left[({}^C D_{a^+}^{n, \alpha} f)(b) + (-1)^n ({}^C D_{b^-}^{n, \alpha} f)(a)\right]$$
$$= \frac{b - a}{2} \int_0^1 \left[(1 - t)^{n - \alpha} - t^{n - \alpha}\right]
    f^{(n+1)}(t a + (1 - t) b)\,\mathrm{d}t.$$ -/
theorem Papers.arxiv_2404_14892.lemma1_caputo_trapezoid_identity
    {n : ℕ} {α a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : α < (n : ℝ))
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hint : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b) :
    (iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
      Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
        (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a) =
      (b - a) / 2 * ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
          iteratedDeriv (n + 1) f (t * a + (1 - t) * b) := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hr := lemma2_caputo_right_identity le_rfl hab le_rfl hα hdiff hint
  have hl := lemma2_caputo_left_identity le_rfl hab le_rfl hα hdiff hint
  have hint_aff : IntervalIntegrable
      (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) volume 0 1 := by
    have hlin : (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) =
        fun t ↦ iteratedDeriv (n + 1) f ((a - b) * t + b) := by
      ext t; congr 1; ring
    rw [hlin]
    have h1 := (hint.symm.comp_add_right b).comp_mul_left (c := a - b)
    simpa [sub_self, div_self (by linarith : a - b ≠ 0)] using h1
  have hγ : 0 < (n : ℝ) - α := sub_pos.mpr hα
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b))
      volume 0 1 :=
    hint_aff.continuousOn_mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ.le)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b))
      volume 0 1 :=
    hint_aff.continuousOn_mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.le)
  have hsub_int : (∫ t in (0 : ℝ)..1,
      ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
        iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) =
      (∫ t in (0 : ℝ)..1,
        (1 - t) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) -
      (∫ t in (0 : ℝ)..1,
        t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) := by
    have hcongr : (fun t : ℝ ↦
        ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
          iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) =
        fun t ↦ (1 - t) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b) -
          t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b) := by
      ext t; exact sub_mul _ _ _
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2]
  have hl' : (∫ t in (0 : ℝ)..1,
      t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f (t * a + (1 - t) * b)) =
      -(iteratedDeriv n f a / (b - a) -
        Real.Gamma ((n : ℝ) - α + 1) / (b - a) ^ ((n : ℝ) - α + 1) *
          caputoDerivOrder n α a f b) := by
    linarith [hl]
  rw [hsub_int, ← hr, hl']
  have hpow : (b - a) ^ ((n : ℝ) - α + 1) = (b - a) * (b - a) ^ ((n : ℝ) - α) := by
    rw [Real.rpow_add_one hlen.ne', mul_comm]
  rw [hpow]
  have hrpow_ne : (b - a) ^ ((n : ℝ) - α) ≠ 0 := (Real.rpow_pos_of_pos hlen _).ne'
  field_simp [hlen.ne', hrpow_ne]
  ring

/-- **Counterexample to the unbound $(x, y)$ misprint in Lemma 1** (`arXiv:2404.14892v1`, line 252):
for $f(t) = t^3$ ($C^\infty$ on $\mathbb{R}$), $n = 1$, $\alpha = 1/2$, $[a, b] = [0, 2]$, and
sub-points $x = 0, y = 1 \in [0, 2]$ ($x < y$), the left-hand side of Lemma 1 depends only on
$(a, b)$ and equals $8/5$, whereas the literal right-hand side with $f^{(n+1)}(t x + (1 - t) y)$
evaluates to $4/5 \neq 8/5$. -/
theorem Papers.arxiv_2404_14892.lemma1_unbound_xy_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 3
    let n : ℕ := 1
    let α : ℝ := 1 / 2
    let a : ℝ := 0
    let b : ℝ := 2
    let x : ℝ := 0
    let y : ℝ := 1
    ContDiff ℝ (⊤ : ℕ∞) f ∧ a < b ∧ x ∈ Icc a b ∧ y ∈ Icc a b ∧ x < y ∧
      (iteratedDeriv n f a + iteratedDeriv n f b) / 2 -
        Real.Gamma ((n : ℝ) - α + 1) / (2 * (b - a) ^ ((n : ℝ) - α)) *
          (caputoDerivOrder n α a f b + (-1 : ℝ) ^ n * caputoDerivRightOrder n α b f a) ≠
        (b - a) / 2 * ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ ((n : ℝ) - α) - t ^ ((n : ℝ) - α)) *
            iteratedDeriv (n + 1) f (t * x + (1 - t) * y) := by
  dsimp only
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t ^ 3) := contDiff_id.pow 3
  refine ⟨hcd, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_⟩
  have hder2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) = fun t ↦ 6 * t := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦ s ^ 3) = fun s ↦ 3 * s ^ 2 := by
      ext s; rw [(hasDerivAt_pow 3 s).deriv]; simp
    rw [hd1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul 3
    rw [hd2.deriv]; ring
  have hdiff1 : ∀ z ∈ Icc (0 : ℝ) 2,
      DifferentiableAt ℝ (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3)) z := fun z _ ↦ by
    have hc1 : ContDiff ℝ (1 : ℕ) (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3)) := by
      simpa using (hcd.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).iterate_deriv' 1 1
    exact hc1.differentiable one_ne_zero z
  have hint2 : IntervalIntegrable (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3)) volume 0 2 := by
    rw [hder2]; exact (continuous_const.mul continuous_id').intervalIntegrable 0 2
  rw [lemma1_caputo_trapezoid_identity (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ)) hdiff1 hint2]
  rw [hder2]
  have heq2 : (∫ t in (0 : ℝ)..1,
      ((1 - t) ^ (((1 : ℕ) : ℝ) - 1 / 2) - t ^ (((1 : ℕ) : ℝ) - 1 / 2)) *
        (6 * (t * 0 + (1 - t) * 2))) =
      2 * ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ ((1 : ℝ) / 2) - t ^ ((1 : ℝ) / 2)) * (6 * (1 - t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    norm_num; ring
  have heq1 : (∫ t in (0 : ℝ)..1,
      ((1 - t) ^ (((1 : ℕ) : ℝ) - 1 / 2) - t ^ (((1 : ℕ) : ℝ) - 1 / 2)) *
        (6 * (t * 0 + (1 - t) * 1))) =
      ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ ((1 : ℝ) / 2) - t ^ ((1 : ℝ) / 2)) * (6 * (1 - t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    norm_num
  rw [heq2, heq1]
  have hi1 : (∫ t in (0 : ℝ)..1, (1 - t) ^ ((1 : ℝ) / 2) * (6 * (1 - t))) = 12 / 5 := by
    have hcongr : EqOn (fun t : ℝ ↦ (1 - t) ^ ((1 : ℝ) / 2) * (6 * (1 - t)))
        (fun t : ℝ ↦ 6 * (t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((5 : ℝ) / 2 - 1))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      dsimp only
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
        show (5 : ℝ) / 2 - 1 = 1 / 2 + 1 by norm_num,
        Real.rpow_add' h1t (by norm_num), Real.rpow_one]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      TauCeti.integral_rpow_mul_one_sub_rpow zero_lt_one (by norm_num),
      ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  have hi2 : (∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) / 2) * (6 * (1 - t))) = 8 / 5 := by
    have hcongr : EqOn (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * (6 * (1 - t)))
        (fun t : ℝ ↦ 6 * (t ^ ((3 : ℝ) / 2 - 1) * (1 - t) ^ ((2 : ℝ) - 1))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro t _
      dsimp only
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num),
      ProbabilityTheory.beta_comm,
      show (2 : ℝ) = 1 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num),
      ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  have hint_a : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ ((1 : ℝ) / 2) * (6 * (1 - t))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
      Or.inr (by norm_num)).mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hint_b : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * (6 * (1 - t))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hval : (∫ t in (0 : ℝ)..1,
      ((1 - t) ^ ((1 : ℝ) / 2) - t ^ ((1 : ℝ) / 2)) * (6 * (1 - t))) = 4 / 5 := by
    have hcongr : (fun t : ℝ ↦ ((1 - t) ^ ((1 : ℝ) / 2) - t ^ ((1 : ℝ) / 2)) * (6 * (1 - t))) =
        fun t ↦ (1 - t) ^ ((1 : ℝ) / 2) * (6 * (1 - t)) -
          t ^ ((1 : ℝ) / 2) * (6 * (1 - t)) := by
      ext t; exact sub_mul _ _ _
    rw [hcongr, intervalIntegral.integral_sub hint_a hint_b, hi1, hi2]
    norm_num
  rw [hval]
  norm_num

end FundamentalLemmas

/-! ### 4. Reusable Unit-Interval Kernel & Beta Evaluations -/

section KernelEvaluations

open Papers.arxiv_2404_14892

/-- Evaluation of $\int_0^1 (1 - t)^\gamma\,\mathrm{d}t = \frac{1}{\gamma + 1}$ for
$\gamma > -1$. -/
theorem Papers.arxiv_2404_14892.integral_one_sub_rpow {γ : ℝ} (hγ : -1 < γ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ γ) = 1 / (γ + 1) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ γ) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl hγ), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

/-- Evaluation of $\int_0^1 t (1 - t)^\gamma\,\mathrm{d}t = \mathrm{B}(2, \gamma + 1) =
\frac{1}{(\gamma + 1)(\gamma + 2)}$ for $\gamma > -1$. -/
theorem Papers.arxiv_2404_14892.integral_mul_one_sub_rpow {γ : ℝ} (hγ : -1 < γ) :
    (∫ t in (0 : ℝ)..1, t * (1 - t) ^ γ) = beta 2 (γ + 1) ∧
      beta 2 (γ + 1) = 1 / ((γ + 1) * (γ + 2)) := by
  have hcongr : EqOn (fun t : ℝ ↦ t * (1 - t) ^ γ)
      (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * (1 - t) ^ ((γ + 1) - 1)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t _
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, add_sub_cancel_right]
  have hint_eq : (∫ t in (0 : ℝ)..1, t * (1 - t) ^ γ) = beta 2 (γ + 1) := by
    rw [intervalIntegral.integral_congr hcongr]
    exact TauCeti.integral_rpow_mul_one_sub_rpow two_pos (by linarith)
  have hbeta_eq : beta 2 (γ + 1) = 1 / ((γ + 1) * (γ + 2)) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left one_ne_zero (by linarith),
      ProbabilityTheory.beta_one_left (by linarith),
      show 1 + (γ + 1) = γ + 2 by ring, one_div, one_div, one_div, mul_inv_rev]
    norm_num
  exact ⟨hint_eq, hbeta_eq⟩

/-- Beta shift identity used in Theorem 5 (`arXiv:2404.14892v1`, lines 628–629): for $\gamma > 0$,
$\mathrm{B}(2, \gamma + 1) = \frac{\gamma}{\gamma + 2} \mathrm{B}(2, \gamma)$. -/
theorem Papers.arxiv_2404_14892.beta_two_add_one_right {γ : ℝ} (hγ : 0 < γ) :
    beta 2 (γ + 1) = γ / (γ + 2) * beta 2 γ := by
  rw [ProbabilityTheory.beta_comm 2 (γ + 1),
    ProbabilityTheory.beta_add_one_left hγ.ne' (by linarith),
    ProbabilityTheory.beta_comm γ 2, add_comm γ 2]

/-- Interval integrability of $t \mapsto |1 - 2 t|^\gamma$ on $[0, 1]$ for $\gamma > -1$. -/
theorem Papers.arxiv_2404_14892.intervalIntegrable_abs_one_sub_two_mul_rpow
    {γ : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun t : ℝ ↦ |1 - 2 * t| ^ γ) volume 0 1 := by
  have hl := (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := (0 : ℝ)) (q := 1 / 2) (α := 0) (β := γ) neg_one_lt_zero hγ).const_mul ((2 : ℝ) ^ γ)
  have hr := (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := (1 / 2 : ℝ)) (q := 1) (α := γ) (β := 0) hγ neg_one_lt_zero).const_mul ((2 : ℝ) ^ γ)
  have hl' : IntervalIntegrable (fun t : ℝ ↦ |1 - 2 * t| ^ γ) volume 0 (1 / 2) := by
    refine hl.congr fun t _ ↦ ?_
    rw [Real.rpow_zero, one_mul, ← Real.mul_rpow two_pos.le (abs_nonneg _),
      show (2 : ℝ) * |t - 1 / 2| = |2 * t - 1| by
        rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul]; congr 1; ring,
      abs_sub_comm]
  have hr' : IntervalIntegrable (fun t : ℝ ↦ |1 - 2 * t| ^ γ) volume (1 / 2) 1 := by
    refine hr.congr fun t _ ↦ ?_
    rw [Real.rpow_zero, mul_one, ← Real.mul_rpow two_pos.le (abs_nonneg _),
      show (2 : ℝ) * |t - 1 / 2| = |2 * t - 1| by
        rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul]; congr 1; ring,
      abs_sub_comm]
  exact hl'.trans hr'

/-- Symmetric unit-interval power integral: for $\gamma > -1$,
$\int_0^1 |1 - 2 t|^\gamma\,\mathrm{d}t = \frac{1}{\gamma + 1}$. -/
theorem Papers.arxiv_2404_14892.integral_abs_one_sub_two_mul_rpow {γ : ℝ} (hγ : -1 < γ) :
    (∫ t in (0 : ℝ)..1, |1 - 2 * t| ^ γ) = 1 / (γ + 1) := by
  have hint_all := intervalIntegrable_abs_one_sub_two_mul_rpow hγ
  have hint_l : IntervalIntegrable (fun t : ℝ ↦ |1 - 2 * t| ^ γ) volume 0 (1 / 2) :=
    hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hint_r : IntervalIntegrable (fun t : ℝ ↦ |1 - 2 * t| ^ γ) volume (1 / 2) 1 :=
    hint_all.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hl : (∫ t in (0 : ℝ)..(1 / 2), |1 - 2 * t| ^ γ) = 1 / (2 * (γ + 1)) := by
    have hcongr : EqOn (fun t : ℝ ↦ |1 - 2 * t| ^ γ)
        (fun t : ℝ ↦ ((-2 : ℝ) * t + 1) ^ γ) (uIcc 0 (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      dsimp only
      rw [abs_of_nonneg (by linarith [ht.2]), show 1 - 2 * t = (-2) * t + 1 by ring]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ γ) (by norm_num : (-2 : ℝ) ≠ 0) 1]
    norm_num [smul_eq_mul]
    rw [intervalIntegral.integral_symm 0 1, integral_rpow (Or.inl hγ), Real.one_rpow,
      Real.zero_rpow (by linarith)]
    field_simp [show γ + 1 ≠ 0 by linarith]
    ring
  have hr : (∫ t in (1 / 2 : ℝ)..1, |1 - 2 * t| ^ γ) = 1 / (2 * (γ + 1)) := by
    have hcongr : EqOn (fun t : ℝ ↦ |1 - 2 * t| ^ γ)
        (fun t : ℝ ↦ ((2 : ℝ) * t + (-1)) ^ γ) (uIcc (1 / 2) 1) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1]),
        show 2 * t - 1 = 2 * t + (-1) by ring]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ γ) (by norm_num : (2 : ℝ) ≠ 0) (-1)]
    norm_num [smul_eq_mul]
    rw [integral_rpow (Or.inl hγ), Real.one_rpow, Real.zero_rpow (by linarith)]
    field_simp [show γ + 1 ≠ 0 by linarith]
    ring
  rw [hl, hr]
  field_simp [show γ + 1 ≠ 0 by linarith]
  ring

/-- Weighted symmetric unit-interval integral: for $\gamma > -1$,
$\int_0^1 t |1 - 2 t|^\gamma\,\mathrm{d}t = \frac{1}{2 (\gamma + 1)}$. -/
theorem Papers.arxiv_2404_14892.integral_mul_abs_one_sub_two_mul_rpow {γ : ℝ} (hγ : -1 < γ) :
    (∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ) = 1 / (2 * (γ + 1)) := by
  have hint_base := intervalIntegrable_abs_one_sub_two_mul_rpow hγ
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ t * |1 - 2 * t| ^ γ) volume 0 1 :=
    hint_base.continuousOn_mul continuousOn_id
  have hint_1t : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * |1 - 2 * t| ^ γ) volume 0 1 :=
    hint_base.continuousOn_mul (continuousOn_const.sub continuousOn_id)
  have hsym : (∫ t in (0 : ℝ)..1, (1 - t) * |1 - 2 * t| ^ γ) =
      ∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u * |1 - 2 * u| ^ γ) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 - 2 * (1 - t) = -(1 - 2 * t) by ring, abs_neg]
  have hsum : (∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ) +
      (∫ t in (0 : ℝ)..1, (1 - t) * |1 - 2 * t| ^ γ) = 1 / (γ + 1) := by
    rw [← intervalIntegral.integral_add hint_t hint_1t]
    have hcongr : (∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ + (1 - t) * |1 - 2 * t| ^ γ) =
        ∫ t in (0 : ℝ)..1, |1 - 2 * t| ^ γ :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, integral_abs_one_sub_two_mul_rpow hγ]
  rw [hsym] at hsum
  have hdiv : 2 * (∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ) = 1 / (γ + 1) := by linarith
  calc (∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ)
      = (2 * ∫ t in (0 : ℝ)..1, t * |1 - 2 * t| ^ γ) / 2 := by ring
    _ = (1 / (γ + 1)) / 2 := by rw [hdiv]
    _ = 1 / (2 * (γ + 1)) := by rw [div_div, mul_comm]

/-- Dual weighted symmetric unit-interval integral: for $\gamma > -1$,
$\int_0^1 (1 - t) |1 - 2 t|^\gamma\,\mathrm{d}t = \frac{1}{2 (\gamma + 1)}$. -/
theorem Papers.arxiv_2404_14892.integral_one_sub_mul_abs_one_sub_two_mul_rpow
    {γ : ℝ} (hγ : -1 < γ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * |1 - 2 * t| ^ γ) = 1 / (2 * (γ + 1)) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u * |1 - 2 * u| ^ γ) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) * |1 - 2 * (1 - t)| ^ γ) =
      ∫ t in (0 : ℝ)..1, (1 - t) * |1 - 2 * t| ^ γ :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show 1 - 2 * (1 - t) = -(1 - 2 * t) by ring, abs_neg]
  rw [← hcongr, hcomp, integral_mul_abs_one_sub_two_mul_rpow hγ]

end KernelEvaluations
