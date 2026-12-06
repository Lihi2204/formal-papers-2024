module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2404_04288.FiniteDifferenceDefs
public import Papers.arxiv_2404_04288.LaplaceDefs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PaperLib.FieldTheory.IsAlgClosed.Roots
import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev

/-!
# Newton Series Convergence for Laplace Transforms and Rational Functions

Formalizes the convergence theory for Newton series developed in Sections 1 and 2 of
`manuscript.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Summability of $\sum_{k=0}^\infty \left\|\binom{w}{k}\right\|$ when $\mathrm{Re}(w) > 0$,
   and the binomial series at $e^{-t} - 1$ for $t > 0$.
2. Convergence of Newton series for exponential-polynomials $P(w) e^{\lambda w}$ when
   $\|e^\lambda - 1\| < 1$ and $\mathrm{Im}(\lambda) \in (-\pi, \pi]$ (in particular for
   $\lambda = -b$ with $b \in [0, \log 2)$ and for polynomials).
3. **Theorem 2** (`theorem2_hasNewtonSeries`, `theorem2_hasNewtonSeries_of_cond`, and Section 1
   **Proposition 2** `prop2_hasNewtonSeries`): if $\mathcal{L}^{-1} f$ is a linear combination
   of locally integrable functions and $\delta^{(m)}(t - b)$ with $b \in [0, \log 2)$ and
   $z_0 \in \mathcal{A}_L(f)$, then the Newton series of $f$ centered at $z_0$ converges to
   $f(z)$ on the half-plane $\mathrm{Re}(z) > \mathrm{Re}(z_0)$.
4. **Corollary 2** (`corollary2_ratFunc_hasNewtonSeries`): every real-coefficient rational
   function $R \in \mathbb{R}(X)$ admits a convergent Newton series centered at $z_0$ on
   $\mathrm{Re}(z) > \mathrm{Re}(z_0)$ whenever $\mathrm{Re}(\sigma) < \mathrm{Re}(z_0)$ for
   every complex pole $\sigma$ of $R$ (strictly generalizing Corollary 2 by dropping the redundant
   $0 < \mathrm{Re}(z_0)$ restriction).
5. **Divergence & non-vacuity witnesses**: `sin_pi_newtonSeries_diverges` and
   `sin_pi_newtonSeries_partialSum_ne_tendsto` for $z \mapsto \sin(\pi z)$ at $z_0 = 0, z = 1/2$,
   together with concrete non-vacuity witnesses for Theorem 2 (`theorem2_nonvacuity_witness`) and
   Corollary 2 (`corollary2_nonvacuity_witness`).

## Source correspondence

In `manuscript.tex`:
- Interpolation property (`manuscript.tex:142`): `newtonSeries_partialSum_eq_self`.
- Remark (`manuscript.tex:144`): `sin_pi_newtonSeries_diverges`,
  `sin_pi_newtonSeries_partialSum_ne_tendsto`.
- Proposition 2 (`manuscript.tex:145-147`): `prop2_hasNewtonSeries`.
- Theorem 2 (`manuscript.tex:288-360`): `theorem2_hasNewtonSeries`,
  `theorem2_hasNewtonSeries_of_cond`.
- Corollary 2 (`manuscript.tex:362-384`, generalized): `corollary2_ratFunc_hasNewtonSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset MeasureTheory Polynomial Set TopologicalSpace
open scoped Distributions Topology

/-! ### Binomial coefficients and summability for `Re(w) > 0` -/

/-- Recurrence relation for generalized binomial coefficients:
$\binom{w}{k+1} = \binom{w}{k} \cdot \frac{w - k}{k + 1}$. -/
theorem ringChoose_succ (w : ℂ) (k : ℕ) :
    Ring.choose w (k + 1) = Ring.choose w k * ((w - (k : ℂ)) / ((k : ℂ) + 1)) := by
  have hk1 : ((k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
  apply mul_left_cancel₀ hk1
  have hL : ((k + 1).factorial : ℂ) * Ring.choose w (k + 1) =
      (descPochhammer ℤ (k + 1)).smeval w := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hR : ((k + 1).factorial : ℂ) * (Ring.choose w k * ((w - (k : ℂ)) / ((k : ℂ) + 1))) =
      (descPochhammer ℤ k).smeval w * (w - (k : ℂ)) := by
    have hk_eq : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hden : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hpoch : (descPochhammer ℤ k).smeval w = (k.factorial : ℂ) * Ring.choose w k := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    rw [hk_eq, hpoch]
    field_simp [hden]
  rw [hL, hR, descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast,
    pow_one, pow_zero, nsmul_one]

private lemma norm_sub_nat_le_sub_half_re {w : ℂ} (hw : 0 < w.re) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ (w.re / 2 : ℝ) ≤ (K₀ : ℝ) ∧
      ∀ k ≥ K₀, ‖w - (k : ℂ)‖ ≤ (k : ℝ) - w.re / 2 := by
  set δ : ℝ := w.re / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (‖w‖ ^ 2 / (2 * δ))
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge δ
  let K₀ : ℕ := max 1 (max K₁ K₂)
  have hK₀_1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_K₁ : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀_K₂ : K₂ ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hK₀_re : δ ≤ (K₀ : ℝ) := hK₂.trans (by exact_mod_cast hK₀_K₂)
  refine ⟨K₀, hK₀_1, hK₀_re, fun k hk ↦ ?_⟩
  have hkK₁ : ‖w‖ ^ 2 / (2 * δ) ≤ (k : ℝ) := hK₁.trans (by exact_mod_cast hK₀_K₁.trans hk)
  have hkδ : δ ≤ (k : ℝ) := hK₂.trans (by exact_mod_cast hK₀_K₂.trans hk)
  have hnonneg : 0 ≤ (k : ℝ) - δ := sub_nonneg.mpr hkδ
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ‖w - (k : ℂ)‖ ^ 2 = (k : ℝ) ^ 2 - 4 * δ * (k : ℝ) + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero]
    have hnorm : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : w.re = 2 * δ := by dsimp [δ]; ring
    rw [hnorm, hre]
    ring
  have h2δ : ‖w‖ ^ 2 ≤ 2 * δ * (k : ℝ) := by
    have := (div_le_iff₀' (by positivity : 0 < 2 * δ)).mp hkK₁
    linarith
  rw [hsq]
  nlinarith

/-- For $\mathrm{Re}(w) > 0$, the series $\sum_{k=0}^\infty \left\|\binom{w}{k}\right\|$
converges. -/
theorem summable_norm_ring_choose_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Summable (fun k : ℕ ↦ ‖Ring.choose w k‖) := by
  set δ : ℝ := w.re / 2
  set α : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hα : 1 < α := by linarith
  obtain ⟨K₀, hK₀_pos, hK₀_re, hbound⟩ := norm_sub_nat_le_sub_half_re hw
  have hstep : ∀ k ≥ K₀,
      ‖Ring.choose w (k + 1)‖ * ((k + 1 : ℕ) : ℝ) ^ α ≤
        ‖Ring.choose w k‖ * (k : ℝ) ^ α := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le hK₀_pos hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hk_sub_nonneg : 0 ≤ (k : ℝ) - δ := sub_nonneg.mpr (hK₀_re.trans (by exact_mod_cast hk))
    have hbern : ((k : ℝ) - δ) / ((k : ℝ) + 1) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ α := by
      have hs : (-1 : ℝ) ≤ -((k : ℝ) + 1)⁻¹ := by
        rw [neg_le_neg_iff]
        exact inv_le_one_of_one_le₀ (by linarith)
      have hb := one_add_mul_self_le_rpow_one_add hs hα.le
      have hlhs : 1 + α * -((k : ℝ) + 1)⁻¹ = ((k : ℝ) - δ) / ((k : ℝ) + 1) := by
        dsimp [α, δ]; field_simp [hk1_pos.ne']; ring
      have hrhs : 1 + -((k : ℝ) + 1)⁻¹ = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      rwa [hlhs, hrhs] at hb
    have hnorm_succ : ‖Ring.choose w (k + 1)‖ ≤
        ‖Ring.choose w k‖ * (((k : ℝ) - δ) / ((k : ℝ) + 1)) := by
      rw [ringChoose_succ, norm_mul, norm_div]
      have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        have hc : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hk1_pos.le]
      rw [hden]
      gcongr
      exact hbound k hk
    have hpow_div : ((k : ℝ) / ((k : ℝ) + 1)) ^ α * ((k : ℝ) + 1) ^ α = (k : ℝ) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_cancel₀ _ hk1_pos.ne']
    calc ‖Ring.choose w (k + 1)‖ * ((k + 1 : ℕ) : ℝ) ^ α
        ≤ (‖Ring.choose w k‖ * (((k : ℝ) - δ) / ((k : ℝ) + 1))) * ((k : ℝ) + 1) ^ α := by
          push_cast; gcongr
      _ ≤ (‖Ring.choose w k‖ * ((k : ℝ) / ((k : ℝ) + 1)) ^ α) * ((k : ℝ) + 1) ^ α := by
          gcongr
      _ = ‖Ring.choose w k‖ * (((k : ℝ) / ((k : ℝ) + 1)) ^ α * ((k : ℝ) + 1) ^ α) := by ring
      _ = ‖Ring.choose w k‖ * (k : ℝ) ^ α := by rw [hpow_div]
  have hmono : ∀ n : ℕ,
      ‖Ring.choose w (n + K₀)‖ * ((n + K₀ : ℕ) : ℝ) ^ α ≤
        ‖Ring.choose w K₀‖ * (K₀ : ℝ) ^ α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : K₀ ≤ n + K₀ := Nat.le_add_left _ _
      have hsucc : n + 1 + K₀ = (n + K₀) + 1 := by omega
      rw [hsucc]
      exact (hstep (n + K₀) hle).trans ih
  let C : ℝ := ‖Ring.choose w K₀‖ * (K₀ : ℝ) ^ α
  have hC : 0 ≤ C := by positivity
  have hdom : Summable (fun k : ℕ ↦ C * (k : ℝ) ^ (-α)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  refine (summable_nat_add_iff K₀).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff K₀).mpr hdom)
  have hkn_pos : (0 : ℝ) < ((n + K₀ : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hK₀_pos (Nat.le_add_left K₀ n)
  calc ‖Ring.choose w (n + K₀)‖
      = (‖Ring.choose w (n + K₀)‖ * ((n + K₀ : ℕ) : ℝ) ^ α) *
          ((n + K₀ : ℕ) : ℝ) ^ (-α) := by
        rw [mul_assoc, ← Real.rpow_add hkn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * ((n + K₀ : ℕ) : ℝ) ^ (-α) := by
        gcongr
        exact hmono n

/-- Binomial series expansion at $e^{-t} - 1$ for $t > 0$:
$\sum_{k=0}^\infty \binom{w}{k} (e^{-t} - 1)^k = e^{-wt}$. -/
theorem hasSum_ring_choose_mul_exp_sub_one {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasSum (fun k : ℕ ↦ Ring.choose w k * (Complex.exp (-(t : ℂ)) - 1) ^ k)
      (Complex.exp (-w * (t : ℂ))) := by
  let x : ℂ := Complex.exp (-(t : ℂ)) - 1
  have hx_eq : x = (((Real.exp (-t) - 1 : ℝ) : ℂ)) := by
    simp [x, Complex.ofReal_exp]
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hx_norm : ‖x‖ < 1 := by
    rw [hx_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hexp_lt)]
    linarith
  have hx_ball : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hx_norm
  have hsum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := w)).hasSum hx_ball
  rw [zero_add] at hsum
  have h1x : 1 + x = ((Real.exp (-t) : ℝ) : ℂ) := by
    rw [hx_eq]; push_cast; ring
  have hpow : (1 + x) ^ w = Complex.exp (-w * (t : ℂ)) := by
    rw [h1x, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne')]
    have hlog : Complex.log ((Real.exp (-t) : ℝ) : ℂ) = ((-t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    rw [hlog]
    congr 1
    push_cast
    ring
  rw [hpow] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_fin]
  rfl

/-! ### Newton series of exponential-polynomials -/

private lemma norm_exp_neg_sub_one_lt_one_of_mem_Ico {b : ℝ}
    (hb : b ∈ Set.Ico (0 : ℝ) (Real.log 2)) :
    ‖Complex.exp (-(b : ℂ)) - 1‖ < 1 := by
  have hexp_le : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.1)
  have hexp_gt : (1 / 2 : ℝ) < Real.exp (-b) := by
    have h1 : -Real.log 2 < -b := neg_lt_neg hb.2
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    rw [← h2]
    exact Real.exp_lt_exp.mpr h1
  have hreal : Complex.exp (-(b : ℂ)) - 1 = (((Real.exp (-b) - 1 : ℝ) : ℂ)) := by
    simp [Complex.ofReal_exp]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hexp_le)]
  linarith

/-- Convergence of the Newton series of $w \mapsto e^{\lambda w}$ when
$\|e^\lambda - 1\| < 1$ and $\mathrm{Im}(\lambda) \in (-\pi, \pi]$. -/
theorem hasNewtonSeries_cexp_of_norm_lt_one {lam : ℂ} (hlam : ‖Complex.exp lam - 1‖ < 1)
    (him : lam.im ∈ Set.Ioc (-Real.pi) Real.pi) (z₀ z : ℂ) :
    HasNewtonSeries (fun w ↦ Complex.exp (lam * w)) z₀ z := by
  rw [hasNewtonSeries_iff]
  let x : ℂ := Complex.exp lam - 1
  have hx_ball : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hlam
  have hsum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := z - z₀)).hasSum hx_ball
  rw [zero_add] at hsum
  have hpow : (1 + x) ^ (z - z₀) = Complex.exp (lam * (z - z₀)) := by
    have h1x : 1 + x = Complex.exp lam := by dsimp [x]; ring
    rw [h1x, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero lam), Complex.log_exp him.1 him.2]
  rw [hpow] at hsum
  have hsum_mul := hsum.mul_left (Complex.exp (lam * z₀))
  have hexp_eq : Complex.exp (lam * z₀) * Complex.exp (lam * (z - z₀)) =
      Complex.exp (lam * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp_eq] at hsum_mul
  refine hsum_mul.congr_fun fun k ↦ ?_
  rw [newtonSeriesTerm_apply, forwardDiff_cexp]
  simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_fin,
    Complex.ofReal_one, mul_one]
  dsimp [x]
  ring

private lemma forwardDiff_one_ring_choose (m j : ℕ) (z₀ w : ℂ) :
    forwardDiff 1 j (fun u ↦ Ring.choose (u - z₀) m) w =
      if j ≤ m then Ring.choose (w - z₀) (m - j) else 0 := by
  induction j generalizing m w with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero =>
      rw [forwardDiff_succ_left]
      have hconst : (fun u : ℂ ↦ Ring.choose (u + (1 : ℝ) - z₀) 0 - Ring.choose (u - z₀) 0) =
          0 := by
        ext u; simp
      have hfd0 : forwardDiff 1 j (0 : ℂ → ℂ) w = 0 := by
        rw [forwardDiff_eq_sum]
        simp
      rw [hconst, hfd0]
      simp
    | succ m =>
      rw [forwardDiff_succ_left]
      have hstep : (fun u : ℂ ↦
            Ring.choose (u + (1 : ℝ) - z₀) (m + 1) - Ring.choose (u - z₀) (m + 1)) =
          fun u ↦ Ring.choose (u - z₀) m := by
        ext u
        have harg : u + (1 : ℝ) - z₀ = (u - z₀) + 1 := by push_cast; ring
        rw [harg, Ring.choose_succ_succ, add_sub_cancel_right]
      rw [hstep, ih m w]
      simp [Nat.succ_sub_succ_eq_sub]

/-- At the expansion center $z_0$,
$\Delta_1^j[w \mapsto \binom{w - z_0}{m}](z_0) = \delta_{j,m}$. -/
theorem forwardDiff_one_ring_choose_self (m j : ℕ) (z₀ : ℂ) :
    forwardDiff 1 j (fun w ↦ Ring.choose (w - z₀) m) z₀ = if j = m then 1 else 0 := by
  rw [forwardDiff_one_ring_choose, sub_self, Ring.choose_zero_ite]
  by_cases hjm : j ≤ m <;> by_cases heq : j = m <;> simp [hjm, heq]
  omega

/-- Convergence of the Newton series of $w \mapsto \binom{w - z_0}{m} e^{\lambda w}$ when
$\|e^\lambda - 1\| < 1$ and $\mathrm{Im}(\lambda) \in (-\pi, \pi]$. -/
theorem hasNewtonSeries_ring_choose_mul_cexp {lam : ℂ} (hlam : ‖Complex.exp lam - 1‖ < 1)
    (him : lam.im ∈ Set.Ioc (-Real.pi) Real.pi) (m : ℕ) (z₀ z : ℂ) :
    HasNewtonSeries (fun w ↦ Ring.choose (w - z₀) m * Complex.exp (lam * w)) z₀ z := by
  rw [hasNewtonSeries_iff]
  let x : ℂ := Complex.exp lam - 1
  have hx_ball : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hlam
  have hsum :=
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (z - z₀) - (m : ℂ))).hasSum hx_ball
  rw [zero_add] at hsum
  have hpow : (1 + x) ^ ((z - z₀) - (m : ℂ)) =
      Complex.exp (lam * ((z - z₀) - (m : ℂ))) := by
    have h1x : 1 + x = Complex.exp lam := by dsimp [x]; ring
    rw [h1x, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero lam), Complex.log_exp him.1 him.2]
  rw [hpow] at hsum
  let pre : ℂ := Ring.choose (z - z₀) m * Complex.exp (lam * (z₀ + (m : ℂ)))
  have hsum_mul := hsum.mul_left pre
  have htarget : pre * Complex.exp (lam * ((z - z₀) - (m : ℂ))) =
      Ring.choose (z - z₀) m * Complex.exp (lam * z) := by
    dsimp [pre]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [htarget] at hsum_mul
  have hshift :
      HasSum (fun r : ℕ ↦ newtonSeriesTerm
        (fun w ↦ Ring.choose (w - z₀) m * Complex.exp (lam * w)) z₀ z (r + m))
        (Ring.choose (z - z₀) m * Complex.exp (lam * z)) := by
    refine hsum_mul.congr_fun fun r ↦ ?_
    rw [newtonSeriesTerm_apply, forwardDiff_leibniz]
    have hfd_sum :
        ∑ j ∈ Finset.range (r + m + 1),
          ((r + m).choose j : ℂ) * forwardDiff 1 j (fun w ↦ Ring.choose (w - z₀) m) z₀ *
            forwardDiff 1 (r + m - j) (fun w ↦ Complex.exp (lam * w))
              (z₀ + (j : ℂ) * (1 : ℝ)) =
          ((r + m).choose m : ℂ) * Complex.exp (lam * (z₀ + (m : ℂ))) * x ^ r := by
      have hm_mem : m ∈ Finset.range (r + m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single m]
      · rw [forwardDiff_one_ring_choose_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_one, Nat.add_sub_cancel, forwardDiff_cexp]
        simp [x]
        ring
      · intro j _ hj
        rw [forwardDiff_one_ring_choose_self, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
          mul_zero, zero_mul]
      · intro hnot; exact absurd hm_mem hnot
    rw [hfd_sum]
    simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
      Finset.card_fin]
    have hch := Ring.choose_smul_choose (z - z₀) (Nat.le_add_left m r)
    rw [Nat.add_sub_cancel, nsmul_eq_mul] at hch
    calc Ring.choose (z - z₀) (r + m) *
            (((r + m).choose m : ℂ) * Complex.exp (lam * (z₀ + (m : ℂ))) * x ^ r)
        = (((r + m).choose m : ℂ) * Ring.choose (z - z₀) (r + m)) *
            Complex.exp (lam * (z₀ + (m : ℂ))) * x ^ r := by ring
      _ = (Ring.choose (z - z₀) m * Ring.choose ((z - z₀) - (m : ℂ)) r) *
            Complex.exp (lam * (z₀ + (m : ℂ))) * x ^ r := by rw [hch]
      _ = pre * (Ring.choose (z - z₀ - (m : ℂ)) r * x ^ r) := by dsimp [pre]; ring
  refine (hasSum_nat_add_iff' m).mp ?_
  rw [Finset.sum_eq_zero]
  · rw [sub_zero]
    exact hshift.congr_fun fun n ↦ by rw [Nat.add_comm]
  · intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [newtonSeriesTerm_apply, forwardDiff_leibniz]
    have hzero :
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * forwardDiff 1 j (fun w ↦ Ring.choose (w - z₀) m) z₀ *
            forwardDiff 1 (k - j) (fun w ↦ Complex.exp (lam * w))
              (z₀ + (j : ℂ) * (1 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j ≠ m := by
        have := Finset.mem_range.mp hj
        omega
      rw [forwardDiff_one_ring_choose_self, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne),
        mul_zero, zero_mul]
    rw [hzero, mul_zero]

private noncomputable def choosePoly (z₀ : ℂ) (m : ℕ) : Polynomial ℂ :=
  ((m.factorial : ℂ)⁻¹ • (descPochhammer ℂ m)).comp (Polynomial.X - Polynomial.C z₀)

private lemma descPochhammer_monic_complex (m : ℕ) : (descPochhammer ℂ m).Monic := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (monic_X_sub_C (m : ℂ))

private lemma choosePoly_natDegree (z₀ : ℂ) (m : ℕ) : (choosePoly z₀ m).natDegree = m := by
  dsimp [choosePoly]
  have hm_ne : (m.factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m)
  rw [natDegree_comp, natDegree_X_sub_C, mul_one, natDegree_smul_of_smul_regular]
  · exact descPochhammer_natDegree ℂ m
  · exact fun _ _ h ↦ by simpa [smul_eq_mul, hm_ne] using h

private lemma choosePoly_leadingCoeff (z₀ : ℂ) (m : ℕ) :
    (choosePoly z₀ m).leadingCoeff = (m.factorial : ℂ)⁻¹ := by
  dsimp [choosePoly]
  rw [leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
    (monic_X_sub_C z₀).leadingCoeff, one_pow, mul_one, leadingCoeff_smul_of_smul_regular]
  · rw [(descPochhammer_monic_complex m).leadingCoeff, smul_eq_mul, mul_one]
  · have hm_ne : (m.factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m)
    exact fun _ _ h ↦ by simpa [smul_eq_mul, hm_ne] using h

private lemma descPochhammer_smeval_int_eq_complex (m : ℕ) (r : ℂ) :
    (descPochhammer ℤ m).smeval r = (descPochhammer ℂ m).eval r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, descPochhammer_succ_right, eval_mul, eval_sub,
      eval_X, eval_natCast, smeval_sub, smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one]

private lemma choosePoly_eval (z₀ w : ℂ) (m : ℕ) :
    (choosePoly z₀ m).eval w = Ring.choose (w - z₀) m := by
  dsimp [choosePoly]
  rw [eval_comp, eval_sub, eval_X, eval_C, eval_smul, smul_eq_mul, Ring.choose_eq_smul,
    smul_eq_mul, descPochhammer_smeval_int_eq_complex]

private lemma exists_poly_eq_sum_choosePoly (z₀ : ℂ) :
    ∀ (d : ℕ) (P : Polynomial ℂ), P.natDegree ≤ d →
      ∃ c : ℕ → ℂ,
        ∀ w : ℂ, P.eval w = ∑ m ∈ Finset.range (d + 1), c m * Ring.choose (w - z₀) m := by
  intro d
  induction d with
  | zero =>
    intro P hP
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hP)
    refine ⟨fun _ ↦ a, fun w ↦ ?_⟩
    simp
  | succ d ih =>
    intro P hP
    let a : ℂ := P.coeff (d + 1) * ((d + 1).factorial : ℂ)
    let Q : Polynomial ℂ := P - Polynomial.C a * choosePoly z₀ (d + 1)
    have hQ_deg : Q.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkd | hk_gt
      · have hkeq : k = d + 1 := hkd.symm
        rw [hkeq]
        have hcoeff : (choosePoly z₀ (d + 1)).coeff (d + 1) = ((d + 1).factorial : ℂ)⁻¹ := by
          have hc := Polynomial.coeff_natDegree (p := choosePoly z₀ (d + 1))
          rwa [choosePoly_natDegree, choosePoly_leadingCoeff] at hc
        have hfac : ((d + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d + 1)
        rw [hcoeff]
        dsimp [a]
        field_simp [hfac]
      · have hk1 : P.natDegree < k := lt_of_le_of_lt hP hk_gt
        have hk2 : (choosePoly z₀ (d + 1)).natDegree < k := by
          rw [choosePoly_natDegree]; exact hk_gt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk1,
          Polynomial.coeff_eq_zero_of_natDegree_lt hk2, mul_zero]
    obtain ⟨c, hc⟩ := ih Q hQ_deg
    refine ⟨fun m ↦ if m = d + 1 then a else c m, fun w ↦ ?_⟩
    rw [Finset.sum_range_succ]
    have hsum : ∑ m ∈ Finset.range (d + 1),
        (if m = d + 1 then a else c m) * Ring.choose (w - z₀) m =
        ∑ m ∈ Finset.range (d + 1), c m * Ring.choose (w - z₀) m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ d + 1 := (Finset.mem_range.mp hm).ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsum, ← hc w]
    have hQeval : Q.eval w = P.eval w - a * Ring.choose (w - z₀) (d + 1) := by
      simp [Q, choosePoly_eval]
    rw [hQeval]
    ring

/-- Convergence of the Newton series of $w \mapsto P(w) e^{\lambda w}$ for any complex polynomial
$P$ when $\|e^\lambda - 1\| < 1$ and $\mathrm{Im}(\lambda) \in (-\pi, \pi]$. -/
theorem hasNewtonSeries_poly_mul_cexp {lam : ℂ} (hlam : ‖Complex.exp lam - 1‖ < 1)
    (him : lam.im ∈ Set.Ioc (-Real.pi) Real.pi) (P : Polynomial ℂ) (z₀ z : ℂ) :
    HasNewtonSeries (fun w ↦ P.eval w * Complex.exp (lam * w)) z₀ z := by
  obtain ⟨c, hc⟩ := exists_poly_eq_sum_choosePoly z₀ P.natDegree P le_rfl
  have hfun : (fun w ↦ P.eval w * Complex.exp (lam * w)) =
      fun w ↦ ∑ m ∈ Finset.range (P.natDegree + 1),
        c m * (Ring.choose (w - z₀) m * Complex.exp (lam * w)) := by
    ext w
    rw [hc w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfun]
  refine hasNewtonSeries_finset_sum (Finset.range (P.natDegree + 1)) _ fun m _ ↦ ?_
  exact hasNewtonSeries_const_mul (c m) (hasNewtonSeries_ring_choose_mul_cexp hlam him m z₀ z)

/-- Specialization of `hasNewtonSeries_poly_mul_cexp` to $\lambda = -b$ with $b \in [0, \log 2)$. -/
theorem hasNewtonSeries_poly_mul_cexp_neg_real {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) (Real.log 2))
    (P : Polynomial ℂ) (z₀ z : ℂ) :
    HasNewtonSeries (fun w ↦ P.eval w * Complex.exp (-(b : ℂ) * w)) z₀ z := by
  have him : (-(b : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  exact hasNewtonSeries_poly_mul_cexp (norm_exp_neg_sub_one_lt_one_of_mem_Ico hb) him P z₀ z

/-- The Newton series of any complex polynomial $P$ centered at any $z_0 \in \mathbb{C}$ converges
to $P(z)$ for all $z \in \mathbb{C}$. -/
theorem hasNewtonSeries_poly (P : Polynomial ℂ) (z₀ z : ℂ) :
    HasNewtonSeries (fun w ↦ P.eval w) z₀ z := by
  have hb0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (Real.log 2) := ⟨le_rfl, Real.log_pos one_lt_two⟩
  simpa using hasNewtonSeries_poly_mul_cexp_neg_real hb0 P z₀ z

/-- The $n$-th partial sum of the Newton series of any function $f : \mathbb{C} \to \mathbb{C}$
centered at $z_0$ agrees with $f$ at $z = z_0 + m$ for every $m \le n$. -/
theorem newtonSeries_partialSum_eq_self (f : ℂ → ℂ) (z₀ : ℂ) {m n : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1), newtonSeriesTerm f z₀ (z₀ + (m : ℂ)) k =
      f (z₀ + (m : ℂ)) := by
  have hgn := shift_eq_sum_fwdDiff_iter (h := (1 : ℂ)) f m z₀
  rw [nsmul_eq_mul, mul_one] at hgn
  rw [hgn]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [newtonSeriesTerm_apply, add_sub_cancel_left, Ring.choose_natCast,
      forwardDiff_apply, Complex.ofReal_one, nsmul_eq_mul]
  · intro k _ hknot
    have hlt : m < k := Nat.lt_of_not_ge fun hle ↦
      hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [newtonSeriesTerm_apply, add_sub_cancel_left, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

/-! ### Theorem 2 and Proposition 2 -/

private lemma hasNewtonSeries_laplaceFunc_of_mem_abs {m : ℝ → ℂ} {z₀ z : ℂ}
    (hz₀ : z₀ ∈ laplaceAbsConvSet m) (hz : z₀.re < z.re) :
    HasNewtonSeries (laplaceFunc m) z₀ z := by
  rw [hasNewtonSeries_iff]
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℂ := fun k t ↦
    Ring.choose (z - z₀) k * (Complex.exp (-z₀ * (t : ℂ)) * (Complex.exp (-(t : ℂ)) - 1) ^ k * m t)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have h1 := (lemma1_forwardDiff_laplace_abs (g := m) (f := laplaceFunc m)
      (fun _ _ ↦ rfl) k (h := 1) zero_le_one hz₀).1
    simpa [F, μ] using h1.const_mul (Ring.choose (z - z₀) k)
  have hz₀_int : Integrable (fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ)) * m t) μ :=
    (mem_laplaceAbsConvSet_iff m z₀).mp hz₀
  have hF_bound : ∀ k : ℕ, ∀ᵐ t ∂μ,
      ‖F k t‖ ≤ ‖Ring.choose (z - z₀) k‖ * ‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have hnorm_exp_sub : ‖Complex.exp (-(t : ℂ)) - 1‖ ≤ 1 := by
      have hreal : Complex.exp (-(t : ℂ)) - 1 = (((Real.exp (-t) - 1 : ℝ) : ℂ)) := by
        simp [Complex.ofReal_exp]
      have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hexp_lt)]
      linarith
    have hpow_le : ‖Complex.exp (-(t : ℂ)) - 1‖ ^ k ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hnorm_exp_sub
    calc ‖F k t‖
        = ‖Ring.choose (z - z₀) k‖ *
            (‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ * ‖Complex.exp (-(t : ℂ)) - 1‖ ^ k) := by
          dsimp [F]
          simp only [norm_mul, norm_pow]
          ring
      _ ≤ ‖Ring.choose (z - z₀) k‖ * (‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ * 1) := by
          gcongr
      _ = ‖Ring.choose (z - z₀) k‖ * ‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ := by ring
  have hF_sum : Summable fun k : ℕ ↦ ∫ t : ℝ, ‖F k t‖ ∂μ := by
    have hchoose_sum : Summable fun k : ℕ ↦ ‖Ring.choose (z - z₀) k‖ :=
      summable_norm_ring_choose_of_re_pos (by simpa [Complex.sub_re] using sub_pos.mpr hz)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hchoose_sum.mul_right (∫ t : ℝ, ‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ ∂μ))
    calc ∫ t : ℝ, ‖F k t‖ ∂μ
        ≤ ∫ t : ℝ, ‖Ring.choose (z - z₀) k‖ * ‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ ∂μ :=
          integral_mono_ae (hF_int k).norm (hz₀_int.norm.const_mul _) (hF_bound k)
      _ = ‖Ring.choose (z - z₀) k‖ * ∫ t : ℝ, ‖Complex.exp (-z₀ * (t : ℂ)) * m t‖ ∂μ :=
          integral_const_mul _ _
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm_eq : ∀ k : ℕ, ∫ t : ℝ, F k t ∂μ = newtonSeriesTerm (laplaceFunc m) z₀ z k := fun k ↦ by
    have h1 := (lemma1_forwardDiff_laplace_abs (g := m) (f := laplaceFunc m)
      (fun _ _ ↦ rfl) k (h := 1) zero_le_one hz₀).2
    rw [newtonSeriesTerm_apply, h1]
    have hmul := integral_const_mul (Ring.choose (z - z₀) k)
      (fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ)) * (Complex.exp (-(t : ℂ)) - 1) ^ k * m t)
      (μ := μ)
    simpa [F, μ] using hmul
  have hlim_eq : ∫ t : ℝ, (∑' k : ℕ, F k t) ∂μ = laplaceFunc m z := by
    rw [laplaceFunc_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have hbin := (hasSum_ring_choose_mul_exp_sub_one ht_pos (z - z₀)).mul_left
      (Complex.exp (-z₀ * (t : ℂ)) * m t)
    have hF_tsum : (∑' k : ℕ, F k t) =
        Complex.exp (-z₀ * (t : ℂ)) * m t * Complex.exp (-(z - z₀) * (t : ℂ)) := by
      refine HasSum.tsum_eq ?_
      refine hbin.congr_fun fun k ↦ ?_
      dsimp [F]
      ring
    rw [hF_tsum]
    calc Complex.exp (-z₀ * (t : ℂ)) * m t * Complex.exp (-(z - z₀) * (t : ℂ))
        = (Complex.exp (-z₀ * (t : ℂ)) * Complex.exp (-(z - z₀) * (t : ℂ))) * m t := by ring
      _ = Complex.exp (-z * (t : ℂ)) * m t := by
          rw [← Complex.exp_add]
          congr 2
          ring
  rw [← hlim_eq, show newtonSeriesTerm (laplaceFunc m) z₀ z = fun k ↦ ∫ t : ℝ, F k t ∂μ from
    funext fun k ↦ (hterm_eq k).symm]
  exact hsum_int

/-- If $T$ is a linear combination of locally integrable functions and Dirac derivatives
$\delta^{(m)}(t - b)$ with $b \in [0, \log 2)$, $f$ agrees with $\mathcal{L}[T]$ on
$\mathcal{A}_L(T)$, and $z_0 \in \mathcal{A}_L(T)$, then the Newton series of $f$ centered at
$z_0$ converges to $f(z)$ for every $z$ with $\mathrm{Re}(z) > \mathrm{Re}(z_0)$. -/
theorem theorem2_hasNewtonSeries
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ico (0 : ℝ) (Real.log 2)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ laplaceDistAbsConvSet T) (hz : z₀.re < z.re) :
    HasNewtonSeries f z₀ z := by
  obtain ⟨m, s, b, hm, hs, hT_eq⟩ := exists_reduced_laplaceSingularDecomp hT
  have hconv_eq : laplaceDistAbsConvSet T = laplaceAbsConvSet m :=
    laplaceDistAbsConvSet_eq_of_decomp hm hT_eq
  have hz₀_m : z₀ ∈ laplaceAbsConvSet m := hconv_eq ▸ hz₀
  let pSing : ℂ → ℂ := fun w ↦ ∑ p ∈ s, b p * (w ^ p.2 * Complex.exp (-(p.1 : ℂ) * w))
  have hpSing : HasNewtonSeries pSing z₀ z := by
    refine hasNewtonSeries_finset_sum s _ fun p hp ↦ ?_
    refine hasNewtonSeries_const_mul (b p) ?_
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using
      hasNewtonSeries_poly_mul_cexp_neg_real (hs p hp) (Polynomial.X ^ p.2) z₀ z
  have hreg : HasNewtonSeries (laplaceFunc m) z₀ z :=
    hasNewtonSeries_laplaceFunc_of_mem_abs hz₀_m hz
  have hsum : HasNewtonSeries (laplaceFunc m + pSing) z₀ z := hasNewtonSeries_add hreg hpSing
  have hagree : ∀ w : ℂ, z₀.re ≤ w.re → f w = (laplaceFunc m + pSing) w := fun w hw ↦ by
    have hw_T : w ∈ laplaceDistAbsConvSet T := laplaceDistAbsConvSet_mono_re hz₀ hw
    rw [hf w hw_T, laplaceDistTransform_eq_of_decomp hm hT_eq w]
    simp only [Pi.add_apply, pSing]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hasNewtonSeries_iff] at hsum ⊢
  rw [hagree z hz.le]
  refine hsum.congr_fun fun k ↦ ?_
  simp only [newtonSeriesTerm_apply]
  congr 1
  refine forwardDiff_congr fun j _ ↦ ?_
  have hj_re : z₀.re ≤ (z₀ + (j : ℂ) * (1 : ℝ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one, le_add_iff_nonneg_right]
    positivity
  exact hagree _ hj_re

/-- Conditional-transform Newton series convergence: if $T$ is a linear combination of locally
integrable functions and Dirac derivatives $\delta^{(m)}(t - b)$ with $b \in [0, \log 2)$, $f$
agrees with the conditional distributional Laplace transform on $\mathcal{C}_L(T)$, and
$z_0 \in \mathcal{A}_L(T)$, then the Newton series of $f$ centered at $z_0$ converges to $f(z)$
for $\mathrm{Re}(z) > \mathrm{Re}(z_0)$. -/
theorem theorem2_hasNewtonSeries_of_cond
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ico (0 : ℝ) (Real.log 2)) T)
    (hf : ∀ w ∈ laplaceDistCondConvSet T, f w = laplaceDistCondTransform T w)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ laplaceDistAbsConvSet T) (hz : z₀.re < z.re) :
    HasNewtonSeries f z₀ z := by
  refine theorem2_hasNewtonSeries hT (fun w hw ↦ ?_) hz₀ hz
  rw [hf w (laplaceDistAbsConvSet_subset_condConvSet T hw),
    laplaceDistCondTransform_eq_laplaceDistTransform_of_mem_abs hw]

/-- If $T$ is a linear combination of locally integrable functions and Dirac derivatives
$\delta^{(m)}(t - b)$ with $b \in [0, \log 2)$, $f$ agrees with $\mathcal{L}[T]$ on
$\mathcal{A}_L(T)$, and $z_0 \in \mathcal{A}_L(T)$, then the Newton series of $f$ centered at
$z_0$ converges to $f(z)$ for every $z$ with $\mathrm{Re}(z) > \mathrm{Re}(z_0)$. -/
theorem prop2_hasNewtonSeries
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ico (0 : ℝ) (Real.log 2)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ laplaceDistAbsConvSet T) (hz : z₀.re < z.re) :
    HasNewtonSeries f z₀ z :=
  theorem2_hasNewtonSeries hT hf hz₀ hz

/-! ### Corollary 2: Real rational functions -/

private noncomputable def poleKernel (coeff α : ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  (coeff / (j.factorial : ℂ)) * (t : ℂ) ^ j * Complex.exp (α * (t : ℂ))

private lemma exp_complex_mul_ofReal_eq_trig (a : ℂ) (t : ℝ) :
    Complex.exp (a * (t : ℂ)) =
      (Real.exp (a.re * t) * Real.cos (a.im * t) : ℂ) +
        Complex.I * (Real.exp (a.re * t) * Real.sin (a.im * t) : ℂ) := by
  have harg : a * (t : ℂ) = ((a.re * t : ℝ) : ℂ) + ((a.im * t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  push_cast
  ring

private lemma poleKernel_eq_trig (coeff α : ℂ) (j : ℕ) (t : ℝ) :
    poleKernel coeff α j t =
      (coeff / (j.factorial : ℂ)) *
        ((t : ℂ) ^ j * (Real.exp (α.re * t) : ℂ) * (Real.cos (α.im * t) : ℂ)) +
      (Complex.I * coeff / (j.factorial : ℂ)) *
        ((t : ℂ) ^ j * (Real.exp (α.re * t) : ℂ) * (Real.sin (α.im * t) : ℂ)) := by
  dsimp [poleKernel]
  rw [exp_complex_mul_ofReal_eq_trig]
  push_cast
  ring

private lemma continuous_poleKernel (coeff α : ℂ) (j : ℕ) :
    Continuous (poleKernel coeff α j) := by
  change Continuous fun t : ℝ ↦
    (coeff / (j.factorial : ℂ)) * (t : ℂ) ^ j * Complex.exp (α * (t : ℂ))
  fun_prop

private lemma poleKernel_locallyIntegrable (coeff α : ℂ) (j : ℕ) :
    LocallyIntegrable (poleKernel coeff α j) :=
  (continuous_poleKernel coeff α j).locallyIntegrable

private lemma mem_laplaceAbsConvSet_poleKernel (coeff α : ℂ) (j : ℕ) {w : ℂ} (hw : α.re < w.re) :
    w ∈ laplaceAbsConvSet (poleKernel coeff α j) := by
  rw [mem_laplaceAbsConvSet_iff]
  have hre : 0 < (w - α).re := by simpa [Complex.sub_re] using sub_pos.mpr hw
  have hint := (SelbergClass.integrableOn_pow_mul_exp_neg_mul_complex_Ioi j hre).const_mul
    (coeff / (j.factorial : ℂ))
  refine IntegrableOn.congr_fun hint (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp [poleKernel]
  calc (coeff / (j.factorial : ℂ)) * ((t : ℂ) ^ j * Complex.exp (-(w - α) * (t : ℂ)))
      = (coeff / (j.factorial : ℂ)) *
          ((t : ℂ) ^ j * (Complex.exp (-w * (t : ℂ)) * Complex.exp (α * (t : ℂ)))) := by
        rw [← Complex.exp_add]
        congr 3
        ring
    _ = Complex.exp (-w * (t : ℂ)) *
          ((coeff / (j.factorial : ℂ)) * (t : ℂ) ^ j * Complex.exp (α * (t : ℂ))) := by ring

private lemma laplaceFunc_poleKernel (coeff α : ℂ) (j : ℕ) {w : ℂ} (hw : α.re < w.re) :
    laplaceFunc (poleKernel coeff α j) w = coeff / (w - α) ^ (j + 1) := by
  rw [laplaceFunc_apply]
  have hre : 0 < (w - α).re := by simpa [Complex.sub_re] using sub_pos.mpr hw
  have heq : (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * poleKernel coeff α j t) =
      fun t : ℝ ↦ (coeff / (j.factorial : ℂ)) *
        ((t : ℂ) ^ j * Complex.exp (-(w - α) * (t : ℂ))) := by
    ext t
    dsimp [poleKernel]
    have hexp : Complex.exp (-(w - α) * (t : ℂ)) =
        Complex.exp (-w * (t : ℂ)) * Complex.exp (α * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [heq, integral_const_mul, SelbergClass.integral_pow_mul_exp_neg_mul_complex_Ioi j hre]
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hfac]

private lemma ratFunc_eval_eq_eval_div (R : RatFunc ℝ) (w : ℂ) :
    RatFunc.eval (algebraMap ℝ ℂ) w R =
      (R.num.map (algebraMap ℝ ℂ)).eval w / (R.denom.map (algebraMap ℝ ℂ)).eval w := by
  simp only [RatFunc.eval, Polynomial.eval_map]

private lemma mem_rootSet_map_iff {Q : ℝ[X]} (hQ : Q ≠ 0) (σ : ℂ) :
    σ ∈ (Q.map (algebraMap ℝ ℂ)).rootSet ℂ ↔ σ ∈ Q.rootSet ℂ := by
  have hQc : Q.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hQ
  rw [Polynomial.mem_rootSet_of_ne hQc, Polynomial.mem_rootSet_of_ne hQ, Polynomial.aeval_def,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r; simp
  rw [hcomp]

private lemma partial_fraction_taylor_term_eq {u : ℂ[X]} {α : ℂ} {m : ℕ}
    (hu : u.degree < (m : WithBot ℕ)) {w : ℂ} (hwa : w ≠ α) :
    u.eval w / (w - α) ^ m =
      ∑ k ∈ Finset.range m,
        ((u.comp (Polynomial.X + Polynomial.C α)).coeff k) / (w - α) ^ (m - 1 - k + 1) := by
  rcases m with _ | m
  · have hu0 : u = 0 := by
      by_contra hne
      have hge : (0 : WithBot ℕ) ≤ u.degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact hge.not_gt hu
    simp [hu0]
  · let u₁ : ℂ[X] := u.comp (Polynomial.X + Polynomial.C α)
    have hu₁_deg : u₁.natDegree < m + 1 := by
      by_cases hu0 : u = 0
      · simp [u₁, hu0]
      · have hu_deg : u.natDegree < m + 1 := by
          rw [Polynomial.degree_eq_natDegree hu0] at hu
          exact WithBot.coe_lt_coe.mp hu
        have hcomp : u₁.natDegree ≤ u.natDegree * (Polynomial.X + Polynomial.C α).natDegree :=
          Polynomial.natDegree_comp_le
        rw [Polynomial.natDegree_X_add_C, mul_one] at hcomp
        exact lt_of_le_of_lt hcomp hu_deg
    have heval : u.eval w = ∑ k ∈ Finset.range (m + 1), u₁.coeff k * (w - α) ^ k := by
      have hcomp : u.eval w = u₁.eval (w - α) := by
        dsimp [u₁]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          sub_add_cancel]
      rw [hcomp, Polynomial.eval_eq_sum_range' hu₁_deg (w - α)]
    rw [heval, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m + 1 := Finset.mem_range.mp hk
    have hexp : m + 1 = k + (m - k + 1) := by omega
    have hwa_ne : w - α ≠ 0 := sub_ne_zero.mpr hwa
    have hpow_ne : (w - α) ^ k ≠ 0 := pow_ne_zero k hwa_ne
    conv_lhs => rhs; rw [hexp, pow_add]
    dsimp [u₁]
    rw [mul_comm ((w - α) ^ k), mul_div_mul_right _ _ hpow_ne]

private lemma laplaceAbsConvSet_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    {z : ℂ} (hF : ∀ i ∈ s, z ∈ laplaceAbsConvSet (F i)) :
    z ∈ laplaceAbsConvSet (fun t ↦ ∑ i ∈ s, F i t) := by
  rw [mem_laplaceAbsConvSet_iff]
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * ∑ i ∈ s, F i t) =
      fun t : ℝ ↦ ∑ i ∈ s, (Complex.exp (-z * (t : ℂ)) * F i t) := by
    ext t; rw [Finset.mul_sum]
  rw [heq]
  exact integrable_finsetSum s fun i hi ↦ (mem_laplaceAbsConvSet_iff (F i) z).mp (hF i hi)

private lemma laplaceFunc_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    {z : ℂ} (hF : ∀ i ∈ s, z ∈ laplaceAbsConvSet (F i)) :
    laplaceFunc (fun t ↦ ∑ i ∈ s, F i t) z = ∑ i ∈ s, laplaceFunc (F i) z := by
  simp_rw [laplaceFunc_apply]
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * ∑ i ∈ s, F i t) =
      fun t : ℝ ↦ ∑ i ∈ s, (Complex.exp (-z * (t : ℂ)) * F i t) := by
    ext t; rw [Finset.mul_sum]
  rw [heq]
  exact integral_finsetSum s fun i hi ↦ (mem_laplaceAbsConvSet_iff (F i) z).mp (hF i hi)

/-- Let $R \in \mathbb{R}(X)$ be a rational function with real coefficients, and let
$z_0 \in \mathbb{C}$ satisfy $\mathrm{Re}(\sigma) < \mathrm{Re}(z_0)$ for every complex pole
$\sigma$ of $R$. Then the Newton series of $R$ centered at $z_0$ exists and converges to $R(z)$
for all $z \in \mathbb{C}$ with $\mathrm{Re}(z) > \mathrm{Re}(z_0)$. -/
theorem corollary2_ratFunc_hasNewtonSeries (R : RatFunc ℝ) {z₀ z : ℂ}
    (hz₀_poles : ∀ σ ∈ R.denom.rootSet ℂ, σ.re < z₀.re) (hz : z₀.re < z.re) :
    HasNewtonSeries (fun w : ℂ ↦ RatFunc.eval (algebraMap ℝ ℂ) w R) z₀ z := by
  let P : ℂ[X] := R.num.map (algebraMap ℝ ℂ)
  let Q : ℂ[X] := R.denom.map (algebraMap ℝ ℂ)
  have hQ_ne : Q ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr (RatFunc.denom_ne_zero R)
  let pPoly : ℂ[X] := P / Q
  let rRem : ℂ[X] := P % Q
  have hdiv_mod : Q * pPoly + rRem = P := EuclideanDomain.div_add_mod P Q
  have hrem_deg : rRem.degree < Q.degree := Polynomial.degree_mod_lt P hQ_ne
  obtain ⟨r, ⟨hr_deg, hr_eq⟩, _⟩ := Polynomial.existsUnique_partial_fractions hQ_ne hrem_deg
  have hQ_roots : ∀ a : Q.rootSet ℂ, (a : ℂ).re < z₀.re := fun a ↦
    hz₀_poles (a : ℂ) ((mem_rootSet_map_iff (RatFunc.denom_ne_zero R) (a : ℂ)).mp a.2)
  let term : Q.rootSet ℂ → ℕ → ℝ → ℂ := fun a k ↦
    poleKernel ((r a).comp (Polynomial.X + Polynomial.C (a : ℂ)) |>.coeff k) (a : ℂ)
      (Q.rootMultiplicity (a : ℂ) - 1 - k)
  let mKer : ℝ → ℂ := fun t ↦
    ∑ a : Q.rootSet ℂ, ∑ k ∈ Finset.range (Q.rootMultiplicity (a : ℂ)), term a k t
  have hm_loc : LocallyIntegrable mKer := by
    refine Continuous.locallyIntegrable ?_
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    exact continuous_poleKernel _ _ _
  have hm_abs : ∀ w : ℂ, z₀.re ≤ w.re → w ∈ laplaceAbsConvSet mKer := fun w hw ↦ by
    refine laplaceAbsConvSet_finset_sum Finset.univ _ fun a _ ↦
      laplaceAbsConvSet_finset_sum _ _ fun k _ ↦ ?_
    exact mem_laplaceAbsConvSet_poleKernel _ _ _ (lt_of_lt_of_le (hQ_roots a) hw)
  have hz₀_m : z₀ ∈ laplaceAbsConvSet mKer := hm_abs z₀ le_rfl
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := funcDist mKer
  have hT_decomp : IsLaplaceSingularDecomp (Set.Ico (0 : ℝ) (Real.log 2)) T :=
    isLaplaceSingularDecomp_of_reduced (s := ∅) (b := 0) hm_loc (by simp) (by simp [T])
  have hz₀_T : z₀ ∈ laplaceDistAbsConvSet T := by
    rwa [laplaceDistAbsConvSet_funcDist hm_loc]
  have hLap_ns : HasNewtonSeries (laplaceFunc mKer) z₀ z := by
    have hT_ns := theorem2_hasNewtonSeries (f := laplaceDistTransform T) hT_decomp
      (fun _ _ ↦ rfl) hz₀_T hz
    rw [hasNewtonSeries_iff] at hT_ns ⊢
    have heq_z : laplaceDistTransform T z = laplaceFunc mKer z :=
      laplaceDistTransform_funcDist hm_loc z
    rw [heq_z] at hT_ns
    refine hT_ns.congr_fun fun k ↦ ?_
    simp only [newtonSeriesTerm_apply]
    congr 1
    exact forwardDiff_congr fun j _ ↦ (laplaceDistTransform_funcDist hm_loc _).symm
  have hpoly_ns : HasNewtonSeries (fun w ↦ pPoly.eval w) z₀ z :=
    hasNewtonSeries_poly pPoly z₀ z
  have hsum_ns : HasNewtonSeries (fun w ↦ pPoly.eval w + laplaceFunc mKer w) z₀ z :=
    hasNewtonSeries_add hpoly_ns hLap_ns
  have hagree : ∀ w : ℂ, z₀.re ≤ w.re →
      RatFunc.eval (algebraMap ℝ ℂ) w R = pPoly.eval w + laplaceFunc mKer w := by
    intro w hw
    have hQw : Q.eval w ≠ 0 := by
      intro h0
      have hw_mem : w ∈ Q.rootSet ℂ :=
        (Polynomial.mem_rootSet_of_ne hQ_ne).mpr (by simpa [Polynomial.aeval_def] using h0)
      exact (lt_irrefl z₀.re) (lt_of_le_of_lt hw (hQ_roots ⟨w, hw_mem⟩))
    rw [ratFunc_eval_eq_eval_div]
    change P.eval w / Q.eval w = pPoly.eval w + laplaceFunc mKer w
    have hP_eval : P.eval w = Q.eval w * pPoly.eval w + rRem.eval w := by
      simpa [Polynomial.eval_add, Polynomial.eval_mul] using
        (congrArg (Polynomial.eval w) hdiv_mod).symm
    have hdiv_split : P.eval w / Q.eval w = pPoly.eval w + rRem.eval w / Q.eval w := by
      rw [hP_eval]
      field_simp [hQw]
    rw [hdiv_split]
    congr 1
    rw [Polynomial.eval_div_eval_eq_sum_rootSet_pow hr_eq hQw]
    have hLap_sum : laplaceFunc mKer w = ∑ a : Q.rootSet ℂ,
        ∑ k ∈ Finset.range (Q.rootMultiplicity (a : ℂ)), laplaceFunc (term a k) w := by
      have ha_abs : ∀ a ∈ (Finset.univ : Finset (Q.rootSet ℂ)),
          w ∈ laplaceAbsConvSet
            (fun t ↦ ∑ k ∈ Finset.range (Q.rootMultiplicity (a : ℂ)), term a k t) := by
        intro a _
        refine laplaceAbsConvSet_finset_sum _ _ fun k _ ↦
          mem_laplaceAbsConvSet_poleKernel _ _ _ (lt_of_lt_of_le (hQ_roots a) hw)
      rw [laplaceFunc_finset_sum Finset.univ _ ha_abs]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact laplaceFunc_finset_sum _ _ fun k _ ↦
        mem_laplaceAbsConvSet_poleKernel _ _ _ (lt_of_lt_of_le (hQ_roots a) hw)
    rw [hLap_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hwa : w ≠ (a : ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      linarith [hQ_roots a]
    rw [partial_fraction_taylor_term_eq (hr_deg a) hwa]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (laplaceFunc_poleKernel _ (a : ℂ) _ (lt_of_lt_of_le (hQ_roots a) hw)).symm
  rw [hasNewtonSeries_iff] at hsum_ns ⊢
  rw [hagree z hz.le]
  refine hsum_ns.congr_fun fun k ↦ ?_
  simp only [newtonSeriesTerm_apply]
  congr 1
  refine forwardDiff_congr fun j _ ↦ ?_
  have hj_re : z₀.re ≤ (z₀ + (j : ℂ) * (1 : ℝ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one, le_add_iff_nonneg_right]
    positivity
  exact hagree _ hj_re

/-! ### Divergence example and non-vacuity witnesses -/

/-- For every $z \in \mathbb{C}$ and $k \in \mathbb{N}$, the $k$-th term of the Newton series of
$w \mapsto \sin(\pi w)$ centered at $0$ vanishes as $\sin(\pi n) = 0$ for all $n \in \mathbb{N}$. -/
theorem newtonSeriesTerm_sin_pi_eq_zero (z : ℂ) (k : ℕ) :
    newtonSeriesTerm (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 z k = 0 := by
  rw [newtonSeriesTerm_apply, forwardDiff_eq_sum]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℂ) * Complex.sin ((Real.pi : ℂ) * (0 + (j : ℂ) * (1 : ℝ))) *
        (-1 : ℂ) ^ (k - j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsin : Complex.sin ((Real.pi : ℂ) * (0 + (j : ℂ) * (1 : ℝ))) = 0 := by
      have harg : (Real.pi : ℂ) * (0 + (j : ℂ) * (1 : ℝ)) = (((j : ℝ) * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    rw [hsin, mul_zero, zero_mul]
  rw [hsum, mul_zero]

/-- The Newton series of $w \mapsto \sin(\pi w)$ centered at $0$ vanishes identically and
therefore does not converge to $\sin(\pi / 2) = 1$ at $z = 1/2$. -/
theorem sin_pi_newtonSeries_diverges :
    ¬ HasNewtonSeries (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 (1 / 2) := by
  intro h
  rw [hasNewtonSeries_iff] at h
  have h0 : HasSum (newtonSeriesTerm (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 (1 / 2)) 0 := by
    have hz : (newtonSeriesTerm (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 (1 / 2)) = 0 :=
      funext (newtonSeriesTerm_sin_pi_eq_zero (1 / 2))
    rw [hz]
    exact hasSum_zero
  have heq := h.unique h0
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2)) = 1 := by
    have harg : (Real.pi : ℂ) * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hsin] at heq
  exact one_ne_zero heq

/-- Partial sums of the Newton series of $w \mapsto \sin(\pi w)$ centered at $0$ also fail to
converge to $\sin(\pi / 2) = 1$ at $z = 1 / 2$. -/
theorem sin_pi_newtonSeries_partialSum_ne_tendsto :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      newtonSeriesTerm (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 (1 / 2) k)
      atTop (𝓝 (Complex.sin ((Real.pi : ℂ) * (1 / 2)))) := by
  intro h
  have hzero :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        newtonSeriesTerm (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 (1 / 2) k) =
      fun _ ↦ 0 := by
    ext N
    exact Finset.sum_eq_zero fun k _ ↦ newtonSeriesTerm_sin_pi_eq_zero (1 / 2) k
  rw [hzero] at h
  have heq : (0 : ℂ) = Complex.sin ((Real.pi : ℂ) * (1 / 2)) :=
    tendsto_nhds_unique tendsto_const_nhds h
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2)) = 1 := by
    have harg : (Real.pi : ℂ) * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hsin] at heq
  exact zero_ne_one heq

/-- Non-vacuity witness for Laplace Newton series convergence: the distribution
$T = e^{-t} + \delta'(t - 1/2)$ satisfies `IsLaplaceSingularDecomp [0, log 2) T` with
$0 \in \mathcal{A}_L(T)$ and $\mathcal{L}[T](w) = (w + 1)^{-1} + w e^{-w/2}$, whose Newton series
centered at $0$ converges at $z = 1$. -/
theorem theorem2_nonvacuity_witness :
    let m : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ))
    let T : 𝓓'((⊤ : Opens ℝ), ℂ) := funcDist m + (1 : ℂ) • diracDerivDist 1 (1 / 2)
    IsLaplaceSingularDecomp (Set.Ico (0 : ℝ) (Real.log 2)) T ∧
      (0 : ℂ) ∈ laplaceDistAbsConvSet T ∧
      HasNewtonSeries
        (fun w : ℂ ↦ 1 / (w + 1) + Complex.exp (-(1 / 2 : ℂ) * w) * w) 0 1 := by
  let m : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ))
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := funcDist m + (1 : ℂ) • diracDerivDist 1 (1 / 2)
  have hm : LocallyIntegrable m := Continuous.locallyIntegrable (by dsimp [m]; fun_prop)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) (Real.log 2) :=
    ⟨by norm_num, by linarith [Real.log_two_gt_d9]⟩
  have hT_eq : T = funcDist m + ∑ p ∈ ({((1 / 2 : ℝ), 1)} : Finset (ℝ × ℕ)),
      (1 : ℂ) • diracDerivDist p.2 p.1 := by simp [T]
  have hdecomp : IsLaplaceSingularDecomp (Set.Ico (0 : ℝ) (Real.log 2)) T :=
    isLaplaceSingularDecomp_of_reduced hm (fun p hp ↦ by
      rw [Finset.mem_singleton] at hp; subst hp; exact hhalf) hT_eq
  have hz₀_m : (0 : ℂ) ∈ laplaceAbsConvSet m := by
    rw [mem_laplaceAbsConvSet_iff]
    have h1 := SelbergClass.integrableOn_pow_mul_exp_neg_mul_complex_Ioi 0 (w := 1) (by simp)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [m]
  have hz₀_T : (0 : ℂ) ∈ laplaceDistAbsConvSet T := by
    rwa [laplaceDistAbsConvSet_eq_of_decomp hm hT_eq]
  have hns : HasNewtonSeries
      (fun w : ℂ ↦ 1 / (w + 1) + Complex.exp (-(1 / 2 : ℂ) * w) * w) 0 1 := by
    refine theorem2_hasNewtonSeries hdecomp (fun w hw ↦ ?_) hz₀_T (by simp)
    rw [laplaceDistAbsConvSet_eq_of_decomp hm hT_eq, mem_laplaceAbsConvSet_iff] at hw
    have hw_re : 0 < (w + 1).re := by
      by_contra hle
      push Not at hle
      have hle' : w.re + 1 ≤ 0 := by simpa using hle
      have hge1 : ∀ t ∈ Set.Ioi (0 : ℝ),
          (1 : ℝ) ≤ ‖Complex.exp (-w * (t : ℂ)) * m t‖ := fun t ht ↦ by
        have ht_pos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
        have hexp : Complex.exp (-w * (t : ℂ)) * m t = Complex.exp (-(w + 1) * (t : ℂ)) := by
          dsimp [m]; rw [← Complex.exp_add]; congr 1; ring
        rw [hexp, Complex.norm_exp, Real.one_le_exp_iff]
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
          Complex.ofReal_re, Complex.neg_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
          mul_zero, sub_zero]
        nlinarith [hle', ht_pos]
      have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        hw.norm.mono' (Continuous.aestronglyMeasurable continuous_const)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
            simpa [Real.norm_of_nonneg zero_le_one] using hge1 t ht)
      have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) := by simp
      exact hnot hint1
    rw [laplaceDistTransform_eq_of_decomp hm hT_eq w, laplaceFunc_apply]
    have hint_eq : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * m t =
        1 / (w + 1) := by
      have hcalc : (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * m t) =
          fun t : ℝ ↦ (t : ℂ) ^ 0 * Complex.exp (-(w + 1) * (t : ℂ)) := by
        ext t
        dsimp [m]
        rw [pow_zero, one_mul, ← Complex.exp_add]
        congr 1
        ring
      rw [hcalc, SelbergClass.integral_pow_mul_exp_neg_mul_complex_Ioi 0 hw_re]
      simp
    rw [hint_eq]
    simp only [Finset.sum_singleton, one_mul, pow_one]
    congr 2
    push_cast
    ring
  exact ⟨hdecomp, hz₀_T, hns⟩

/-- Non-vacuity witness for rational Newton series convergence: the non-constant rational function
$R(X) = \frac{1}{(X - 1)^2 (X^2 + 1)} \in \mathbb{R}(X)$ has poles $\{1, i, -i\}$ (a double
real pole at $1$ and complex conjugate poles at $\pm i$), and its Newton series centered at
$z_0 = 2$ converges at $z = 3$. -/
theorem corollary2_nonvacuity_witness :
    let Q₀ : ℝ[X] := (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 1)
    let R : RatFunc ℝ := (1 : RatFunc ℝ) / (algebraMap ℝ[X] (RatFunc ℝ) Q₀)
    R.denom = Q₀ ∧
      (1 : ℂ) ∈ R.denom.rootSet ℂ ∧
      Complex.I ∈ R.denom.rootSet ℂ ∧
      (-Complex.I) ∈ R.denom.rootSet ℂ ∧
      R.denom.rootMultiplicity (1 : ℝ) = 2 ∧
      HasNewtonSeries (fun w : ℂ ↦ RatFunc.eval (algebraMap ℝ ℂ) w R) 2 3 := by
  let Q₀ : ℝ[X] := (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 1)
  let R : RatFunc ℝ := (1 : RatFunc ℝ) / (algebraMap ℝ[X] (RatFunc ℝ) Q₀)
  have hXsq : (Polynomial.X ^ 2 + (1 : ℝ[X])).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (1 : ℝ) (by norm_num : (2 : ℕ) ≠ 0)
  have hQ₀_monic : Q₀.Monic :=
    ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 2).mul hXsq
  have hQ₀_ne : Q₀ ≠ 0 := hQ₀_monic.ne_zero
  have hR_denom : R.denom = Q₀ := by
    have h := RatFunc.denom_div (1 : ℝ[X]) hQ₀_ne
    simp only [map_one] at h
    have hgcd : GCDMonoid.gcd (1 : ℝ[X]) Q₀ = 1 := by simp
    rw [hgcd, EuclideanDomain.div_one, hQ₀_monic.leadingCoeff, inv_one, map_one, one_mul] at h
    exact h
  have h1_mem : (1 : ℂ) ∈ R.denom.rootSet ℂ := by
    rw [hR_denom, Polynomial.mem_rootSet_of_ne hQ₀_ne]
    simp [Q₀]
  have hI_mem : Complex.I ∈ R.denom.rootSet ℂ := by
    rw [hR_denom, Polynomial.mem_rootSet_of_ne hQ₀_ne]
    simp [Q₀, Complex.I_sq]
  have hnegI_mem : (-Complex.I) ∈ R.denom.rootSet ℂ := by
    rw [hR_denom, Polynomial.mem_rootSet_of_ne hQ₀_ne]
    simp [Q₀, Complex.I_sq]
  have hmult1 : R.denom.rootMultiplicity (1 : ℝ) = 2 := by
    rw [hR_denom]
    have hmul : Q₀.rootMultiplicity 1 =
        ((Polynomial.X - 1 : ℝ[X]) ^ 2).rootMultiplicity 1 +
          (Polynomial.X ^ 2 + 1 : ℝ[X]).rootMultiplicity 1 :=
      Polynomial.rootMultiplicity_mul
        (mul_ne_zero (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)) hXsq.ne_zero)
    have h2 : ((Polynomial.X - 1 : ℝ[X]) ^ 2).rootMultiplicity 1 = 2 := by
      rw [← Polynomial.C_1, Polynomial.rootMultiplicity_X_sub_C_pow]
    have h0 : (Polynomial.X ^ 2 + 1 : ℝ[X]).rootMultiplicity 1 = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by norm_num : ¬ (Polynomial.X ^ 2 + 1 : ℝ[X]).IsRoot 1)
    rw [hmul, h2, h0, add_zero]
  have hpoles : ∀ σ ∈ R.denom.rootSet ℂ, σ.re < (2 : ℂ).re := by
    intro σ hσ
    rw [hR_denom, Polynomial.mem_rootSet_of_ne hQ₀_ne] at hσ
    have hev : (σ - 1) ^ 2 * (σ ^ 2 + 1) = 0 := by simpa [Q₀] using hσ
    rcases mul_eq_zero.mp hev with h1 | h2
    · have hσ1 : σ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
      subst hσ1; norm_num
    · have hfac : (σ - Complex.I) * (σ + Complex.I) = 0 := by
        calc (σ - Complex.I) * (σ + Complex.I) = σ ^ 2 - Complex.I ^ 2 := by ring
          _ = σ ^ 2 + 1 := by rw [Complex.I_sq]; ring
          _ = 0 := h2
      rcases mul_eq_zero.mp hfac with hi | hni
      · have hσI : σ = Complex.I := sub_eq_zero.mp hi
        subst hσI; norm_num
      · have hσnI : σ = -Complex.I := eq_neg_of_add_eq_zero_left hni
        subst hσnI; norm_num
  have hns : HasNewtonSeries (fun w : ℂ ↦ RatFunc.eval (algebraMap ℝ ℂ) w R) 2 3 :=
    corollary2_ratFunc_hasNewtonSeries R (z₀ := 2) (z := 3) hpoles (by norm_num)
  exact ⟨hR_denom, h1_mem, hI_mem, hnegI_mem, hmult1, hns⟩

end Papers.arxiv_2404_04288
