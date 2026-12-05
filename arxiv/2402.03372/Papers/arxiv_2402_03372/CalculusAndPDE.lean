module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Saleh, "On a Simple Continuation for
   Partial Sums", arXiv:2402.03372 (v1), https://arxiv.org/abs/2402.03372. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03372.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Calculus and Partial Differential Equations for Continued Sums and Products

Formalizes Sections 3.2 and 3.3 of Kamal Saleh's *On a Simple Continuation for Partial Sums*
(`arXiv:2402.03372v1`), covering upper- and lower-bound differentiation, Taylor expansions, power
series for $H_x$ and $H_x^{(m)}$, first- and second-order PDEs for `contSum` and `contProd`,
and integration of continued sums (`hasDerivAt_contSum_upper`, `iteratedDeriv_contSum_upper`,
`contSum_taylor_upper`, `harmonicCont_powerSeries`, `genHarmonicCont_powerSeries`,
`hasDerivAt_contProd_upper`, `hasDerivAt_contSum_lower`, `contSum_taylor_lower`,
`hasDerivAt_contProd_lower`, `contSum_transport_pde`, `contSum_mixed_second_deriv_pde`,
`contProd_transport_pde`, `contProd_nonlinear_second_deriv_pde`, `integral_contSum_upper`,
`integral_contSum_lower`, `integral_harmonicCont_zero_one`, `integral_genHarmonicCont_zero_one`,
`tsum_zeta_div_eq_eulerMascheroni`, `tsum_descFactorial_zeta_eq`).

Four source discrepancies in `ref.tex` Sections 3.2–3.3 are repaired and documented with explicit
counterexamples (`genHarmonicCont_powerSeries_source_erratum`,
`integral_genHarmonicCont_zero_one_source_erratum`, `tsum_descFactorial_zeta_source_erratum`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_03372

private theorem hasDerivAt_comp_add_const {f : ℝ → ℝ} {f' k t : ℝ}
    (hf : HasDerivAt f f' (k + t)) :
    HasDerivAt (fun z : ℝ ↦ f (k + z)) f' t :=
  (hf.comp t ((hasDerivAt_id t).const_add k)).congr_deriv (mul_one f')

private theorem hasDerivAt_comp_add_const_add_one {f : ℝ → ℝ} {f' k t : ℝ}
    (hf : HasDerivAt f f' (k + t + 1)) :
    HasDerivAt (fun z : ℝ ↦ f (k + z + 1)) f' t :=
  (hf.comp t (((hasDerivAt_id t).const_add k).add_const 1)).congr_deriv (mul_one f')

private theorem hasDerivAt_linear_upper (L y x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ L * (t - y + 1)) L x :=
  ((((hasDerivAt_id x).sub_const y).add_const 1).const_mul L).congr_deriv (mul_one L)

private theorem hasDerivAt_linear_lower (L x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ L * (x - t + 1)) (-L) y :=
  ((((hasDerivAt_id y).const_sub x).add_const 1).const_mul L).congr_deriv (mul_neg_one L)

/-! ### Section 3.2.1: Differentiation with Respect to Upper Bound (`ref.tex:87-91`) -/

/-- Upper-bound differentiation of `contSum` on an open preconnected set under dominated
derivative convergence (`ref.tex:87`):
$\frac{\partial}{\partial x} \mathrm{contSum}(f, L, y, x) = L - \sum_{k=0}^\infty f'(k + x + 1)$. -/
theorem hasDerivAt_contSum_upper {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u k)
    (ht₀ : t₀ ∈ s) (hsum₀ : Summable fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + t₀ + 1))
    (hx : x ∈ s) :
    HasDerivAt (fun t ↦ contSum f L y t)
      (L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1)) x := by
  have hterm : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (fun z ↦ f ((k : ℝ) + y) - f ((k : ℝ) + z + 1))
        (-deriv f ((k : ℝ) + t + 1)) t :=
    fun k t ht ↦ (hasDerivAt_comp_add_const_add_one (hf k t ht)).const_sub (f ((k : ℝ) + y))
  have hsum := hasDerivAt_tsum_of_isPreconnected hu hs hpre hterm
    (fun k t ht ↦ by rw [norm_neg]; exact hbound k t ht) ht₀ hsum₀ hx
  have hcomb := (hasDerivAt_linear_upper L y x).add hsum
  rw [tsum_neg, ← sub_eq_add_neg] at hcomb
  rw [funext (contSum_def f L y)]
  exact hcomb

/-- Derivative value formula for `contSum` with respect to its upper bound (`ref.tex:87`). -/
theorem deriv_contSum_upper {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u k)
    (ht₀ : t₀ ∈ s) (hsum₀ : Summable fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + t₀ + 1))
    (hx : x ∈ s) :
    deriv (fun t ↦ contSum f L y t) x = L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1) :=
  (hasDerivAt_contSum_upper hs hpre hu hf hbound ht₀ hsum₀ hx).deriv

/-- Specialization of `hasDerivAt_contSum_upper` when `y - 1 ∈ s`, where the series vanishes at
`t₀ = y - 1`. -/
theorem hasDerivAt_contSum_upper_of_sub_one_mem {f : ℝ → ℝ} {L y x : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u k)
    (hy : y - 1 ∈ s) (hx : x ∈ s) :
    HasDerivAt (fun t ↦ contSum f L y t)
      (L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1)) x := by
  have hsum₀ : Summable fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + (y - 1) + 1) := by
    convert summable_zero (α := ℝ) using 2 with k; ring
  exact hasDerivAt_contSum_upper hs hpre hu hf hbound hy hsum₀ hx

private theorem iteratedDeriv_contSum_upper_aux {f : ℝ → ℝ} {L y t₀ : ℝ} {s : Set ℝ}
    {u : ℕ → ℕ → ℝ} (hs : IsOpen s) (hpre : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (hsum₀ : Summable fun n : ℕ ↦ f ((n : ℝ) + y) - f ((n : ℝ) + t₀ + 1))
    {m : ℕ} (hm : 1 ≤ m)
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ m → Summable (u j))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (n : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (iteratedDeriv (j - 1) f)
        (iteratedDeriv j f ((n : ℝ) + t + 1)) ((n : ℝ) + t + 1))
    (hbound : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (n : ℕ) (t : ℝ), t ∈ s →
      ‖iteratedDeriv j f ((n : ℝ) + t + 1)‖ ≤ u j n) :
    ∀ x ∈ s, iteratedDeriv m (fun t ↦ contSum f L y t) x =
      (if m = 1 then L else 0) - ∑' n : ℕ, iteratedDeriv m f ((n : ℝ) + x + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro x hx
    simp only [iteratedDeriv_one, ↓reduceIte]
    exact deriv_contSum_upper hs hpre (hu 1 le_rfl le_rfl)
      (by simpa [iteratedDeriv_zero, iteratedDeriv_one] using hf 1 le_rfl le_rfl)
      (by simpa [iteratedDeriv_one] using hbound 1 le_rfl le_rfl) ht₀ hsum₀ hx
  | succ m hm ih =>
    intro x hx
    have hcongr : iteratedDeriv m (fun t ↦ contSum f L y t) =ᶠ[𝓝 x]
        fun t ↦ (if m = 1 then L else 0) - ∑' n : ℕ, iteratedDeriv m f ((n : ℝ) + t + 1) := by
      filter_upwards [hs.mem_nhds hx] with t ht
      exact ih (fun j hj1 hjm ↦ hu j hj1 (Nat.le_succ_of_le hjm))
        (fun j hj1 hjm ↦ hf j hj1 (Nat.le_succ_of_le hjm))
        (fun j hj1 hjm ↦ hbound j hj1 (Nat.le_succ_of_le hjm)) t ht
    have hterm : ∀ (n : ℕ) (t : ℝ), t ∈ s →
        HasDerivAt (fun z : ℝ ↦ iteratedDeriv m f ((n : ℝ) + z + 1))
          (iteratedDeriv (m + 1) f ((n : ℝ) + t + 1)) t := fun n t ht ↦ by
      have h1 := hf (m + 1) (Nat.le_add_left 1 m) le_rfl n t ht
      rw [Nat.add_sub_cancel] at h1
      exact hasDerivAt_comp_add_const_add_one h1
    have hsum_x : Summable fun n : ℕ ↦ iteratedDeriv m f ((n : ℝ) + x + 1) :=
      .of_norm_bounded (hu m hm (Nat.le_succ m)) (fun n ↦ hbound m hm (Nat.le_succ m) n x hx)
    have htsum := (hasDerivAt_tsum_of_isPreconnected (hu (m + 1) (Nat.le_add_left 1 m) le_rfl)
      hs hpre hterm (hbound (m + 1) (Nat.le_add_left 1 m) le_rfl) hx hsum_x hx).const_sub
      (if m = 1 then L else 0)
    rw [iteratedDeriv_succ, hcongr.deriv_eq, htsum.deriv,
      ite_eq_right_iff.mpr fun h ↦ by omega, zero_sub]

/-- Higher-order upper-bound derivative of `contSum` for `m ≥ 2` (`ref.tex:89`):
$\frac{\partial^m}{\partial x^m} \mathrm{contSum}(f, L, y, x) =
-\sum_{n=0}^\infty f^{(m)}(n + x + 1)$. -/
theorem iteratedDeriv_contSum_upper {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (hsum₀ : Summable fun n : ℕ ↦ f ((n : ℝ) + y) - f ((n : ℝ) + t₀ + 1))
    {m : ℕ} (hm : 2 ≤ m)
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ m → Summable (u j))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (n : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (iteratedDeriv (j - 1) f)
        (iteratedDeriv j f ((n : ℝ) + t + 1)) ((n : ℝ) + t + 1))
    (hbound : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (n : ℕ) (t : ℝ), t ∈ s →
      ‖iteratedDeriv j f ((n : ℝ) + t + 1)‖ ≤ u j n)
    (hx : x ∈ s) :
    iteratedDeriv m (fun t ↦ contSum f L y t) x =
      -∑' n : ℕ, iteratedDeriv m f ((n : ℝ) + x + 1) := by
  rw [iteratedDeriv_contSum_upper_aux hs hpre ht₀ hsum₀ (by omega) hu hf hbound x hx,
    ite_eq_right_iff.mpr fun h ↦ by omega, zero_sub]

/-- Evaluation of the higher-order upper-bound derivative of `contSum` at $x = y - 1$ for
`m ≥ 2` (`ref.tex:89`):
$\frac{\partial^m}{\partial x^m}\big|_{x = y - 1} \mathrm{contSum}(f, L, y, x) =
-\sum_{n=0}^\infty f^{(m)}(n + y)$. -/
theorem iteratedDeriv_contSum_upper_at_sub_one {f : ℝ → ℝ} {L y : ℝ} {s : Set ℝ} {u : ℕ → ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hy : y - 1 ∈ s)
    {m : ℕ} (hm : 2 ≤ m)
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ m → Summable (u j))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (n : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (iteratedDeriv (j - 1) f)
        (iteratedDeriv j f ((n : ℝ) + t + 1)) ((n : ℝ) + t + 1))
    (hbound : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (n : ℕ) (t : ℝ), t ∈ s →
      ‖iteratedDeriv j f ((n : ℝ) + t + 1)‖ ≤ u j n) :
    iteratedDeriv m (fun t ↦ contSum f L y t) (y - 1) =
      -∑' n : ℕ, iteratedDeriv m f ((n : ℝ) + y) := by
  have hsum₀ : Summable fun n : ℕ ↦ f ((n : ℝ) + y) - f ((n : ℝ) + (y - 1) + 1) := by
    convert summable_zero (α := ℝ) using 2 with n; ring
  rw [iteratedDeriv_contSum_upper hs hpre hy hsum₀ hm hu hf hbound hy]
  congr 1; exact tsum_congr fun n ↦ by ring_nf

/-- Taylor series expansion of `contSum f L y x` centered at $x = y - 1$ (`ref.tex:89`):
$\mathrm{contSum}(f, L, y, x) = L(x - y + 1) -
\sum_{k=0}^\infty \frac{(x - y + 1)^{k + 1}}{(k + 1)!} \sum_{n=0}^\infty f^{(k + 1)}(n + y)$. -/
theorem contSum_taylor_upper {f : ℝ → ℝ} {L y x : ℝ}
    (htaylor : HasSum (fun m : ℕ ↦
        (x - (y - 1)) ^ m *
          (iteratedDeriv m (fun t ↦ contSum f L y t) (y - 1) / (m.factorial : ℝ)))
      (contSum f L y x))
    (hderiv : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun t ↦ contSum f L y t) (y - 1) =
        (if k = 0 then L else 0) - ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + y)) :
    contSum f L y x = L * (x - y + 1) -
      ∑' k : ℕ, (((x - y + 1) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + y)) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr htaylor
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero, contSum_self_sub_one, sub_zero] at h1
  have hdiff := (hasSum_single 0 fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hk :
      HasSum (fun k : ℕ ↦ if k = 0 then L * (x - y + 1) else 0) (L * (x - y + 1))).sub h1
  have hcongr : (fun k : ℕ ↦ (if k = 0 then L * (x - y + 1) else 0) -
      (x - (y - 1)) ^ (k + 1) *
        (iteratedDeriv (k + 1) (fun t ↦ contSum f L y t) (y - 1) /
          ((k + 1).factorial : ℝ))) =
      fun k : ℕ ↦ (((x - y + 1) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + y)) := by
    ext k; rw [hderiv k, show x - (y - 1) = x - y + 1 by ring]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [↓reduceIte, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]; ring
    · simp only [hk, ↓reduceIte, zero_sub]; ring
  rw [hcongr] at hdiff
  simp only [↓reduceIte] at hdiff
  linarith [hdiff.tsum_eq]

/-- Analyticity-based specialization of `contSum_taylor_upper` on an open ball around $y - 1$. -/
theorem contSum_taylor_upper_of_analyticOn {f : ℝ → ℝ} {L y x : ℝ} {r : ENNReal}
    (hr : 0 < r) (hx : x ∈ Metric.eball (y - 1) r)
    (hanal : AnalyticOn ℝ (fun t ↦ contSum f L y t) (Metric.eball (y - 1) r))
    (hrle : r ≤ (FormalMultilinearSeries.ofScalars ℝ (fun m : ℕ ↦
      iteratedDeriv m (fun t ↦ contSum f L y t) (y - 1) / (m.factorial : ℝ))).radius)
    (hderiv : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun t ↦ contSum f L y t) (y - 1) =
        (if k = 0 then L else 0) - ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + y)) :
    contSum f L y x = L * (x - y + 1) -
      ∑' k : ℕ, (((x - y + 1) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + y)) := by
  have hmem : x - (y - 1) ∈ Metric.eball (0 : ℝ) r := by
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hx
  have hs := (hanal.hasFPowerSeriesOnSubball hr hrle).hasSum hmem
  rw [add_sub_cancel] at hs
  exact contSum_taylor_upper (hs.congr_fun fun m ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]) hderiv

/-! ### Shared Riemann Zeta Helpers (`m ≥ 2`) -/

private theorem summable_one_div_nat_add_one_pow {m : ℕ} (hm : 2 ≤ m) :
    Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ m :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < m))).congr fun n ↦ by push_cast; rfl

private theorem riemannZeta_nat_re_eq_tsum {m : ℕ} (hm : 2 ≤ m) :
    (riemannZeta m).re = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ m := by
  have hs_re : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ m :=
    Real.summable_one_div_nat_pow.mpr (by omega : 1 < m)
  have hs_c : Summable fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ m :=
    (Complex.summable_ofReal.mpr hs_re).congr fun n ↦ by push_cast; rfl
  have hre := congrArg Complex.re (zeta_nat_eq_tsum_of_gt_one (k := m) (by omega))
  rw [Complex.re_tsum hs_c] at hre
  have hterm : (fun n : ℕ ↦ ((1 : ℂ) / (n : ℂ) ^ m).re) = fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ m := by
    ext n; rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre, hterm, hs_re.tsum_eq_zero_add, Nat.cast_zero, zero_pow (by omega : m ≠ 0),
    div_zero, zero_add]
  exact tsum_congr fun n ↦ by push_cast; rfl

private theorem riemannZeta_nat_re_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ (riemannZeta m).re := by
  rw [riemannZeta_nat_re_eq_tsum hm]; exact tsum_nonneg fun _ ↦ by positivity

private theorem riemannZeta_nat_re_ge_one {m : ℕ} (hm : 2 ≤ m) : 1 ≤ (riemannZeta m).re := by
  rw [riemannZeta_nat_re_eq_tsum hm, (summable_one_div_nat_add_one_pow hm).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_pow, div_one]
  linarith [(tsum_nonneg fun _ : ℕ ↦ by positivity :
    0 ≤ ∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ m)]

private theorem riemannZeta_nat_re_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (riemannZeta b).re ≤ (riemannZeta a).re := by
  rw [riemannZeta_nat_re_eq_tsum ha, riemannZeta_nat_re_eq_tsum (by omega)]
  refine (summable_one_div_nat_add_one_pow (by omega)).tsum_le_tsum (fun n ↦ ?_)
    (summable_one_div_nat_add_one_pow ha)
  gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem riemannZeta_nat_re_le_two {m : ℕ} (hm : 2 ≤ m) : (riemannZeta m).re ≤ 2 := by
  have hle := riemannZeta_nat_re_anti le_rfl hm
  rw [riemannZeta_nat_re_eq_tsum le_rfl, (summable_one_div_nat_add_one_pow le_rfl).tsum_eq_zero_add]
    at hle
  simp only [Nat.cast_zero, zero_add, one_pow, div_one] at hle
  have htele : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [sub_nonneg]; gcongr; linarith]
    have hp : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) = 1 - (1 : ℝ) / ((N : ℝ) + 1) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hp]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htail := ((summable_nat_add_iff 1).mpr
      (summable_one_div_nat_add_one_pow le_rfl)).tsum_le_tsum (fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have heq : (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp [hn1.ne', hn2.ne']; ring
    push_cast; rw [heq]; gcongr; linarith) htele.summable
  linarith [htele.tsum_eq]

/-! ### Power Series for $H_x$ and $H_x^{(m)}$ (`ref.tex:89`) -/

private theorem sum_range_add_choose (r N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), Nat.choose (r + j) j = Nat.choose (r + N + 1) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show r + (N + 1) + 1 = (r + N + 1) + 1 by omega,
      show r + (N + 1) = r + N + 1 by omega, Nat.choose_succ_succ (r + N + 1) N,
      Nat.choose_succ_succ (r + N) N]

private theorem hasSum_neg_binomial_nat {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (Nat.choose (m + j - 1) j : ℝ) * u ^ j)
      (((1 + u) ^ m)⁻¹) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hgeom : HasSum (fun j : ℕ ↦ (-u) ^ j) ((1 - (-u))⁻¹) :=
      hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hu)
    rw [sub_neg_eq_add, ← pow_one (1 + u)] at hgeom
    exact hgeom.congr_fun fun j ↦ by
      simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one,
        ← mul_pow, neg_one_mul]
  | succ m hm ih =>
    have h1 : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * u ^ j) ((1 + u)⁻¹) := by
      have hgeom : HasSum (fun j : ℕ ↦ (-u) ^ j) ((1 - (-u))⁻¹) :=
        hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hu)
      rw [sub_neg_eq_add] at hgeom
      exact hgeom.congr_fun fun j ↦ by rw [← mul_pow, neg_one_mul]
    have hnorm1 : Summable fun j : ℕ ↦ ‖(-1 : ℝ) ^ j * u ^ j‖ :=
      (summable_geometric_of_lt_one (abs_nonneg u) hu).congr fun j ↦ by simp [Real.norm_eq_abs]
    have hprod_norm : Summable fun p : ℕ × ℕ ↦
        ‖(-1 : ℝ) ^ p.1 * (Nat.choose (m + p.1 - 1) p.1 : ℝ) * u ^ p.1 *
          ((-1 : ℝ) ^ p.2 * u ^ p.2)‖ :=
      ((ih.summable.norm).mul_of_nonneg hnorm1 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
    have hprod := ih.mul h1 (Summable.of_norm hprod_norm)
    rw [← mul_inv, ← pow_succ] at hprod
    let e : (N : ℕ) × {p : ℕ × ℕ // p ∈ Finset.antidiagonal N} ≃ ℕ × ℕ :=
      { toFun := fun x ↦ x.2.1
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨N, ⟨p, hp⟩⟩ ↦ by cases Finset.mem_antidiagonal.mp hp; rfl
        right_inv := fun _ ↦ rfl }
    have hprod_nat : HasSum (fun N : ℕ ↦ ∑ p ∈ Finset.antidiagonal N,
        (-1 : ℝ) ^ p.1 * (Nat.choose (m + p.1 - 1) p.1 : ℝ) * u ^ p.1 *
          ((-1 : ℝ) ^ p.2 * u ^ p.2)) (((1 + u) ^ (m + 1))⁻¹) :=
      (e.hasSum_iff.mpr hprod).sigma fun N ↦ by
        convert hasSum_fintype (fun x : {p : ℕ × ℕ // p ∈ Finset.antidiagonal N} ↦
          (-1 : ℝ) ^ x.1.1 * (Nat.choose (m + x.1.1 - 1) x.1.1 : ℝ) * u ^ x.1.1 *
            ((-1 : ℝ) ^ x.1.2 * u ^ x.1.2)) using 1
        · rfl
        · rw [Finset.sum_coe_sort (Finset.antidiagonal N) (fun p : ℕ × ℕ ↦
            (-1 : ℝ) ^ p.1 * (Nat.choose (m + p.1 - 1) p.1 : ℝ) * u ^ p.1 *
              ((-1 : ℝ) ^ p.2 * u ^ p.2))]
    refine hprod_nat.congr_fun fun N ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hstep : ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * (Nat.choose (m + j - 1) j : ℝ) * u ^ j *
          ((-1 : ℝ) ^ (N - j) * u ^ (N - j)) =
        ((-1 : ℝ) ^ N * u ^ N) *
          ∑ j ∈ Finset.range (N + 1), (Nat.choose (m - 1 + j) j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + j - 1 = m - 1 + j by omega]
      calc (-1 : ℝ) ^ j * (Nat.choose (m - 1 + j) j : ℝ) * u ^ j *
            ((-1 : ℝ) ^ (N - j) * u ^ (N - j))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (N - j)) * (u ^ j * u ^ (N - j)) *
              (Nat.choose (m - 1 + j) j : ℝ) := by ring
        _ = ((-1 : ℝ) ^ N * u ^ N) * (Nat.choose (m - 1 + j) j : ℝ) := by
            rw [← pow_add, ← pow_add, Nat.add_sub_of_le hjN]
    have hcast : ((Nat.choose (m - 1 + N + 1) N : ℕ) : ℝ) =
        (Nat.choose (m + 1 + N - 1) N : ℝ) := by congr 2; omega
    rw [hstep, ← Nat.cast_sum, sum_range_add_choose, hcast]; ring

private theorem summable_choose_mul_abs_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ (Nat.choose (m + k) (k + 1) : ℝ) * |x| ^ (k + 1) := by
  have hs := (hasSum_neg_binomial_nat hm (u := -|x|) (by simpa using hx)).summable
  refine ((summable_nat_add_iff 1).mpr hs).congr fun k ↦ ?_
  have hsign : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul]; norm_num
  rw [show m + (k + 1) - 1 = m + k by omega, neg_pow |x|]
  linear_combination ((Nat.choose (m + k) (k + 1) : ℝ) * |x| ^ (k + 1)) * hsign

private theorem genHarmonicCont_powerSeries_choose {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < 1) :
    genHarmonicCont m x =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (Nat.choose (m + k) (k + 1) : ℝ) *
        (riemannZeta (m + k + 1)).re * x ^ (k + 1) := by
  rw [genHarmonicCont_def, contSumOne_def, zero_mul, zero_add]
  let g : ℕ × ℕ → ℝ := fun p ↦
    (-1 : ℝ) ^ (p.2 + 2) * (Nat.choose (m + p.2) (p.2 + 1) : ℝ) *
      x ^ (p.2 + 1) / ((p.1 : ℝ) + 1) ^ (m + p.2 + 1)
  have hsum_b : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ :=
    (summable_one_div_nat_add_one_pow le_rfl).congr fun n ↦ one_div _
  have hsum_prod : Summable g := by
    refine .of_norm_bounded (hsum_b.mul_of_nonneg (summable_choose_mul_abs_pow hm hx)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun p ↦ ?_
    have hn1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have hp1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    simp only [g, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, abs_of_pos hp1]
    rw [div_eq_mul_inv, mul_comm (((p.1 : ℝ) + 1) ^ 2)⁻¹]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by omega : 2 ≤ m + p.2 + 1)))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (m + p.2) (p.2 + 1)))
        (pow_nonneg (abs_nonneg x) (p.2 + 1)))
  have hrow : ∀ n : ℕ,
      (((n : ℝ) + 1) ^ m)⁻¹ - (((n : ℝ) + x + 1) ^ m)⁻¹ = ∑' k : ℕ, g (n, k) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hu : |x / ((n : ℝ) + 1)| < 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_lt_one hn_pos]
      exact hx.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hbin := (hasSum_nat_add_iff' 1).mpr (hasSum_neg_binomial_nat hm hu)
    simp only [Finset.sum_range_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
    have hmul := hbin.mul_left (-(((n : ℝ) + 1) ^ m)⁻¹)
    have htarget : -(((n : ℝ) + 1) ^ m)⁻¹ * (((1 + x / ((n : ℝ) + 1)) ^ m)⁻¹ - 1) =
        (((n : ℝ) + 1) ^ m)⁻¹ - (((n : ℝ) + x + 1) ^ m)⁻¹ := by
      have h1 : 1 + x / ((n : ℝ) + 1) = ((n : ℝ) + x + 1) / ((n : ℝ) + 1) := by
        field_simp [hn_pos.ne']; ring
      rw [h1, div_pow, inv_div]; field_simp [hn_pos.ne']; ring
    rw [htarget] at hmul; rw [← hmul.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [g]
    rw [show m + (k + 1) - 1 = m + k by omega, div_pow,
      pow_add ((n : ℝ) + 1) (m + k) 1, pow_add ((n : ℝ) + 1) m k,
      show (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) by rw [pow_succ]; ring]
    simp only [div_eq_mul_inv, mul_inv]
    rw [pow_succ ((n : ℝ) + 1) k, mul_inv]; ring
  have hcol : ∀ k : ℕ,
      ∑' n : ℕ, g (n, k) =
        (-1 : ℝ) ^ (k + 2) * (Nat.choose (m + k) (k + 1) : ℝ) *
          (riemannZeta (m + k + 1)).re * x ^ (k + 1) := by
    intro k
    have hzeta := riemannZeta_nat_re_eq_tsum (m := m + k + 1) (by omega)
    simp_rw [one_div] at hzeta
    have hmul : ∑' n : ℕ, g (n, k) =
        ((-1 : ℝ) ^ (k + 2) * (Nat.choose (m + k) (k + 1) : ℝ) * x ^ (k + 1)) *
          ∑' n : ℕ, (((n : ℝ) + 1) ^ (m + k + 1))⁻¹ := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by simp only [g, div_eq_mul_inv]
    rw [hmul, ← hzeta, show ((m + k + 1 : ℕ) : ℂ) = (m : ℂ) + (k : ℂ) + 1 by push_cast; ring]
    ring
  simp_rw [hrow]
  rw [← hsum_prod.tsum_comm' (fun n ↦ hsum_prod.prod_factor n)
    (fun k ↦ hsum_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)]
  exact tsum_congr hcol

/-- Power series expansion of the harmonic continuation $H_x$ for $|x| < 1$ (`ref.tex:89`):
$H_x = \sum_{k=0}^\infty (-1)^{k + 2} \zeta(k + 2) x^{k + 1}$. -/
theorem harmonicCont_powerSeries {x : ℝ} (hx : |x| < 1) :
    harmonicCont x =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (riemannZeta (k + 2)).re * x ^ (k + 1) := by
  have h1 : harmonicCont x = genHarmonicCont 1 x := by
    rw [harmonicCont_def, genHarmonicCont_def, contSumOne_def, contSumOne_def]; simp
  rw [h1, genHarmonicCont_powerSeries_choose le_rfl hx]
  refine tsum_congr fun k ↦ ?_
  rw [add_comm 1 k, Nat.choose_self,
    show ((1 : ℕ) : ℂ) + (k : ℂ) + 1 = (k : ℂ) + 2 by push_cast; ring]
  simp only [Nat.cast_one, mul_one]

/-- Repaired power series expansion of the generalized harmonic continuation $H_x^{(m)}$ for
$m \ge 2$ and $|x| < 1$ (`ref.tex:89`):
$H_x^{(m)} = \sum_{n=0}^\infty (-1)^{n + 2} \frac{(m + n)_{m - 1}}{(m - 1)!}
\zeta(m + n + 1) x^{n + 1}$. -/
theorem genHarmonicCont_powerSeries {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : |x| < 1) :
    genHarmonicCont m x =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (m + n) (m - 1) : ℝ) / ((m - 1).factorial : ℝ)) *
        (riemannZeta (m + n + 1)).re * x ^ (n + 1) := by
  rw [genHarmonicCont_powerSeries_choose (by omega) hx]
  refine tsum_congr fun n ↦ ?_
  rw [← Nat.choose_symm (by omega : n + 1 ≤ m + n),
    show m + n - (n + 1) = m - 1 by omega,
    Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_div (Nat.factorial_dvd_descFactorial (m + n) (m - 1)) (by positivity)]

/-! ### Upper-Bound Differentiation of `contProd` (`ref.tex:91`) -/

private theorem contProd_eq_exp_contSum_log {f : ℝ → ℝ} {L y x : ℝ}
    (hL : 0 < L) (hfy : ∀ k : ℕ, 0 < f ((k : ℝ) + y))
    (hfx : ∀ k : ℕ, 0 < f ((k : ℝ) + x + 1))
    (hsum : Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + x + 1))) :
    contProd f L y x = Real.exp (contSum (fun t ↦ Real.log (f t)) (Real.log L) y x) := by
  rw [contProd_def, contSum_def, Real.exp_add, ← Real.rpow_def_of_pos hL]
  congr 1
  have hlog : ∀ k : ℕ, Real.log (f ((k : ℝ) + y) / f ((k : ℝ) + x + 1)) =
      Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + x + 1)) :=
    fun k ↦ Real.log_div (hfy k).ne' (hfx k).ne'
  simp_rw [← hlog]
  exact (Real.rexp_tsum_eq_tprod (fun k ↦ div_pos (hfy k) (hfx k))
    (by simpa only [hlog] using hsum)).symm

/-- Upper-bound differentiation of `contProd` (`ref.tex:91`):
$\frac{\partial}{\partial x} \mathrm{contProd}(f, L, y, x) =
\left(\ln L - \sum_{k=0}^\infty \frac{f'(k + x + 1)}{f(k + x + 1)}\right)
\mathrm{contProd}(f, L, y, x)$. -/
theorem hasDerivAt_contProd_upper {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hL : 0 < L) (hfy : ∀ k : ℕ, 0 < f ((k : ℝ) + y))
    (hfs : ∀ (k : ℕ) (t : ℝ), t ∈ s → 0 < f ((k : ℝ) + t + 1))
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      ‖deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1)‖ ≤ u k)
    (ht₀ : t₀ ∈ s)
    (hsum₀ : Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + t₀ + 1)))
    (hx : x ∈ s) :
    HasDerivAt (fun t ↦ contProd f L y t)
      ((Real.log L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1) / f ((k : ℝ) + x + 1)) *
        contProd f L y x) x := by
  have hterm : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (fun z ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + z + 1)))
        (-(deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1))) t := fun k t ht ↦
    (hasDerivAt_comp_add_const_add_one ((hf k t ht).log (hfs k t ht).ne')).const_sub _
  have hd_sum : HasDerivAt (fun t ↦ contSum (fun z ↦ Real.log (f z)) (Real.log L) y t)
      (Real.log L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1) / f ((k : ℝ) + x + 1)) x := by
    have hc := (hasDerivAt_linear_upper (Real.log L) y x).add
      (hasDerivAt_tsum_of_isPreconnected hu hs hpre hterm
        (fun k t ht ↦ by rw [norm_neg]; exact hbound k t ht) ht₀ hsum₀ hx)
    rw [tsum_neg, ← sub_eq_add_neg] at hc
    rwa [funext (contSum_def (fun z ↦ Real.log (f z)) (Real.log L) y)]
  have hd_exp := hd_sum.exp
  have hsum_t : ∀ t ∈ s, Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + t + 1)) := fun t ht ↦
    summable_of_summable_hasDerivAt_of_isPreconnected hu hs hpre hterm
      (fun k z hz ↦ by rw [norm_neg]; exact hbound k z hz) ht₀ hsum₀ ht
  have hev : (fun t ↦ contProd f L y t) =ᶠ[𝓝 x]
      fun t ↦ Real.exp (contSum (fun z ↦ Real.log (f z)) (Real.log L) y t) := by
    filter_upwards [hs.mem_nhds hx] with t ht
    exact contProd_eq_exp_contSum_log hL hfy (fun k ↦ hfs k t ht) (hsum_t t ht)
  rw [← contProd_eq_exp_contSum_log hL hfy (fun k ↦ hfs k x hx) (hsum_t x hx), mul_comm] at hd_exp
  exact hd_exp.congr_of_eventuallyEq hev

/-- Derivative value formula for `contProd` with respect to its upper bound (`ref.tex:91`). -/
theorem deriv_contProd_upper {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hL : 0 < L) (hfy : ∀ k : ℕ, 0 < f ((k : ℝ) + y))
    (hfs : ∀ (k : ℕ) (t : ℝ), t ∈ s → 0 < f ((k : ℝ) + t + 1))
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      ‖deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1)‖ ≤ u k)
    (ht₀ : t₀ ∈ s)
    (hsum₀ : Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + t₀ + 1)))
    (hx : x ∈ s) :
    deriv (fun t ↦ contProd f L y t) x =
      (Real.log L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1) / f ((k : ℝ) + x + 1)) *
        contProd f L y x :=
  (hasDerivAt_contProd_upper hs hpre hu hL hfy hfs hf hbound ht₀ hsum₀ hx).deriv

/-! ### Section 3.2.2: Differentiation with Respect to Lower Bound (`ref.tex:93-94`) -/

/-- Lower-bound differentiation of `contSum` on an open preconnected set under dominated
derivative convergence (`ref.tex:94`):
$\frac{\partial}{\partial y} \mathrm{contSum}(f, L, y, x) = -L + \sum_{k=0}^\infty f'(k + y)$. -/
theorem hasDerivAt_contSum_lower {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t)‖ ≤ u k)
    (ht₀ : t₀ ∈ s) (hsum₀ : Summable fun k : ℕ ↦ f ((k : ℝ) + t₀) - f ((k : ℝ) + x + 1))
    (hy : y ∈ s) :
    HasDerivAt (fun t ↦ contSum f L t x)
      (-L + ∑' k : ℕ, deriv f ((k : ℝ) + y)) y := by
  have hterm : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (fun z ↦ f ((k : ℝ) + z) - f ((k : ℝ) + x + 1))
        (deriv f ((k : ℝ) + t)) t :=
    fun k t ht ↦ (hasDerivAt_comp_add_const (hf k t ht)).sub_const (f ((k : ℝ) + x + 1))
  rw [funext fun t ↦ contSum_def f L t x]
  exact (hasDerivAt_linear_lower L x y).add
    (hasDerivAt_tsum_of_isPreconnected hu hs hpre hterm hbound ht₀ hsum₀ hy)

/-- Derivative value formula for `contSum` with respect to its lower bound (`ref.tex:94`). -/
theorem deriv_contSum_lower {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t)‖ ≤ u k)
    (ht₀ : t₀ ∈ s) (hsum₀ : Summable fun k : ℕ ↦ f ((k : ℝ) + t₀) - f ((k : ℝ) + x + 1))
    (hy : y ∈ s) :
    deriv (fun t ↦ contSum f L t x) y = -L + ∑' k : ℕ, deriv f ((k : ℝ) + y) :=
  (hasDerivAt_contSum_lower hs hpre hu hf hbound ht₀ hsum₀ hy).deriv

/-- Repaired Taylor series expansion of `contSum f L y x` with respect to $y$ centered at
$y_0 = x + 1$ (`ref.tex:94`):
$\mathrm{contSum}(f, L, y, x) = L(x - y + 1) +
\sum_{k=0}^\infty \frac{(y - x - 1)^{k + 1}}{(k + 1)!} \sum_{n=0}^\infty f^{(k + 1)}(n + x + 1)$. -/
theorem contSum_taylor_lower {f : ℝ → ℝ} {L y x : ℝ}
    (htaylor : HasSum (fun m : ℕ ↦
        (y - 1 - x) ^ m *
          (iteratedDeriv m (fun t ↦ contSum f L (x + 1) t) x / (m.factorial : ℝ)))
      (contSum f L (x + 1) (y - 1)))
    (hderiv : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun t ↦ contSum f L (x + 1) t) x =
        (if k = 0 then L else 0) - ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + x + 1)) :
    contSum f L y x = L * (x - y + 1) +
      ∑' k : ℕ, (((y - x - 1) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + x + 1)) := by
  have hup := contSum_taylor_upper (L := L) (y := x + 1) (x := y - 1)
    (by simpa [show y - 1 - (x + 1 - 1) = y - 1 - x by ring] using htaylor)
    (by simpa [add_sub_cancel_right, add_assoc] using hderiv)
  have hassoc : ∀ k : ℕ,
      (∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + (x + 1))) =
        ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + x + 1) :=
    fun k ↦ tsum_congr fun n ↦ by ring_nf
  simp_rw [hassoc] at hup
  rw [contSum_reflection, hup, show y - 1 - (x + 1) + 1 = y - x - 1 by ring]
  linarith

/-- Lower-bound differentiation of `contProd` (`ref.tex:94`):
$\frac{\partial}{\partial y} \mathrm{contProd}(f, L, y, x) =
\left(-\ln L + \sum_{k=0}^\infty \frac{f'(k + y)}{f(k + y)}\right)
\mathrm{contProd}(f, L, y, x)$. -/
theorem hasDerivAt_contProd_lower {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hL : 0 < L) (hfx : ∀ k : ℕ, 0 < f ((k : ℝ) + x + 1))
    (hfs : ∀ (k : ℕ) (t : ℝ), t ∈ s → 0 < f ((k : ℝ) + t))
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)‖ ≤ u k)
    (ht₀ : t₀ ∈ s)
    (hsum₀ : Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + t₀)) - Real.log (f ((k : ℝ) + x + 1)))
    (hy : y ∈ s) :
    HasDerivAt (fun t ↦ contProd f L t x)
      ((-Real.log L + ∑' k : ℕ, deriv f ((k : ℝ) + y) / f ((k : ℝ) + y)) *
        contProd f L y x) y := by
  have hterm : ∀ (k : ℕ) (t : ℝ), t ∈ s →
      HasDerivAt (fun z ↦ Real.log (f ((k : ℝ) + z)) - Real.log (f ((k : ℝ) + x + 1)))
        (deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)) t := fun k t ht ↦
    (hasDerivAt_comp_add_const ((hf k t ht).log (hfs k t ht).ne')).sub_const _
  have hd_sum : HasDerivAt (fun t ↦ contSum (fun z ↦ Real.log (f z)) (Real.log L) t x)
      (-Real.log L + ∑' k : ℕ, deriv f ((k : ℝ) + y) / f ((k : ℝ) + y)) y := by
    rw [funext fun t ↦ contSum_def (fun z ↦ Real.log (f z)) (Real.log L) t x]
    exact (hasDerivAt_linear_lower (Real.log L) x y).add
      (hasDerivAt_tsum_of_isPreconnected hu hs hpre hterm hbound ht₀ hsum₀ hy)
  have hd_exp := hd_sum.exp
  have hsum_t : ∀ t ∈ s, Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + t)) - Real.log (f ((k : ℝ) + x + 1)) := fun t ht ↦
    summable_of_summable_hasDerivAt_of_isPreconnected hu hs hpre hterm hbound ht₀ hsum₀ ht
  have hev : (fun t ↦ contProd f L t x) =ᶠ[𝓝 y]
      fun t ↦ Real.exp (contSum (fun z ↦ Real.log (f z)) (Real.log L) t x) := by
    filter_upwards [hs.mem_nhds hy] with t ht
    exact contProd_eq_exp_contSum_log hL (fun k ↦ hfs k t ht) hfx (hsum_t t ht)
  rw [← contProd_eq_exp_contSum_log hL (fun k ↦ hfs k y hy) hfx (hsum_t y hy), mul_comm] at hd_exp
  exact hd_exp.congr_of_eventuallyEq hev

/-- Derivative value formula for `contProd` with respect to its lower bound (`ref.tex:94`). -/
theorem deriv_contProd_lower {f : ℝ → ℝ} {L y x t₀ : ℝ} {s : Set ℝ} {u : ℕ → ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hu : Summable u)
    (hL : 0 < L) (hfx : ∀ k : ℕ, 0 < f ((k : ℝ) + x + 1))
    (hfs : ∀ (k : ℕ) (t : ℝ), t ∈ s → 0 < f ((k : ℝ) + t))
    (hf : ∀ (k : ℕ) (t : ℝ), t ∈ s → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)‖ ≤ u k)
    (ht₀ : t₀ ∈ s)
    (hsum₀ : Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + t₀)) - Real.log (f ((k : ℝ) + x + 1)))
    (hy : y ∈ s) :
    deriv (fun t ↦ contProd f L t x) y =
      (-Real.log L + ∑' k : ℕ, deriv f ((k : ℝ) + y) / f ((k : ℝ) + y)) *
        contProd f L y x :=
  (hasDerivAt_contProd_lower hs hpre hu hL hfx hfs hf hbound ht₀ hsum₀ hy).deriv

/-! ### Section 3.2.3: Partial Differential Equations (`ref.tex:95-98`) -/

/-- Upper-boundary transport PDE for `contSum` along $y = x + 1$ (`ref.tex:96`). -/
theorem contSum_boundary_transport_upper {f : ℝ → ℝ} {L x : ℝ} {s₁ s₂ : Set ℝ} {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁)
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u₁ k) (hx₁ : x ∈ s₁)
    (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t)‖ ≤ u₂ k) (hx₂ : x + 1 ∈ s₂) :
    deriv (fun t ↦ contSum f L (x + 1) t) x + deriv (fun s ↦ contSum f L s x) (x + 1) = 0 := by
  have hsum₀ : Summable fun k : ℕ ↦ f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + x + 1) := by
    convert summable_zero (α := ℝ) using 2 with k; ring
  rw [deriv_contSum_upper hs₁ hpre₁ hu₁ hf₁ hbound₁ hx₁ hsum₀ hx₁,
    deriv_contSum_lower hs₂ hpre₂ hu₂ hf₂ hbound₂ hx₂ hsum₀ hx₂,
    show (fun k : ℕ ↦ deriv f ((k : ℝ) + (x + 1))) = fun k : ℕ ↦ deriv f ((k : ℝ) + x + 1) from
      funext fun k ↦ by ring_nf]
  ring

/-- Lower-boundary transport PDE for `contSum` along $x = y - 1$ (`ref.tex:96`). -/
theorem contSum_boundary_transport_lower {f : ℝ → ℝ} {L y : ℝ} {s₁ s₂ : Set ℝ} {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁)
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u₁ k) (hy₁ : y - 1 ∈ s₁)
    (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t)‖ ≤ u₂ k) (hy₂ : y ∈ s₂) :
    deriv (fun t ↦ contSum f L y t) (y - 1) + deriv (fun s ↦ contSum f L s (y - 1)) y = 0 := by
  simpa using contSum_boundary_transport_upper (f := f) (L := L) (x := y - 1)
    hs₁ hpre₁ hu₁ hf₁ hbound₁ hy₁ hs₂ hpre₂ hu₂ hf₂ hbound₂ (by simpa using hy₂)

/-- Upper-boundary transport PDE for `contProd` along $y = x + 1$ (`ref.tex:96`). -/
theorem contProd_boundary_transport_upper {f : ℝ → ℝ} {L x : ℝ} {s₁ s₂ : Set ℝ} {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁) (hL : 0 < L)
    (hfs₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → 0 < f ((k : ℝ) + t + 1))
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1)‖ ≤ u₁ k)
    (hx₁ : x ∈ s₁) (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hfs₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → 0 < f ((k : ℝ) + t))
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)‖ ≤ u₂ k)
    (hx₂ : x + 1 ∈ s₂) :
    deriv (fun t ↦ contProd f L (x + 1) t) x + deriv (fun s ↦ contProd f L s x) (x + 1) = 0 := by
  have hsum₀ : Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + (x + 1))) - Real.log (f ((k : ℝ) + x + 1)) := by
    convert summable_zero (α := ℝ) using 2 with k; ring
  rw [deriv_contProd_upper hs₁ hpre₁ hu₁ hL (fun k ↦ hfs₂ k (x + 1) hx₂) hfs₁ hf₁ hbound₁
      hx₁ hsum₀ hx₁,
    deriv_contProd_lower hs₂ hpre₂ hu₂ hL (fun k ↦ hfs₁ k x hx₁) hfs₂ hf₂ hbound₂
      hx₂ hsum₀ hx₂,
    show (fun k : ℕ ↦ deriv f ((k : ℝ) + (x + 1)) / f ((k : ℝ) + (x + 1))) =
      fun k : ℕ ↦ deriv f ((k : ℝ) + x + 1) / f ((k : ℝ) + x + 1) from
      funext fun k ↦ by ring_nf]
  ring

/-- Lower-boundary transport PDE for `contProd` along $x = y - 1$ (`ref.tex:96`). -/
theorem contProd_boundary_transport_lower {f : ℝ → ℝ} {L y : ℝ} {s₁ s₂ : Set ℝ} {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁) (hL : 0 < L)
    (hfs₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → 0 < f ((k : ℝ) + t + 1))
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1)‖ ≤ u₁ k)
    (hy₁ : y - 1 ∈ s₁) (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hfs₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → 0 < f ((k : ℝ) + t))
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)‖ ≤ u₂ k)
    (hy₂ : y ∈ s₂) :
    deriv (fun t ↦ contProd f L y t) (y - 1) + deriv (fun s ↦ contProd f L s (y - 1)) y = 0 := by
  simpa using contProd_boundary_transport_upper (f := f) (L := L) (x := y - 1)
    hs₁ hpre₁ hu₁ hL hfs₁ hf₁ hbound₁ hy₁ hs₂ hpre₂ hu₂ hfs₂ hf₂ hbound₂ (by simpa using hy₂)

/-- First-order transport PDE for `contSum` (`ref.tex:96`):
$\left(\frac{\partial}{\partial x} + \frac{\partial}{\partial y}\right)
\mathrm{contSum}(f, L, y, x) = \mathrm{contSum}(f', 0, y, x)$. -/
theorem contSum_transport_pde {f : ℝ → ℝ} {L y x t₁ t₂ : ℝ} {s₁ s₂ : Set ℝ} {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁)
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u₁ k)
    (ht₁ : t₁ ∈ s₁) (hsum₁ : Summable fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + t₁ + 1))
    (hx : x ∈ s₁) (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t)‖ ≤ u₂ k)
    (ht₂ : t₂ ∈ s₂) (hsum₂ : Summable fun k : ℕ ↦ f ((k : ℝ) + t₂) - f ((k : ℝ) + x + 1))
    (hy : y ∈ s₂) :
    deriv (fun t ↦ contSum f L y t) x + deriv (fun s ↦ contSum f L s x) y =
      contSum (deriv f) 0 y x := by
  rw [deriv_contSum_upper hs₁ hpre₁ hu₁ hf₁ hbound₁ ht₁ hsum₁ hx,
    deriv_contSum_lower hs₂ hpre₂ hu₂ hf₂ hbound₂ ht₂ hsum₂ hy,
    contSum_def, zero_mul, zero_add,
    (Summable.of_norm_bounded hu₂ fun k ↦ hbound₂ k y hy).tsum_sub
      (.of_norm_bounded hu₁ fun k ↦ hbound₁ k x hx)]
  ring

/-- Mixed second-order PDE for `contSum` (`ref.tex:96`):
$\frac{\partial^2}{\partial y \partial x} \mathrm{contSum}(f, L, y, x) = 0$. -/
theorem contSum_mixed_second_deriv_pde {f : ℝ → ℝ} {L y x : ℝ} {s₁ s₂ : Set ℝ} {u₁ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁)
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1)‖ ≤ u₁ k)
    (hx : x ∈ s₁) (hs₂ : IsOpen s₂) (hy : y ∈ s₂)
    (hsum₂ : ∀ s ∈ s₂, Summable fun k : ℕ ↦ f ((k : ℝ) + s) - f ((k : ℝ) + x + 1)) :
    deriv (fun s ↦ deriv (fun t ↦ contSum f L s t) x) y = 0 := by
  have hev : (fun s ↦ deriv (fun t ↦ contSum f L s t) x) =ᶠ[𝓝 y]
      fun _ ↦ L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1) := by
    filter_upwards [hs₂.mem_nhds hy] with s hs
    exact deriv_contSum_upper hs₁ hpre₁ hu₁ hf₁ hbound₁ hx (hsum₂ s hs) hx
  rw [hev.deriv_eq, deriv_const]

/-- First-order transport PDE for `contProd` (`ref.tex:98`):
$\left(\frac{\partial}{\partial x} + \frac{\partial}{\partial y}\right)
\mathrm{contProd}(f, L, y, x) =
\mathrm{contSum}(f'/f, 0, y, x) \cdot \mathrm{contProd}(f, L, y, x)$. -/
theorem contProd_transport_pde {f : ℝ → ℝ} {L y x t₁ t₂ : ℝ} {s₁ s₂ : Set ℝ} {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁) (hL : 0 < L)
    (hfs₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → 0 < f ((k : ℝ) + t + 1))
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1)‖ ≤ u₁ k)
    (ht₁ : t₁ ∈ s₁)
    (hsum₁ : Summable fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + t₁ + 1)))
    (hx : x ∈ s₁) (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hfs₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → 0 < f ((k : ℝ) + t))
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)‖ ≤ u₂ k)
    (ht₂ : t₂ ∈ s₂)
    (hsum₂ : Summable fun k : ℕ ↦ Real.log (f ((k : ℝ) + t₂)) - Real.log (f ((k : ℝ) + x + 1)))
    (hy : y ∈ s₂) :
    deriv (fun t ↦ contProd f L y t) x + deriv (fun s ↦ contProd f L s x) y =
      contSum (fun t ↦ deriv f t / f t) 0 y x * contProd f L y x := by
  rw [deriv_contProd_upper hs₁ hpre₁ hu₁ hL (fun k ↦ hfs₂ k y hy) hfs₁ hf₁ hbound₁ ht₁ hsum₁ hx,
    deriv_contProd_lower hs₂ hpre₂ hu₂ hL (fun k ↦ hfs₁ k x hx) hfs₂ hf₂ hbound₂ ht₂ hsum₂ hy,
    contSum_def, zero_mul, zero_add,
    (Summable.of_norm_bounded hu₂ fun k ↦ hbound₂ k y hy).tsum_sub
      (.of_norm_bounded hu₁ fun k ↦ hbound₁ k x hx)]
  ring

/-- Second-order nonlinear PDE for `contProd` (`ref.tex:98`):
$\mathrm{contProd}(f, L, y, x) \frac{\partial^2}{\partial y \partial x}
\mathrm{contProd}(f, L, y, x) =
\frac{\partial}{\partial x} \mathrm{contProd}(f, L, y, x)
\frac{\partial}{\partial y} \mathrm{contProd}(f, L, y, x)$. -/
theorem contProd_nonlinear_second_deriv_pde {f : ℝ → ℝ} {L y x t₂ : ℝ} {s₁ s₂ : Set ℝ}
    {u₁ u₂ : ℕ → ℝ}
    (hs₁ : IsOpen s₁) (hpre₁ : IsPreconnected s₁) (hu₁ : Summable u₁) (hL : 0 < L)
    (hfs₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → 0 < f ((k : ℝ) + t + 1))
    (hf₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → HasDerivAt f (deriv f ((k : ℝ) + t + 1)) ((k : ℝ) + t + 1))
    (hbound₁ : ∀ (k : ℕ) (t : ℝ), t ∈ s₁ → ‖deriv f ((k : ℝ) + t + 1) / f ((k : ℝ) + t + 1)‖ ≤ u₁ k)
    (hx : x ∈ s₁) (hs₂ : IsOpen s₂) (hpre₂ : IsPreconnected s₂) (hu₂ : Summable u₂)
    (hfs₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → 0 < f ((k : ℝ) + t))
    (hf₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → HasDerivAt f (deriv f ((k : ℝ) + t)) ((k : ℝ) + t))
    (hbound₂ : ∀ (k : ℕ) (t : ℝ), t ∈ s₂ → ‖deriv f ((k : ℝ) + t) / f ((k : ℝ) + t)‖ ≤ u₂ k)
    (ht₂ : t₂ ∈ s₂)
    (hsum₂ : Summable fun k : ℕ ↦ Real.log (f ((k : ℝ) + t₂)) - Real.log (f ((k : ℝ) + x + 1)))
    (hy : y ∈ s₂) :
    contProd f L y x * deriv (fun s ↦ deriv (fun t ↦ contProd f L s t) x) y =
      deriv (fun t ↦ contProd f L y t) x * deriv (fun s ↦ contProd f L s x) y := by
  have hsum_s : ∀ s ∈ s₂, Summable fun k : ℕ ↦
      Real.log (f ((k : ℝ) + s)) - Real.log (f ((k : ℝ) + x + 1)) := fun s hs ↦
    summable_of_summable_hasDerivAt_of_isPreconnected hu₂ hs₂ hpre₂
      (fun k z hz ↦ (hasDerivAt_comp_add_const ((hf₂ k z hz).log (hfs₂ k z hz).ne')).sub_const _)
      hbound₂ ht₂ hsum₂ hs
  let C : ℝ := Real.log L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1) / f ((k : ℝ) + x + 1)
  have hev : (fun s ↦ deriv (fun t ↦ contProd f L s t) x) =ᶠ[𝓝 y]
      fun s ↦ C * contProd f L s x := by
    filter_upwards [hs₂.mem_nhds hy] with s hs
    exact deriv_contProd_upper hs₁ hpre₁ hu₁ hL (fun k ↦ hfs₂ k s hs) hfs₁ hf₁ hbound₁
      hx (hsum_s s hs) hx
  have hd_lo := hasDerivAt_contProd_lower hs₂ hpre₂ hu₂ hL (fun k ↦ hfs₁ k x hx) hfs₂ hf₂ hbound₂
    ht₂ hsum₂ hy
  have hd_up : deriv (fun t ↦ contProd f L y t) x = C * contProd f L y x :=
    deriv_contProd_upper hs₁ hpre₁ hu₁ hL (fun k ↦ hfs₂ k y hy) hfs₁ hf₁ hbound₁
      hx (hsum_s y hy) hx
  rw [hev.deriv_eq, deriv_const_mul _ hd_lo.differentiableAt, hd_up]; ring

/-! ### Section 3.3: Integrating Sums (`ref.tex:99-106`) -/

private theorem continuousOn_tsum_of_dominated {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {s : Set ℝ}
    (hu : Summable u) (hcont : ∀ k : ℕ, ContinuousOn (g k) s)
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖g k t‖ ≤ u k) :
    ContinuousOn (fun t ↦ ∑' k : ℕ, g k t) s := by
  have hfin : ∀ S : Finset ℕ, ContinuousOn (fun t ↦ ∑ k ∈ S, g k t) s := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hcont a).add ih
  exact (tendstoUniformlyOn_tsum hu hbound).continuousOn
    (Filter.Eventually.of_forall hfin).frequently

private theorem hasSum_intervalIntegral_of_dominated_le {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : Summable u)
    (hcont : ∀ k : ℕ, ContinuousOn (g k) (Set.Ioc a b))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ioc a b → ‖g k t‖ ≤ u k) :
    HasSum (fun k : ℕ ↦ ∫ t in a..b, g k t) (∫ t in a..b, ∑' k : ℕ, g k t) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ u k)
    (fun k ↦ (hcont k).aestronglyMeasurable measurableSet_Ioc)
    (fun k ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hbound k t ht)
    (ae_of_all μ fun _ ↦ hu) (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (Summable.of_norm_bounded hu fun k ↦ hbound k t ht).hasSum)
  simp_rw [intervalIntegral.integral_of_le hab]; exact hdom

private theorem hasSum_intervalIntegral_of_dominated {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {a b : ℝ}
    (hu : Summable u)
    (hcont : ∀ k : ℕ, ContinuousOn (g k) (Set.uIcc a b))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc a b → ‖g k t‖ ≤ u k) :
    HasSum (fun k : ℕ ↦ ∫ t in a..b, g k t) (∫ t in a..b, ∑' k : ℕ, g k t) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hcont hbound
    exact hasSum_intervalIntegral_of_dominated_le hab hu
      (fun k ↦ (hcont k).mono Set.Ioc_subset_Icc_self)
      (fun k t ht ↦ hbound k t (Set.Ioc_subset_Icc_self ht))
  · rw [Set.uIcc_of_ge hba] at hcont hbound
    have h := (hasSum_intervalIntegral_of_dominated_le hba hu
      (fun k ↦ (hcont k).mono Set.Ioc_subset_Icc_self)
      (fun k t ht ↦ hbound k t (Set.Ioc_subset_Icc_self ht))).neg
    rw [show (fun k : ℕ ↦ ∫ t in a..b, g k t) = fun k : ℕ ↦ -∫ t in b..a, g k t from
      funext fun k ↦ intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm (f := fun t ↦ ∑' k : ℕ, g k t)]
    exact h

private theorem intervalIntegral_linear_upper (L y a x : ℝ) :
    ∫ t in a..x, L * (t - y + 1) = L * ((x - y + 1) ^ 2 - (a - y + 1) ^ 2) / 2 := by
  have hd : ∀ t ∈ Set.uIcc a x,
      HasDerivAt (fun z : ℝ ↦ L * (z - y + 1) ^ 2 / 2) (L * (t - y + 1)) t := fun t _ ↦
    ((((((hasDerivAt_id t).sub_const y).add_const 1).pow 2).const_mul L).div_const 2).congr_deriv
      (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ ↦ L * (z - y + 1)).intervalIntegrable a x)]
  ring

private theorem intervalIntegral_linear_lower (L x a y : ℝ) :
    ∫ t in a..y, L * (x - t + 1) = L * ((x - a + 1) ^ 2 - (x - y + 1) ^ 2) / 2 := by
  have hd : ∀ t ∈ Set.uIcc a y,
      HasDerivAt (fun z : ℝ ↦ -(L * (x - z + 1) ^ 2 / 2)) (L * (x - t + 1)) t := fun t _ ↦
    ((((((hasDerivAt_id t).const_sub x).add_const 1).pow 2).const_mul L).div_const
      2).neg.congr_deriv (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ ↦ L * (x - z + 1)).intervalIntegrable a y)]
  ring

/-- Repaired upper-bound integration of `contSum` (`ref.tex:100`):
$\int_a^x \mathrm{contSum}(f, L, y, t)\,dt =
\frac{L((x - y + 1)^2 - (a - y + 1)^2)}{2} +
\sum_{k=0}^\infty \left(f(k + y)(x - a) - \int_{k + a + 1}^{k + x + 1} f(t)\,dt\right)$. -/
theorem integral_contSum_upper {f : ℝ → ℝ} {L y a x : ℝ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hcont : ∀ k : ℕ, ContinuousOn (fun t : ℝ ↦ f ((k : ℝ) + t + 1)) (Set.uIcc a x))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc a x →
      ‖f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)‖ ≤ u k) :
    ∫ t in a..x, contSum f L y t =
      L * ((x - y + 1) ^ 2 - (a - y + 1) ^ 2) / 2 +
        ∑' k : ℕ, (f ((k : ℝ) + y) * (x - a) -
          ∫ t in ((k : ℝ) + a + 1)..((k : ℝ) + x + 1), f t) := by
  have hsum := hasSum_intervalIntegral_of_dominated
    (g := fun k t ↦ f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)) hu
    (fun k ↦ continuousOn_const.sub (hcont k)) hbound
  have hser_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + t + 1))) volume a x :=
    (continuousOn_tsum_of_dominated
      (g := fun k t ↦ f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)) hu
      (fun k ↦ continuousOn_const.sub (hcont k)) hbound).intervalIntegrable
  simp_rw [contSum_def]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ L * (t - y + 1)).intervalIntegrable a x) hser_int,
    intervalIntegral_linear_upper, ← hsum.tsum_eq]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont k).intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (x - a)]
  congr 1
  rw [show ∫ t in a..x, f ((k : ℝ) + t + 1) = ∫ t in a..x, f (t + ((k : ℝ) + 1)) from
      intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring,
    intervalIntegral.integral_comp_add_right f ((k : ℝ) + 1),
    show a + ((k : ℝ) + 1) = (k : ℝ) + a + 1 by ring,
    show x + ((k : ℝ) + 1) = (k : ℝ) + x + 1 by ring]

/-- Repaired lower-bound integration of `contSum` (`ref.tex:102`):
$\int_a^y \mathrm{contSum}(f, L, t, x)\,dt =
\frac{L((x - a + 1)^2 - (x - y + 1)^2)}{2} +
\sum_{k=0}^\infty \left(\int_{k + a}^{k + y} f(t)\,dt - f(k + x + 1)(y - a)\right)$. -/
theorem integral_contSum_lower {f : ℝ → ℝ} {L x a y : ℝ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hcont : ∀ k : ℕ, ContinuousOn (fun t : ℝ ↦ f ((k : ℝ) + t)) (Set.uIcc a y))
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc a y →
      ‖f ((k : ℝ) + t) - f ((k : ℝ) + x + 1)‖ ≤ u k) :
    ∫ t in a..y, contSum f L t x =
      L * ((x - a + 1) ^ 2 - (x - y + 1) ^ 2) / 2 +
        ∑' k : ℕ, ((∫ t in ((k : ℝ) + a)..((k : ℝ) + y), f t) -
          f ((k : ℝ) + x + 1) * (y - a)) := by
  have hsum := hasSum_intervalIntegral_of_dominated
    (g := fun k t ↦ f ((k : ℝ) + t) - f ((k : ℝ) + x + 1)) hu
    (fun k ↦ (hcont k).sub continuousOn_const) hbound
  have hser_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑' k : ℕ, (f ((k : ℝ) + t) - f ((k : ℝ) + x + 1))) volume a y :=
    (continuousOn_tsum_of_dominated
      (g := fun k t ↦ f ((k : ℝ) + t) - f ((k : ℝ) + x + 1)) hu
      (fun k ↦ (hcont k).sub continuousOn_const) hbound).intervalIntegrable
  simp_rw [contSum_def]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ L * (x - t + 1)).intervalIntegrable a y) hser_int,
    intervalIntegral_linear_lower, ← hsum.tsum_eq]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [intervalIntegral.integral_sub (hcont k).intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (y - a)]
  congr 1
  rw [show ∫ t in a..y, f ((k : ℝ) + t) = ∫ t in a..y, f (t + (k : ℝ)) from
      intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring,
    intervalIntegral.integral_comp_add_right f (k : ℝ), add_comm a (k : ℝ), add_comm y (k : ℝ)]

private theorem harmonicCont_term_bound (k : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    ‖((k : ℝ) + 1)⁻¹ - ((k : ℝ) + t + 1)⁻¹‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkt : (0 : ℝ) < (k : ℝ) + t + 1 := by linarith [ht.1]
  have hdiff : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + t + 1)⁻¹ =
      t / (((k : ℝ) + 1) * ((k : ℝ) + t + 1)) := by field_simp [hk.ne', hkt.ne']; ring
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 (by positivity))]
  calc t / (((k : ℝ) + 1) * ((k : ℝ) + t + 1))
      ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
        gcongr
        · exact ht.2
        · linarith [ht.1]
    _ = (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by ring

private theorem genHarmonicCont_term_bound (m k : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    ‖(((k : ℝ) + 1) ^ m)⁻¹ - (((k : ℝ) + t + 1) ^ m)⁻¹‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ m := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkt : (0 : ℝ) < (k : ℝ) + t + 1 := by linarith [ht.1]
  have hle : ((k : ℝ) + 1) ^ m ≤ ((k : ℝ) + t + 1) ^ m := by gcongr; linarith [ht.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) hle))]
  linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((k : ℝ) + t + 1) ^ m),
    (one_div (((k : ℝ) + 1) ^ m)).symm]

private theorem continuousOn_harmonicCont_uIcc_zero_one :
    ContinuousOn harmonicCont (Set.uIcc 0 1) :=
  (continuousOn_tsum_of_dominated
    (g := fun k x ↦ (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + x + 1)⁻¹))
    (summable_one_div_nat_add_one_pow le_rfl)
    (fun k ↦ continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]))
    (fun k _ ht ↦ harmonicCont_term_bound k ht)).congr fun x _ ↦ by
      rw [harmonicCont_def, contSumOne_def]; ring

private theorem continuousOn_genHarmonicCont_uIcc_zero_one {m : ℕ} (hm : 2 ≤ m) :
    ContinuousOn (genHarmonicCont m) (Set.uIcc 0 1) :=
  (continuousOn_tsum_of_dominated
    (g := fun k x ↦ ((((k : ℝ) + 1) ^ m)⁻¹ - (((k : ℝ) + x + 1) ^ m)⁻¹))
    (summable_one_div_nat_add_one_pow hm)
    (fun k ↦ continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact pow_ne_zero m (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])))
    (fun k _ ht ↦ genHarmonicCont_term_bound m k ht)).congr fun x _ ↦ by
      rw [genHarmonicCont_def, contSumOne_def]; ring

/-- Integral evaluation of the harmonic continuation on $[0, 1]$ (`ref.tex:104`):
$\int_0^1 H_x\,dx = \gamma$. -/
theorem integral_harmonicCont_zero_one :
    ∫ x in (0 : ℝ)..1, harmonicCont x = Real.eulerMascheroniConstant := by
  have hcont : ∀ k : ℕ, ContinuousOn (fun t : ℝ ↦ ((k : ℝ) + t + 1)⁻¹) (Set.uIcc 0 1) := fun k ↦
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
  have hint := integral_contSum_upper (f := fun t : ℝ ↦ t⁻¹) (L := 0) (y := 1) (a := 0) (x := 1)
    (summable_one_div_nat_add_one_pow le_rfl) hcont (fun k _ ht ↦ harmonicCont_term_bound k ht)
  rw [show (fun x : ℝ ↦ harmonicCont x) = fun x : ℝ ↦ contSum (fun t : ℝ ↦ t⁻¹) 0 1 x from
      funext fun x ↦ by rw [harmonicCont_def, contSumOne_def, contSum_def]; simp, hint]
  simp only [zero_mul, zero_div, zero_add, sub_zero, mul_one]
  have hterm : ∀ k : ℕ,
      ((k : ℝ) + 1)⁻¹ - ∫ t in ((k : ℝ) + 0 + 1)..((k : ℝ) + 1 + 1), t⁻¹ =
        (1 : ℝ) / ((k : ℝ) + 1) - (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [show (k : ℝ) + 0 + 1 = (k : ℝ) + 1 by ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
      integral_inv_of_pos hk1 hk2, Real.log_div hk2.ne' hk1.ne', one_div]
  simp_rw [hterm]
  have hnonneg : ∀ k : ℕ,
      0 ≤ (1 : ℝ) / ((k : ℝ) + 1) - (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [← Real.log_div hk2.ne' hk1.ne', sub_nonneg]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    have hdiv : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by
      field_simp [hk1.ne']; ring
    linarith
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        ((1 : ℝ) / ((k : ℝ) + 1) - (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1))) =
      (harmonic N : ℝ) - Real.log ((N : ℝ) + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, harmonic_succ]; push_cast; ring
  have hhas : HasSum
      (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)))
      Real.eulerMascheroniConstant := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]; simp_rw [hpartial]
    exact Real.tendsto_harmonic_sub_log_add_one
  exact hhas.tsum_eq

private theorem hasSum_telescope_one_div_pow {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ r - (1 : ℝ) / ((k : ℝ) + 2) ^ r) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [sub_nonneg]; gcongr; linarith]
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      ((1 : ℝ) / ((k : ℝ) + 1) ^ r - (1 : ℝ) / ((k : ℝ) + 2) ^ r) =
      1 - (1 : ℝ) / ((N : ℝ) + 1) ^ r := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [hpart]
  have hpow := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow r
  rw [zero_pow (by omega : r ≠ 0)] at hpow
  simpa using tendsto_const_nhds.sub (hpow.congr fun N ↦ by simp [one_div])

/-- Repaired integral evaluation of the generalized harmonic continuation $H_x^{(m)}$ on $[0, 1]$
for $m \ge 2$ (`ref.tex:104`):
$\int_0^1 H_x^{(m)}\,dx = \zeta(m) - \frac{1}{m - 1}$. -/
theorem integral_genHarmonicCont_zero_one {m : ℕ} (hm : 2 ≤ m) :
    ∫ x in (0 : ℝ)..1, genHarmonicCont m x = (riemannZeta m).re - 1 / ((m : ℝ) - 1) := by
  have hcont : ∀ k : ℕ, ContinuousOn (fun t : ℝ ↦ (((k : ℝ) + t + 1) ^ m)⁻¹) (Set.uIcc 0 1) :=
    fun k ↦ ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact pow_ne_zero m (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])
  have hint := integral_contSum_upper (f := fun t : ℝ ↦ (t ^ m)⁻¹) (L := 0) (y := 1)
    (a := 0) (x := 1) (summable_one_div_nat_add_one_pow hm) hcont
    (fun k _ ht ↦ genHarmonicCont_term_bound m k ht)
  rw [show (fun x : ℝ ↦ genHarmonicCont m x) =
      fun x : ℝ ↦ contSum (fun t : ℝ ↦ (t ^ m)⁻¹) 0 1 x from
      funext fun x ↦ by rw [genHarmonicCont_def, contSumOne_def, contSum_def]; simp, hint]
  simp only [zero_mul, zero_div, zero_add, sub_zero, mul_one]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_ne : ((m : ℝ) - 1) ≠ 0 := by linarith
  have hterm : ∀ k : ℕ,
      (((k : ℝ) + 1) ^ m)⁻¹ - ∫ t in ((k : ℝ) + 0 + 1)..((k : ℝ) + 1 + 1), (t ^ m)⁻¹ =
        (1 : ℝ) / ((k : ℝ) + 1) ^ m -
          (1 / ((m : ℝ) - 1)) *
            ((1 : ℝ) / ((k : ℝ) + 1) ^ (m - 1) - (1 : ℝ) / ((k : ℝ) + 2) ^ (m - 1)) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [show (k : ℝ) + 0 + 1 = (k : ℝ) + 1 by ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
      show ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), (t ^ m)⁻¹ =
        ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), t ^ (-(m : ℤ)) from
        intervalIntegral.integral_congr fun t _ ↦ (zpow_neg t m).symm, integral_zpow]
    · have hexp : -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) := by omega
      have hpow1 : ((k : ℝ) + 1) ^ m = ((k : ℝ) + 1) ^ (m - 1) * ((k : ℝ) + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hexp, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, hpow1,
        Int.cast_neg, Int.cast_natCast, show -(m : ℝ) + 1 = -((m : ℝ) - 1) by ring]
      field_simp [hm1_ne, pow_ne_zero (m - 1) hk1.ne', pow_ne_zero (m - 1) hk2.ne']; ring
    · right; refine ⟨by omega, fun h0 ↦ ?_⟩
      rw [Set.uIcc_of_le (by linarith)] at h0; linarith [h0.1]
  simp_rw [hterm]
  have htele := hasSum_telescope_one_div_pow (by omega : 1 ≤ m - 1)
  rw [(summable_one_div_nat_add_one_pow hm).tsum_sub (htele.summable.mul_left _),
    tsum_mul_left, htele.tsum_eq, ← riemannZeta_nat_re_eq_tsum hm]
  ring

/-! ### Alternating Zeta Series Evaluations (`ref.tex:106`) -/

private theorem alternating_antitone_tail_bound {d : ℕ → ℝ} {l : ℝ}
    (hanti : Antitone d) (hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * d k)
      atTop (𝓝 l)) (N : ℕ) :
    |l - ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * d k| ≤ d (2 * N) := by
  have hlo := hanti.alternating_series_le_tendsto hlim N
  have hhi := hanti.tendsto_le_alternating_series hlim N
  rw [Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * N) = 1 by simp [pow_mul], one_mul] at hhi
  rw [abs_le]; constructor <;> linarith [hanti (by omega : 2 * N ≤ 2 * N + 1)]

private theorem Ioo_zero_one_mem_nhdsWithin :
    Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
  rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]
  exact inter_mem_nhdsWithin (Set.Iio (1 : ℝ)) (Ioi_mem_nhds zero_lt_one)

private theorem tendsto_integral_uIcc_nhdsWithin_Iio {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc 0 1)) :
    Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, g x)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self
  exact (((intervalIntegral.continuousOn_primitive_interval (μ := volume)
    hg.integrableOn_uIcc) 1 (by simp) |>.mono hsub).tendsto).mono_left
    (le_inf inf_le_left (le_principal_iff.mpr Ioo_zero_one_mem_nhdsWithin))

private theorem integral_alternating_powerSeries {c : ℕ → ℝ} (hc0 : ∀ k : ℕ, 0 ≤ c k)
    {b : ℝ} (hb0 : 0 ≤ b) (hb_sum : Summable fun k : ℕ ↦ c k * b ^ (k + 1)) :
    ∫ x in (0 : ℝ)..b, ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * c k * x ^ (k + 1) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * ((c k / ((k : ℝ) + 2)) * b ^ (k + 2)) := by
  have hsum := hasSum_intervalIntegral_of_dominated
    (g := fun k (x : ℝ) ↦ (-1 : ℝ) ^ (k + 2) * c k * x ^ (k + 1)) (a := 0) (b := b) hb_sum
    (fun k ↦ ((continuous_pow (k + 1)).const_mul _).continuousOn)
    (fun k x hx ↦ by
      rw [Set.uIcc_of_le hb0] at hx
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hc0 k), abs_of_nonneg hx.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (hc0 k))
  rw [← hsum.tsum_eq]; refine tsum_congr fun k ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
  simp only [pow_add]; push_cast; ring

/-- Alternating zeta series representation of the Euler–Mascheroni constant (`ref.tex:106`):
$\sum_{k=0}^\infty \frac{(-1)^{k + 2} \zeta(k + 2)}{k + 2} = \gamma$. -/
theorem tsum_zeta_div_eq_eulerMascheroni :
    Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 2) * (riemannZeta (k + 2)).re / ((k : ℝ) + 2))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hcast : ∀ n : ℕ, ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 := fun n ↦ by push_cast; ring
  let c : ℕ → ℝ := fun k ↦ (riemannZeta (k + 2)).re / ((k : ℝ) + 2)
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by
    simp only [c, ← hcast]; exact div_nonneg (riemannZeta_nat_re_nonneg (by omega)) (by positivity)
  have hc_anti : Antitone c := fun a b hab ↦ by
    simp only [c, ← hcast]
    have h1 := riemannZeta_nat_re_anti (by omega) (by omega : a + 2 ≤ b + 2)
    have h2 := riemannZeta_nat_re_nonneg (m := a + 2) (by omega)
    gcongr
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ (riemannZeta 2).re / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (riemannZeta 2).re * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
          (tendsto_const_nhds (x := (riemannZeta 2).re)).mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      exact h1.congr fun k ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hc_nonneg fun k ↦ ?_
    simp only [c]
    exact div_le_div_of_nonneg_right
      (by rw [← hcast]; exact riemannZeta_nat_re_anti le_rfl (by omega : 2 ≤ k + 2))
      (by positivity)
  obtain ⟨L₁, hL₁⟩ := hc_anti.tendsto_alternating_series_of_tendsto_zero hc_tend
  have hlim_int : Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, harmonicCont x)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 Real.eulerMascheroniConstant) := by
    rw [← integral_harmonicCont_zero_one]
    exact tendsto_integral_uIcc_nhdsWithin_Iio continuousOn_harmonicCont_uIcc_zero_one
  have hlim_ser : Tendsto (fun b : ℝ ↦ ∑' k : ℕ, (-1 : ℝ) ^ k * (c k * b ^ (k + 2)))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 L₁) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have h2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hc_tend.comp h2) (ε / 3) (by positivity)
    have hN' : c (2 * N) < ε / 3 := by
      simpa [Real.dist_eq, abs_of_nonneg (hc_nonneg _)] using hN N le_rfl
    obtain ⟨δ₁, hδ₁, hpoly_close⟩ := Metric.continuousAt_iff.mp
      (by fun_prop : Continuous fun b : ℝ ↦
        ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * (c k * b ^ (k + 2))).continuousAt
      (ε / 3) (by positivity)
    refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun b hb_mem hb_dist ↦ ?_⟩
    have hb0 : 0 ≤ b := by
      rw [Real.dist_eq, abs_lt] at hb_dist; linarith [hb_dist.1, min_le_right δ₁ (1 / 2 : ℝ)]
    have hb1 : b ≤ 1 := le_of_lt hb_mem
    have hcb_anti : Antitone fun k : ℕ ↦ c k * b ^ (k + 2) := fun i j hij ↦
      mul_le_mul (hc_anti hij) (pow_le_pow_of_le_one hb0 hb1 (by omega))
        (pow_nonneg hb0 _) (hc_nonneg i)
    have hcb_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * (c k * b ^ (k + 2)) := by
      refine .of_norm_bounded ((summable_geometric_of_lt_one hb0 (hb_mem : b < 1)).mul_left (c 0))
        fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (hc_nonneg k) (pow_nonneg hb0 _)), pow_add]
      have h1 : c k * (b ^ k * b ^ 2) ≤ c 0 * (b ^ k * 1) :=
        mul_le_mul (hc_anti (Nat.zero_le k))
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 hb1) (by positivity))
          (by positivity) (hc_nonneg 0)
      linarith
    have htail_b := alternating_antitone_tail_bound hcb_anti hcb_sum.hasSum.tendsto_sum_nat N
    have htail_1 := alternating_antitone_tail_bound hc_anti hL₁ N
    have hpoly_b := hpoly_close (hb_dist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hpoly_b ⊢
    have hcb_le : c (2 * N) * b ^ (2 * N + 2) ≤ c (2 * N) :=
      mul_le_of_le_one_right (hc_nonneg _) (pow_le_one₀ hb0 hb1)
    have htri1 := abs_sub_le (∑' k : ℕ, (-1 : ℝ) ^ k * (c k * b ^ (k + 2)))
      (∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * (c k * b ^ (k + 2))) L₁
    have htri2 := abs_sub_le
      (∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * (c k * b ^ (k + 2)))
      (∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * c k) L₁
    rw [abs_sub_comm (∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * c k) L₁] at htri2
    simp only [one_pow, mul_one] at hpoly_b; linarith
  have hev_eq : (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, harmonicCont x) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun b : ℝ ↦ ∑' k : ℕ, (-1 : ℝ) ^ k * (c k * b ^ (k + 2)) := by
    filter_upwards [Ioo_zero_one_mem_nhdsWithin] with b hb
    have hz0 : ∀ k : ℕ, 0 ≤ (riemannZeta ((k : ℂ) + 2)).re := fun k ↦ by
      rw [← hcast]; exact riemannZeta_nat_re_nonneg (by omega)
    have hb_ge : Summable fun k : ℕ ↦ (riemannZeta (k + 2)).re * b ^ (k + 1) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hz0 k) (pow_nonneg hb.1.le _))
        (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hb.1.le hb.2).mul_left ((riemannZeta 2).re * b))
      have hzle : (riemannZeta ((k : ℂ) + 2)).re ≤ (riemannZeta 2).re := by
        rw [← hcast]; exact riemannZeta_nat_re_anti le_rfl (by omega : 2 ≤ k + 2)
      calc (riemannZeta ((k : ℂ) + 2)).re * b ^ (k + 1)
          = (riemannZeta ((k : ℂ) + 2)).re * (b ^ k * b) := by rw [pow_succ]
        _ ≤ (riemannZeta 2).re * (b ^ k * b) :=
            mul_le_mul_of_nonneg_right hzle (mul_nonneg (pow_nonneg hb.1.le _) hb.1.le)
        _ = (riemannZeta 2).re * b * b ^ k := by ring
    rw [show ∫ x in (0 : ℝ)..b, harmonicCont x = ∫ x in (0 : ℝ)..b, ∑' k : ℕ,
          (-1 : ℝ) ^ (k + 2) * (riemannZeta (k + 2)).re * x ^ (k + 1) from
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hb.1.le] at hx
          exact harmonicCont_powerSeries (by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt hb.2),
      integral_alternating_powerSeries hz0 hb.1.le hb_ge]
  rw [← tendsto_nhds_unique hlim_ser (hlim_int.congr' hev_eq)]
  refine hL₁.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [c, pow_add]; ring

/-- Repaired Abel-limit zeta series evaluation for `k ≥ 2` (`ref.tex:106`):
$\lim_{b \to 1^-} \sum_{n=0}^\infty (-1)^{n + 2} \frac{(k + n)_{k - 1}}{(k - 1)! (n + 2)}
\zeta(k + n + 1) b^{n + 2} = \zeta(k) - \frac{1}{k - 1}$. -/
theorem tsum_descFactorial_zeta_eq {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun b : ℝ ↦ ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (k + n) (k - 1) : ℝ) / (((k - 1).factorial : ℝ) * ((n : ℝ) + 2))) *
        (riemannZeta (k + n + 1)).re * b ^ (n + 2))
      (nhdsWithin 1 (Set.Iio 1))
      (𝓝 ((riemannZeta k).re - 1 / ((k : ℝ) - 1))) := by
  have hcast : ∀ n : ℕ, ((k + n + 1 : ℕ) : ℂ) = (k : ℂ) + (n : ℂ) + 1 := fun n ↦ by push_cast; ring
  have hlim_int : Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, genHarmonicCont k x)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((riemannZeta k).re - 1 / ((k : ℝ) - 1))) := by
    rw [← integral_genHarmonicCont_zero_one hk]
    exact tendsto_integral_uIcc_nhdsWithin_Iio (continuousOn_genHarmonicCont_uIcc_zero_one hk)
  have hev_eq : (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, genHarmonicCont k x) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun b : ℝ ↦ ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (k + n) (k - 1) : ℝ) / (((k - 1).factorial : ℝ) * ((n : ℝ) + 2))) *
        (riemannZeta (k + n + 1)).re * b ^ (n + 2) := by
    filter_upwards [Ioo_zero_one_mem_nhdsWithin] with b hb
    have hc0 : ∀ n : ℕ, 0 ≤
        ((Nat.descFactorial (k + n) (k - 1) : ℝ) / ((k - 1).factorial : ℝ)) *
          (riemannZeta ((k : ℂ) + (n : ℂ) + 1)).re := fun n ↦ by
      rw [← hcast]; exact mul_nonneg (by positivity) (riemannZeta_nat_re_nonneg (by omega))
    have hb_ge : Summable fun n : ℕ ↦
        ((Nat.descFactorial (k + n) (k - 1) : ℝ) / ((k - 1).factorial : ℝ)) *
          (riemannZeta (k + n + 1)).re * b ^ (n + 1) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc0 n) (pow_nonneg hb.1.le _))
        (fun n ↦ ?_)
        ((summable_choose_mul_abs_pow (by omega : 1 ≤ k)
          (by rw [abs_of_pos hb.1]; exact hb.2)).mul_left (riemannZeta 2).re)
      rw [← Nat.choose_symm (by omega : n + 1 ≤ k + n), show k + n - (n + 1) = k - 1 by omega,
        Nat.choose_eq_descFactorial_div_factorial,
        Nat.cast_div (Nat.factorial_dvd_descFactorial (k + n) (k - 1)) (by positivity),
        abs_of_pos hb.1]
      have hz : (riemannZeta ((k : ℂ) + (n : ℂ) + 1)).re ≤ (riemannZeta 2).re := by
        rw [← hcast]; exact riemannZeta_nat_re_anti le_rfl (by omega : 2 ≤ k + n + 1)
      have hp : 0 ≤ ((k + n).descFactorial (k - 1) : ℝ) / ((k - 1).factorial : ℝ) * b ^ (n + 1) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hb.1.le _)
      nlinarith
    rw [show ∫ x in (0 : ℝ)..b, genHarmonicCont k x =
        ∫ x in (0 : ℝ)..b, ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
          (((Nat.descFactorial (k + n) (k - 1) : ℝ) / ((k - 1).factorial : ℝ)) *
            (riemannZeta (k + n + 1)).re) * x ^ (n + 1) from
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hb.1.le] at hx
          rw [genHarmonicCont_powerSeries hk (by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt hb.2)]
          exact tsum_congr fun _ ↦ by ring,
      integral_alternating_powerSeries hc0 hb.1.le hb_ge]
    refine tsum_congr fun n ↦ ?_
    have hfac_ne : (((k - 1).factorial : ℝ)) ≠ 0 := by positivity
    have hn_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
    simp only [pow_add]; field_simp [hfac_ne, hn_ne]
  exact hlim_int.congr' hev_eq

/-! ### Source Discrepancy Counterexamples (`ref.tex:89, 104, 106`) -/

/-- Counterexample to the literal `ref.tex:89` formula for $H_x^{(m)}$ at $m = 3, x = 1/4$:
$H_{1/4}^{(3)} < \frac{3}{4}$, whereas the literal series
$\sum_{n=0}^\infty (-1)^{n+2} \frac{(3 + n)_2}{(n + 1)!} \zeta(n + 4) (1/4)^{n+1} > \frac{3}{4}$. -/
theorem genHarmonicCont_powerSeries_source_erratum :
    genHarmonicCont 3 (1 / 4) ≠
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ)) *
        (riemannZeta (3 + n + 1)).re * (1 / 4 : ℝ) ^ (n + 1) := by
  have hcast : ∀ n : ℕ, ((3 + n + 1 : ℕ) : ℂ) = 3 + (n : ℂ) + 1 := fun n ↦ by push_cast; ring
  have h_lhs : genHarmonicCont 3 (1 / 4) ≤ 3 / 4 := by
    rw [genHarmonicCont_def, contSumOne_def, zero_mul, zero_add]
    have hdom : ∀ k : ℕ,
        (((k : ℝ) + 1) ^ 3)⁻¹ - (((k : ℝ) + (1 / 4 : ℝ) + 1) ^ 3)⁻¹ ≤
          (3 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2 - (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkt : (0 : ℝ) < (k : ℝ) + 5 / 4 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [show (k : ℝ) + (1 / 4 : ℝ) + 1 = (k : ℝ) + 5 / 4 by ring]
      field_simp [pow_ne_zero 3 hk.ne', pow_ne_zero 3 hkt.ne',
        pow_ne_zero 2 hk.ne', pow_ne_zero 2 hk2.ne']
      nlinarith [sq_nonneg ((k : ℝ) + 1), sq_nonneg ((k : ℝ) + 2),
        sq_nonneg ((k : ℝ) * ((k : ℝ) + 1))]
    have htele : HasSum (fun k : ℕ ↦
        (3 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2 - (1 : ℝ) / ((k : ℝ) + 2) ^ 2)) (3 / 4) := by
      simpa using (hasSum_telescope_one_div_pow (by norm_num : 1 ≤ 2)).mul_left (3 / 4 : ℝ)
    have hsum_lhs : Summable fun k : ℕ ↦
        (((k : ℝ) + 1) ^ 3)⁻¹ - (((k : ℝ) + (1 / 4 : ℝ) + 1) ^ 3)⁻¹ :=
      .of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (inv_anti₀ (by positivity) (by gcongr; linarith)))
        hdom htele.summable
    exact (hsum_lhs.tsum_le_tsum hdom htele.summable).trans_eq htele.tsum_eq
  let a : ℕ → ℝ := fun n ↦
    ((Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ)) *
      (riemannZeta (3 + n + 1)).re * (1 / 4 : ℝ) ^ (n + 1)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    simp only [a, ← hcast]
    exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (riemannZeta_nat_re_nonneg (by omega))) (by positivity)
  have hd_eq : ∀ n : ℕ, Nat.descFactorial (3 + n) 2 = (3 + n) * (2 + n) := fun n ↦ by
    simp [Nat.descFactorial_succ]; ring
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    simp only [a, ← hcast]
    have hdesc : (Nat.descFactorial (3 + (n + 1)) (3 - 1) : ℝ) / (((n + 1) + 1).factorial : ℝ) ≤
        (Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ) := by
      rw [show 3 - 1 = 2 by rfl, hd_eq, hd_eq, Nat.factorial_succ (n + 1)]
      push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hquad : (3 + ((n : ℝ) + 1)) * (2 + ((n : ℝ) + 1)) ≤
          (3 + (n : ℝ)) * (2 + (n : ℝ)) * (((n : ℝ) + 1) + 1) := by nlinarith [sq_nonneg (n : ℝ)]
      exact (mul_le_mul_of_nonneg_right hquad
        (Nat.cast_nonneg (α := ℝ) ((n + 1).factorial))).trans_eq (by ring)
    exact mul_le_mul (mul_le_mul hdesc
      (riemannZeta_nat_re_anti (by omega : 2 ≤ 3 + n + 1) (by omega))
      (riemannZeta_nat_re_nonneg (by omega)) (by positivity))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (by positivity) (mul_nonneg (by positivity) (riemannZeta_nat_re_nonneg (by omega)))
  have ha_sum : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * a n := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 3) fun n ↦ ?_
    have hnat : (3 + n) * (2 + n) ≤ 6 * (n + 1).factorial := by
      match n with
      | 0 => decide
      | 1 => decide
      | m + 2 =>
        have hf := Nat.mul_le_mul_left (m + 2) (Nat.factorial_pos (m + 1))
        rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]; nlinarith
    have hd : (Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ) ≤ 6 := by
      rw [show 3 - 1 = 2 by rfl, hd_eq, div_le_iff₀ (by positivity)]; exact_mod_cast hnat
    have hz := riemannZeta_nat_re_le_two (m := 3 + n + 1) (by omega)
    have hz0 := riemannZeta_nat_re_nonneg (m := 3 + n + 1) (by omega)
    rw [hcast] at hz hz0
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (ha_nonneg n)]
    simp only [a, pow_succ']
    have h12 : ((Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ)) *
        (riemannZeta (3 + n + 1)).re ≤ 12 := by nlinarith
    calc ((Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ)) *
          (riemannZeta (3 + n + 1)).re * (1 / 4 * (1 / 4) ^ n)
        ≤ 12 * (1 / 4 * (1 / 4) ^ n) := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = 3 * (1 / 4) ^ n := by ring
  have h_rhs : (3 / 4 : ℝ) <
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ)) *
        (riemannZeta (3 + n + 1)).re * (1 / 4 : ℝ) ^ (n + 1) := by
    simp_rw [show ∀ n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (3 + n) (3 - 1) : ℝ) / ((n + 1).factorial : ℝ)) *
        (riemannZeta (3 + n + 1)).re * (1 / 4 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ n * a n from
      fun n ↦ by simp only [a, pow_add]; ring]
    have hle4 := ha_anti.alternating_series_le_tendsto ha_sum.hasSum.tendsto_sum_nat 2
    rw [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hle4
    simp only [zero_add, pow_zero, one_mul, pow_one, neg_mul] at hle4
    rw [show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num, show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num] at hle4
    have hz4 := riemannZeta_nat_re_ge_one (by norm_num : 2 ≤ 4)
    have hz5 := riemannZeta_nat_re_le_two (by norm_num : 2 ≤ 5)
    have hz6 := riemannZeta_nat_re_ge_one (by norm_num : 2 ≤ 6)
    have hz7 := riemannZeta_nat_re_le_two (by norm_num : 2 ≤ 7)
    simp only [a, show (3 + 0).descFactorial (3 - 1) = 6 by decide,
      show (3 + 1).descFactorial (3 - 1) = 12 by decide,
      show (3 + 2).descFactorial (3 - 1) = 20 by decide,
      show (3 + 3).descFactorial (3 - 1) = 30 by decide,
      show (0 + 1).factorial = 1 by decide, show (1 + 1).factorial = 2 by decide,
      show (2 + 1).factorial = 6 by decide, show (3 + 1).factorial = 24 by decide,
      Nat.cast_ofNat, Nat.cast_one] at hle4 ⊢
    norm_num at hz4 hz5 hz6 hz7 hle4 ⊢; linarith
  linarith

/-- Counterexample to the literal `ref.tex:104` integral formula at $m = 3$:
$\int_0^1 H_x^{(3)}\,dx = \zeta(3) - \frac{1}{2} \ne \zeta(3) - 3 + 1$. -/
theorem integral_genHarmonicCont_zero_one_source_erratum :
    ∫ x in (0 : ℝ)..1, genHarmonicCont 3 x ≠ (riemannZeta 3).re - (3 : ℝ) + 1 := by
  rw [integral_genHarmonicCont_zero_one (by norm_num)]; intro h; linarith

/-- Counterexample to the literal `ref.tex:106` series at $k = 2$:
the series $\sum_{n=0}^\infty (-1)^{n+2} \frac{(2+n)_1}{1!(n+2)} \zeta(n+3)$ diverges (so its
`tsum` is $0 \ne \zeta(2) - 1$). -/
theorem tsum_descFactorial_zeta_source_erratum :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (2 + n) (2 - 1) : ℝ) / (((2 - 1).factorial : ℝ) * ((n : ℝ) + 2))) *
        (riemannZeta (2 + n + 1)).re) ≠ (riemannZeta 2).re - (2 : ℝ) + 1 := by
  have hcast : ∀ n : ℕ, ((2 + n + 1 : ℕ) : ℂ) = 2 + (n : ℂ) + 1 := fun n ↦ by push_cast; ring
  have hnot : ¬Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 2) *
      ((Nat.descFactorial (2 + n) (2 - 1) : ℝ) / (((2 - 1).factorial : ℝ) * ((n : ℝ) + 2))) *
      (riemannZeta (2 + n + 1)).re := by
    intro hsum; have hnorm := hsum.tendsto_atTop_zero.norm; rw [norm_zero] at hnorm
    have hge : ∀ n : ℕ, 1 ≤ ‖(-1 : ℝ) ^ (n + 2) *
        ((Nat.descFactorial (2 + n) (2 - 1) : ℝ) / (((2 - 1).factorial : ℝ) * ((n : ℝ) + 2))) *
        (riemannZeta (2 + n + 1)).re‖ := fun n ↦ by
      have hdesc : (Nat.descFactorial (2 + n) (2 - 1) : ℝ) /
          (((2 - 1).factorial : ℝ) * ((n : ℝ) + 2)) = 1 := by
        simp only [show 2 - 1 = 1 by rfl, Nat.descFactorial_one, Nat.factorial_one,
          Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_mul]
        rw [add_comm (2 : ℝ)]; exact div_self (by positivity : ((n : ℝ) + 2) ≠ 0)
      rw [hdesc, mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        ← hcast, abs_of_nonneg (riemannZeta_nat_re_nonneg (by omega))]
      exact riemannZeta_nat_re_ge_one (by omega)
    linarith [ge_of_tendsto' hnorm hge]
  rw [tsum_eq_zero_of_not_summable hnot]
  have hz := riemannZeta_nat_re_eq_tsum (m := 2) le_rfl
  rw [(summable_one_div_nat_add_one_pow le_rfl).tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr (summable_one_div_nat_add_one_pow le_rfl)).tsum_eq_zero_add] at hz
  have hnonneg : 0 ≤ ∑' n : ℕ, (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) + 1) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  simp_rw [one_div] at hnonneg; push_cast at hnonneg hz; norm_num at hz; linarith

end Papers.arxiv_2402_03372
