module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.XiRegularization
public import Papers.arxiv_2410_20929.ThermodynamicLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermodynamic-Limit Analysis of the Discrete Correlator Sums $S_0$ and $S_1$

Formalization of the $S_0$ and $S_1$ portions of Appendix A of Sant'Ana and Liu
(`arXiv:2410.20929v4`): finite-size Bethe-root lattices $\mu_j = 2\pi j / L$ and
$\lambda_\ell = 2\pi(\ell + 1/2)/L$, the discrete oscillatory sums $S_0$ and $S_1$,
midpoint Riemann-sum convergence, exact odd-symmetry cancellation for $\sum (j - 1/2)^{-1}$,
and iterated thermodynamic limits to $\frac{1}{2\pi}\Upsilon(x, t)$ and
$\frac{1}{2\pi}\Xi(x, t, q)$ under standard Lean axioms. The second-order sum $S_2$ is
formalized in `DiscreteSumS2Limit.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. Oscillatory Function and Finite-$L$ Lattices -/

/-- Oscillatory phase function $f(\mu) = e^{i(t\mu^2 - x\mu)}$. -/
def tgOscillatoryFn (x t mu : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t * mu ^ 2 - x * mu : ℝ) : ℂ))
/-- Unapplied defining equation for `tgOscillatoryFn`. -/
theorem tgOscillatoryFn_def : tgOscillatoryFn = fun x t mu : ℝ ↦
    Complex.exp (Complex.I * ((t * mu ^ 2 - x * mu : ℝ) : ℂ)) := by rfl
/-- Evaluation of `tgOscillatoryFn`. -/
@[simp] theorem tgOscillatoryFn_apply (x t mu : ℝ) :
    tgOscillatoryFn x t mu = Complex.exp (Complex.I * ((t * mu ^ 2 - x * mu : ℝ) : ℂ)) := by rfl
/-- Unit modulus of the oscillatory phase function `tgOscillatoryFn`. -/
theorem norm_tgOscillatoryFn (x t mu : ℝ) : ‖tgOscillatoryFn x t mu‖ = 1 := by
  rw [tgOscillatoryFn_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]
/-- Derivative of `k ↦ tgOscillatoryFn x t k` on `ℝ`. -/
theorem hasDerivAt_tgOscillatoryFn (x t mu : ℝ) :
    HasDerivAt (fun k : ℝ ↦ tgOscillatoryFn x t k)
      (Complex.I * ((2 * t * mu - x : ℝ) : ℂ) * tgOscillatoryFn x t mu) mu := by
  have hof : HasDerivAt (fun k : ℝ ↦ (k : ℂ)) 1 mu := Complex.ofRealCLM.hasDerivAt (x := mu)
  have harg : HasDerivAt (fun k : ℝ ↦ Complex.I * ((t * k ^ 2 - x * k : ℝ) : ℂ))
      (Complex.I * ((2 * t * mu - x : ℝ) : ℂ)) mu := by
    have h1 := (((hof.pow 2).const_mul (t : ℂ)).sub (hof.const_mul (x : ℂ))).const_mul Complex.I
    exact (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun k ↦ by push_cast; rfl)).congr_deriv (by push_cast; ring)
  simpa only [tgOscillatoryFn_apply, mul_comm] using harg.cexp
/-- Finite-volume integer momentum lattice $\mu_j = 2\pi j / L$. -/
def tgLatticeMu (L : ℝ) (j : ℤ) : ℝ := 2 * Real.pi * (j : ℝ) / L
/-- Unapplied defining equation for `tgLatticeMu`. -/
theorem tgLatticeMu_def : tgLatticeMu = fun (L : ℝ) (j : ℤ) ↦ 2 * Real.pi * (j : ℝ) / L := by rfl
/-- Evaluation of `tgLatticeMu`. -/
@[simp] theorem tgLatticeMu_apply (L : ℝ) (j : ℤ) :
    tgLatticeMu L j = 2 * Real.pi * (j : ℝ) / L := by rfl
/-- Finite-volume half-integer momentum lattice $\lambda_\ell = 2\pi(\ell + 1/2) / L$. -/
def tgLatticeLambda (L : ℝ) (l : ℤ) : ℝ := 2 * Real.pi * ((l : ℝ) + 1 / 2) / L
/-- Unapplied defining equation for `tgLatticeLambda`. -/
theorem tgLatticeLambda_def :
    tgLatticeLambda = fun (L : ℝ) (l : ℤ) ↦ 2 * Real.pi * ((l : ℝ) + 1 / 2) / L := by rfl
/-- Evaluation of `tgLatticeLambda`. -/
@[simp] theorem tgLatticeLambda_apply (L : ℝ) (l : ℤ) :
    tgLatticeLambda L l = 2 * Real.pi * ((l : ℝ) + 1 / 2) / L := by rfl

/-! ### 2. Discrete Sums $S_0$, $S_1$, $S_2$ -/

/-- Discrete zeroth-order sum $S_0 = \frac{1}{L}\sum_{j=-M}^M f(\mu_j)$. -/
def tgSumS0 (L x t : ℝ) (M : ℕ) : ℂ :=
  (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tgOscillatoryFn x t (tgLatticeMu L j)
/-- Unapplied defining equation for `tgSumS0`. -/
theorem tgSumS0_def : tgSumS0 = fun (L x t : ℝ) (M : ℕ) ↦
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tgOscillatoryFn x t (tgLatticeMu L j) := by rfl
/-- Evaluation of `tgSumS0`. -/
@[simp] theorem tgSumS0_apply (L x t : ℝ) (M : ℕ) : tgSumS0 L x t M =
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tgOscillatoryFn x t (tgLatticeMu L j) := by rfl
/-- Discrete first-order Cauchy-kernel sum $S_1 = \frac{1}{L}\sum_{j=-M}^M
\frac{f(\mu_j)}{\mu_j - \lambda_\ell}$. -/
def tgSumS1 (L x t : ℝ) (l : ℤ) (M : ℕ) : ℂ :=
  (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
    tgOscillatoryFn x t (tgLatticeMu L j) / ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ)
/-- Unapplied defining equation for `tgSumS1`. -/
theorem tgSumS1_def : tgSumS1 = fun (L x t : ℝ) (l : ℤ) (M : ℕ) ↦
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      tgOscillatoryFn x t (tgLatticeMu L j) /
        ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) := by rfl
/-- Evaluation of `tgSumS1`. -/
@[simp] theorem tgSumS1_apply (L x t : ℝ) (l : ℤ) (M : ℕ) : tgSumS1 L x t l M =
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      tgOscillatoryFn x t (tgLatticeMu L j) /
        ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) := by rfl
/-! ### 3. Unified Midpoint Riemann-Sum Helper and $S_0$ Thermodynamic Limit -/

/-- No integer equals $1/2$: $(k : \mathbb{R}) - 1/2 \neq 0$. -/
theorem int_sub_half_ne_zero (k : ℤ) : (k : ℝ) - 1 / 2 ≠ 0 := fun h ↦ by
  have : (2 * k : ℤ) = 1 :=
    Int.cast_injective (by push_cast; linarith : ((2 * k : ℤ) : ℝ) = (1 : ℤ))
  omega

/-- Exact difference between the integer and half-integer momentum lattices:
$\mu_j - \lambda_\ell = \frac{2\pi}{L}(j - \ell - 1/2)$. -/
theorem tgLatticeMu_sub_tgLatticeLambda (L : ℝ) (j l : ℤ) :
    tgLatticeMu L j - tgLatticeLambda L l =
      (2 * Real.pi / L) * ((j : ℝ) - (l : ℝ) - 1 / 2) := by
  rw [tgLatticeMu_apply, tgLatticeLambda_apply]; ring

/-- Non-vanishing of the lattice separation $\mu_j - \lambda_\ell \neq 0$ for $L \neq 0$. -/
theorem tgLatticeMu_sub_tgLatticeLambda_ne_zero {L : ℝ} (hL : L ≠ 0) (j l : ℤ) :
    tgLatticeMu L j - tgLatticeLambda L l ≠ 0 := by
  rw [tgLatticeMu_sub_tgLatticeLambda]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL)
    (by simpa [Int.cast_sub] using int_sub_half_ne_zero (j - l))

private lemma tgLatticeMu_injective {L : ℝ} (hL : L ≠ 0) : Function.Injective (tgLatticeMu L) := by
  intro j₁ j₂ h; rw [tgLatticeMu_apply, tgLatticeMu_apply] at h
  have hmul : 2 * Real.pi * (j₁ : ℝ) = 2 * Real.pi * (j₂ : ℝ) := by
    simpa [div_mul_cancel₀ _ hL] using congrArg (· * L) h
  exact Int.cast_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul)

private lemma norm_midpoint_sum_sub_integral_le {g : ℝ → ℂ} {a₀ h ε : ℝ} {n : ℕ}
    (hh : 0 < h) (hg : ContinuousOn g (Set.Icc a₀ (a₀ + (n : ℝ) * h)))
    (hosc : ∀ u ∈ Set.Icc a₀ (a₀ + (n : ℝ) * h), ∀ v ∈ Set.Icc a₀ (a₀ + (n : ℝ) * h),
      |u - v| ≤ h / 2 → ‖g u - g v‖ ≤ ε) :
    ‖(h : ℂ) * (∑ k ∈ Finset.range n, g (a₀ + ((k : ℝ) + 1 / 2) * h)) -
        ∫ u in a₀..(a₀ + (n : ℝ) * h), g u‖ ≤ (n : ℝ) * h * ε := by
  let x : ℕ → ℝ := fun k ↦ a₀ + (k : ℝ) * h
  have hx_mem : ∀ k : ℕ, k ≤ n → x k ∈ Set.Icc a₀ (a₀ + (n : ℝ) * h) := fun k hk ↦
    ⟨by dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg k) hh.le],
     by dsimp only [x]; nlinarith [show (k : ℝ) ≤ (n : ℝ) from by exact_mod_cast hk]⟩
  have hg_int : ∀ u ∈ Set.Icc a₀ (a₀ + (n : ℝ) * h), ∀ v ∈ Set.Icc a₀ (a₀ + (n : ℝ) * h),
      IntervalIntegrable g volume u v :=
    fun u hu v hv ↦ (hg.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ Finset.range m, ∫ u in (x k)..(x (k + 1)), g u) = ∫ u in a₀..(x m), g u := by
    intro m; induction m with
    | zero => intro _; simp [x]
    | succ m ih =>
      intro hm; rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg_int a₀ (by simpa [x] using hx_mem 0 (Nat.zero_le n))
          (x m) (hx_mem m (Nat.le_of_succ_le hm)))
        (hg_int (x m) (hx_mem m (Nat.le_of_succ_le hm)) (x (m + 1)) (hx_mem (m + 1) hm))
  have hdiff_sub : ∀ k : ℕ, x (k + 1) - x k = h := fun k ↦ by dsimp only [x]; push_cast; ring
  have hrhs_sum : (h : ℂ) * (∑ k ∈ Finset.range n, g (a₀ + ((k : ℝ) + 1 / 2) * h)) =
      ∑ k ∈ Finset.range n, ∫ _u in (x k)..(x (k + 1)), g (a₀ + ((k : ℝ) + 1 / 2) * h) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, hdiff_sub k, Complex.real_smul]
  have hdiff_eq : (h : ℂ) * (∑ k ∈ Finset.range n, g (a₀ + ((k : ℝ) + 1 / 2) * h)) -
        ∫ u in a₀..(a₀ + (n : ℝ) * h), g u =
      ∑ k ∈ Finset.range n,
        ∫ u in (x k)..(x (k + 1)), (g (a₀ + ((k : ℝ) + 1 / 2) * h) - g u) := by
    rw [hrhs_sum, show a₀ + (n : ℝ) * h = x n from rfl, ← hsplit n le_rfl,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hg_int _ (hx_mem k hk_lt.le) _ (hx_mem (k + 1) hk_lt))).symm
  rw [hdiff_eq]; refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range n,
        ‖∫ u in (x k)..(x (k + 1)), (g (a₀ + ((k : ℝ) + 1 / 2) * h) - g u)‖
      ≤ ∑ _k ∈ Finset.range n, ε * h := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hxk_le : x k ≤ x (k + 1) := by dsimp only [x]; push_cast; linarith
        have hc_sub : a₀ + ((k : ℝ) + 1 / 2) * h ∈ Set.Icc (x k) (x (k + 1)) := by
          dsimp only [x]; constructor <;> [linarith; (push_cast; linarith)]
        have hc_mem := Set.Icc_subset_Icc (hx_mem k hk_lt.le).1 (hx_mem (k + 1) hk_lt).2 hc_sub
        have hbd : ∀ u ∈ Set.uIoc (x k) (x (k + 1)),
            ‖g (a₀ + ((k : ℝ) + 1 / 2) * h) - g u‖ ≤ ε := fun u hu ↦ by
          rw [Set.uIoc_of_le hxk_le] at hu
          have hu_sub : u ∈ Set.Icc (x k) (x (k + 1)) := ⟨hu.1.le, hu.2⟩
          have hu_mem := Set.Icc_subset_Icc (hx_mem k hk_lt.le).1 (hx_mem (k + 1) hk_lt).2 hu_sub
          have habs : |(a₀ + ((k : ℝ) + 1 / 2) * h) - u| ≤ h / 2 := by
            rw [abs_le]; dsimp only [x] at hu_sub; push_cast at hu_sub
            constructor <;> linarith [hu_sub.1, hu_sub.2]
          exact hosc _ hc_mem _ hu_mem habs
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rwa [hdiff_sub k, abs_of_pos hh] at hnorm
    _ = (n : ℝ) * h * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Relation between $2\pi S_0$ and `tgDiscreteUpsilon` on the finite-$L$ momentum lattice. -/
theorem tgSumS0_eq_tgDiscreteUpsilon (L x t : ℝ) (M : ℕ) :
    2 * (Real.pi : ℂ) * tgSumS0 L x t M =
      tgDiscreteUpsilon L ((Finset.Icc (-(M : ℤ)) M).image (tgLatticeMu L)) x t := by
  by_cases hL : L = 0
  · subst hL; simp [tgSumS0_apply, tgDiscreteUpsilon_apply]
  · rw [tgSumS0_apply, tgDiscreteUpsilon_apply,
      Finset.sum_image (fun j₁ _ j₂ _ h ↦ tgLatticeMu_injective hL h), ← mul_assoc]
    simp only [tgOscillatoryFn_apply]; congr 1; ring

private lemma norm_integral_endpoints_sub_le {g : ℝ → ℂ} {A B a b a' b' M : ℝ}
    (hg : ContinuousOn g (Set.Icc A B)) (hM : ∀ u ∈ Set.Icc A B, ‖g u‖ ≤ M)
    (ha : a ∈ Set.Icc A B) (hb : b ∈ Set.Icc A B)
    (ha' : a' ∈ Set.Icc A B) (hb' : b' ∈ Set.Icc A B) :
    ‖(∫ u in a'..b', g u) - ∫ u in a..b, g u‖ ≤ M * (|a' - a| + |b' - b|) := by
  have hint : ∀ u ∈ Set.Icc A B, ∀ v ∈ Set.Icc A B, IntervalIntegrable g volume u v :=
    fun u hu v hv ↦ (hg.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : (∫ u in a'..b', g u) =
      (∫ u in a'..a, g u) + (∫ u in a..b, g u) + ∫ u in b..b', g u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint a' ha' a ha) (hint a ha b hb),
      intervalIntegral.integral_add_adjacent_intervals (hint a' ha' b hb) (hint b hb b' hb')]
  rw [show (∫ u in a'..b', g u) - ∫ u in a..b, g u =
      (∫ u in a'..a, g u) + ∫ u in b..b', g u by rw [hsplit]; ring]
  have h1 : ‖∫ u in a'..a, g u‖ ≤ M * |a' - a| := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a') (b := a) (f := g)
      (C := M) fun u hu ↦ hM u (Set.uIcc_subset_Icc ha' ha (Set.uIoc_subset_uIcc hu))
    rwa [abs_sub_comm] at hbd
  have h2 : ‖∫ u in b..b', g u‖ ≤ M * |b' - b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b') (f := g)
      (C := M) fun u hu ↦ hM u (Set.uIcc_subset_Icc hb hb' (Set.uIoc_subset_uIcc hu))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Convergence of the lattice cutoff $\lfloor R L / (2\pi) \rfloor \cdot (2\pi / L) \to R$ as
$L \to +\infty$. -/
theorem tendsto_floor_mul_step {R : ℝ} (hR : 0 < R) :
    Tendsto (fun L : ℝ ↦ (Nat.floor (R * L / (2 * Real.pi)) : ℝ) * (2 * Real.pi / L))
      atTop (𝓝 R) := by
  have hlow : Tendsto (fun L : ℝ ↦ R - 2 * Real.pi / L) atTop (𝓝 R) := by
    simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := R)).sub
      ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hmul := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor (R * L / (2 * Real.pi))).le
      (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hL).le
    have : (R * L / (2 * Real.pi) - 1) * (2 * Real.pi / L) = R - 2 * Real.pi / L := by
      field_simp [hL.ne', Real.pi_ne_zero]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hmul := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (mul_nonneg hR.le hL.le) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)))
      (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hL).le
    have : R * L / (2 * Real.pi) * (2 * Real.pi / L) = R := by
      field_simp [hL.ne', Real.pi_ne_zero]
    linarith

/-- Convergence of parameter-dependent midpoint Riemann sums with mesh $2\pi / L$ and converging
endpoints to the interval integral $\int_a^b g(q, u)\,du$. -/
theorem tendsto_param_midpoint_sum {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {qSeq a₀ : ℝ → ℝ} {n : ℝ → ℕ} {q a b : ℝ} (hab : a < b)
    (hq : Tendsto qSeq atTop (𝓝 q)) (ha : Tendsto a₀ atTop (𝓝 a))
    (hb : Tendsto (fun L ↦ a₀ L + (n L : ℝ) * (2 * Real.pi / L)) atTop (𝓝 b)) :
    Tendsto (fun L ↦ ((2 * Real.pi / L : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (n L), g (qSeq L) (a₀ L + ((k : ℝ) + 1 / 2) * (2 * Real.pi / L)))
      atTop (𝓝 (∫ u in a..b, g q u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set K : Set (ℝ × ℝ) := Set.Icc (q - 1) (q + 1) ×ˢ Set.Icc (a - 1) (b + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  set M : ℝ := max M₀ 0; set W : ℝ := b - a + 2
  have hM : ∀ p ∈ K, ‖g p.1 p.2‖ ≤ M := fun p hp ↦ (hM₀ p hp).trans (le_max_left _ _)
  have hW : 0 < W := by dsimp only [W]; linarith
  set η : ℝ := ε / (6 * W); have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  set ρ : ℝ := min 1 (ε / (6 * (M + 1))); have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  have h0 : Tendsto (fun L : ℝ ↦ 2 * Real.pi / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev : ∀ᶠ L : ℝ in atTop, (0 < L ∧ 2 * Real.pi / L < min 1 δ) ∧
      |qSeq L - q| < min 1 δ ∧ |a₀ L - a| < ρ ∧
      |a₀ L + (n L : ℝ) * (2 * Real.pi / L) - b| < ρ := by
    have h1 := hq.eventually (Metric.ball_mem_nhds q (lt_min zero_lt_one hδ_pos))
    have h2 := ha.eventually (Metric.ball_mem_nhds a hρ)
    have h3 := hb.eventually (Metric.ball_mem_nhds b hρ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      h0.eventually (Iio_mem_nhds (lt_min zero_lt_one hδ_pos)), h1, h2, h3] with L hL hh h1 h2 h3
    simp only [Real.dist_eq] at h1 h2 h3; exact ⟨⟨hL, hh⟩, h1, h2, h3⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev; refine ⟨L₀, fun L hL ↦ ?_⟩
  rcases hL₀ L hL with ⟨⟨hL_pos, hh_lt⟩, hq_lt, ha_lt, hb_lt⟩
  set h : ℝ := 2 * Real.pi / L; have hh_pos : 0 < h := div_pos (by positivity) hL_pos
  set b₀ : ℝ := a₀ L + (n L : ℝ) * h
  have hqL_mem : qSeq L ∈ Set.Icc (q - 1) (q + 1) := by
    have := abs_lt.mp (lt_of_lt_of_le hq_lt (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
  have hq_mem : q ∈ Set.Icc (q - 1) (q + 1) := ⟨by linarith, by linarith⟩
  have haL_mem : a₀ L ∈ Set.Icc (a - 1) (b + 1) := by
    have := abs_lt.mp (lt_of_lt_of_le ha_lt (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
  have hbL_mem : b₀ ∈ Set.Icc (a - 1) (b + 1) := by
    have := abs_lt.mp (lt_of_lt_of_le hb_lt (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
  have hsub_Icc : Set.Icc (a₀ L) b₀ ⊆ Set.Icc (a - 1) (b + 1) :=
    Set.Icc_subset_Icc haL_mem.1 hbL_mem.2
  have hnh_le_W : (n L : ℝ) * h ≤ W := by
    have := abs_lt.mp (lt_of_lt_of_le ha_lt (min_le_left _ _))
    have := abs_lt.mp (lt_of_lt_of_le hb_lt (min_le_left _ _))
    dsimp only [b₀, W] at *; linarith
  have hstep1 : ‖(h : ℂ) * (∑ k ∈ Finset.range (n L),
        g (qSeq L) (a₀ L + ((k : ℝ) + 1 / 2) * h)) -
      (h : ℂ) * (∑ k ∈ Finset.range (n L),
        g q (a₀ L + ((k : ℝ) + 1 / 2) * h))‖ ≤ (n L : ℝ) * h * η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hh_pos]
    calc h * ‖∑ k ∈ Finset.range (n L),
          (g (qSeq L) (a₀ L + ((k : ℝ) + 1 / 2) * h) - g q (a₀ L + ((k : ℝ) + 1 / 2) * h))‖
        ≤ h * ∑ k ∈ Finset.range (n L),
            ‖g (qSeq L) (a₀ L + ((k : ℝ) + 1 / 2) * h) - g q (a₀ L + ((k : ℝ) + 1 / 2) * h)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh_pos.le
      _ ≤ h * ∑ _k ∈ Finset.range (n L), η := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hh_pos.le
          have hk_lt : (k : ℝ) + 1 ≤ (n L : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          have hu_mem : a₀ L + ((k : ℝ) + 1 / 2) * h ∈ Set.Icc (a - 1) (b + 1) :=
            hsub_Icc ⟨by linarith [mul_pos (by positivity : 0 < (k : ℝ) + 1 / 2) hh_pos],
              by dsimp only [b₀]; nlinarith⟩
          have hd : dist (qSeq L, a₀ L + ((k : ℝ) + 1 / 2) * h)
              (q, a₀ L + ((k : ℝ) + 1 / 2) * h) < δ := by
            rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
            exact lt_of_lt_of_le hq_lt (min_le_right _ _)
          simpa [dist_eq_norm] using (hδ _ ⟨hqL_mem, hu_mem⟩ _ ⟨hq_mem, hu_mem⟩ hd).le
      _ = (n L : ℝ) * h * η := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hstep2 : ‖(h : ℂ) * (∑ k ∈ Finset.range (n L), g q (a₀ L + ((k : ℝ) + 1 / 2) * h)) -
      ∫ u in (a₀ L)..b₀, g q u‖ ≤ (n L : ℝ) * h * η := by
    refine norm_midpoint_sum_sub_integral_le hh_pos
      (hg.comp (continuous_const.prodMk continuous_id)).continuousOn fun u hu v hv huv ↦ ?_
    have hd : dist (q, u) (q, v) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact huv.trans_lt (by linarith [lt_of_lt_of_le hh_lt (min_le_right _ _)])
    simpa [dist_eq_norm] using (hδ _ ⟨hq_mem, hsub_Icc hu⟩ _ ⟨hq_mem, hsub_Icc hv⟩ hd).le
  have hstep3 : ‖(∫ u in (a₀ L)..b₀, g q u) - ∫ u in a..b, g q u‖ < ε / 3 := by
    have hle := norm_integral_endpoints_sub_le (A := a - 1) (B := b + 1) (a := a) (b := b) (M := M)
      (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun u hu ↦ hM (q, u) ⟨hq_mem, hu⟩) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      haL_mem hbL_mem
    have hsum_lt : |a₀ L - a| + |b₀ - b| < ε / (3 * (M + 1)) :=
      (add_lt_add (lt_of_lt_of_le ha_lt (min_le_right _ _))
        (lt_of_lt_of_le hb_lt (min_le_right _ _))).trans_eq
        (by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring)
    calc ‖(∫ u in (a₀ L)..b₀, g q u) - ∫ u in a..b, g q u‖ ≤ M * (|a₀ L - a| + |b₀ - b|) := hle
      _ ≤ (M + 1) * (|a₀ L - a| + |b₀ - b|) :=
          mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ε / 3 := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
  have h12 : (n L : ℝ) * h * η ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_right hnh_le_W hη.le).trans_eq (by dsimp only [η]; field_simp [hW.ne'])
  rw [dist_eq_norm]
  have htri := (norm_sub_le_norm_sub_add_norm_sub _
      ((h : ℂ) * ∑ k ∈ Finset.range (n L), g q (a₀ L + ((k : ℝ) + 1 / 2) * h)) _).trans
    (add_le_add hstep1 ((norm_sub_le_norm_sub_add_norm_sub _ (∫ u in (a₀ L)..b₀, g q u) _).trans
      (add_le_add hstep2 hstep3.le)))
  linarith

/-- Finite-cutoff thermodynamic limit of $S_0$ on $[-R, R]$ as $L \to +\infty$. -/
theorem tendsto_tgSumS0_intervalIntegral {R : ℝ} (hR : 0 < R) (x t : ℝ) :
    Tendsto (fun L : ℝ ↦ tgSumS0 L x t (Nat.floor (R * L / (2 * Real.pi)))) atTop
      (𝓝 ((1 / (2 * (Real.pi : ℂ))) * ∫ k in (-R)..R, tgOscillatoryFn x t k)) := by
  have hg : Continuous (Function.uncurry fun (_ : ℝ) (k : ℝ) ↦ tgOscillatoryFn x t k) := by
    rw [show Function.uncurry (fun (_ : ℝ) (k : ℝ) ↦ tgOscillatoryFn x t k) =
        fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((t * p.2 ^ 2 - x * p.2 : ℝ) : ℂ)) from
      funext fun p ↦ tgOscillatoryFn_apply x t p.2]; fun_prop
  have hstep0 : Tendsto (fun L : ℝ ↦ 2 * Real.pi / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hfloor := tendsto_floor_mul_step hR
  have ha : Tendsto (fun L : ℝ ↦
      -((Nat.floor (R * L / (2 * Real.pi)) : ℝ) + 1 / 2) * (2 * Real.pi / L)) atTop (𝓝 (-R)) := by
    have h1 := (hfloor.add (hstep0.const_mul (1 / 2 : ℝ))).neg
    rw [mul_zero, add_zero] at h1; exact h1.congr fun L ↦ by ring
  have hb : Tendsto (fun L : ℝ ↦
      -((Nat.floor (R * L / (2 * Real.pi)) : ℝ) + 1 / 2) * (2 * Real.pi / L) +
        ((2 * Nat.floor (R * L / (2 * Real.pi)) + 1 : ℕ) : ℝ) * (2 * Real.pi / L))
      atTop (𝓝 R) := by
    have h1 := hfloor.add (hstep0.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at h1; exact h1.congr fun L ↦ by push_cast; ring
  refine ((tendsto_param_midpoint_sum hg (by linarith : -R < R)
    (tendsto_const_nhds (x := (0 : ℝ))) ha hb).const_mul (1 / (2 * (Real.pi : ℂ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
  set M : ℕ := Nat.floor (R * L / (2 * Real.pi))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [tgSumS0_apply, ← mul_assoc,
    show (1 / (2 * (Real.pi : ℂ))) * ((2 * Real.pi / L : ℝ) : ℂ) = 1 / (L : ℂ) by
      push_cast; field_simp [hpi]]
  congr 1
  exact Finset.sum_nbij' (fun k : ℕ ↦ (k : ℤ) - (M : ℤ)) (fun j : ℤ ↦ (j + (M : ℤ)).toNat)
    (fun k hk ↦ by rw [Finset.mem_Icc]; have := Finset.mem_range.mp hk; constructor <;> omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega))
    (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
    (fun k _ ↦ by rw [tgLatticeMu_apply]; congr 1; push_cast; ring)
/-- Iterated thermodynamic limit of $S_0$ to $\frac{1}{2\pi}\Upsilon(x, t)$. -/
theorem tendsto_tgSumS0_iterated {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀,
      ‖tgSumS0 L x t (Nat.floor (R * L / (2 * Real.pi))) -
          (1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t‖ < δ := by
  intro δ hδ
  have hups : Tendsto (fun R : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) * ∫ k in (-R)..R, tgOscillatoryFn x t k)
      atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t)) :=
    ((tendsto_intervalIntegral_upsilon ht x).const_mul _).congr fun R ↦
      congrArg _ (intervalIntegral.integral_congr fun k _ ↦ by
        rw [tgOscillatoryFn_apply]; congr 1; push_cast; ring)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hups (δ / 2) (half_pos hδ)
  refine ⟨max R₁ 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) hR)
  have hI_dist := hR₁ R (le_trans (le_max_left R₁ 1) hR); rw [dist_eq_norm] at hI_dist
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_tgSumS0_intervalIntegral hR_pos x t) (δ / 2) (half_pos hδ)
  refine ⟨max L₁ 1, by positivity, fun L hL ↦ ?_⟩
  have hL_dist := hL₁ L (le_trans (le_max_left L₁ 1) hL); rw [dist_eq_norm] at hL_dist
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hL_dist hI_dist).trans_eq (add_halves δ))

/-! ### 4. $S_1$ Odd-Symmetry Cancellation and Cauchy PV Limit -/

/-- Exact odd-symmetry cancellation $\sum_{j=1-M}^M \frac{1}{j - 1/2} = 0$. -/
theorem sum_inv_sub_half_paired_eq_zero (M : ℕ) :
    ∑ j ∈ Finset.Icc (1 - (M : ℤ)) M, (1 : ℝ) / ((j : ℝ) - 1 / 2) = 0 := by
  refine Finset.sum_involution (fun j _ ↦ 1 - j) ?_ (fun _ _ _ h ↦ by omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ ↦ by omega)
  intro j _; push_cast
  rw [show (1 : ℝ) - (j : ℝ) - 1 / 2 = -((j : ℝ) - 1 / 2) by ring, div_neg, add_neg_cancel]

/-- Asymptotic cancellation of the shifted symmetric sum
$\sum_{j=-M}^M \frac{1}{j - \ell - 1/2} \to 0$ as $M \to \infty$. -/
theorem tendsto_sum_inv_sub_half_shifted (l : ℤ) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2))
      atTop (𝓝 0) := by
  have hbound : ∀ M : ℕ, l.natAbs + 1 ≤ M →
      |∑ j ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2)| ≤
        ((2 * l.natAbs + 1 : ℕ) : ℝ) / ((M - l.natAbs : ℕ) : ℝ) := by
    intro M hM; set K : ℕ := M - l.natAbs; have hK_pos : 0 < K := by omega
    have hreindex : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) =
        ∑ k ∈ Finset.Icc (-(M : ℤ) - l) ((M : ℤ) - l), (1 : ℝ) / ((k : ℝ) - 1 / 2) :=
      Finset.sum_nbij' (fun j ↦ j - l) (fun k ↦ k + l)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by push_cast; rfl)
    have hsub : Finset.Icc (1 - (K : ℤ)) K ⊆ Finset.Icc (-(M : ℤ) - l) ((M : ℤ) - l) :=
      fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
    set T := Finset.Icc (-(M : ℤ) - l) ((M : ℤ) - l) \ Finset.Icc (1 - (K : ℤ)) K
    rw [hreindex, ← Finset.sum_sdiff hsub, sum_inv_sub_half_paired_eq_zero K, add_zero]
    have hcard : T.card = 2 * l.natAbs + 1 := by
      dsimp only [T]; rw [Finset.card_sdiff_of_subset hsub, Int.card_Icc, Int.card_Icc]; omega
    calc |∑ k ∈ T, (1 : ℝ) / ((k : ℝ) - 1 / 2)|
        ≤ ∑ k ∈ T, |(1 : ℝ) / ((k : ℝ) - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ T, (1 : ℝ) / (K : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          dsimp only [T] at hk; rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
          have hge : (K : ℝ) ≤ |(k : ℝ) - 1 / 2| := by
            rcases lt_or_ge k (1 - (K : ℤ)) with hlt | hge'
            · have : (k : ℝ) ≤ -(K : ℝ) := by exact_mod_cast (show k ≤ -(K : ℤ) by omega)
              rw [abs_of_neg (by linarith)]; linarith
            · have : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (K : ℤ) + 1 ≤ k by omega)
              rw [abs_of_pos (by linarith)]; linarith
          rw [abs_div, abs_one]; exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hK_pos) hge
      _ = ((2 * l.natAbs + 1 : ℕ) : ℝ) / (K : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := ((2 * l.natAbs + 1 : ℕ) : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat l.natAbs)))
  filter_upwards [eventually_ge_atTop (l.natAbs + 1)] with M hM
  simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound M hM

/-- Exact splitting of $S_1$ into its regularized difference-quotient sum and the
harmonic constant-numerator sum. -/
theorem tgSumS1_split {L : ℝ} (hL : L ≠ 0) (x t : ℝ) (l : ℤ) (M : ℕ) :
    tgSumS1 L x t l M =
      (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
        (tgOscillatoryFn x t (tgLatticeMu L j) - tgOscillatoryFn x t (tgLatticeLambda L l)) /
          ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) +
      (1 / (2 * (Real.pi : ℂ))) * tgOscillatoryFn x t (tgLatticeLambda L l) *
        ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ((1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) : ℂ) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [tgSumS1_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : (((j : ℝ) - (l : ℝ) - 1 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa [Int.cast_sub] using int_sub_half_ne_zero (j - l))
  rw [tgLatticeMu_sub_tgLatticeLambda]; push_cast at hne ⊢; field_simp [hLc, hpi, hne]; ring

/-- Punctured symmetric integral invariance under subtracting $f(q)$ from the numerator
(by oddness of $k \mapsto (k - q)^{-1}$). -/
theorem cauchyPV_tgXi_sub_eq {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (x t q : ℝ) :
    (∫ k in (q - R)..(q - ε),
        (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ)) +
      (∫ k in (q + ε)..(q + R),
        (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ)) =
      (∫ k in (q - R)..(q - ε), tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) +
      (∫ k in (q + ε)..(q + R), tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) := by
  have hf_cont : Continuous (fun k : ℝ ↦ tgOscillatoryFn x t k) := by
    rw [funext fun k ↦ tgOscillatoryFn_apply x t k]; fun_prop
  have hint_div : ∀ (g : ℝ → ℂ) (a b : ℝ), Continuous g →
      (∀ k ∈ Set.uIcc a b, ((k - q : ℝ) : ℂ) ≠ 0) →
      IntervalIntegrable (fun k ↦ g k / ((k - q : ℝ) : ℂ)) volume a b :=
    fun g a b hg hne ↦ (ContinuousOn.div hg.continuousOn (by fun_prop) hne).intervalIntegrable
  have hne_l : ∀ k ∈ Set.uIcc (q - R) (q - ε), ((k - q : ℝ) : ℂ) ≠ 0 := fun k hk ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hk; exact Complex.ofReal_ne_zero.mpr (by linarith [hk.2])
  have hne_r : ∀ k ∈ Set.uIcc (q + ε) (q + R), ((k - q : ℝ) : ℂ) ≠ 0 := fun k hk ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hk; exact Complex.ofReal_ne_zero.mpr (by linarith [hk.1])
  have hodd : (∫ k in (q - R)..(q - ε), tgOscillatoryFn x t q / ((k - q : ℝ) : ℂ)) +
      (∫ k in (q + ε)..(q + R), tgOscillatoryFn x t q / ((k - q : ℝ) : ℂ)) = 0 := by
    have h1 := intervalIntegral.integral_comp_add_right
      (fun k : ℝ ↦ tgOscillatoryFn x t q / ((k - q : ℝ) : ℂ)) q (a := -R) (b := -ε)
    have h2 := intervalIntegral.integral_comp_add_right
      (fun k : ℝ ↦ tgOscillatoryFn x t q / ((k - q : ℝ) : ℂ)) q (a := ε) (b := R)
    rw [show -R + q = q - R by ring, show -ε + q = q - ε by ring] at h1
    rw [show ε + q = q + ε by ring, show R + q = q + R by ring] at h2
    rw [← h1, ← h2]; simp only [add_sub_cancel_right]
    have hneg := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ tgOscillatoryFn x t q / (u : ℂ)) (a := ε) (b := R)
    simp only [Complex.ofReal_neg, div_neg, intervalIntegral.integral_neg] at hneg
    rw [← hneg, neg_add_cancel]
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub (hint_div _ _ _ hf_cont hne_l)
      (hint_div _ _ _ continuous_const hne_l),
    intervalIntegral.integral_sub (hint_div _ _ _ hf_cont hne_r)
      (hint_div _ _ _ continuous_const hne_r)]
  linear_combination -hodd

private def oscDiffQuot (x t q k : ℝ) : ℂ :=
  if k = q then Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgOscillatoryFn x t q
  else (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ)

private lemma oscDiffQuot_eq_integral (x t q k : ℝ) :
    oscDiffQuot x t q k = ∫ s in (0 : ℝ)..1,
      Complex.I * ((2 * t * (q + s * (k - q)) - x : ℝ) : ℂ) *
        tgOscillatoryFn x t (q + s * (k - q)) := by
  dsimp only [oscDiffQuot]; split_ifs with h
  · subst h; simp
  · have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ tgOscillatoryFn x t (q + r * (k - q)))
        (((k - q : ℝ) : ℂ) * (Complex.I * ((2 * t * (q + s * (k - q)) - x : ℝ) : ℂ) *
          tgOscillatoryFn x t (q + s * (k - q)))) s := fun s ↦ by
      have haff : HasDerivAt (fun r : ℝ ↦ q + r * (k - q)) (k - q) s := by
        simpa using ((hasDerivAt_id s).mul_const (k - q)).const_add q
      exact ((hasDerivAt_tgOscillatoryFn x t (q + s * (k - q))).scomp
        (h := fun r : ℝ ↦ q + r * (k - q)) s haff).congr_deriv (by simp only [Complex.real_smul])
    have hcont : Continuous (fun s : ℝ ↦ ((k - q : ℝ) : ℂ) * (Complex.I *
        ((2 * t * (q + s * (k - q)) - x : ℝ) : ℂ) * tgOscillatoryFn x t (q + s * (k - q)))) := by
      simp_rw [tgOscillatoryFn_apply]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable (μ := volume) 0 1)
    rw [zero_mul, add_zero, one_mul, add_sub_cancel, intervalIntegral.integral_const_mul,
      mul_comm] at hftc
    exact (eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)) hftc).symm

private lemma continuous_oscDiffQuot (x t : ℝ) :
    Continuous (Function.uncurry (oscDiffQuot x t)) := by
  rw [show Function.uncurry (oscDiffQuot x t) = fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1,
      Complex.I * ((2 * t * (p.1 + s * (p.2 - p.1)) - x : ℝ) : ℂ) *
        tgOscillatoryFn x t (p.1 +
          s * (p.2 - p.1)) from funext fun ⟨q, k⟩ ↦ oscDiffQuot_eq_integral ..]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by simp_rw [tgOscillatoryFn_apply]; fun_prop) 0 1

/-- Symmetric cancellation of the integration-by-parts boundary terms
$-(f(q - \varepsilon) - f(q)) / (-\varepsilon) + (f(q + \varepsilon) - f(q)) / \varepsilon \to 0$
as $\varepsilon \to 0^+$. -/
theorem tendsto_osc_boundary_symm (x t q : ℝ) :
    ∀ δ > 0, ∃ ε₂ > 0, ∀ ε ∈ Set.Ioo 0 ε₂,
      ‖(-(tgOscillatoryFn x t (q - ε) - tgOscillatoryFn x t q) / ((-ε : ℝ) : ℂ)) -
        (-(tgOscillatoryFn x t (q + ε) - tgOscillatoryFn x t q) / ((ε : ℝ) : ℂ))‖ < δ := by
  intro δ hδ
  have hcont : Continuous (fun ε : ℝ ↦ oscDiffQuot x t q (q + ε) - oscDiffQuot x t q (q - ε)) :=
    ((continuous_oscDiffQuot x t).comp
      (continuous_const.prodMk (continuous_const.add continuous_id))).sub
    ((continuous_oscDiffQuot x t).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id)))
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.tendsto_nhds_nhds.mp
    (by simpa only [add_zero, sub_zero, sub_self] using hcont.tendsto 0) δ hδ
  refine ⟨ε₂, hε₂_pos, fun ε hε ↦ ?_⟩
  have hrew : (-(tgOscillatoryFn x t (q - ε) - tgOscillatoryFn x t q) / ((-ε : ℝ) : ℂ)) -
        (-(tgOscillatoryFn x t (q + ε) - tgOscillatoryFn x t q) / ((ε : ℝ) : ℂ)) =
      oscDiffQuot x t q (q + ε) - oscDiffQuot x t q (q - ε) := by
    dsimp only [oscDiffQuot]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hε.1]),
      ite_eq_right_iff.mpr (fun h ↦ by linarith [hε.1]),
      show q + ε - q = ε by ring, show q - ε - q = -ε by ring]; ring
  rw [hrew]
  simpa [dist_zero_right] using hε₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2)

/-- Upgrading an iterated punctured symmetric Cauchy principal value limit of a continuous
function to the limit of its full symmetric interval integral $\int_{c-R}^{c+R} g(k)\,dk$. -/
theorem tendsto_integral_of_punctured {g : ℝ → ℂ} (hg : Continuous g) {c : ℝ} {L : ℂ}
    (hpv : ∀ δ > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ ε₀ ∈ Set.Ioo 0 R, ∀ ε ∈ Set.Ioo 0 ε₀,
      ‖((∫ k in (c - R)..(c - ε), g k) + ∫ k in (c + ε)..(c + R), g k) - L‖ < δ) :
    Tendsto (fun R : ℝ ↦ ∫ k in (c - R)..(c + R), g k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨R₀, _, hR₀⟩ := hpv (δ / 2) (half_pos hδ); refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨ε₀, hε₀_mem, hε₀⟩ := hR₀ R hR
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Set.Icc (c - R) (c + R)))
  set M : ℝ := max M₀ 0; set ε : ℝ := min (ε₀ / 2) (δ / (4 * (M + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_mem.1) (by positivity)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_mem.1)
  have hε_lt_R : ε < R := lt_trans hε_lt_ε₀ hε₀_mem.2
  have hsplit : (∫ k in (c - R)..(c + R), g k) -
      ((∫ k in (c - R)..(c - ε), g k) + ∫ k in (c + ε)..(c + R), g k) =
      ∫ k in (c - ε)..(c + ε), g k := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (c - R) (c - ε))
      (hg.intervalIntegrable (μ := volume) (c - ε) (c + ε))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (c - R) (c + ε))
      (hg.intervalIntegrable (μ := volume) (c + ε) (c + R))
    linear_combination h2.symm - h1
  have hmid : ‖∫ k in (c - ε)..(c + ε), g k‖ ≤ δ / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := c - ε) (b := c + ε) (f := g) fun k hk ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hk
        exact (hM₀ k ⟨by linarith [hk.1], by linarith [hk.2]⟩).trans (le_max_left _ _)
    rw [show c + ε - (c - ε) = 2 * ε by ring, abs_of_pos (by positivity)] at hle
    have hε_bd : ε ≤ δ / (4 * (M + 1)) := min_le_right _ _
    have hM_nn : 0 ≤ M := le_max_right _ _
    calc ‖∫ k in (c - ε)..(c + ε), g k‖ ≤ M * (2 * ε) := hle
      _ ≤ (M + 1) * (2 * (δ / (4 * (M + 1)))) := by gcongr; linarith
      _ = δ / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by
    rw [hsplit]
    exact (add_lt_add_of_le_of_lt hmid (hε₀ ε ⟨hε_pos, hε_lt_ε₀⟩)).trans_eq (add_halves δ))

private lemma tendsto_integral_oscDiffQuot {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ k in (q - R)..(q + R), oscDiffQuot x t q k) atTop (𝓝 (tgXi x t q)) := by
  refine tendsto_integral_of_punctured (g := oscDiffQuot x t q)
    ((continuous_oscDiffQuot x t).comp (continuous_const.prodMk continuous_id)) fun δ hδ ↦ ?_
  obtain ⟨R₀, hR₀⟩ := cauchyPV_tgXi_iterated ht x q δ hδ
  refine ⟨max R₀ 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₀ 1) hR)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hR₀ R (le_trans (le_max_left R₀ 1) hR)
  refine ⟨min ε₀ (R / 2), ⟨lt_min hε₀_pos (half_pos hR_pos),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR_pos)⟩, fun ε hε ↦ ?_⟩
  have hε_le_R : ε ≤ R := hε.2.le.trans ((min_le_right _ _).trans (half_lt_self hR_pos).le)
  have hcg : ∀ a b : ℝ, (∀ k ∈ Set.uIcc a b, k ≠ q) →
      (∫ k in a..b, oscDiffQuot x t q k) =
      ∫ k in a..b, (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) :=
    fun a b hne ↦ intervalIntegral.integral_congr fun k hk ↦ by
      dsimp only [oscDiffQuot]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hne k hk))]
  rw [hcg (q - R) (q - ε) (fun k hk ↦ by rw [Set.uIcc_of_le (by linarith)] at hk; linarith [hk.2,
      hε.1]),
    hcg (q + ε) (q + R) (fun k hk ↦ by rw [Set.uIcc_of_le (by linarith)] at hk; linarith [hk.1,
      hε.1]),
    cauchyPV_tgXi_sub_eq hε.1 hε_le_R x t q]
  have hcongr : ∀ a b : ℝ, (∫ k in a..b, tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) =
      ∫ k in a..b, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
        ((k - q : ℝ) : ℂ) := fun a b ↦ intervalIntegral.integral_congr fun k _ ↦ by
    rw [tgOscillatoryFn_apply]; congr 2; push_cast; ring
  rw [hcongr, hcongr]; exact hε₀ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩

/-- Iterated thermodynamic limit of the centered $S_1$ sum around $\lambda_{\ell(L)} \to q$
converging to $\frac{1}{2\pi}\Xi(x, t, q)$. -/
theorem tendsto_tgSumS1_shifted_iterated {t : ℝ} (ht : t ≠ 0) (x q : ℝ) (lSeq : ℝ → ℤ)
    (hlSeq : Tendsto (fun L : ℝ ↦ tgLatticeLambda L (lSeq L)) atTop (𝓝 q)) :
    ∀ δ > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀,
      ‖(1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (lSeq L - ↑(Nat.floor (R * L / (2 * Real.pi))))
          (lSeq L + ↑(Nat.floor (R * L / (2 * Real.pi)))),
          tgOscillatoryFn x t (tgLatticeMu L j) /
            ((tgLatticeMu L j - tgLatticeLambda L (lSeq L) : ℝ) : ℂ) -
        (1 / (2 * (Real.pi : ℂ))) * tgXi x t q‖ < δ := by
  intro δ hδ
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp
    ((tendsto_integral_oscDiffQuot ht x q).const_mul (1 / (2 * (Real.pi : ℂ)))) (δ / 2)
      (half_pos hδ)
  refine ⟨max R₁ 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) hR)
  have hI_dist := hR₁ R (le_trans (le_max_left R₁ 1) hR); rw [dist_eq_norm] at hI_dist
  have hfloor := tendsto_floor_mul_step hR_pos
  have ha : Tendsto (fun L : ℝ ↦ tgLatticeLambda L (lSeq L) -
      ((Nat.floor (R * L / (2 * Real.pi)) : ℝ) + 1) * (2 * Real.pi / L))
      atTop (𝓝 (q - R)) := by
    have h1 := hlSeq.sub (hfloor.add ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop tendsto_id))
    rw [add_zero] at h1; exact h1.congr fun L ↦ by dsimp only [id_eq]; ring
  have hb : Tendsto (fun L : ℝ ↦ tgLatticeLambda L (lSeq L) -
      ((Nat.floor (R * L / (2 * Real.pi)) : ℝ) + 1) * (2 * Real.pi / L) +
      ((2 * Nat.floor (R * L / (2 * Real.pi)) + 1 : ℕ) : ℝ) * (2 * Real.pi / L))
      atTop (𝓝 (q + R)) := (hlSeq.add hfloor).congr fun L ↦ by push_cast; ring
  have hreg := (tendsto_param_midpoint_sum (continuous_oscDiffQuot x t)
    (by linarith : q - R < q + R) hlSeq ha hb).const_mul (1 / (2 * (Real.pi : ℂ)))
  have hrem : Tendsto (fun L : ℝ ↦
      (1 / (2 * (Real.pi : ℂ))) * tgOscillatoryFn x t (tgLatticeLambda L (lSeq L)) *
        (((1 : ℝ) / (-(Nat.floor (R * L / (2 * Real.pi)) : ℝ) - 1 / 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hM_top : Tendsto (fun L : ℝ ↦ (Nat.floor (R * L / (2 * Real.pi)) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun L ↦ (Nat.sub_one_lt_floor (R * L / (2 * Real.pi))).le)
        ((((tendsto_id.const_mul_atTop hR_pos).atTop_div_const
          (by positivity : (0 : ℝ) < 2 * Real.pi)).atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun L ↦ by dsimp only [id_eq]; ring)
    have hinv : Tendsto (fun L : ℝ ↦ (1 / (2 * Real.pi)) *
        (1 / ((Nat.floor (R * L / (2 * Real.pi)) : ℝ) + 1 / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.div_atTop
        (hM_top.atTop_add tendsto_const_nhds)).const_mul (1 / (2 * Real.pi))
    refine squeeze_zero_norm (fun L ↦ ?_) hinv
    rw [norm_mul, norm_mul, norm_tgOscillatoryFn, mul_one, norm_div, norm_one, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      show -(Nat.floor (R * L / (2 * Real.pi)) : ℝ) - 1 / 2 =
        -((Nat.floor (R * L / (2 * Real.pi)) : ℝ) + 1 / 2) by ring,
      div_neg, abs_neg, abs_of_pos (by positivity)]
  have hsum_lim := hreg.add hrem; rw [add_zero] at hsum_lim
  have hfull_lim : Tendsto (fun L : ℝ ↦
      (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (lSeq L - ↑(Nat.floor (R * L / (2 * Real.pi))))
          (lSeq L + ↑(Nat.floor (R * L / (2 * Real.pi)))),
        tgOscillatoryFn x t (tgLatticeMu L j) /
          ((tgLatticeMu L j - tgLatticeLambda L (lSeq L) : ℝ) : ℂ))
      atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * ∫ k in (q - R)..(q + R), oscDiffQuot x t q k)) := by
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    set M : ℕ := Nat.floor (R * L / (2 * Real.pi)); set l : ℤ := lSeq L
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsplit_S : (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (l - (M : ℤ)) (l + (M : ℤ)),
          tgOscillatoryFn x t (tgLatticeMu L j) /
            ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) =
        (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (l - (M : ℤ)) (l + (M : ℤ)),
          oscDiffQuot x t (tgLatticeLambda L l) (tgLatticeMu L j) +
        (1 / (2 * (Real.pi : ℂ))) * tgOscillatoryFn x t (tgLatticeLambda L l) *
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (((1 : ℝ) / ((m : ℝ) - 1 / 2) : ℝ) : ℂ) := by
      have hre : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (((1 : ℝ) / ((m : ℝ) - 1 / 2) : ℝ) : ℂ) =
          ∑ j ∈ Finset.Icc (l - (M : ℤ)) (l + (M : ℤ)),
            (((1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) : ℝ) : ℂ) :=
        Finset.sum_nbij' (fun m ↦ l + m) (fun j ↦ j - l)
          (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun m _ ↦ by congr 1; push_cast; ring_nf)
      rw [hre, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne_mu : tgLatticeMu L j ≠ tgLatticeLambda L l :=
        sub_ne_zero.mp (tgLatticeMu_sub_tgLatticeLambda_ne_zero hL.ne' j l)
      dsimp only [oscDiffQuot]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_mu)]
      have hdiff : ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ) / (L : ℂ)) * (((j : ℝ) - (l : ℝ) - 1 / 2 : ℝ) : ℂ) := by
        rw [tgLatticeMu_sub_tgLatticeLambda]; push_cast; ring
      have hne_m : (((j : ℝ) - (l : ℝ) - 1 / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by simpa [Int.cast_sub] using int_sub_half_ne_zero (j - l))
      rw [hdiff]; push_cast; field_simp [hLc, hpi, hne_m]; ring
    have hharm : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (((1 : ℝ) / ((m : ℝ) - 1 / 2) : ℝ) : ℂ) =
        (((1 : ℝ) / (-(M : ℝ) - 1 / 2) : ℝ) : ℂ) := by
      have hcons : Finset.Icc (-(M : ℤ)) (M : ℤ) =
          insert (-(M : ℤ)) (Finset.Icc (1 - (M : ℤ)) (M : ℤ)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hcons, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ← Complex.ofReal_sum,
        sum_inv_sub_half_paired_eq_zero M, Complex.ofReal_zero, add_zero]; push_cast; rfl
    have hreg_eq : (1 / (2 * (Real.pi : ℂ))) * (((2 * Real.pi / L : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (2 * M + 1), oscDiffQuot x t (tgLatticeLambda L l)
            (tgLatticeLambda L l - ((M : ℝ) + 1) * (2 * Real.pi / L) +
              ((k : ℝ) + 1 / 2) * (2 * Real.pi / L))) =
        (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc (l - (M : ℤ)) (l + (M : ℤ)),
          oscDiffQuot x t (tgLatticeLambda L l) (tgLatticeMu L j) := by
      rw [← mul_assoc, show (1 / (2 * (Real.pi : ℂ))) * ((2 * Real.pi / L : ℝ) : ℂ) =
          1 / (L : ℂ) by push_cast; field_simp [hpi]]
      congr 1
      refine Finset.sum_nbij' (fun k : ℕ ↦ l - (M : ℤ) + (k : ℤ))
        (fun j : ℤ ↦ (j - (l - (M : ℤ))).toNat)
        (fun k hk ↦ by rw [Finset.mem_Icc]; have := Finset.mem_range.mp hk; constructor <;> omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega))
        (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun k _ ↦ by congr 1; rw [tgLatticeMu_apply, tgLatticeLambda_apply]; push_cast; ring)
    rw [hsplit_S, hharm, hreg_eq]
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp hfull_lim (δ / 2) (half_pos hδ)
  refine ⟨max L₁ 1, by positivity, fun L hL ↦ ?_⟩
  have hL_dist := hL₁ L (le_trans (le_max_left L₁ 1) hL); rw [dist_eq_norm] at hL_dist
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hL_dist hI_dist).trans_eq (add_halves δ))

end Papers.arxiv_2410_20929
