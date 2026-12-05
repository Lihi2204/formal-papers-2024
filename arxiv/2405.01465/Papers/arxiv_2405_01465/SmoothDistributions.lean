module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Infinite Smoothness and All-Order Vanishing Derivatives at the Origin

This module proves that the Log-Normal probability density function (Section 4.3, line 932) and
the zero-location Lévy probability density function (Section 4.2, line 899) of Ben Rached, Hoel,
and Meo (arXiv:2405.01465v1) are infinitely differentiable (`C^∞`) on `ℝ` and satisfy
`f^{(k)}(0) = 0` for every `k : ℕ`, using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_01465.contDiff_logNormalPDFReal_top`:
  For `v > 0`, `TauCeti.Probability.logNormalPDFReal μ v` is `C^∞` on `ℝ`.
* `Papers.arxiv_2405_01465.iteratedDeriv_logNormalPDFReal_zero`:
  For `v > 0` and every `k : ℕ`, `iteratedDeriv k (TauCeti.Probability.logNormalPDFReal μ v) 0 = 0`.
* `Papers.arxiv_2405_01465.contDiff_levyPDFReal_top`:
  For `c > 0`, `TauCeti.Probability.levyPDFReal 0 c` is `C^∞` on `ℝ`.
* `Papers.arxiv_2405_01465.iteratedDeriv_levyPDFReal_zero`:
  For `c > 0` and every `k : ℕ`, `iteratedDeriv k (TauCeti.Probability.levyPDFReal 0 c) 0 = 0`.

## Source correspondence

* Section 4.2 (`\label{sec:estKnownDistr}`, line 899):
  `contDiff_levyPDFReal_top`, `iteratedDeriv_levyPDFReal_zero`.
* Section 4.3 (`\label{sec:Lognormal}`, line 932):
  `contDiff_logNormalPDFReal_top`, `iteratedDeriv_logNormalPDFReal_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01465

open Filter Real Set
open scoped NNReal Topology

/-! ### 1. General Smoothness Principle for Derivative-Closed Flat-at-Zero Families -/

/-- Finite sum of real functions each tending to `0` along a filter `l` also tends to `0`. -/
private theorem tendsto_finset_sum_zero {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a predicate `P` on functions `ℝ → ℝ` is closed under right-half-line differentiation,
consists of functions vanishing on `(-∞, 0]`, and every member satisfies `x⁻¹ * g(x) → 0` as
`x → 0⁺`, then every member is `C^∞` on `ℝ` and all its iterated derivatives vanish at `0`. -/
private theorem contDiff_and_iteratedDeriv_zero_of_flat_family
    (P : (ℝ → ℝ) → Prop)
    (h_nonpos : ∀ g, P g → ∀ x ≤ 0, g x = 0)
    (h_slope : ∀ g, P g → Tendsto (fun x : ℝ ↦ x⁻¹ * g x) (𝓝[>] 0) (𝓝 0))
    (h_deriv : ∀ g, P g → ∃ g', P g' ∧ ∀ x > 0, HasDerivAt g (g' x) x) :
    ∀ g, P g →
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ k : ℕ, iteratedDeriv k g 0 = 0 := by
  have h_diff_and_P : ∀ g, P g → Differentiable ℝ g ∧ P (deriv g) := by
    intro g hg
    obtain ⟨g', hg', hderiv_pos⟩ := h_deriv g hg
    have hall : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have heq : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [gt_mem_nhds hx] with y hy
          exact h_nonpos g hg y hy.le
        rw [h_nonpos g' hg' x hx.le]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
      · rw [h_nonpos g' hg' 0 le_rfl, hasDerivAt_iff_tendsto_slope_zero]
        have hlt : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) (𝓝[<] 0) (𝓝 0) := by
          have hzero : (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) =ᶠ[𝓝[<] 0] fun _ ↦ (0 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            simp [h_nonpos g hg t ht.le, h_nonpos g hg 0 le_rfl]
          exact tendsto_const_nhds.congr' hzero.symm
        have hgt : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) (𝓝[>] 0) (𝓝 0) := by
          refine (h_slope g hg).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [h_nonpos g hg 0 le_rfl, smul_eq_mul]
        have hsup : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
          rw [← nhdsWithin_union, Set.Iio_union_Ioi]
        rw [hsup]
        exact hlt.sup hgt
      · exact hderiv_pos x hx
    have hderiv_eq : deriv g = g' := funext fun x ↦ (hall x).deriv
    exact ⟨fun x ↦ (hall x).differentiableAt, hderiv_eq.symm ▸ hg'⟩
  have h_cont : ∀ g, P g → Continuous g := fun g hg ↦ (h_diff_and_P g hg).1.continuous
  have h_contDiff_nat : ∀ n : ℕ, ∀ g, P g → ContDiff ℝ (n : WithTop ℕ∞) g := by
    intro n
    induction n with
    | zero =>
      intro g hg
      exact contDiff_zero.mpr (h_cont g hg)
    | succ n ih =>
      intro g hg
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨(h_diff_and_P g hg).1, ?_, ih (deriv g) (h_diff_and_P g hg).2⟩
      intro htop
      exact absurd htop WithTop.coe_ne_top
  have h_iter_P : ∀ k : ℕ, ∀ g, P g → P (iteratedDeriv k g) := by
    intro k
    induction k with
    | zero =>
      intro g hg
      simpa using hg
    | succ k ih =>
      intro g hg
      rw [iteratedDeriv_succ]
      exact (h_diff_and_P _ (ih g hg)).2
  intro g hg
  exact ⟨contDiff_infty.mpr fun n ↦ h_contDiff_nat n g hg,
    fun k ↦ h_nonpos _ (h_iter_P k g hg) 0 le_rfl⟩

/-! ### 2. All-Order Smoothness of the Zero-Location Lévy Density -/

/-- Canonical polynomial-times-exponential form for all derivatives of `levyPDFReal 0 c`:
`p(x⁻¹) * x ^ (-3 / 2) * exp (-c / (2 * x))` for `x > 0`, and `0` for `x ≤ 0`. -/
private noncomputable def levyForm (c : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else p.eval x⁻¹ * x ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (2 * x))

/-- For `c > 0` and `n : ℕ`, `x⁻¹ ^ n * x ^ (-3 / 2) * exp (-c / (2 * x)) → 0` as `x → 0⁺`. -/
private theorem tendsto_levyMonomial_zero {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (x⁻¹) ^ n * x ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (2 * x)))
      (𝓝[>] 0) (𝓝 0) := by
  have hc2 : 0 < c / 2 := div_pos hc two_pos
  have harg : Tendsto (fun x : ℝ ↦ c / (2 * x)) (𝓝[>] 0) atTop := by
    have heq : (fun x : ℝ ↦ c / (2 * x)) = fun x : ℝ ↦ (c / 2) * x⁻¹ := by
      ext x; ring
    rw [heq]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hc2
  have hupper : Tendsto (fun x : ℝ ↦ (2 / c) ^ (n + 2) * ((c / (2 * x)) ^ (n + 2) *
      Real.exp (-(c / (2 * x))))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2)).comp harg)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    positivity
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hinv_ge : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1.le
    have hrpow_le : x ^ (-(3 / 2 : ℝ)) ≤ (x⁻¹) ^ 2 := by
      have h1 : x ^ (-(3 / 2 : ℝ)) = (x⁻¹) ^ ((3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hx0.le, Real.inv_rpow hx0.le]
      rw [h1]
      calc
        (x⁻¹) ^ ((3 / 2 : ℝ)) ≤ (x⁻¹) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hinv_ge (by norm_num)
        _ = (x⁻¹) ^ 2 := Real.rpow_natCast _ 2
    have hprod_le : (x⁻¹) ^ n * x ^ (-(3 / 2 : ℝ)) ≤ (x⁻¹) ^ (n + 2) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hrew : (2 / c) ^ (n + 2) * ((c / (2 * x)) ^ (n + 2) * Real.exp (-(c / (2 * x)))) =
        (x⁻¹) ^ (n + 2) * Real.exp (-c / (2 * x)) := by
      have hbase : (2 / c) * (c / (2 * x)) = x⁻¹ := by
        have hcne : c ≠ 0 := hc.ne'
        have hxne : x ≠ 0 := hx0.ne'
        field_simp
      rw [← mul_assoc, ← mul_pow, hbase, neg_div]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le

/-- For `c > 0` and any polynomial `p`, `levyForm c p x → 0` as `x → 0⁺`. -/
private theorem tendsto_levyForm_zero {c : ℝ} (hc : 0 < c) (p : Polynomial ℝ) :
    Tendsto (levyForm c p) (𝓝[>] 0) (𝓝 0) := by
  have hsum : Tendsto
      (fun x : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * ((x⁻¹) ^ i * x ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (2 * x))))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.range (p.natDegree + 1)) fun i _ ↦ by
      simpa using (tendsto_levyMonomial_zero hc i).const_mul (p.coeff i)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [levyForm, ite_eq_right (not_le.mpr hx'),
    Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Derivative of `levyForm c p` on `(0, ∞)` stays in the `levyForm c` family. -/
private theorem hasDerivAt_levyForm_of_pos {c : ℝ} (p : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (levyForm c p)
      (levyForm c
        (-(Polynomial.X ^ 2 * p.derivative) - Polynomial.C (3 / 2 : ℝ) * Polynomial.X * p +
          Polynomial.C (c / 2) * Polynomial.X ^ 2 * p) x) x := by
  have heq : levyForm c p =ᶠ[𝓝 x]
      fun y : ℝ ↦ p.eval y⁻¹ * y ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (2 * y)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [levyForm, ite_eq_right (not_le.mpr hy)]
  have hxne : x ≠ 0 := hx.ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxne
  have hd_poly : HasDerivAt (fun y : ℝ ↦ p.eval y⁻¹) (p.derivative.eval x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    (p.hasDerivAt x⁻¹).comp x hd_inv
  have hd_rpow : HasDerivAt (fun y : ℝ ↦ y ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hxne)
  have hd_exp_arg : HasDerivAt (fun y : ℝ ↦ -c / (2 * y)) ((c / 2) * (x ^ 2)⁻¹) x := by
    have h1 : (fun y : ℝ ↦ -c / (2 * y)) = fun y : ℝ ↦ (-c / 2) * y⁻¹ := by
      ext y; ring
    rw [h1]
    exact (hd_inv.const_mul (-c / 2)).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c / (2 * y)))
      (Real.exp (-c / (2 * x)) * ((c / 2) * (x ^ 2)⁻¹)) x :=
    hd_exp_arg.exp
  have hd_prod := (hd_poly.mul hd_rpow).mul hd_exp
  refine (hd_prod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [levyForm, ite_eq_right (not_le.mpr hx)]
  have hrpow_sub : x ^ (-(3 / 2 : ℝ) - 1) = x⁻¹ * x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_sub hx, Real.rpow_one, div_eq_inv_mul]
  have hinv_sq : (x ^ 2)⁻¹ = (x⁻¹) ^ 2 := (inv_pow x 2).symm
  rw [hrpow_sub, hinv_sq]
  simp only [Pi.mul_apply, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Combined smoothness and vanishing-derivatives theorem for `levyPDFReal 0 c`. -/
private theorem levyPDFReal_smooth_and_vanish {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ (⊤ : ℕ∞) (TauCeti.Probability.levyPDFReal 0 c) ∧
      ∀ k : ℕ, iteratedDeriv k (TauCeti.Probability.levyPDFReal 0 c) 0 = 0 := by
  refine contDiff_and_iteratedDeriv_zero_of_flat_family
    (fun g ↦ ∃ p : Polynomial ℝ, g = levyForm c p)
    (fun g ⟨p, hp⟩ x hx ↦ by rw [hp, levyForm, ite_eq_left hx])
    (fun g ⟨p, hp⟩ ↦ by
      rw [hp]
      refine (tendsto_levyForm_zero hc (Polynomial.X * p)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      rw [levyForm, levyForm, ite_eq_right (not_le.mpr hx'), ite_eq_right (not_le.mpr hx'),
        Polynomial.eval_mul, Polynomial.eval_X]
      ring)
    (fun g ⟨p, hp⟩ ↦ ⟨_, ⟨_, rfl⟩, fun x hx ↦ hp ▸ hasDerivAt_levyForm_of_pos p hx⟩)
    _ ?_
  refine ⟨Polynomial.C (Real.sqrt (c / (2 * Real.pi))), funext fun x ↦ ?_⟩
  by_cases hx : x ≤ 0
  · rw [TauCeti.Probability.levyPDFReal_of_le hx c, levyForm, ite_eq_left hx]
  · have hx' : 0 < x := not_le.mp hx
    rw [TauCeti.Probability.levyPDFReal_of_lt hx', levyForm, ite_eq_right hx,
      Polynomial.eval_C, sub_zero]

/-- Section 4.2 (line 899): for `c > 0`, the zero-location Lévy density `levyPDFReal 0 c` is
infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_levyPDFReal_top {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ (⊤ : ℕ∞) (TauCeti.Probability.levyPDFReal 0 c) :=
  (levyPDFReal_smooth_and_vanish hc).1

/-- Section 4.2 (line 899): for `c > 0`, every iterated derivative of the zero-location Lévy
density `levyPDFReal 0 c` vanishes at `0`. -/
theorem iteratedDeriv_levyPDFReal_zero {c : ℝ} (hc : 0 < c) (k : ℕ) :
    iteratedDeriv k (TauCeti.Probability.levyPDFReal 0 c) 0 = 0 :=
  (levyPDFReal_smooth_and_vanish hc).2 k

/-! ### 3. All-Order Smoothness of the Log-Normal Density -/

/-- Canonical polynomial-in-`log x` times Gaussian form for all derivatives of `logNormalPDFReal`:
`p(log x) * x⁻¹ ^ m * exp (-(log x - μ)² / (2 * v))` for `x > 0`, and `0` for `x ≤ 0`. -/
private noncomputable def logNormalForm
    (μ : ℝ) (v : ℝ≥0) (m : ℕ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else p.eval (Real.log x) * (x⁻¹) ^ m * Real.exp (-(Real.log x - μ) ^ 2 / (2 * (v : ℝ)))

/-- For `v > 0` and any `m, j : ℕ`,
`(log x)^j * x⁻¹^m * exp (-(log x - μ)² / (2 * v)) → 0` as `x → 0⁺`. -/
private theorem tendsto_logNormalMonomial_zero {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) (m j : ℕ) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ j * (x⁻¹) ^ m *
      Real.exp (-(Real.log x - μ) ^ 2 / (2 * (v : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have h2v : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  have hu_lim : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hmain_u : Tendsto
      (fun u : ℝ ↦ u ^ j * Real.exp ((m : ℝ) * u - (u + μ) ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
    have hdom : ∀ᶠ u : ℝ in atTop,
        (m : ℝ) * u - (u + μ) ^ 2 / (2 * (v : ℝ)) ≤ -u := by
      have hquad : Tendsto
          (fun u : ℝ ↦ u * (u / (2 * (v : ℝ)) + (2 * μ / (2 * (v : ℝ)) - ((m : ℝ) + 1))))
          atTop atTop :=
        Tendsto.atTop_mul_atTop₀ tendsto_id
          ((tendsto_id.atTop_div_const h2v).atTop_add tendsto_const_nhds)
      filter_upwards [hquad.eventually_ge_atTop (-(μ ^ 2 / (2 * (v : ℝ))))] with u hu
      have halg : (m : ℝ) * u - (u + μ) ^ 2 / (2 * (v : ℝ)) + u =
          -(u * (u / (2 * (v : ℝ)) + (2 * μ / (2 * (v : ℝ)) - ((m : ℝ) + 1))) +
            μ ^ 2 / (2 * (v : ℝ))) := by
        field_simp
        ring
      linarith
    refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact mul_nonneg (pow_nonneg hu j) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hdom] with u hu hle
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (pow_nonneg hu j)
  have hcomp : Tendsto
      (fun x : ℝ ↦ (-1 : ℝ) ^ j * ((-Real.log x) ^ j *
        Real.exp ((m : ℝ) * (-Real.log x) - (-Real.log x + μ) ^ 2 / (2 * (v : ℝ)))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hmain_u.comp hu_lim).const_mul ((-1 : ℝ) ^ j)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hinv_pow : (x⁻¹) ^ m = Real.exp ((m : ℝ) * (-Real.log x)) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hx']
  have hlog_pow : (-1 : ℝ) ^ j * (-Real.log x) ^ j = (Real.log x) ^ j := by
    rw [← mul_pow]
    simp
  have hsq : (-Real.log x + μ) ^ 2 = (Real.log x - μ) ^ 2 := by ring
  rw [hinv_pow, hsq, ← mul_assoc, hlog_pow, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For `v > 0`, `m : ℕ`, and any polynomial `p`, `logNormalForm μ v m p x → 0` as `x → 0⁺`. -/
private theorem tendsto_logNormalForm_zero {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (m : ℕ) (p : Polynomial ℝ) :
    Tendsto (logNormalForm μ v m p) (𝓝[>] 0) (𝓝 0) := by
  have hsum : Tendsto
      (fun x : ℝ ↦ ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * ((Real.log x) ^ j * (x⁻¹) ^ m *
          Real.exp (-(Real.log x - μ) ^ 2 / (2 * (v : ℝ)))))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.range (p.natDegree + 1)) fun j _ ↦ by
      simpa using (tendsto_logNormalMonomial_zero (μ := μ) hv m j).const_mul (p.coeff j)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [logNormalForm, ite_eq_right (not_le.mpr hx'),
    Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Derivative of `logNormalForm μ v m p` on `(0, ∞)` stays in the `logNormalForm μ v` family. -/
private theorem hasDerivAt_logNormalForm_of_pos {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (m : ℕ) (p : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logNormalForm μ v m p)
      (logNormalForm μ v (m + 1)
        (p.derivative - Polynomial.C (m : ℝ) * p -
          Polynomial.C ((v : ℝ)⁻¹) * (Polynomial.X - Polynomial.C μ) * p) x) x := by
  have heq : logNormalForm μ v m p =ᶠ[𝓝 x]
      fun y : ℝ ↦ p.eval (Real.log y) * (y⁻¹) ^ m *
        Real.exp (-(Real.log y - μ) ^ 2 / (2 * (v : ℝ))) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [logNormalForm, ite_eq_right (not_le.mpr hy)]
  have hxne : x ≠ 0 := hx.ne'
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
  have hd_poly : HasDerivAt (fun y : ℝ ↦ p.eval (Real.log y))
      (p.derivative.eval (Real.log x) * x⁻¹) x :=
    (p.hasDerivAt (Real.log x)).comp x hd_log
  have hd_inv_pow : HasDerivAt (fun y : ℝ ↦ (y⁻¹) ^ m) (-(m : ℝ) * (x⁻¹) ^ (m + 1)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y⁻¹) ^ m)
        ((m : ℝ) * (x⁻¹) ^ (m - 1) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_pow m x⁻¹).comp x (hasDerivAt_inv hxne)
    refine h1.congr_deriv ?_
    cases m with
    | zero => simp
    | succ k =>
      have hsq : (x ^ 2)⁻¹ = x⁻¹ * x⁻¹ := by rw [pow_two, mul_inv]
      rw [Nat.add_sub_cancel, hsq]
      ring
  have hd_exp_arg : HasDerivAt (fun y : ℝ ↦ -(Real.log y - μ) ^ 2 / (2 * (v : ℝ)))
      (-((v : ℝ)⁻¹ * (Real.log x - μ)) * x⁻¹) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ Real.log y - μ) x⁻¹ x := hd_log.sub_const μ
    have hsq : HasDerivAt (fun y : ℝ ↦ (Real.log y - μ) ^ 2)
        (2 * (Real.log x - μ) * x⁻¹) x := by
      have hmul := (hsub.mul hsub).congr_deriv (by ring :
        x⁻¹ * (Real.log x - μ) + (Real.log x - μ) * x⁻¹ = 2 * (Real.log x - μ) * x⁻¹)
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [pow_two]
    refine ((hsq.neg).div_const (2 * (v : ℝ))).congr_deriv ?_
    field_simp
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(Real.log y - μ) ^ 2 / (2 * (v : ℝ))))
      (Real.exp (-(Real.log x - μ) ^ 2 / (2 * (v : ℝ))) *
        (-((v : ℝ)⁻¹ * (Real.log x - μ)) * x⁻¹)) x :=
    hd_exp_arg.exp
  have hd_prod := (hd_poly.mul hd_inv_pow).mul hd_exp
  refine (hd_prod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [logNormalForm, ite_eq_right (not_le.mpr hx)]
  simp only [Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, pow_succ]
  ring

/-- Combined smoothness and vanishing-derivatives theorem for `logNormalPDFReal μ v`. -/
private theorem logNormalPDFReal_smooth_and_vanish {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) :
    ContDiff ℝ (⊤ : ℕ∞) (TauCeti.Probability.logNormalPDFReal μ v) ∧
      ∀ k : ℕ, iteratedDeriv k (TauCeti.Probability.logNormalPDFReal μ v) 0 = 0 := by
  refine contDiff_and_iteratedDeriv_zero_of_flat_family
    (fun g ↦ ∃ (m : ℕ) (p : Polynomial ℝ), g = logNormalForm μ v m p)
    (fun g ⟨m, p, hp⟩ x hx ↦ by rw [hp, logNormalForm, ite_eq_left hx])
    (fun g ⟨m, p, hp⟩ ↦ by
      rw [hp]
      refine (tendsto_logNormalForm_zero (μ := μ) hv (m + 1) p).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      rw [logNormalForm, logNormalForm, ite_eq_right (not_le.mpr hx'),
        ite_eq_right (not_le.mpr hx'), pow_succ]
      ring)
    (fun g ⟨m, p, hp⟩ ↦ ⟨_, ⟨m + 1, _, rfl⟩,
      fun x hx ↦ hp ▸ hasDerivAt_logNormalForm_of_pos hv m p hx⟩)
    _ ?_
  refine ⟨1, Polynomial.C (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹, funext fun x ↦ ?_⟩
  by_cases hx : x ≤ 0
  · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hx, logNormalForm, ite_eq_left hx]
  · have hx' : 0 < x := not_le.mp hx
    rw [TauCeti.Probability.logNormalPDFReal_of_pos hx', logNormalForm, ite_eq_right hx,
      Polynomial.eval_C, pow_one, mul_inv]
    ring

/-- Section 4.3 (line 932): for `v > 0`, the Log-Normal density `logNormalPDFReal μ v` is
infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_logNormalPDFReal_top {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) :
    ContDiff ℝ (⊤ : ℕ∞) (TauCeti.Probability.logNormalPDFReal μ v) :=
  (logNormalPDFReal_smooth_and_vanish hv).1

/-- Section 4.3 (line 932): for `v > 0`, every iterated derivative of the Log-Normal density
`logNormalPDFReal μ v` vanishes at `0`. -/
theorem iteratedDeriv_logNormalPDFReal_zero {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) (k : ℕ) :
    iteratedDeriv k (TauCeti.Probability.logNormalPDFReal μ v) 0 = 0 :=
  (logNormalPDFReal_smooth_and_vanish hv).2 k

end Papers.arxiv_2405_01465
