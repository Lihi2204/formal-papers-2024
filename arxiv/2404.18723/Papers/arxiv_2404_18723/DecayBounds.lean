module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Akansha, "Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
Bounded Variation", arXiv:2404.18723 (v1), https://arxiv.org/abs/2404.18723. Original paper
copyright (c) 2024 S. Akansha, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2404_18723.ChebyshevTVar

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Section 3: Decay Bounds for Chebyshev Coefficients on General Intervals

This module formalizes the Chebyshev coefficient decay bounds in Section 3 (`Decay bounds for
Chebyshev Coefficients`) of S. Akansha, *Exploring Chebyshev Polynomial Approximations: Error
Estimates for Functions of Bounded Variation* (`arXiv:2404.18723v1`), under standard Lean axioms:

* **Chebyshev derivative recurrence (`\label{eq:c_j^ridentity}`)**:
  $c_j^{(r)} = \frac{b - a}{4j}\bigl(c_{j - 1}^{(r + 1)} - c_{j + 1}^{(r + 1)}\bigr)$ for $j \ge 1$,
  proved under the fundamental theorem of calculus (`intervalChebyshevCoeff_eq_sub_of_ftc`) so
  that $f^{(r)}$ need only be absolutely continuous on $[a, b]$ and $f^{(r + 1)}$ may admit jump
  discontinuities.
* **Theorem 3.1 (`\label{thm:coeffbound}`)**: Majidian–Trefethen parity-product decay estimate for
  interval Chebyshev coefficients $|c_j(f)|$ ($j \ge k + 1$) in terms of
  $V_k = \mathcal{V}_T(a, b; f^{(k)})$.
* **Lemma 3.1 (`\label{thm:c_jformula}`)**: Xiang's iterated-derivative Chebyshev coefficient
  identity expressing $c_j(f)$ ($j \ge p + 1$, and desingularized at $j = p$) as an alternating
  binomial combination of $c_{j + 2i - p}(f^{(p)})$.
* **Theorem 3.2 (`\label{thm:decayc_jinV_k}`)**: Xiang's bounded-variation Chebyshev coefficient
  decay estimate $|c_j(f^{(k)})| \le \frac{2 V_k}{j \pi}$ ($j \ge 1$) and
  $|c_j(f)| \le \frac{2 V_k}{\pi}\bigl(\frac{b - a}{4}\bigr)^k \sum_{i=0}^k \binom{k}{i}
  \frac{1}{(j + i)(j + i - 1)\cdots(j + i - k)}$ ($j \ge k + 1$), where
  $V_k = \mathrm{Var}_{[a, b]}(f^{(k)})$.

## Main declarations

* `Papers.«arxiv-2404.18723».intervalChebyshevCoeff_eq_sub_of_ftc`,
  `Papers.«arxiv-2404.18723».intervalChebyshevCoeff_eq_sub_of_hasDerivWithinAt`
* `Papers.«arxiv-2404.18723».abs_intervalChebyshevCoeff_le_of_boundedVariationOn`
* `Papers.«arxiv-2404.18723».abs_intervalChebyshevCoeff_le_of_chebyshevTVar`
* `Papers.«arxiv-2404.18723».majidianEvenProd`, `Papers.«arxiv-2404.18723».majidianOddProd`,
  `Papers.«arxiv-2404.18723».majidianDecayBound`
* `Papers.«arxiv-2404.18723».thm_coeffbound_general`, `Papers.«arxiv-2404.18723».thm_coeffbound`,
  `Papers.«arxiv-2404.18723».thm_coeffbound_of_continuousOn`
* `Papers.«arxiv-2404.18723».fallingProd`, `Papers.«arxiv-2404.18723».xiangDecayBound`
* `Papers.«arxiv-2404.18723».thm_c_jformula_of_ge`, `Papers.«arxiv-2404.18723».thm_c_jformula`
* `Papers.«arxiv-2404.18723».thm_decayc_jinV_k`

## Source correspondence

`errestimates.tex` (`arXiv:2404.18723v1`, Section 3, lines 339–472):
* Theorem 3.1 (`\label{thm:coeffbound}`, lines 339–406): `majidianEvenProd`, `majidianOddProd`,
  `majidianDecayBound`, `thm_coeffbound_general`, `thm_coeffbound`,
  `thm_coeffbound_of_continuousOn`.
* Lemma 3.1 (`\label{thm:c_jformula}`, lines 413–423): `fallingProd`, `thm_c_jformula_of_ge`,
  `thm_c_jformula`.
* Theorem 3.2 (`\label{thm:decayc_jinV_k}`, lines 425–471):
  `abs_intervalChebyshevCoeff_le_of_boundedVariationOn`, `xiangDecayBound`, `thm_decayc_jinV_k`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial.Chebyshev Set Topology
open scoped Polynomial Real ENNReal

namespace Papers.arxiv_2404_18723

/-! ### Derivative recurrence and bounded-variation coefficient decay on $[a, b]$ -/

/-- **Chebyshev derivative recurrence on $[a, b]$ under FTC (`\label{eq:c_j^ridentity}`)**:
if $f$ is absolutely continuous on $[a, b]$ with integrable derivative $f'$ ($f(x) - f(a) =
\int_a^x f'(t)\,\mathrm{d}t$ for all $x \in [a, b]$) and $\theta \mapsto f'(\mathsf{G}(\cos\theta))$
is integrable on $[0, \pi]$, then for every $j \ge 1$,
$c_j(a, b; f) = \frac{b - a}{4 j}\bigl(c_{j - 1}(a, b; f') - c_{j + 1}(a, b; f')\bigr)$. -/
theorem intervalChebyshevCoeff_eq_sub_of_ftc {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ}
    (hftc : ∀ x ∈ Set.Icc a b, f x - f a = ∫ t in a..x, f' t)
    (hint_ab : IntervalIntegrable f' volume a b)
    (hint_cos : IntervalIntegrable (fun θ ↦ f' (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    {j : ℕ} (hj : 1 ≤ j) :
    intervalChebyshevCoeff a b f j =
      ((b - a) / (4 * (j : ℝ))) *
        (intervalChebyshevCoeff a b f' (j - 1) - intervalChebyshevCoeff a b f' (j + 1)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  let ψ : ℝ → ℝ := fun θ ↦ f' (affineMap a b (Real.cos θ)) * (-((b - a) / 2) * Real.sin θ)
  let Φ₀ : ℝ → ℝ := fun θ ↦ ∫ τ in (0 : ℝ)..θ, ψ τ
  let Ψ : ℝ → ℝ := fun θ ↦ Real.sin ((j : ℝ) * θ) / (j : ℝ)
  have hψ_int : IntervalIntegrable ψ volume 0 Real.pi := by
    have hmul : ψ = fun θ ↦ f' (affineMap a b (Real.cos θ)) * (-((b - a) / 2) * Real.sin θ) := rfl
    rw [hmul]
    exact hint_cos.mul_continuousOn ((continuous_const.mul Real.continuous_sin).continuousOn)
  have hΦ₀_eq : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, f b + Φ₀ θ = f (affineMap a b (Real.cos θ)) := by
    intro θ hθ
    have h_comp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := fun τ ↦ affineMap a b (Real.cos τ))
      (f' := fun τ ↦ -((b - a) / 2) * Real.sin τ)
      (g := f')
      ((continuous_affineMap a b).comp Real.continuous_cos).continuousOn
      (fun τ _ ↦ by
        have hd := (hasDerivAt_affineMap a b (Real.cos τ)).comp τ (Real.hasDerivAt_cos τ)
        refine hd.congr_deriv ?_
        ring)
      (fun τ hτ ↦ by
        rw [min_eq_left hθ.1, max_eq_right hθ.1] at hτ
        have hsin := Real.sin_nonneg_of_mem_Icc ⟨hτ.1.le, hτ.2.le.trans hθ.2⟩
        have hba_pos : 0 < (b - a) / 2 := div_pos (sub_pos.mpr hab) two_pos
        nlinarith)
    have hg0 : affineMap a b (Real.cos 0) = b := by
      rw [Real.cos_zero, affineMap_def]; ring
    rw [hg0] at h_comp
    dsimp only [Function.comp_def] at h_comp
    have hx_mem : affineMap a b (Real.cos θ) ∈ Set.Icc a b :=
      affineMap_mem_Icc hab.le ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have h_sub_x : Set.uIcc a (affineMap a b (Real.cos θ)) ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx_mem.1, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_right hx_mem.2
    have h_sub_xb : Set.uIcc (affineMap a b (Real.cos θ)) b ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx_mem.2, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_left hx_mem.1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_ab.mono_set h_sub_x) (hint_ab.mono_set h_sub_xb)
    have hftc_x := hftc (affineMap a b (Real.cos θ)) hx_mem
    have hftc_b := hftc b ⟨hab.le, le_rfl⟩
    have hsymm : ∫ u in b..(affineMap a b (Real.cos θ)), f' u =
        -∫ u in (affineMap a b (Real.cos θ))..b, f' u :=
      intervalIntegral.integral_symm _ _
    dsimp only [Φ₀]
    linarith [h_comp, hadj, hftc_x, hftc_b, hsymm]
  have hΦ₀_ac : AbsolutelyContinuousOnInterval Φ₀ 0 Real.pi :=
    hψ_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hΨ_deriv : ∀ θ : ℝ, HasDerivAt Ψ (Real.cos ((j : ℝ) * θ)) θ := by
    intro θ
    have hd := ((Real.hasDerivAt_sin ((j : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (j : ℝ))).div_const (j : ℝ)
    refine hd.congr_deriv ?_
    simp only [mul_one]
    field_simp [hj_pos.ne']
  have hcos_int : IntervalIntegrable (fun τ : ℝ ↦ Real.cos ((j : ℝ) * τ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hΨ_eq_int : Ψ = fun θ ↦ ∫ τ in (0 : ℝ)..θ, Real.cos ((j : ℝ) * τ) := by
    ext θ
    have hftc_Ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hΨ_deriv τ)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 θ)
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
    linarith
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 Real.pi := by
    rw [hΨ_eq_int]
    exact hcos_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hibp := hΦ₀_ac.integral_mul_deriv_eq_deriv_mul hΨ_ac
  have h_deriv_Ψ : deriv Ψ = fun θ ↦ Real.cos ((j : ℝ) * θ) := by
    ext θ; exact (hΨ_deriv θ).deriv
  have h_deriv_Φ₀ : deriv Φ₀ =ᵐ[volume.restrict (Set.uIoc 0 Real.pi)] ψ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hae := IntervalIntegrable.ae_hasDerivAt_integral hψ_int
    filter_upwards [hae] with θ hθ hmem
    exact (hθ (Set.uIoc_subset_uIcc hmem) 0 (by simp)).deriv
  have h_cos_zero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * θ) = 0 := by
    have hftc_c := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hΨ_deriv τ) hcos_int
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
    have hΨpi : Ψ Real.pi = 0 := by simp [Ψ, Real.sin_nat_mul_pi]
    linarith
  have hΦ₀cos_int : IntervalIntegrable (fun θ ↦ Φ₀ θ * Real.cos ((j : ℝ) * θ)) volume 0 Real.pi :=
    hΦ₀_ac.continuousOn.intervalIntegrable.mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have h_lhs_eq : ∫ θ in (0 : ℝ)..Real.pi, f (affineMap a b (Real.cos θ)) * Real.cos ((j : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Φ₀ θ * deriv Ψ θ := by
    have h_split :
        (∫ θ in (0 : ℝ)..Real.pi, f (affineMap a b (Real.cos θ)) * Real.cos ((j : ℝ) * θ)) =
          (∫ θ in (0 : ℝ)..Real.pi, f b * Real.cos ((j : ℝ) * θ)) +
            ∫ θ in (0 : ℝ)..Real.pi, Φ₀ θ * Real.cos ((j : ℝ) * θ) := by
      rw [← intervalIntegral.integral_add (hcos_int.const_mul (f b)) hΦ₀cos_int]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [← hΦ₀_eq θ hθ]
      ring
    rw [h_split, intervalIntegral.integral_const_mul, h_cos_zero, mul_zero, zero_add, h_deriv_Ψ]
  have h_rhs_eq : ∫ θ in (0 : ℝ)..Real.pi, deriv Φ₀ θ * Ψ θ =
      ∫ θ in (0 : ℝ)..Real.pi, ψ θ * Ψ θ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at h_deriv_Φ₀
    filter_upwards [h_deriv_Φ₀] with θ hθ hmem
    rw [hθ hmem]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨpi : Ψ Real.pi = 0 := by simp [Ψ, Real.sin_nat_mul_pi]
  rw [intervalChebyshevCoeff_eq_integral_cos, intervalChebyshevCoeff_eq_integral_cos,
    intervalChebyshevCoeff_eq_integral_cos, h_lhs_eq, hibp, hΨpi, hΨ0, mul_zero, mul_zero,
    sub_zero, zero_sub, h_rhs_eq]
  have h_trig : (fun θ : ℝ ↦ -(ψ θ * Ψ θ)) =
      fun θ : ℝ ↦ ((b - a) / (4 * (j : ℝ))) *
        (f' (affineMap a b (Real.cos θ)) * Real.cos (((j - 1 : ℕ) : ℝ) * θ) -
          f' (affineMap a b (Real.cos θ)) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) := by
    ext θ
    dsimp only [ψ, Ψ]
    have h1 : (((j + 1 : ℕ) : ℝ) * θ) = (j : ℝ) * θ + θ := by push_cast; ring
    have h2 : (((j - 1 : ℕ) : ℝ) * θ) = (j : ℝ) * θ - θ := by
      rw [Nat.cast_sub hj, Nat.cast_one]; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    field_simp [hj_pos.ne']
    ring
  have hint_minus : IntervalIntegrable
      (fun θ : ℝ ↦ f' (affineMap a b (Real.cos θ)) * Real.cos (((j - 1 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    hint_cos.mul_continuousOn
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have hint_plus : IntervalIntegrable
      (fun θ : ℝ ↦ f' (affineMap a b (Real.cos θ)) * Real.cos (((j + 1 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    hint_cos.mul_continuousOn
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  rw [← intervalIntegral.integral_neg, h_trig,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_minus hint_plus]
  ring

/-- **Chebyshev derivative recurrence on $[a, b]$ (`\label{eq:c_j^ridentity}`)**:
if $f$ has within-interval derivative $f'$ on $[a, b]$ and
$\theta \mapsto f'(\mathsf{G}(\cos \theta))$ is integrable on $[0, \pi]$, then for $j \ge 1$,
$c_j(a, b; f) = \frac{b - a}{4 j}\bigl(c_{j - 1}(a, b; f') - c_{j + 1}(a, b; f')\bigr)$. -/
theorem intervalChebyshevCoeff_eq_sub_of_hasDerivWithinAt {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hint : IntervalIntegrable (fun θ ↦ f' (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    {j : ℕ} (hj : 1 ≤ j) :
    intervalChebyshevCoeff a b f j =
      ((b - a) / (4 * (j : ℝ))) *
        (intervalChebyshevCoeff a b f' (j - 1) - intervalChebyshevCoeff a b f' (j + 1)) := by
  let u : ℝ → ℝ := fun y ↦ f (affineMap a b y)
  let u' : ℝ → ℝ := fun y ↦ ((b - a) / 2) * f' (affineMap a b y)
  have hu_deriv : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt u (u' y) (Set.Icc (-1) 1) y := by
    intro y hy
    have h1 := hderiv (affineMap a b y) (affineMap_mem_Icc hab.le hy)
    have h2 := (hasDerivAt_affineMap a b y).hasDerivWithinAt (s := Set.Icc (-1 : ℝ) 1)
    have hcomp := h1.scomp y h2 (fun z hz ↦ affineMap_mem_Icc hab.le hz)
    simpa only [Function.comp_def, smul_eq_mul, u, u', mul_comm] using hcomp
  have hu'_int : IntervalIntegrable (fun θ ↦ u' (Real.cos θ)) volume 0 Real.pi :=
    hint.const_mul ((b - a) / 2)
  have hrec := chebyshevCosCoeff_eq_sub_of_hasDerivWithinAt hu_deriv hu'_int hj
  have h_coeff_f : intervalChebyshevCoeff a b f j = chebyshevCosCoeff u j := by
    rw [intervalChebyshevCoeff_eq_integral_cos, chebyshevCosCoeff_def]
  have h_coeff_f' : ∀ m : ℕ, chebyshevCosCoeff u' m =
      ((b - a) / 2) * intervalChebyshevCoeff a b f' m := fun m ↦ by
    rw [chebyshevCosCoeff_def, intervalChebyshevCoeff_eq_integral_cos]
    dsimp only [u']
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [h_coeff_f, hrec, h_coeff_f' (j - 1), h_coeff_f' (j + 1)]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  field_simp [hj_pos.ne']
  ring

/-- **Bounded-variation Chebyshev coefficient decay on $[a, b]$** (first inequality of
Theorem 3.2 `\label{thm:decayc_jinV_k}`): if $g$ has bounded variation on $[a, b]$ ($a < b$),
then for every $j \ge 1$,
$|c_j(a, b; g)| \le \frac{2\,\mathrm{Var}_{[a, b]}(g)}{j \pi}$. -/
theorem abs_intervalChebyshevCoeff_le_of_boundedVariationOn {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc a b)) {j : ℕ} (hj : 1 ≤ j) :
    |intervalChebyshevCoeff a b g j| ≤
      (2 * (eVariationOn g (Set.Icc a b)).toReal) / ((j : ℝ) * Real.pi) := by
  let u : ℝ → ℝ := fun θ ↦ g (affineMap a b (Real.cos θ))
  have hvar_u : eVariationOn u (Set.Icc 0 Real.pi) ≤ eVariationOn g (Set.Icc a b) :=
    eVariationOn.comp_le_of_antitoneOn g (fun θ ↦ affineMap a b (Real.cos θ))
      (strictAntiOn_affineMap_cos hab).antitoneOn
      (fun θ _ ↦ affineMap_mem_Icc hab.le ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hu_bv : BoundedVariationOn u (Set.Icc 0 Real.pi) := ne_top_of_le_ne_top hg hvar_u
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hcos := abs_integral_mul_cos_le_of_boundedVariationOn Real.pi_pos.le hj_pos hu_bv
  have hsin_pi : Real.sin ((j : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi j
  simp only [hsin_pi, mul_zero, abs_zero, zero_add, one_mul, sub_zero, Real.sin_zero] at hcos
  rw [intervalChebyshevCoeff_eq_integral_cos, abs_mul,
    abs_of_pos (div_pos two_pos Real.pi_pos)]
  have htoReal : (eVariationOn u (Set.Icc 0 Real.pi)).toReal ≤
      (eVariationOn g (Set.Icc a b)).toReal := ENNReal.toReal_mono hg hvar_u
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, u θ * Real.cos ((j : ℝ) * θ)|
      ≤ (2 / Real.pi) * ((eVariationOn u (Set.Icc 0 Real.pi)).toReal / (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
    _ ≤ (2 / Real.pi) * ((eVariationOn g (Set.Icc a b)).toReal / (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htoReal hj_pos.le) (by positivity)
    _ = (2 * (eVariationOn g (Set.Icc a b)).toReal) / ((j : ℝ) * Real.pi) := by ring

private lemma eVariationOn_Icc_le_chebyshevTVar_of_rightContinuous {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc a b))
    (hca : ContinuousWithinAt g (Set.Icc a b) a)
    (hcb : ContinuousWithinAt g (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ici x) x) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal ((b - a) / 2) * chebyshevTVar a b g := by
  have hg_univ := boundedVariationOn_clampIcc hab.le hg
  have h_eq_rl : Set.EqOn g (clampIcc a b g).rightLim (Set.Icc a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hgt
    · have h_ev : clampIcc a b g =ᶠ[𝓝[>] a] g := by
        filter_upwards [Ioo_mem_nhdsGT hab] with y hy
        exact clampIcc_of_mem_Icc g ⟨hy.1.le, hy.2.le⟩
      have h_mem : ∀ᶠ y in 𝓝[>] a, y ∈ Set.Icc a b := by
        filter_upwards [Ioo_mem_nhdsGT hab] with y hy
        exact ⟨hy.1.le, hy.2.le⟩
      have ht : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
        hca.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
          (tendsto_id.mono_left nhdsWithin_le_nhds) h_mem)
      have _ : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact (rightLim_eq_of_tendsto (ht.congr' h_ev.symm)).symm
    · rcases hx.2.eq_or_lt with hxb | hlt
      · subst hxb
        have h_ev : clampIcc a x g =ᶠ[𝓝[>] x] fun _ ↦ g x := by
          filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ Set.Ioi x)
          exact clampIcc_of_ge_right hab.le g hy.le
        have _ : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact (rightLim_eq_of_tendsto (tendsto_const_nhds.congr' h_ev.symm)).symm
      · have h_ev : clampIcc a b g =ᶠ[𝓝[>] x] g := by
          filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
          exact clampIcc_of_mem_Icc g ⟨hgt.le.trans hy.1.le, hy.2.le⟩
        have ht : Tendsto g (𝓝[>] x) (𝓝 (g x)) :=
          (hrc x ⟨hgt, hlt⟩).tendsto.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)
        have _ : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact (rightLim_eq_of_tendsto (ht.congr' h_ev.symm)).symm
  have ha_sing : hg_univ.vectorMeasure.variation {a} = 0 := by
    have h_rl : (clampIcc a b g).rightLim a = g a := (h_eq_rl ⟨le_rfl, hab.le⟩).symm
    have h_ll : (clampIcc a b g).leftLim a = g a := by
      have h_ev : clampIcc a b g =ᶠ[𝓝[<] a] fun _ ↦ g a := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ Set.Iio a)
        exact clampIcc_of_le_left hab.le g hy.le
      have hnb : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot le_rfl
      exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' h_ev.symm)
    rw [hg_univ.variation_vectorMeasure_singleton, h_rl, h_ll, sub_self, eNorm_zero]
  have hb_sing : hg_univ.vectorMeasure.variation {b} = 0 := by
    have h_rl : (clampIcc a b g).rightLim b = g b := (h_eq_rl ⟨hab.le, le_rfl⟩).symm
    have h_ll : (clampIcc a b g).leftLim b = g b := by
      have h_ev : clampIcc a b g =ᶠ[𝓝[<] b] g := by
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        exact clampIcc_of_mem_Icc g ⟨hy.1.le, hy.2.le⟩
      have h_mem : ∀ᶠ y in 𝓝[<] b, y ∈ Set.Icc a b := by
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        exact ⟨hy.1.le, hy.2.le⟩
      have ht : Tendsto g (𝓝[<] b) (𝓝 (g b)) :=
        hcb.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
          (tendsto_id.mono_left nhdsWithin_le_nhds) h_mem)
      have hnb : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot le_rfl
      exact leftLim_eq_of_tendsto (ht.congr' h_ev.symm)
    rw [hg_univ.variation_vectorMeasure_singleton, h_rl, h_ll, sub_self, eNorm_zero]
  have hIcc_Ioo : hg_univ.vectorMeasure.variation (Set.Icc a b) =
      hg_univ.vectorMeasure.variation (Set.Ioo a b) := by
    have h_ins : ({b} ∪ ({a} ∪ Set.Ioo a b) : Set ℝ) = Set.Icc a b := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro (rfl | rfl | ⟨h1, h2⟩); exacts [⟨hab.le, le_rfl⟩, ⟨le_rfl, hab.le⟩, ⟨h1.le, h2.le⟩]
      · intro hx; rcases hx.2.eq_or_lt with rfl | h2
        · exact Or.inl rfl
        · rcases hx.1.eq_or_lt with rfl | h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hd1 : Disjoint ({b} : Set ℝ) ({a} ∪ Set.Ioo a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_singleton_iff] at h1; subst h1
        rcases h2 with h2 | h2
        · rw [Set.mem_singleton_iff] at h2; linarith
        · exact lt_irrefl _ h2.2
    have hd2 : Disjoint ({a} : Set ℝ) (Set.Ioo a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_singleton_iff] at h1; subst h1; exact lt_irrefl _ h2.1
    rw [← h_ins, measure_union hd1 (measurableSet_singleton a |>.union measurableSet_Ioo),
      measure_union hd2 measurableSet_Ioo, ha_sing, hb_sing, zero_add, zero_add]
  have h_split : Set.Ioc (a - 1) b = Set.Ioo (a - 1) a ∪ Set.Icc a b := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · intro hx; rcases lt_or_ge x a with hlt | hge
      · exact Or.inl ⟨hx.1, hlt⟩
      · exact Or.inr ⟨hge, hx.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨h1, h2.le.trans hab.le⟩, ⟨by linarith, h2⟩]
  have hconst : Set.EqOn (clampIcc a b g).rightLim (fun _ ↦ g a) (Set.Ioo (a - 1) a) := by
    intro x hx
    have h_ev : clampIcc a b g =ᶠ[𝓝[>] x] fun _ ↦ g a := by
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact clampIcc_of_le_left hab.le g hy.2.le
    have hnb : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact rightLim_eq_of_tendsto (tendsto_const_nhds.congr' h_ev.symm)
  have hvar_zero : eVariationOn (fun _ : ℝ ↦ g a) (Set.Ioo (a - 1) a) = 0 := by
    unfold eVariationOn; simp
  have h_disj : Disjoint (Set.Ioo (a - 1) a) (Set.Icc a b) :=
    Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo (a - 1) a) (h2 : _ ∈ Set.Icc a b) ↦
      not_lt_of_ge h2.1 h1.2
  have h_union := measure_union (μ := hg_univ.vectorMeasure.variation) h_disj measurableSet_Icc
  rw [← h_split, hg_univ.variation_vectorMeasure_Ioc,
    hg_univ.variation_vectorMeasure_Ioo_right, eVariationOn.congr hconst,
    hvar_zero, zero_add, hIcc_Ioo] at h_union
  have hvar_le : eVariationOn g (Set.Icc a b) ≤ hg_univ.vectorMeasure.variation (Set.Ioo a b) := by
    calc eVariationOn g (Set.Icc a b)
        = eVariationOn (clampIcc a b g).rightLim (Set.Icc a b) := eVariationOn.congr h_eq_rl
      _ ≤ eVariationOn (clampIcc a b g).rightLim (Set.Ioc (a - 1) b) :=
          eVariationOn.mono _ fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
      _ = hg_univ.vectorMeasure.variation (Set.Ioo a b) := h_union
  exact hvar_le.trans (variation_Ioo_le_chebyshevTVar hab hg_univ)

/-- Chebyshev $T$-variation coefficient decay (base step $m = 0$ of Eq. 3.5):
$|c_j(a, b; g)| \le \frac{b - a}{j \pi} \mathcal{V}_T(a, b; g)$ for $j \ge 1$. -/
theorem abs_intervalChebyshevCoeff_le_of_chebyshevTVar {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc a b))
    (hca : ContinuousWithinAt g (Set.Icc a b) a)
    (hcb : ContinuousWithinAt g (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ici x) x)
    (hvt : chebyshevTVar a b g ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) :
    |intervalChebyshevCoeff a b g j| ≤
      ((b - a) / ((j : ℝ) * Real.pi)) * (chebyshevTVar a b g).toReal := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvar := eVariationOn_Icc_le_chebyshevTVar_of_rightContinuous hab hg hca hcb hrc
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt) hvar
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  refine (abs_intervalChebyshevCoeff_le_of_boundedVariationOn hab hg hj).trans ?_
  calc (2 * (eVariationOn g (Set.Icc a b)).toReal) / ((j : ℝ) * Real.pi)
      ≤ (2 * (((b - a) / 2) * (chebyshevTVar a b g).toReal)) / ((j : ℝ) * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htoReal two_pos.le) (by positivity)
    _ = ((b - a) / ((j : ℝ) * Real.pi)) * (chebyshevTVar a b g).toReal := by ring

/-! ### Theorem 3.1 (`\label{thm:coeffbound}`): Majidian–Trefethen decay bound on $[a, b]$ -/

/-- Even-order Majidian denominator product $\prod_{i = -s}^{s} (j + 2i)$ ($k = 2s$). -/
def majidianEvenProd (j s : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ))

theorem majidianEvenProd_def (j s : ℕ) :
    majidianEvenProd j s = ∏ i ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ)) :=
  rfl

/-- Odd-order Majidian denominator product $\prod_{i = -s}^{s + 1} (j + 2i - 1)$ ($k = 2s + 1$). -/
def majidianOddProd (j s : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1), ((j : ℝ) + 2 * (i : ℝ) - 1)

theorem majidianOddProd_def (j s : ℕ) :
    majidianOddProd j s =
      ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1), ((j : ℝ) + 2 * (i : ℝ) - 1) :=
  rfl

/-- Majidian–Trefethen interval Chebyshev coefficient decay bound
(Eq. 3.3 `\label{eq:coeffbound1}`). -/
noncomputable def majidianDecayBound (a b V : ℝ) (k j : ℕ) : ℝ :=
  if k % 2 = 0 then
    let s := k / 2
    ((b - a) / 2) ^ (2 * s + 1) * (2 * V / (Real.pi * majidianEvenProd j s))
  else
    let s := k / 2
    ((b - a) / 2) ^ (2 * s + 2) * (2 * V / (Real.pi * majidianOddProd j s))

theorem majidianDecayBound_even (a b V : ℝ) (s j : ℕ) :
    majidianDecayBound a b V (2 * s) j =
      ((b - a) / 2) ^ (2 * s + 1) * (2 * V / (Real.pi * majidianEvenProd j s)) := by
  simp [majidianDecayBound]

theorem majidianDecayBound_odd (a b V : ℝ) (s j : ℕ) :
    majidianDecayBound a b V (2 * s + 1) j =
      ((b - a) / 2) ^ (2 * s + 2) * (2 * V / (Real.pi * majidianOddProd j s)) := by
  simp [majidianDecayBound, Nat.add_div]

private def majidianUniProd (j m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range (m + 1), ((j : ℝ) + 2 * (r : ℝ) - (m : ℝ))

private lemma majidianUniProd_two_mul (j s : ℕ) :
    majidianUniProd j (2 * s) = majidianEvenProd j s := by
  unfold majidianUniProd majidianEvenProd
  refine Finset.prod_bij (fun (r : ℕ) _ ↦ (r : ℤ) - (s : ℤ)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc]; omega
  · intro r₁ _ r₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨(i + (s : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    push_cast; ring

private lemma majidianUniProd_two_mul_add_one (j s : ℕ) :
    majidianUniProd j (2 * s + 1) = majidianOddProd j s := by
  unfold majidianUniProd majidianOddProd
  refine Finset.prod_bij (fun (r : ℕ) _ ↦ (r : ℤ) - (s : ℤ)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc]; omega
  · intro r₁ _ r₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨(i + (s : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    push_cast; ring

private lemma majidianUniProd_pos {j m : ℕ} (hj : m + 1 ≤ j) : 0 < majidianUniProd j m := by
  unfold majidianUniProd
  refine Finset.prod_pos fun r _ ↦ ?_
  have h1 : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  have h2 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  push_cast at h1
  linarith

private lemma inv_majidianUniProd_add_inv_majidianUniProd {j m : ℕ} (hj : m + 2 ≤ j) :
    (majidianUniProd (j - 1) m)⁻¹ + (majidianUniProd (j + 1) m)⁻¹ =
      2 * (j : ℝ) / majidianUniProd j (m + 1) := by
  have hj1 : m + 1 ≤ j - 1 := by omega
  have hj2 : m + 1 ≤ j + 1 := by omega
  have hj3 : m + 2 ≤ j := hj
  have hp1 : 0 < majidianUniProd (j - 1) m := majidianUniProd_pos hj1
  have hp2 : 0 < majidianUniProd (j + 1) m := majidianUniProd_pos hj2
  have hp3 : 0 < majidianUniProd j (m + 1) := majidianUniProd_pos hj3
  have hrel1 : majidianUniProd j (m + 1) =
      majidianUniProd (j - 1) m * ((j : ℝ) + (m : ℝ) + 1) := by
    unfold majidianUniProd
    rw [Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      push_cast; ring
    · push_cast; ring
  have hrel2 : majidianUniProd j (m + 1) =
      ((j : ℝ) - ((m : ℝ) + 1)) * majidianUniProd (j + 1) m := by
    unfold majidianUniProd
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · push_cast; ring
    · exact Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
  have hne_a : (j : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
  have hne_b : (j : ℝ) - ((m : ℝ) + 1) ≠ 0 := by
    have : ((m + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    push_cast at this; linarith
  have h1 : (majidianUniProd (j - 1) m)⁻¹ =
      ((j : ℝ) + (m : ℝ) + 1) / majidianUniProd j (m + 1) := by
    rw [hrel1]; field_simp [hp1.ne', hne_a]
  have h2 : (majidianUniProd (j + 1) m)⁻¹ =
      ((j : ℝ) - ((m : ℝ) + 1)) / majidianUniProd j (m + 1) := by
    rw [hrel2]; field_simp [hp2.ne', hne_b]
  rw [h1, h2, ← add_div]
  congr 1; ring

/-- **General intermediate decay bound (Eq. 3.5 `\label{eq:coeffboundgeneral}`)**:
for every $m \le k$ and $j \ge m + 1$,
$|c_j(a, b; f^{(k - m)})| \le \mathrm{majidianDecayBound}(a, b, V_k, m, j)$. -/
theorem thm_coeffbound_general {a b : ℝ} (hab : a < b) {k : ℕ}
    {derivIter : ℕ → ℝ → ℝ}
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b))
    (hca : ContinuousWithinAt (derivIter k) (Set.Icc a b) a)
    (hcb : ContinuousWithinAt (derivIter k) (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (derivIter k) (Set.Ici x) x)
    (hvt : chebyshevTVar a b (derivIter k) ≠ ⊤)
    {m : ℕ} (hm : m ≤ k) {j : ℕ} (hj : m + 1 ≤ j) :
    |intervalChebyshevCoeff a b (derivIter (k - m)) j| ≤
      majidianDecayBound a b (chebyshevTVar a b (derivIter k)).toReal m j := by
  have h_uni : ∀ m ≤ k, ∀ j, m + 1 ≤ j →
      |intervalChebyshevCoeff a b (derivIter (k - m)) j| ≤
        (2 * (chebyshevTVar a b (derivIter k)).toReal / Real.pi) *
          ((b - a) / 2) ^ (m + 1) / majidianUniProd j m := by
    intro m hm
    induction m with
    | zero =>
      intro j hj
      simp only [Nat.sub_zero, zero_add, pow_one, majidianUniProd, Finset.range_one,
        Finset.prod_singleton, Nat.cast_zero, mul_zero, add_zero, sub_zero]
      refine (abs_intervalChebyshevCoeff_le_of_chebyshevTVar hab hbv hca hcb hrc hvt hj).trans_eq ?_
      ring
    | succ m ihm =>
      intro j hj
      have hr : k - (m + 1) < k := by omega
      have hr1 : k - (m + 1) + 1 = k - m := by omega
      have hrec := intervalChebyshevCoeff_eq_sub_of_ftc hab
        (hftc (k - (m + 1)) hr) (hint_ab (k - (m + 1)) hr) (hint (k - (m + 1)) hr)
        (by omega : 1 ≤ j)
      rw [hr1] at hrec
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hV_nn : 0 ≤ (chebyshevTVar a b (derivIter k)).toReal := ENNReal.toReal_nonneg
      have h_ih1 := ihm (by omega) (j - 1) (by omega)
      have h_ih2 := ihm (by omega) (j + 1) (by omega)
      rw [hrec, abs_mul, abs_of_pos (by positivity : 0 < (b - a) / (4 * (j : ℝ)))]
      calc ((b - a) / (4 * (j : ℝ))) *
              |intervalChebyshevCoeff a b (derivIter (k - m)) (j - 1) -
                intervalChebyshevCoeff a b (derivIter (k - m)) (j + 1)|
          ≤ ((b - a) / (4 * (j : ℝ))) *
              (|intervalChebyshevCoeff a b (derivIter (k - m)) (j - 1)| +
                |intervalChebyshevCoeff a b (derivIter (k - m)) (j + 1)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ ≤ ((b - a) / (4 * (j : ℝ))) *
              ((2 * (chebyshevTVar a b (derivIter k)).toReal / Real.pi) *
                ((b - a) / 2) ^ (m + 1) / majidianUniProd (j - 1) m +
              (2 * (chebyshevTVar a b (derivIter k)).toReal / Real.pi) *
                ((b - a) / 2) ^ (m + 1) / majidianUniProd (j + 1) m) :=
            mul_le_mul_of_nonneg_left (add_le_add h_ih1 h_ih2) (by positivity)
        _ = ((b - a) / (4 * (j : ℝ))) *
              ((2 * (chebyshevTVar a b (derivIter k)).toReal / Real.pi) *
                ((b - a) / 2) ^ (m + 1) *
                ((majidianUniProd (j - 1) m)⁻¹ + (majidianUniProd (j + 1) m)⁻¹)) := by
            ring
        _ = ((b - a) / (4 * (j : ℝ))) *
              ((2 * (chebyshevTVar a b (derivIter k)).toReal / Real.pi) *
                ((b - a) / 2) ^ (m + 1) *
                (2 * (j : ℝ) / majidianUniProd j (m + 1))) := by
            rw [inv_majidianUniProd_add_inv_majidianUniProd hj]
        _ = (2 * (chebyshevTVar a b (derivIter k)).toReal / Real.pi) *
              ((b - a) / 2) ^ (m + 1 + 1) / majidianUniProd j (m + 1) := by
            rw [pow_succ]; field_simp [hj_pos.ne']; ring
  refine (h_uni m hm j hj).trans_eq ?_
  rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
  · rw [majidianDecayBound_even, ← majidianUniProd_two_mul]; ring
  · rw [majidianDecayBound_odd, ← majidianUniProd_two_mul_add_one]; ring

/-- **Theorem 3.1 (`\label{thm:coeffbound}`)**: for $k \ge 0$, if $f = f^{(0)}, f^{(1)}, \dots,
f^{(k-1)}$ are absolutely continuous on $[a, b]$ ($a < b$) and $f^{(k)}$ has bounded variation
and finite Chebyshev $T$-variation $V_k = \mathcal{V}_T(a, b; f^{(k)})$ (with right-continuity on
$(a, b)$ and continuity at $a, b$), then for every $j \ge k + 1$,
$|c_j(a, b; f)| \le \mathrm{majidianDecayBound}(a, b, V_k, k, j)$. -/
theorem thm_coeffbound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k : ℕ}
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b))
    (hca : ContinuousWithinAt (derivIter k) (Set.Icc a b) a)
    (hcb : ContinuousWithinAt (derivIter k) (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (derivIter k) (Set.Ici x) x)
    (hvt : chebyshevTVar a b (derivIter k) ≠ ⊤)
    {j : ℕ} (hj : k + 1 ≤ j) :
    |intervalChebyshevCoeff a b f j| ≤
      majidianDecayBound a b (chebyshevTVar a b (derivIter k)).toReal k j := by
  have h := thm_coeffbound_general hab hftc hint_ab hint hbv hca hcb hrc hvt le_rfl hj
  simpa only [Nat.sub_self, h0] using h

/-- Corollary of Theorem 3.1 when $f^{(k)}$ is continuous on $[a, b]$. -/
theorem thm_coeffbound_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k : ℕ}
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b))
    (hcont : ContinuousOn (derivIter k) (Set.Icc a b))
    (hvt : chebyshevTVar a b (derivIter k) ≠ ⊤)
    {j : ℕ} (hj : k + 1 ≤ j) :
    |intervalChebyshevCoeff a b f j| ≤
      majidianDecayBound a b (chebyshevTVar a b (derivIter k)).toReal k j :=
  thm_coeffbound hab h0 hftc hint_ab hint hbv (hcont a ⟨le_rfl, hab.le⟩) (hcont b ⟨hab.le, le_rfl⟩)
    (fun _ hx ↦ (hcont.continuousAt (Icc_mem_nhds hx.1 hx.2)).continuousWithinAt) hvt hj

/-! ### Lemma 3.1 (`\label{thm:c_jformula}`) and Theorem 3.2 (`\label{thm:decayc_jinV_k}`) -/

/-- Falling product $x(x - 1)\cdots(x - p)$ with $p + 1$ factors. -/
def fallingProd (x : ℝ) (p : ℕ) : ℝ :=
  ∏ r ∈ Finset.range (p + 1), (x - (r : ℝ))

theorem fallingProd_def (x : ℝ) (p : ℕ) :
    fallingProd x p = ∏ r ∈ Finset.range (p + 1), (x - (r : ℝ)) :=
  rfl

theorem fallingProd_zero (x : ℝ) : fallingProd x 0 = x := by
  simp [fallingProd]

theorem fallingProd_succ_right (x : ℝ) (p : ℕ) :
    fallingProd x (p + 1) = fallingProd x p * (x - ((p + 1 : ℕ) : ℝ)) := by
  unfold fallingProd
  rw [Finset.prod_range_succ]

theorem fallingProd_succ_left (x : ℝ) (p : ℕ) :
    fallingProd (x + 1) (p + 1) = (x + 1) * fallingProd x p := by
  unfold fallingProd
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun (r : ℕ) _ ↦ ?_
  push_cast; ring

theorem fallingProd_pos {x : ℝ} {p : ℕ} (hx : (p : ℝ) < x) : 0 < fallingProd x p := by
  unfold fallingProd
  refine Finset.prod_pos fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hr_le : (r : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hr)
  linarith

/-- Xiang's bounded-variation Chebyshev coefficient decay bound (Eq. 3.8 `\label{cjXiang.eq}`):
$\frac{2 V_k}{\pi}\left(\frac{b - a}{4}\right)^k \sum_{i = 0}^{k} \binom{k}{i}
\frac{1}{(j + i)(j + i - 1)\cdots(j + i - k)}$. -/
noncomputable def xiangDecayBound (a b V : ℝ) (k j : ℕ) : ℝ :=
  (2 * V / Real.pi) * ((b - a) / 4) ^ k *
    ∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℝ) / fallingProd ((j + i : ℕ) : ℝ) k)

theorem xiangDecayBound_def (a b V : ℝ) (k j : ℕ) :
    xiangDecayBound a b V k j =
      (2 * V / Real.pi) * ((b - a) / 4) ^ k *
        ∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℝ) / fallingProd ((j + i : ℕ) : ℝ) k) :=
  rfl

private lemma add_one_mul_choose_eq (p i : ℕ) :
    (i + 1) * Nat.choose (p + 1) (i + 1) = (p + 1) * Nat.choose p i := by
  induction p generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 2)]
  | succ p ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.choose_succ_succ (p + 1) (i + 1), Nat.choose_succ_succ p i]
      have h1 : (i + 2) * Nat.choose (p + 1) (i + 2) = (p + 1) * Nat.choose p (i + 1) := ih (i + 1)
      have h2 : (i + 1) * Nat.choose (p + 1) (i + 1) = (p + 1) * Nat.choose p i := ih i
      simp only [Nat.succ_eq_add_one] at h1 h2 ⊢
      calc (i + 1 + 1) * (Nat.choose (p + 1) (i + 1) + Nat.choose (p + 1) (i + 2))
          = (i + 1) * Nat.choose (p + 1) (i + 1) + Nat.choose (p + 1) (i + 1) +
              (i + 2) * Nat.choose (p + 1) (i + 2) := by ring
        _ = (p + 1) * Nat.choose p i + (Nat.choose p (i + 1) + Nat.choose p i) +
              (p + 1) * Nat.choose p (i + 1) := by
            rw [h2, h1, Nat.choose_succ_succ p i]; ring
        _ = (p + 1 + 1) * (Nat.choose p i + Nat.choose p (i + 1)) := by ring

private lemma xiang_binomial_step (b a : ℝ) (c_prev c_next : ℕ → ℝ) {p j : ℕ}
    (hp : 1 ≤ p) (hj : p + 2 ≤ j)
    (hrec : ∀ i ∈ Finset.range (p + 1),
      c_prev (j + 2 * i - p) =
        ((b - a) / (4 * ((j + 2 * i - p : ℕ) : ℝ))) *
          (c_next (j + 2 * i - p - 1) - c_next (j + 2 * i - p + 1))) :
    ((b - a) / 4) ^ p *
        ∑ i ∈ Finset.range (p + 1),
          (Nat.choose p i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (p : ℝ))) /
            fallingProd ((j + i : ℕ) : ℝ) p) * c_prev (j + 2 * i - p) =
      ((b - a) / 4) ^ (p + 1) *
        ∑ i ∈ Finset.range (p + 2),
          (Nat.choose (p + 1) i : ℝ) *
            (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - ((p + 1 : ℕ) : ℝ))) /
              fallingProd ((j + i : ℕ) : ℝ) (p + 1)) * c_next (j + 2 * i - (p + 1)) := by
  let w : ℕ → ℝ := fun i ↦
    (Nat.choose p i : ℝ) * (-1 : ℝ) ^ i / fallingProd ((j + i : ℕ) : ℝ) p
  have h_lhs :
      ((b - a) / 4) ^ p *
          ∑ i ∈ Finset.range (p + 1),
            (Nat.choose p i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (p : ℝ))) /
              fallingProd ((j + i : ℕ) : ℝ) p) * c_prev (j + 2 * i - p) =
        ((b - a) / 4) ^ (p + 1) *
          ((∑ i ∈ Finset.range (p + 1), w i * c_next (j + 2 * i - p - 1)) -
            ∑ i ∈ Finset.range (p + 1), w i * c_next (j + 2 * i - p + 1)) := by
    have h_term : ∀ i ∈ Finset.range (p + 1),
        (Nat.choose p i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (p : ℝ))) /
          fallingProd ((j + i : ℕ) : ℝ) p) * c_prev (j + 2 * i - p) =
        ((b - a) / 4) * (w i * (c_next (j + 2 * i - p - 1) - c_next (j + 2 * i - p + 1))) := by
      intro i hi
      rw [hrec i hi]
      have hne : ((j + 2 * i - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((j + 2 * i - p : ℕ) : ℝ) = (j : ℝ) + 2 * (i : ℝ) - (p : ℝ) := by
        rw [Nat.cast_sub (by omega : p ≤ j + 2 * i)]; push_cast; ring
      dsimp only [w]
      rw [hcast] at hne ⊢
      field_simp [hne]
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, ← mul_assoc, ← pow_succ,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
  rw [h_lhs]
  congr 1
  rw [Finset.sum_range_succ' (fun i ↦ w i * c_next (j + 2 * i - p - 1)) p,
    Finset.sum_range_succ (fun i ↦ w i * c_next (j + 2 * i - p + 1)) p,
    Finset.sum_range_succ' (fun i ↦ (Nat.choose (p + 1) i : ℝ) *
      (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - ((p + 1 : ℕ) : ℝ))) /
        fallingProd ((j + i : ℕ) : ℝ) (p + 1)) * c_next (j + 2 * i - (p + 1))) (p + 1),
    Finset.sum_range_succ (fun i ↦ (Nat.choose (p + 1) (i + 1) : ℝ) *
      (((-1 : ℝ) ^ (i + 1) * ((j : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ))) /
        fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1)) *
        c_next (j + 2 * (i + 1) - (p + 1))) p]
  have h_zero : w 0 * c_next (j + 2 * 0 - p - 1) =
      (Nat.choose (p + 1) 0 : ℝ) *
        (((-1 : ℝ) ^ 0 * ((j : ℝ) + 2 * (0 : ℝ) - ((p + 1 : ℕ) : ℝ))) /
          fallingProd ((j + 0 : ℕ) : ℝ) (p + 1)) * c_next (j + 2 * 0 - (p + 1)) := by
    have hidx : j + 2 * 0 - p - 1 = j + 2 * 0 - (p + 1) := by omega
    rw [hidx]
    congr 1
    dsimp only [w]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, add_zero]
    rw [fallingProd_succ_right]
    have hne : (j : ℝ) - ((p + 1 : ℕ) : ℝ) ≠ 0 := by
      have : ((p + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      push_cast at this ⊢; linarith
    field_simp [hne]
    ring
  have h_top : -(w p * c_next (j + 2 * p - p + 1)) =
      (Nat.choose (p + 1) (p + 1) : ℝ) *
        (((-1 : ℝ) ^ (p + 1) * ((j : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ))) /
          fallingProd ((j + (p + 1) : ℕ) : ℝ) (p + 1)) *
          c_next (j + 2 * (p + 1) - (p + 1)) := by
    have hidx : j + 2 * p - p + 1 = j + 2 * (p + 1) - (p + 1) := by omega
    rw [hidx]
    have hfp : fallingProd ((j + (p + 1) : ℕ) : ℝ) (p + 1) =
        (((j + (p + 1) : ℕ) : ℝ)) * fallingProd ((j + p : ℕ) : ℝ) p := by
      have hc : ((j + (p + 1) : ℕ) : ℝ) = ((j + p : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hc, fallingProd_succ_left]
    dsimp only [w]
    rw [hfp]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_succ]
    have hne : ((j + (p + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : (j : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ) =
        ((j + (p + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hnum]
    field_simp [hne]
  have h_mid :
      (∑ i ∈ Finset.range p, w (i + 1) * c_next (j + 2 * (i + 1) - p - 1)) -
        ∑ i ∈ Finset.range p, w i * c_next (j + 2 * i - p + 1) =
      ∑ i ∈ Finset.range p, (Nat.choose (p + 1) (i + 1) : ℝ) *
        (((-1 : ℝ) ^ (i + 1) * ((j : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ))) /
          fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1)) *
          c_next (j + 2 * (i + 1) - (p + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    have hidx1 : j + 2 * (i + 1) - p - 1 = j + 2 * (i + 1) - (p + 1) := by omega
    have hidx2 : j + 2 * i - p + 1 = j + 2 * (i + 1) - (p + 1) := by omega
    rw [hidx1, hidx2, ← sub_mul]
    congr 1
    dsimp only [w]
    have hfp1 : fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1) =
        fallingProd ((j + (i + 1) : ℕ) : ℝ) p *
          (((j + (i + 1) : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ)) :=
      fallingProd_succ_right _ p
    have hfp2 : fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1) =
        (((j + (i + 1) : ℕ) : ℝ)) * fallingProd ((j + i : ℕ) : ℝ) p := by
      have hc : ((j + (i + 1) : ℕ) : ℝ) = ((j + i : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hc, fallingProd_succ_left]
    have hpos1 : 0 < fallingProd ((j + (i + 1) : ℕ) : ℝ) p := by
      refine fallingProd_pos ?_
      have : ((p + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      push_cast at this ⊢; linarith
    have hpos2 : 0 < fallingProd ((j + i : ℕ) : ℝ) p := by
      refine fallingProd_pos ?_
      have : ((p + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      push_cast at this ⊢; linarith
    have hpos3 : 0 < fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1) := by
      refine fallingProd_pos ?_
      have : ((p + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      push_cast at this ⊢; linarith
    have hbinom1 : (Nat.choose (p + 1) (i + 1) : ℝ) =
        (Nat.choose p (i + 1) : ℝ) + (Nat.choose p i : ℝ) := by
      rw [Nat.choose_succ_succ p i, Nat.cast_add]; ring
    have hbinom2 : ((i + 1 : ℕ) : ℝ) * (Nat.choose (p + 1) (i + 1) : ℝ) =
        ((p + 1 : ℕ) : ℝ) * (Nat.choose p i : ℝ) := by
      exact_mod_cast add_one_mul_choose_eq p i
    have hq1 : (fallingProd ((j + (i + 1) : ℕ) : ℝ) p)⁻¹ =
        (((j + (i + 1) : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ)) /
          fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1) := by
      have hne : (((j + (i + 1) : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ)) ≠ 0 := by
        have : ((p + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        push_cast at this ⊢; linarith
      rw [hfp1]; field_simp [hpos1.ne', hpos3.ne', hne]
    have hq2 : (fallingProd ((j + i : ℕ) : ℝ) p)⁻¹ =
        (((j + (i + 1) : ℕ) : ℝ)) / fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1) := by
      rw [hfp2]; field_simp [hpos2.ne', hpos3.ne']
    calc (Nat.choose p (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) / fallingProd ((j + (i + 1) : ℕ) : ℝ) p -
            (Nat.choose p i : ℝ) * (-1 : ℝ) ^ i / fallingProd ((j + i : ℕ) : ℝ) p
        = (-1 : ℝ) ^ (i + 1) *
            ((Nat.choose p (i + 1) : ℝ) * (fallingProd ((j + (i + 1) : ℕ) : ℝ) p)⁻¹ +
              (Nat.choose p i : ℝ) * (fallingProd ((j + i : ℕ) : ℝ) p)⁻¹) := by
          rw [pow_succ]; ring
      _ = (-1 : ℝ) ^ (i + 1) *
            (((Nat.choose p (i + 1) : ℝ) + (Nat.choose p i : ℝ)) *
                ((j + (i + 1) : ℕ) : ℝ) -
              ((p + 1 : ℕ) : ℝ) * (Nat.choose p (i + 1) : ℝ)) /
              fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1) := by
          rw [hq1, hq2]; ring
      _ = (Nat.choose (p + 1) (i + 1) : ℝ) *
            (((-1 : ℝ) ^ (i + 1) * ((j : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ))) /
              fallingProd ((j + (i + 1) : ℕ) : ℝ) (p + 1)) := by
          have hchoose_symm : ((p + 1 : ℕ) : ℝ) * (Nat.choose p (i + 1) : ℝ) =
              (((p + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) * (Nat.choose (p + 1) (i + 1) : ℝ) := by
            calc ((p + 1 : ℕ) : ℝ) * (Nat.choose p (i + 1) : ℝ)
                = ((p + 1 : ℕ) : ℝ) *
                    ((Nat.choose (p + 1) (i + 1) : ℝ) - (Nat.choose p i : ℝ)) := by
                  rw [hbinom1]; ring
              _ = ((p + 1 : ℕ) : ℝ) * (Nat.choose (p + 1) (i + 1) : ℝ) -
                    ((i + 1 : ℕ) : ℝ) * (Nat.choose (p + 1) (i + 1) : ℝ) := by
                  rw [mul_sub, ← hbinom2]
              _ = (((p + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) * (Nat.choose (p + 1) (i + 1) : ℝ) := by
                  ring
          rw [← hbinom1, hchoose_symm]
          push_cast; ring
  linarith

/-- **Lemma 3.1 (`\label{thm:c_jformula}`, strict regime $j \ge p + 1$)**:
for $1 \le p \le k$ and $j \ge p + 1$,
$c_j(a, b; f) = \left(\frac{b - a}{4}\right)^p \sum_{i = 0}^{p} \binom{p}{i}
\frac{(-1)^i (j + 2i - p)}{(j + i)(j + i - 1)\cdots(j + i - p)} c_{j + 2i - p}(a, b; f^{(p)})$. -/
theorem thm_c_jformula_of_ge {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k : ℕ}
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    {p : ℕ} (hp1 : 1 ≤ p) (hpk : p ≤ k) {j : ℕ} (hj : p + 1 ≤ j) :
    intervalChebyshevCoeff a b f j =
      ((b - a) / 4) ^ p *
        ∑ i ∈ Finset.range (p + 1),
          (Nat.choose p i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (p : ℝ))) /
            fallingProd ((j + i : ℕ) : ℝ) p) *
            intervalChebyshevCoeff a b (derivIter p) (j + 2 * i - p) := by
  induction p, hp1 using Nat.le_induction generalizing j with
  | base =>
    have hrec := intervalChebyshevCoeff_eq_sub_of_ftc hab
      (hftc 0 (by omega)) (hint_ab 0 (by omega)) (hint 0 (by omega)) (by omega : 1 ≤ j)
    rw [h0, zero_add] at hrec
    rw [hrec, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, pow_zero, pow_one,
      Nat.cast_zero, mul_zero, add_zero]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjm1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : ((2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      push_cast at this; linarith
    have hjp1_pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hfp0 : fallingProd (j : ℝ) 1 = (j : ℝ) * ((j : ℝ) - 1) := by
      rw [fallingProd_succ_right, fallingProd_zero]; push_cast; ring
    have hfp1 : fallingProd ((j + 1 : ℕ) : ℝ) 1 = ((j : ℝ) + 1) * (j : ℝ) := by
      rw [fallingProd_succ_right, fallingProd_zero]; push_cast; ring
    rw [hfp0, hfp1, show j + 2 - 1 = j + 1 by omega]
    field_simp [hj_pos.ne', hjm1_pos.ne', hjp1_pos.ne']
    ring
  | succ p hp1 ih =>
    rw [ih (by omega) (by omega)]
    refine xiang_binomial_step b a _ _ hp1 hj fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact intervalChebyshevCoeff_eq_sub_of_ftc hab
      (hftc p (by omega)) (hint_ab p (by omega)) (hint p (by omega)) (by omega : 1 ≤ j + 2 * i - p)

private lemma fallingProd_eq_factorial (n : ℕ) :
    fallingProd ((n + 1 : ℕ) : ℝ) n = (Nat.factorial (n + 1) : ℝ) := by
  induction n with
  | zero =>
    rw [fallingProd_zero]
    norm_num
  | succ n ih =>
    have hc : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hc, fallingProd_succ_left, ih]
    norm_cast

/-- **Lemma 3.1 (`\label{thm:c_jformula}`, including the desingularized boundary case $j = p$)**:
for $1 \le p \le k$ and $j \ge p$, where cancelling $(j + 2i - p)$ against $(j + i - p)$ at
$i = 0$ and $j = p$ yields $\frac{1}{p!} c_0^{(p)}$. -/
theorem thm_c_jformula {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k : ℕ}
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    {p : ℕ} (hp1 : 1 ≤ p) (hpk : p ≤ k) {j : ℕ} (hj : p ≤ j) :
    intervalChebyshevCoeff a b f j =
      ((b - a) / 4) ^ p *
        ∑ i ∈ Finset.range (p + 1),
          (if i = 0 ∧ j = p then
             (1 / (Nat.factorial p : ℝ)) * intervalChebyshevCoeff a b (derivIter p) 0
           else (Nat.choose p i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (p : ℝ))) /
             fallingProd ((j + i : ℕ) : ℝ) p) *
             intervalChebyshevCoeff a b (derivIter p) (j + 2 * i - p)) := by
  rcases hj.eq_or_lt with rfl | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rcases eq_or_ne m 0 with rfl | hm0
    · have hrec := intervalChebyshevCoeff_eq_sub_of_ftc hab
        (hftc 0 (by omega)) (hint_ab 0 (by omega)) (hint 0 (by omega)) le_rfl
      rw [h0, zero_add] at hrec
      rw [hrec, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [↓reduceIte, zero_add, Nat.factorial_one, Nat.cast_one, one_ne_zero,
        false_and, and_self, Nat.choose_self, pow_one, mul_one, Nat.reduceAdd,
        fallingProd_succ_right, fallingProd_zero, Nat.sub_self]
      push_cast
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [h2]
      ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [thm_c_jformula_of_ge hab h0 hftc hint_ab hint hm1 (by omega : m ≤ k) le_rfl]
      let c_prev : ℕ → ℝ := intervalChebyshevCoeff a b (derivIter m)
      let c_next : ℕ → ℝ := intervalChebyshevCoeff a b (derivIter (m + 1))
      let w : ℕ → ℝ := fun i ↦
        (Nat.choose m i : ℝ) * (-1 : ℝ) ^ i / fallingProd (((m + 1) + i : ℕ) : ℝ) m
      have h_lhs :
          ((b - a) / 4) ^ m *
              ∑ i ∈ Finset.range (m + 1),
                (Nat.choose m i : ℝ) *
                  (((-1 : ℝ) ^ i * (((m + 1 : ℕ) : ℝ) + 2 * (i : ℝ) - (m : ℝ))) /
                    fallingProd (((m + 1) + i : ℕ) : ℝ) m) *
                  c_prev ((m + 1) + 2 * i - m) =
            ((b - a) / 4) ^ (m + 1) *
              ((∑ i ∈ Finset.range (m + 1), w i * c_next (2 * i)) -
                ∑ i ∈ Finset.range (m + 1), w i * c_next (2 * i + 2)) := by
        have h_term : ∀ i ∈ Finset.range (m + 1),
            (Nat.choose m i : ℝ) *
              (((-1 : ℝ) ^ i * (((m + 1 : ℕ) : ℝ) + 2 * (i : ℝ) - (m : ℝ))) /
                fallingProd (((m + 1) + i : ℕ) : ℝ) m) *
              c_prev ((m + 1) + 2 * i - m) =
            ((b - a) / 4) * (w i * (c_next (2 * i) - c_next (2 * i + 2))) := by
          intro i _
          have hidx0 : (m + 1) + 2 * i - m = 2 * i + 1 := by omega
          have hrec := intervalChebyshevCoeff_eq_sub_of_ftc hab
            (hftc m (by omega)) (hint_ab m (by omega)) (hint m (by omega))
            (by omega : 1 ≤ (m + 1) + 2 * i - m)
          dsimp only [c_prev, c_next, w]
          rw [hrec, hidx0]
          simp only [Nat.add_sub_cancel]
          have hne : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnum : ((m + 1 : ℕ) : ℝ) + 2 * (i : ℝ) - (m : ℝ) = ((2 * i + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hnum]
          field_simp [hne]
        rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, ← mul_assoc, ← pow_succ,
          ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
      rw [h_lhs]
      congr 1
      rw [Finset.sum_range_succ' (fun i ↦ w i * c_next (2 * i)) m,
        Finset.sum_range_succ (fun i ↦ w i * c_next (2 * i + 2)) m,
        Finset.sum_range_succ' (fun i ↦
          if i = 0 ∧ m + 1 = m + 1 then (1 / (Nat.factorial (m + 1) : ℝ)) * c_next 0
          else (Nat.choose (m + 1) i : ℝ) *
            (((-1 : ℝ) ^ i * (((m + 1 : ℕ) : ℝ) + 2 * (i : ℝ) - ((m + 1 : ℕ) : ℝ))) /
              fallingProd (((m + 1) + i : ℕ) : ℝ) (m + 1)) *
            c_next ((m + 1) + 2 * i - (m + 1))) (m + 1),
        Finset.sum_range_succ (fun i ↦
          if i + 1 = 0 ∧ m + 1 = m + 1 then (1 / (Nat.factorial (m + 1) : ℝ)) * c_next 0
          else (Nat.choose (m + 1) (i + 1) : ℝ) *
            (((-1 : ℝ) ^ (i + 1) *
              (((m + 1 : ℕ) : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) /
              fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1)) *
            c_next ((m + 1) + 2 * (i + 1) - (m + 1))) m]
      simp only [↓reduceIte, and_self, false_and, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have h_zero : w 0 * c_next (2 * 0) = (1 / (Nat.factorial (m + 1) : ℝ)) * c_next 0 := by
        dsimp only [w]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.add_zero,
          MulZeroClass.mul_zero, fallingProd_eq_factorial]
      have h_top : -(w m * c_next (2 * m + 2)) =
          (Nat.choose (m + 1) (m + 1) : ℝ) *
            (((-1 : ℝ) ^ (m + 1) *
              (((m + 1 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) /
              fallingProd (((m + 1) + (m + 1) : ℕ) : ℝ) (m + 1)) *
            c_next ((m + 1) + 2 * (m + 1) - (m + 1)) := by
        have hidx : 2 * m + 2 = (m + 1) + 2 * (m + 1) - (m + 1) := by omega
        rw [← hidx]
        have hfp : fallingProd (((m + 1) + (m + 1) : ℕ) : ℝ) (m + 1) =
            (((m + 1) + (m + 1) : ℕ) : ℝ) * fallingProd (((m + 1) + m : ℕ) : ℝ) m := by
          have hc : (((m + 1) + (m + 1) : ℕ) : ℝ) = (((m + 1) + m : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hc, fallingProd_succ_left]
        dsimp only [w]
        rw [hfp]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_succ]
        have hne : (((m + 1) + (m + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnum : ((m + 1 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) =
            (((m + 1) + (m + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [hnum]
        field_simp [hne]
      have h_mid :
          (∑ i ∈ Finset.range m, w (i + 1) * c_next (2 * (i + 1))) -
            ∑ i ∈ Finset.range m, w i * c_next (2 * i + 2) =
          ∑ i ∈ Finset.range m, (Nat.choose (m + 1) (i + 1) : ℝ) *
            (((-1 : ℝ) ^ (i + 1) *
              (((m + 1 : ℕ) : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) /
              fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1)) *
            c_next ((m + 1) + 2 * (i + 1) - (m + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hce1 : c_next (2 * (i + 1)) = c_next (2 * i + 2) := congr_arg c_next (by omega)
        have hce2 : c_next (2 * i + 2) = c_next ((m + 1) + 2 * (i + 1) - (m + 1)) :=
          congr_arg c_next (by omega)
        rw [hce1, hce2, ← sub_mul]
        congr 1
        dsimp only [w]
        have hfp1 : fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1) =
            fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) m *
              ((((m + 1) + (i + 1) : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
          fallingProd_succ_right _ m
        have hfp2 : fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1) =
            ((((m + 1) + (i + 1) : ℕ) : ℝ)) * fallingProd (((m + 1) + i : ℕ) : ℝ) m := by
          have hc : (((m + 1) + (i + 1) : ℕ) : ℝ) = (((m + 1) + i : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hc, fallingProd_succ_left]
        have hpos1 : 0 < fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) m := by
          refine fallingProd_pos ?_
          push_cast; linarith
        have hpos2 : 0 < fallingProd (((m + 1) + i : ℕ) : ℝ) m := by
          refine fallingProd_pos ?_
          push_cast; linarith
        have hpos3 : 0 < fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1) := by
          refine fallingProd_pos ?_
          push_cast; linarith
        have hbinom1 : (Nat.choose (m + 1) (i + 1) : ℝ) =
            (Nat.choose m (i + 1) : ℝ) + (Nat.choose m i : ℝ) := by
          rw [Nat.choose_succ_succ m i, Nat.cast_add]; ring
        have hbinom2 : ((i + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m i : ℝ) := by
          exact_mod_cast add_one_mul_choose_eq m i
        have hq1 : (fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) m)⁻¹ =
            ((((m + 1) + (i + 1) : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) /
              fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1) := by
          rw [hfp1]; field_simp [hpos1.ne', hpos3.ne']
        have hq2 : (fallingProd (((m + 1) + i : ℕ) : ℝ) m)⁻¹ =
            ((((m + 1) + (i + 1) : ℕ) : ℝ)) /
              fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1) := by
          rw [hfp2]; field_simp [hpos2.ne', hpos3.ne']
        calc (Nat.choose m (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) /
                fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) m -
              (Nat.choose m i : ℝ) * (-1 : ℝ) ^ i /
                fallingProd (((m + 1) + i : ℕ) : ℝ) m
            = (-1 : ℝ) ^ (i + 1) *
                ((Nat.choose m (i + 1) : ℝ) *
                    (fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) m)⁻¹ +
                  (Nat.choose m i : ℝ) *
                    (fallingProd (((m + 1) + i : ℕ) : ℝ) m)⁻¹) := by
              rw [pow_succ]; ring
          _ = (-1 : ℝ) ^ (i + 1) *
                (((Nat.choose m (i + 1) : ℝ) + (Nat.choose m i : ℝ)) *
                    (((m + 1) + (i + 1) : ℕ) : ℝ) -
                  ((m + 1 : ℕ) : ℝ) * (Nat.choose m (i + 1) : ℝ)) /
                  fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1) := by
              rw [hq1, hq2]; ring
          _ = (Nat.choose (m + 1) (i + 1) : ℝ) *
                (((-1 : ℝ) ^ (i + 1) *
                  (((m + 1 : ℕ) : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) /
                  fallingProd (((m + 1) + (i + 1) : ℕ) : ℝ) (m + 1)) := by
              have hchoose_symm : ((m + 1 : ℕ) : ℝ) * (Nat.choose m (i + 1) : ℝ) =
                  (((m + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) *
                    (Nat.choose (m + 1) (i + 1) : ℝ) := by
                calc ((m + 1 : ℕ) : ℝ) * (Nat.choose m (i + 1) : ℝ)
                    = ((m + 1 : ℕ) : ℝ) *
                        ((Nat.choose (m + 1) (i + 1) : ℝ) - (Nat.choose m i : ℝ)) := by
                      rw [hbinom1]; ring
                  _ = ((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ) -
                        ((i + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ) := by
                      rw [mul_sub, ← hbinom2]
                  _ = (((m + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) *
                        (Nat.choose (m + 1) (i + 1) : ℝ) := by
                      ring
              rw [← hbinom1, hchoose_symm]
              push_cast; ring
      linarith
  · rw [thm_c_jformula_of_ge hab h0 hftc hint_ab hint hp1 hpk hgt]
    refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hne : ¬(i = 0 ∧ j = p) := fun h ↦ absurd h.2 hgt.ne'
    simp [hne]

/-- **Theorem 3.2 (`\label{thm:decayc_jinV_k}`)**: if $f, f', \dots, f^{(k-1)}$ are absolutely
continuous on $[a, b]$ and $f^{(k)}$ is of bounded variation on $[a, b]$ with
$V_k = \mathrm{Var}_{[a, b]}(f^{(k)}) < \infty$, then
1. $|c_j(a, b; f^{(k)})| \le \frac{2 V_k}{j \pi}$ for every $j \ge 1$, and
2. when $k \ge 1$ and $j \ge k + 1$,
   $|c_j(a, b; f)| \le \frac{2 V_k}{\pi}\left(\frac{b - a}{4}\right)^k \sum_{i = 0}^{k}
   \binom{k}{i}\frac{1}{(j + i)(j + i - 1)\cdots(j + i - k)}$. -/
theorem thm_decayc_jinV_k {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k : ℕ}
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b)) :
    (∀ {j : ℕ}, 1 ≤ j →
      |intervalChebyshevCoeff a b (derivIter k) j| ≤
        2 * (eVariationOn (derivIter k) (Set.Icc a b)).toReal / ((j : ℝ) * Real.pi)) ∧
    (1 ≤ k → ∀ {j : ℕ}, k + 1 ≤ j →
      |intervalChebyshevCoeff a b f j| ≤
        xiangDecayBound a b (eVariationOn (derivIter k) (Set.Icc a b)).toReal k j) := by
  refine ⟨fun hj ↦ abs_intervalChebyshevCoeff_le_of_boundedVariationOn hab hbv hj, ?_⟩
  intro hk1 j hj
  rw [thm_c_jformula_of_ge hab h0 hftc hint_ab hint hk1 le_rfl hj]
  have hba_pos : 0 < (b - a) / 4 := div_pos (sub_pos.mpr hab) (by norm_num)
  rw [abs_mul, abs_pow, abs_of_pos hba_pos]
  calc ((b - a) / 4) ^ k *
        |∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (k : ℝ))) /
            fallingProd ((j + i : ℕ) : ℝ) k) *
            intervalChebyshevCoeff a b (derivIter k) (j + 2 * i - k)|
      ≤ ((b - a) / 4) ^ k *
          ∑ i ∈ Finset.range (k + 1),
            |(Nat.choose k i : ℝ) * (((-1 : ℝ) ^ i * ((j : ℝ) + 2 * (i : ℝ) - (k : ℝ))) /
              fallingProd ((j + i : ℕ) : ℝ) k) *
              intervalChebyshevCoeff a b (derivIter k) (j + 2 * i - k)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((b - a) / 4) ^ k *
          ∑ i ∈ Finset.range (k + 1),
            ((2 * (eVariationOn (derivIter k) (Set.Icc a b)).toReal / Real.pi) *
              ((Nat.choose k i : ℝ) / fallingProd ((j + i : ℕ) : ℝ) k)) := by
        gcongr with i hi
        have hidx_ge : 1 ≤ j + 2 * i - k := by omega
        have hc_bd := abs_intervalChebyshevCoeff_le_of_boundedVariationOn hab hbv hidx_ge
        have hnum_pos : (0 : ℝ) < (j : ℝ) + 2 * (i : ℝ) - (k : ℝ) := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          push_cast at this; linarith
        have hfp_pos : 0 < fallingProd ((j + i : ℕ) : ℝ) k := by
          refine fallingProd_pos ?_
          have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          push_cast at this ⊢; linarith
        have hcast : ((j + 2 * i - k : ℕ) : ℝ) = (j : ℝ) + 2 * (i : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ j + 2 * i)]; push_cast; ring
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Nat.abs_cast, abs_of_pos hnum_pos, abs_of_pos hfp_pos]
        calc (Nat.choose k i : ℝ) * (((j : ℝ) + 2 * (i : ℝ) - (k : ℝ)) /
                fallingProd ((j + i : ℕ) : ℝ) k) *
              |intervalChebyshevCoeff a b (derivIter k) (j + 2 * i - k)|
            ≤ (Nat.choose k i : ℝ) * (((j : ℝ) + 2 * (i : ℝ) - (k : ℝ)) /
                fallingProd ((j + i : ℕ) : ℝ) k) *
              (2 * (eVariationOn (derivIter k) (Set.Icc a b)).toReal /
                (((j + 2 * i - k : ℕ) : ℝ) * Real.pi)) := by
              gcongr
          _ = (2 * (eVariationOn (derivIter k) (Set.Icc a b)).toReal / Real.pi) *
                ((Nat.choose k i : ℝ) / fallingProd ((j + i : ℕ) : ℝ) k) := by
              rw [hcast]
              field_simp [hnum_pos.ne', hfp_pos.ne', Real.pi_ne_zero]
    _ = xiangDecayBound a b (eVariationOn (derivIter k) (Set.Icc a b)).toReal k j := by
        rw [← Finset.mul_sum]
        unfold xiangDecayBound
        ring

end Papers.arxiv_2404_18723

end
