module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_4$", arXiv:2402.18931, https://arxiv.org/abs/2402.18931v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18931.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ of Appell's $F_4$:
Difference Equations, Difference-Differential Equations, and Euler--Gamma Integrals

Formal and analytic difference equations for $\mathcal{F}_4^{(1)}$, difference-differential
equations for $\mathcal{F}_4^{(2)}$, and terminating Euler--Gamma integral representations with
non-terminating divergence counterexamples from Dwivedi and Sahai (`arXiv:2402.18931v2`).

## Main declarations

* `Papers.arxiv_2402_18931.discreteTheta_neg_one_pow_ascPochhammer_mul`.
* `Papers.arxiv_2402_18931.seriesDiscreteTheta`, `Papers.arxiv_2402_18931.seriesDiscreteTheta_def`,
  `Papers.arxiv_2402_18931.seriesDiscreteTheta_apply`,
  `Papers.arxiv_2402_18931.coeff_seriesDiscreteTheta`.
* `Papers.arxiv_2402_18931.bivDiscreteEulerShift`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShift_def`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShift_apply`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShift_eq_discreteTheta`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShift_eq_seriesDiscreteTheta`,
  `Papers.arxiv_2402_18931.coeff_bivDiscreteEulerShift`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁Series_diffEq_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_diffEq_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_zero_zero_diffEq_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_zero_zero_diffEq_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diffEq_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diffEq_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diffEq_witness`.
* `Papers.arxiv_2402_18931.discreteAppellF4₂Series_diffEq_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_diffEq_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diffEq_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diffEq_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diffEq_witness`.
* `Papers.arxiv_2402_18931.integrableOn_discreteAppellF4₁_kernel_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_integral_fst`,
  `Papers.arxiv_2402_18931.integrableOn_discreteAppellF4₁_kernel_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_integral_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_integral_witness`,
  `Papers.arxiv_2402_18931.not_summable_integral_kernel_at_half`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 2 (`lines 207–210`, Eq. `(209)`):
    `discreteTheta_neg_one_pow_ascPochhammer_mul`.
  - Section 2 (`lines 211–232`, Eqs. `(2.15)` and `(2.16)`):
    `discreteAppellF4₁Series_diffEq_fst`, `discreteAppellF4₁Series_diffEq_snd`,
    `discreteAppellF4₁_diffEq_fst`, `discreteAppellF4₁_diffEq_snd` (with `(0, 0)` classical
    Appell PDE specializations `discreteAppellF4₁Series_zero_zero_diffEq_fst`,
    `discreteAppellF4₁Series_zero_zero_diffEq_snd`).
  - Section 2 (`lines 309–326`, Eqs. `(2.18)` and `(2.20)`):
    `integrableOn_discreteAppellF4₁_kernel_fst`, `discreteAppellF4₁_eq_integral_fst`,
    `integrableOn_discreteAppellF4₁_kernel_snd`, `discreteAppellF4₁_eq_integral_snd`, and
    `not_summable_integral_kernel_at_half`.
  - Section 6 (`lines 651–656`): `discreteAppellF4₂Series_diffEq_fst`,
    `discreteAppellF4₂Series_diffEq_snd`, `discreteAppellF4₂_diffEq_fst`,
    `discreteAppellF4₂_diffEq_snd`.

## Formalization Notes

* Section 2 (`lines 309–321`, Eqs. `(2.18)` and `(2.20)`) of `arXiv:2402.18931v2` states the
  Euler--Gamma integral representations for general complex `a, b, t₁, t₂` and writes `k₁, k₂`
  on the left-hand side against a common `k` on the right-hand side. For convergence of the
  Gamma moment integrals and the Kampé de Fériet integrand series inside `(0, ∞)`, one needs
  `k₁ = k₂ = k ≠ 0`, `0 < a.re` (resp. `0 < b.re`), and terminating parameters
  (`t₁, t₂ ∈ ℕ` or `b ∈ -ℕ`, resp. `a ∈ -ℕ`). For non-terminating `t₁ = 1 / 2`, the integrand
  series diverges on `(10, ∞)` even for `(x, y) = (1 / 10, 0)` inside Horn's domain, witnessed
  at `u = 20` by `not_summable_integral_kernel_at_half`.
* Section 6 (`line 655`) writes `\Theta` without subscript in the second factor
  `(\frac{1}{k}\Theta + b)`, matching `\Theta_t` in the preceding factor.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset Polynomial
open scoped Nat Topology

/-! ### 1. Discrete Euler Eigen-Identity and Series Operators -/

/-- Eigen-identity for alternating rising Pochhammer symbols of step `n * k` under
`DiscreteDiff.discreteTheta`. -/
theorem discreteTheta_neg_one_pow_ascPochhammer_mul (n k : ℕ) (t : ℂ) :
    DiscreteDiff.discreteTheta
        (fun s ↦ (-1 : ℂ) ^ (n * k) * (ascPochhammer ℂ (n * k)).eval (-s)) t =
      (n * k : ℂ) * ((-1 : ℂ) ^ (n * k) * (ascPochhammer ℂ (n * k)).eval (-t)) := by
  rw [DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer]; push_cast; rfl

/-- Coefficientwise discrete Euler operator `t • (F t - F (t - 1))` on
`F : ℂ → MvPowerSeries σ ℂ`. -/
@[expose] def seriesDiscreteTheta {σ : Type*} (F : ℂ → MvPowerSeries σ ℂ) (t : ℂ) :
    MvPowerSeries σ ℂ := t • (F t - F (t - 1))

/-- Definitional expansion of `Papers.arxiv_2402_18931.seriesDiscreteTheta`. -/
theorem seriesDiscreteTheta_def {σ : Type*} (F : ℂ → MvPowerSeries σ ℂ) :
    seriesDiscreteTheta F = fun t ↦ t • (F t - F (t - 1)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_18931.seriesDiscreteTheta`. -/
theorem seriesDiscreteTheta_apply {σ : Type*} (F : ℂ → MvPowerSeries σ ℂ) (t : ℂ) :
    seriesDiscreteTheta F t = t • (F t - F (t - 1)) := rfl

/-- Coefficient extraction for `Papers.arxiv_2402_18931.seriesDiscreteTheta`. -/
@[simp, grind =]
theorem coeff_seriesDiscreteTheta {σ : Type*} (F : ℂ → MvPowerSeries σ ℂ) (t : ℂ)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (seriesDiscreteTheta F t) =
      DiscreteDiff.discreteTheta (fun s ↦ MvPowerSeries.coeff d (F s)) t := by
  rw [seriesDiscreteTheta_apply, DiscreteDiff.discreteTheta_apply, map_smul, map_sub, smul_eq_mul]

/-- Combined shifted discrete Euler operator `(k₁⁻¹ Θ₁ + k₂⁻¹ Θ₂ + lam) G s₁ s₂` on
`G : ℂ → ℂ → M`. -/
@[expose] def bivDiscreteEulerShift {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → M) (s₁ s₂ : ℂ) : M :=
  (k₁ : ℂ)⁻¹ • (s₁ • (G s₁ s₂ - G (s₁ - 1) s₂)) +
    (k₂ : ℂ)⁻¹ • (s₂ • (G s₁ s₂ - G s₁ (s₂ - 1))) + lam • G s₁ s₂

/-- Definitional expansion of `Papers.arxiv_2402_18931.bivDiscreteEulerShift`. -/
theorem bivDiscreteEulerShift_def {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → M) :
    bivDiscreteEulerShift k₁ k₂ lam G = fun s₁ s₂ ↦
      (k₁ : ℂ)⁻¹ • (s₁ • (G s₁ s₂ - G (s₁ - 1) s₂)) +
        (k₂ : ℂ)⁻¹ • (s₂ • (G s₁ s₂ - G s₁ (s₂ - 1))) + lam • G s₁ s₂ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_18931.bivDiscreteEulerShift`. -/
theorem bivDiscreteEulerShift_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → M) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShift k₁ k₂ lam G s₁ s₂ =
      (k₁ : ℂ)⁻¹ • (s₁ • (G s₁ s₂ - G (s₁ - 1) s₂)) +
        (k₂ : ℂ)⁻¹ • (s₂ • (G s₁ s₂ - G s₁ (s₂ - 1))) + lam • G s₁ s₂ := rfl

/-- Expansion of `Papers.arxiv_2402_18931.bivDiscreteEulerShift` on `ℂ`-valued functions via
`DiscreteDiff.discreteTheta`. -/
theorem bivDiscreteEulerShift_eq_discreteTheta (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → ℂ)
    (s₁ s₂ : ℂ) : bivDiscreteEulerShift k₁ k₂ lam G s₁ s₂ =
      (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ G u s₂) s₁ +
        (k₂ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ G s₁ v) s₂ + lam * G s₁ s₂ := by
  rw [bivDiscreteEulerShift_apply, DiscreteDiff.discreteTheta_apply,
    DiscreteDiff.discreteTheta_apply]; simp only [smul_eq_mul]

/-- Expansion of `Papers.arxiv_2402_18931.bivDiscreteEulerShift` on `MvPowerSeries` families via
`Papers.arxiv_2402_18931.seriesDiscreteTheta`. -/
theorem bivDiscreteEulerShift_eq_seriesDiscreteTheta {σ : Type*}
    (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → MvPowerSeries σ ℂ) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShift k₁ k₂ lam G s₁ s₂ =
      (k₁ : ℂ)⁻¹ • seriesDiscreteTheta (fun u ↦ G u s₂) s₁ +
        (k₂ : ℂ)⁻¹ • seriesDiscreteTheta (fun v ↦ G s₁ v) s₂ + lam • G s₁ s₂ := by
  rw [bivDiscreteEulerShift_apply, seriesDiscreteTheta_apply, seriesDiscreteTheta_apply]

/-- Coefficient extraction for `Papers.arxiv_2402_18931.bivDiscreteEulerShift` on `MvPowerSeries`.
-/
@[simp, grind =]
theorem coeff_bivDiscreteEulerShift {σ : Type*}
    (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → MvPowerSeries σ ℂ) (s₁ s₂ : ℂ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (bivDiscreteEulerShift k₁ k₂ lam G s₁ s₂) =
      bivDiscreteEulerShift k₁ k₂ lam (fun u v ↦ MvPowerSeries.coeff d (G u v)) s₁ s₂ := by
  rw [bivDiscreteEulerShift_apply, bivDiscreteEulerShift_apply]
  simp only [map_add, map_sub, map_smul]

private lemma coeff_X_mul_fin2 (i : Fin 2) (G : MvPowerSeries (Fin 2) ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (MvPowerSeries.X i * G) =
      if nu i = 0 then 0 else MvPowerSeries.coeff (nu - Finsupp.single i 1) G := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases hi : nu i = 0
  · have hnot : ¬ Finsupp.single i 1 ≤ nu := fun hle ↦ by
      have h1 := hle i; simp only [Finsupp.single_eq_same, hi] at h1; omega
    simp [hi, hnot]
  · have hle : Finsupp.single i 1 ≤ nu := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hji]
    simp [hi, hle]

private lemma discreteTheta_eq_of_natCast_le (F P : ℂ → ℂ) {T : ℕ}
    (h : ∀ n ≤ T, F (n : ℂ) = P (n : ℂ)) :
    ∀ n ≤ T, DiscreteDiff.discreteTheta F (n : ℂ) = DiscreteDiff.discreteTheta P (n : ℂ) := by
  intro n hn; cases n with
  | zero => simp [DiscreteDiff.discreteTheta_apply]
  | succ m =>
    have h1 := h (m + 1) hn; have h0 := h m (Nat.le_of_succ_le hn)
    simp only [DiscreteDiff.discreteTheta_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show F ((m : ℂ) + 1) = P ((m : ℂ) + 1) by simpa using h1, h0]

private lemma bivDiscreteEulerShift_eq_of_natCast_le {F P : ℂ → ℂ → ℂ} {T₁ T₂ : ℕ}
    (k₁ k₂ : ℕ) (lam : ℂ) (h : ∀ n₁ ≤ T₁, ∀ n₂ ≤ T₂, F (n₁ : ℂ) (n₂ : ℂ) = P (n₁ : ℂ) (n₂ : ℂ)) :
    ∀ n₁ ≤ T₁, ∀ n₂ ≤ T₂, bivDiscreteEulerShift k₁ k₂ lam F (n₁ : ℂ) (n₂ : ℂ) =
      bivDiscreteEulerShift k₁ k₂ lam P (n₁ : ℂ) (n₂ : ℂ) := by
  intro n₁ hn₁ n₂ hn₂; simp only [bivDiscreteEulerShift_eq_discreteTheta]
  rw [discreteTheta_eq_of_natCast_le (fun u ↦ F u (n₂ : ℂ)) (fun u ↦ P u (n₂ : ℂ))
      (fun m hm ↦ h m hm n₂ hn₂) n₁ hn₁,
    discreteTheta_eq_of_natCast_le (fun v ↦ F (n₁ : ℂ) v) (fun v ↦ P (n₁ : ℂ) v)
      (fun m hm ↦ h n₁ hn₁ m hm) n₂ hn₂, h n₁ hn₁ n₂ hn₂]

private lemma bivDiscreteEulerShift_bivariateFinsetSum (k₁ k₂ M N : ℕ) (lam : ℂ)
    (C : ℂ → ℂ → ℕ → ℕ → ℂ) (x y s₁ s₂ : ℂ) :
    bivDiscreteEulerShift k₁ k₂ lam
        (fun u v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C u v m n * x ^ m * y ^ n) s₁ s₂ =
      ∑ m ∈ range M, ∑ n ∈ range N,
        bivDiscreteEulerShift k₁ k₂ lam (fun u v ↦ C u v m n) s₁ s₂ * x ^ m * y ^ n := by
  simp only [bivDiscreteEulerShift_eq_discreteTheta, discreteTheta_bivariateFinsetSum,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma bivDiscreteEulerShift_const_mul_F4₁Coeff (a b c₁ c₂ : ℂ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (m n : ℕ) (A lam s₁ s₂ : ℂ) :
    bivDiscreteEulerShift k₁ k₂ lam
        (fun u v ↦ A * discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n) s₁ s₂ =
      ((m : ℂ) + (n : ℂ) + lam) * (A * discreteAppellF4₁Coeff a b c₁ c₂ s₁ s₂ k₁ k₂ m n) := by
  have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
  have hk₂0 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂
  rw [bivDiscreteEulerShift_eq_discreteTheta]
  simp only [DiscreteDiff.discreteTheta_const_mul, discreteTheta_discreteAppellF4₁Coeff_fst,
    discreteTheta_discreteAppellF4₁Coeff_snd]
  field_simp [hk₁0, hk₂0]

private lemma bivDiscreteEulerShift_twice_F4₁Coeff (a b c₁ c₂ : ℂ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (m n : ℕ) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n)) s₁ s₂ =
      (a + m + n) * (b + m + n) * discreteAppellF4₁Coeff a b c₁ c₂ s₁ s₂ k₁ k₂ m n := by
  have h1 : bivDiscreteEulerShift k₁ k₂ b
      (fun u v ↦ discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n) = fun u v ↦
      ((m : ℂ) + (n : ℂ) + b) * discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n := by
    ext u v; simpa only [one_mul] using
      bivDiscreteEulerShift_const_mul_F4₁Coeff a b c₁ c₂ hk₁ hk₂ m n 1 b u v
  rw [h1, bivDiscreteEulerShift_const_mul_F4₁Coeff a b c₁ c₂ hk₁ hk₂ m n
    ((m : ℂ) + (n : ℂ) + b) a s₁ s₂]; ring

private lemma discreteTheta_const_mul_F4₂Coeff (a b c₁ c₂ : ℂ) {k : ℕ} (hk : k ≠ 0)
    (m n : ℕ) (A lam s : ℂ) :
    (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
        (fun u ↦ A * discreteAppellF4₂Coeff a b c₁ c₂ u k m n) s +
      lam * (A * discreteAppellF4₂Coeff a b c₁ c₂ s k m n) =
      ((m : ℂ) + (n : ℂ) + lam) * (A * discreteAppellF4₂Coeff a b c₁ c₂ s k m n) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [DiscreteDiff.discreteTheta_const_mul, discreteTheta_discreteAppellF4₂Coeff]
  field_simp [hk0]

private lemma discreteTheta_twice_F4₂Coeff (a b c₁ c₂ : ℂ) {k : ℕ} (hk : k ≠ 0)
    (m n : ℕ) (s : ℂ) :
    (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
        (fun v ↦ discreteAppellF4₂Coeff a b c₁ c₂ v k m n) u +
        b * discreteAppellF4₂Coeff a b c₁ c₂ u k m n) s +
      a * ((k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
          (fun v ↦ discreteAppellF4₂Coeff a b c₁ c₂ v k m n) s +
        b * discreteAppellF4₂Coeff a b c₁ c₂ s k m n) =
      (a + m + n) * (b + m + n) * discreteAppellF4₂Coeff a b c₁ c₂ s k m n := by
  have h1 : (fun u ↦ (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
        (fun v ↦ discreteAppellF4₂Coeff a b c₁ c₂ v k m n) u +
      b * discreteAppellF4₂Coeff a b c₁ c₂ u k m n) =
      fun u ↦ ((m : ℂ) + (n : ℂ) + b) * discreteAppellF4₂Coeff a b c₁ c₂ u k m n := by
    ext u; simpa only [one_mul] using discreteTheta_const_mul_F4₂Coeff a b c₁ c₂ hk m n 1 b u
  rw [h1, congrFun h1 s, discreteTheta_const_mul_F4₂Coeff a b c₁ c₂ hk m n
    ((m : ℂ) + (n : ℂ) + b) a s]; ring

/-! ### 2. Difference Equations for `F₄⁽¹⁾` -/

/-- Formal `MvPowerSeries (Fin 2) ℂ` difference equation in the first parameter `t₁` for
`discreteAppellF4₁Series` (`k₁, k₂ ≠ 0`, `∀ n, c₁ + n ≠ 0`). -/
theorem discreteAppellF4₁Series_diffEq_fst (a b c₁ c₂ t₁ t₂ : ℂ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    seriesDiscreteTheta (fun s₁ ↦
        (k₁ : ℂ)⁻¹ • seriesDiscreteTheta
          (fun u ↦ discreteAppellF4₁Series a b c₁ c₂ u t₂ k₁ k₂) s₁ +
        (c₁ - 1) • discreteAppellF4₁Series a b c₁ c₂ s₁ t₂ k₁ k₂) t₁ -
      ((k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁)) •
        (MvPowerSeries.X 0 * DiscreteDiff.backShift (k₁ : ℂ) (fun s₁ ↦
          bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b
            (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂)) s₁ t₂) t₁) = 0 := by
  have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
  ext nu; simp only [MvPowerSeries.coeff_zero, map_sub, MvPowerSeries.coeff_smul,
    coeff_seriesDiscreteTheta, coeff_X_mul_fin2, map_add, coeff_discreteAppellF4₁Series]
  have hinner : (fun s₁ ↦ (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta
      (fun u ↦ discreteAppellF4₁Coeff a b c₁ c₂ u t₂ k₁ k₂ (nu 0) (nu 1)) s₁ +
      (c₁ - 1) * discreteAppellF4₁Coeff a b c₁ c₂ s₁ t₂ k₁ k₂ (nu 0) (nu 1)) =
      fun s₁ ↦ ((nu 0 : ℂ) + c₁ - 1) *
        discreteAppellF4₁Coeff a b c₁ c₂ s₁ t₂ k₁ k₂ (nu 0) (nu 1) := by
    ext s₁; rw [discreteTheta_discreteAppellF4₁Coeff_fst]; field_simp [hk₁0]; ring
  rw [hinner, DiscreteDiff.discreteTheta_const_mul]; dsimp only
  rw [discreteTheta_discreteAppellF4₁Coeff_fst]
  cases hm : nu 0 with
  | zero => simp
  | succ p =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      DiscreteDiff.backShift_apply, coeff_bivDiscreteEulerShift, coeff_discreteAppellF4₁Series,
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero, hm, Nat.add_sub_cancel]
    rw [bivDiscreteEulerShift_twice_F4₁Coeff a b c₁ c₂ hk₁ hk₂ p (nu 1) (t₁ - k₁) t₂]
    have hstep := discreteAppellF4₁Coeff_succ_left a b c₂ t₁ t₂ k₁ k₂ p (nu 1) (hc₁ p)
    push_cast; linear_combination (k₁ : ℂ) * hstep

/-- Formal `MvPowerSeries (Fin 2) ℂ` difference equation in the second parameter `t₂` for
`discreteAppellF4₁Series` (`k₁, k₂ ≠ 0`, `∀ n, c₂ + n ≠ 0`). -/
theorem discreteAppellF4₁Series_diffEq_snd (a b c₁ c₂ t₁ t₂ : ℂ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    seriesDiscreteTheta (fun s₂ ↦
        (k₂ : ℂ)⁻¹ • seriesDiscreteTheta
          (fun v ↦ discreteAppellF4₁Series a b c₁ c₂ t₁ v k₁ k₂) s₂ +
        (c₂ - 1) • discreteAppellF4₁Series a b c₁ c₂ t₁ s₂ k₁ k₂) t₂ -
      ((k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂)) •
        (MvPowerSeries.X 1 * DiscreteDiff.backShift (k₂ : ℂ) (fun s₂ ↦
          bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b
            (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂)) t₁ s₂) t₂) = 0 := by
  have hk₂0 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂
  ext nu; simp only [MvPowerSeries.coeff_zero, map_sub, MvPowerSeries.coeff_smul,
    coeff_seriesDiscreteTheta, coeff_X_mul_fin2, map_add, coeff_discreteAppellF4₁Series]
  have hinner : (fun s₂ ↦ (k₂ : ℂ)⁻¹ * DiscreteDiff.discreteTheta
      (fun v ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ v k₁ k₂ (nu 0) (nu 1)) s₂ +
      (c₂ - 1) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ s₂ k₁ k₂ (nu 0) (nu 1)) =
      fun s₂ ↦ ((nu 1 : ℂ) + c₂ - 1) *
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ s₂ k₁ k₂ (nu 0) (nu 1) := by
    ext s₂; rw [discreteTheta_discreteAppellF4₁Coeff_snd]; field_simp [hk₂0]; ring
  rw [hinner, DiscreteDiff.discreteTheta_const_mul]; dsimp only
  rw [discreteTheta_discreteAppellF4₁Coeff_snd]
  cases hn : nu 1 with
  | zero => simp
  | succ q =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      DiscreteDiff.backShift_apply, coeff_bivDiscreteEulerShift, coeff_discreteAppellF4₁Series,
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero, hn, Nat.add_sub_cancel]
    rw [bivDiscreteEulerShift_twice_F4₁Coeff a b c₁ c₂ hk₁ hk₂ (nu 0) q t₁ (t₂ - k₂)]
    have hstep := discreteAppellF4₁Coeff_succ_right a b c₁ t₁ t₂ k₁ k₂ (nu 0) q (hc₂ q)
    push_cast; linear_combination (k₂ : ℂ) * hstep

private lemma coeff_coordEulerOp_sum_add (a : ℂ) (F : MvPowerSeries (Fin 2) ℂ)
    (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu
        (MvPowerSeries.coordEulerOp 0 F + MvPowerSeries.coordEulerOp 1 F + a • F) =
      (a + nu 0 + nu 1) * MvPowerSeries.coeff nu F := by
  simp only [map_add, MvPowerSeries.coeff_coordEulerOp, MvPowerSeries.coeff_smul]; ring

/-- Formal `(k₁, k₂) = (0, 0)` specialization: classical Appell `F₄` Euler PDE in the first
coordinate (`∀ n, c₁ + n ≠ 0`). -/
theorem discreteAppellF4₁Series_zero_zero_diffEq_fst (a b c₁ c₂ t₁ t₂ : ℂ)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    let F := discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ 0 0
    let opB := MvPowerSeries.coordEulerOp 0 F + MvPowerSeries.coordEulerOp 1 F + b • F
    MvPowerSeries.coordEulerOp 0 (MvPowerSeries.coordEulerOp 0 F + (c₁ - 1) • F) -
      MvPowerSeries.X 0 *
        (MvPowerSeries.coordEulerOp 0 opB + MvPowerSeries.coordEulerOp 1 opB + a • opB) = 0 := by
  intro F opB; ext nu; simp only [MvPowerSeries.coeff_zero, map_sub, coeff_X_mul_fin2]
  cases hm : nu 0 with
  | zero => simp [map_add, MvPowerSeries.coeff_coordEulerOp, hm]
  | succ p =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    dsimp only [opB]; rw [coeff_coordEulerOp_sum_add, coeff_coordEulerOp_sum_add]
    simp only [map_add, MvPowerSeries.coeff_coordEulerOp, MvPowerSeries.coeff_smul]
    dsimp only [F]; simp only [coeff_discreteAppellF4₁Series, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Nat.sub_zero, hm, Nat.add_sub_cancel]
    have hstep := discreteAppellF4₁Coeff_succ_left a b c₂ t₁ t₂ 0 0 p (nu 1) (hc₁ p)
    simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, Nat.cast_zero, sub_zero] at hstep
    push_cast; linear_combination hstep

/-- Formal `(k₁, k₂) = (0, 0)` specialization: classical Appell `F₄` Euler PDE in the second
coordinate (`∀ n, c₂ + n ≠ 0`). -/
theorem discreteAppellF4₁Series_zero_zero_diffEq_snd (a b c₁ c₂ t₁ t₂ : ℂ)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    let F := discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ 0 0
    let opB := MvPowerSeries.coordEulerOp 0 F + MvPowerSeries.coordEulerOp 1 F + b • F
    MvPowerSeries.coordEulerOp 1 (MvPowerSeries.coordEulerOp 1 F + (c₂ - 1) • F) -
      MvPowerSeries.X 1 *
        (MvPowerSeries.coordEulerOp 0 opB + MvPowerSeries.coordEulerOp 1 opB + a • opB) = 0 := by
  intro F opB; ext nu; simp only [MvPowerSeries.coeff_zero, map_sub, coeff_X_mul_fin2]
  cases hn : nu 1 with
  | zero => simp [map_add, MvPowerSeries.coeff_coordEulerOp, hn]
  | succ q =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    dsimp only [opB]; rw [coeff_coordEulerOp_sum_add, coeff_coordEulerOp_sum_add]
    simp only [map_add, MvPowerSeries.coeff_coordEulerOp, MvPowerSeries.coeff_smul]
    dsimp only [F]; simp only [coeff_discreteAppellF4₁Series, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Nat.sub_zero, hn, Nat.add_sub_cancel]
    have hstep := discreteAppellF4₁Coeff_succ_right a b c₁ t₁ t₂ 0 0 (nu 0) q (hc₂ q)
    simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, Nat.cast_zero, sub_zero] at hstep
    push_cast; linear_combination hstep

private lemma bivFinsetSum_lin_comb {M N : ℕ} (a₁ a₂ : ℂ) (A B C : ℕ → ℕ → ℂ) (x y : ℂ)
    (h : ∀ m n, a₁ * A m n + a₂ * B m n = C m n) :
    a₁ * ∑ m ∈ range M, ∑ n ∈ range N, A m n * x ^ m * y ^ n +
      a₂ * ∑ m ∈ range M, ∑ n ∈ range N, B m n * x ^ m * y ^ n =
      ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * y ^ n := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ ↦ by linear_combination x ^ m * y ^ n * h m n

private lemma bivFinsetSum_diff_shift_match {M₀ N₀ : ℕ}
    (L R : ℕ → ℕ → ℂ) (x y : ℂ) (h0 : ∀ n, L 0 n = 0) (htail : ∀ n, R M₀ n = 0)
    (hstep : ∀ p n, L (p + 1) n = R p n) :
    ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (N₀ + 1), L m n * x ^ m * y ^ n -
      ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (N₀ + 1), R m n * x ^ (m + 1) * y ^ n = 0 := by
  rw [Finset.sum_comm (s := range (M₀ + 1)) (t := range (N₀ + 1)),
    Finset.sum_comm (s := range (M₀ + 1)) (t := range (N₀ + 1)), ← sum_sub_distrib]
  refine sum_eq_zero fun n _ ↦ ?_
  rw [sum_range_succ', sum_range_succ, h0 n, zero_mul, zero_mul, add_zero,
    htail n, zero_mul, zero_mul, add_zero, ← sum_sub_distrib]
  exact sum_eq_zero fun p _ ↦ by rw [hstep p n]; ring

private lemma bivFinsetSum_mul_shift {M N : ℕ} (c : ℂ) (R : ℕ → ℕ → ℂ) (x y : ℂ) :
    c * x * ∑ m ∈ range M, ∑ n ∈ range N, R m n * x ^ m * y ^ n =
      ∑ m ∈ range M, ∑ n ∈ range N, (c * R m n) * x ^ (m + 1) * y ^ n := by
  rw [Finset.mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; exact sum_congr rfl fun n _ ↦ by rw [pow_succ']; ring

private lemma bivFinsetSum_F4₁_diffEq_fst (a b c₁ c₂ t₁ t₂ : ℂ)
    {k₁ k₂ M₀ N₀ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hvan : ∀ n, discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ (M₀ + 1) n = 0) (x y : ℂ) :
    let P : ℂ → ℂ → ℂ := fun u v ↦ ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (N₀ + 1),
      discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n * x ^ m * y ^ n
    DiscreteDiff.discreteTheta (fun s₁ ↦
        (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ P u t₂) s₁ +
        (c₁ - 1) * P s₁ t₂) t₁ -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
        DiscreteDiff.backShift (k₁ : ℂ) (fun s₁ ↦
          bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b P) s₁ t₂) t₁ = 0 := by
  intro P; have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
  have hinner : (fun s₁ ↦ (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ P u t₂) s₁ +
      (c₁ - 1) * P s₁ t₂) = fun s₁ ↦ ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (N₀ + 1),
        (((m : ℂ) + c₁ - 1) * discreteAppellF4₁Coeff a b c₁ c₂ s₁ t₂ k₁ k₂ m n) *
          x ^ m * y ^ n := by
    ext s₁; dsimp only [P]; rw [discreteTheta_bivariateFinsetSum]
    exact bivFinsetSum_lin_comb _ _ _ _ _ x y fun m n ↦ by
      rw [discreteTheta_discreteAppellF4₁Coeff_fst]; field_simp [hk₁0]; ring
  rw [hinner, discreteTheta_bivariateFinsetSum]
  have hlhs_coeff : ∀ m n : ℕ, DiscreteDiff.discreteTheta (fun s₁ ↦
      ((m : ℂ) + c₁ - 1) * discreteAppellF4₁Coeff a b c₁ c₂ s₁ t₂ k₁ k₂ m n) t₁ =
      (m * k₁ : ℂ) * ((m : ℂ) + c₁ - 1) *
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := fun m n ↦ by
    rw [DiscreteDiff.discreteTheta_const_mul]; dsimp only
    rw [discreteTheta_discreteAppellF4₁Coeff_fst]; ring
  have hrhs1 : bivDiscreteEulerShift k₁ k₂ b P = fun s₁ s₂ ↦
      ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (N₀ + 1),
        ((m : ℂ) + n + b) * discreteAppellF4₁Coeff a b c₁ c₂ s₁ s₂ k₁ k₂ m n *
          x ^ m * y ^ n := by
    ext s₁ s₂; dsimp only [P]; rw [bivDiscreteEulerShift_bivariateFinsetSum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    simpa only [one_mul] using (congrArg (· * x ^ m * y ^ n)
      (bivDiscreteEulerShift_const_mul_F4₁Coeff a b c₁ c₂ hk₁ hk₂ m n 1 b s₁ s₂))
  rw [hrhs1, DiscreteDiff.backShift_apply, bivDiscreteEulerShift_bivariateFinsetSum]
  have hrhs2 : ∀ m n : ℕ, bivDiscreteEulerShift k₁ k₂ a (fun u v ↦
      ((m : ℂ) + n + b) * discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n) (t₁ - k₁) t₂ =
      (a + m + n) * (b + m + n) *
        discreteAppellF4₁Coeff a b c₁ c₂ (t₁ - k₁) t₂ k₁ k₂ m n := fun m n ↦ by
    rw [bivDiscreteEulerShift_const_mul_F4₁Coeff a b c₁ c₂ hk₁ hk₂ m n
      ((m : ℂ) + n + b) a (t₁ - k₁) t₂]; ring
  simp_rw [hlhs_coeff, hrhs2]; rw [bivFinsetSum_mul_shift]
  refine bivFinsetSum_diff_shift_match
    (fun m n ↦ (m * k₁ : ℂ) * ((m : ℂ) + c₁ - 1) *
      discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n)
    (fun m n ↦ (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) *
      ((a + m + n) * (b + m + n) * discreteAppellF4₁Coeff a b c₁ c₂ (t₁ - k₁) t₂ k₁ k₂ m n))
    x y (fun n ↦ by simp) (fun n ↦ by
      have hstep := discreteAppellF4₁Coeff_succ_left a b c₂ t₁ t₂ k₁ k₂ M₀ n (hc₁ M₀)
      rw [hvan n, mul_zero] at hstep; linear_combination -(k₁ : ℂ) * hstep)
    (fun p n ↦ by
      have hstep := discreteAppellF4₁Coeff_succ_left a b c₂ t₁ t₂ k₁ k₂ p n (hc₁ p)
      push_cast; linear_combination (k₁ : ℂ) * hstep)

/-- Terminating analytic difference equation in the first parameter `t₁` for `discreteAppellF4₁`
(`k₁, k₂ ≠ 0`, `∀ n, c₁ + n ≠ 0`). -/
theorem discreteAppellF4₁_diffEq_fst (a b c₁ c₂ t₁ t₂ : ℂ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, k₁ ≤ T₁ ∧ t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    DiscreteDiff.discreteTheta (fun s₁ ↦
        (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta
          (fun u ↦ discreteAppellF4₁ a b c₁ c₂ u t₂ k₁ k₂ x y) s₁ +
        (c₁ - 1) * discreteAppellF4₁ a b c₁ c₂ s₁ t₂ k₁ k₂ x y) t₁ -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
        DiscreteDiff.backShift (k₁ : ℂ) (fun s₁ ↦
          bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b
            (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y)) s₁ t₂) t₁ = 0 := by
  rcases hterm with ⟨T₁, T₂, hk₁T₁, rfl, rfl⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · let F : ℂ → ℂ → ℂ := fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y
    let P : ℂ → ℂ → ℂ := fun u v ↦ ∑ m ∈ range (T₁ + 1), ∑ n ∈ range (T₂ + 1),
      discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n * x ^ m * y ^ n
    have hFP : ∀ n₁ ≤ T₁, ∀ n₂ ≤ T₂, F (n₁ : ℂ) (n₂ : ℂ) = P (n₁ : ℂ) (n₂ : ℂ) := fun _ _ _ _ ↦
      discreteAppellF4₁_eq_sum_of_support (fun _ _ h ↦ h.elim
        (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le a b c₁ c₂ _ hk₁ rfl (by omega))
        (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le a b c₁ c₂ _ hk₂ rfl (by omega)))
        x y
    have hL1 := discreteTheta_eq_of_natCast_le (fun u ↦ F u (T₂ : ℂ)) (fun u ↦ P u (T₂ : ℂ))
      fun m hm ↦ hFP m hm T₂ le_rfl
    have hL2 := discreteTheta_eq_of_natCast_le
      (fun s₁ ↦ (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ F u (T₂ : ℂ)) s₁ +
        (c₁ - 1) * F s₁ (T₂ : ℂ))
      (fun s₁ ↦ (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ P u (T₂ : ℂ)) s₁ +
        (c₁ - 1) * P s₁ (T₂ : ℂ)) (fun m hm ↦ by rw [hL1 m hm, hFP m hm T₂ le_rfl]) T₁ le_rfl
    have hR2 : DiscreteDiff.backShift (k₁ : ℂ) (fun s₁ ↦
        bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b F) s₁ (T₂ : ℂ)) (T₁ : ℂ) =
        DiscreteDiff.backShift (k₁ : ℂ) (fun s₁ ↦
          bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b P) s₁ (T₂ : ℂ))
          (T₁ : ℂ) := by
      rw [DiscreteDiff.backShift_apply, DiscreteDiff.backShift_apply, ← Nat.cast_sub hk₁T₁]
      exact bivDiscreteEulerShift_eq_of_natCast_le k₁ k₂ a
        (bivDiscreteEulerShift_eq_of_natCast_le k₁ k₂ b hFP) (T₁ - k₁) (Nat.sub_le T₁ k₁) T₂ le_rfl
    change DiscreteDiff.discreteTheta _ (T₁ : ℂ) -
        (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-(T₁ : ℂ)) * x *
          DiscreteDiff.backShift (k₁ : ℂ) (fun s₁ ↦
            bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b F) s₁ (T₂ : ℂ))
            (T₁ : ℂ) = 0
    rw [hL2, hR2]
    exact bivFinsetSum_F4₁_diffEq_fst a b c₁ c₂ (T₁ : ℂ) (T₂ : ℂ) hk₁ hk₂ hc₁
      (fun n ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le a b c₁ c₂ _ hk₁ rfl le_rfl) x y
  · simp_rw [show ∀ u v, discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y =
        ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
          discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n * x ^ m * y ^ n from
      fun u v ↦ discreteAppellF4₁_eq_sum_of_a_neg_natCast b c₁ c₂ u v ha x y]
    exact bivFinsetSum_F4₁_diffEq_fst a b c₁ c₂ t₁ t₂ hk₁ hk₂ hc₁
      (fun n ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast b c₁ c₂ t₁ t₂ ha (by omega)) x y
  · simp_rw [show ∀ u v, discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y =
        ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
          discreteAppellF4₁Coeff a b c₁ c₂ u v k₁ k₂ m n * x ^ m * y ^ n from
      fun u v ↦ discreteAppellF4₁_eq_sum_of_b_neg_natCast a c₁ c₂ u v hb x y]
    exact bivFinsetSum_F4₁_diffEq_fst a b c₁ c₂ t₁ t₂ hk₁ hk₂ hc₁
      (fun n ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast a c₁ c₂ t₁ t₂ hb (by omega)) x y

private lemma bivDiscreteEulerShift_swap {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k₁ k₂ : ℕ) (lam : ℂ) (G : ℂ → ℂ → M) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShift k₂ k₁ lam (fun v u ↦ G u v) s₂ s₁ =
      bivDiscreteEulerShift k₁ k₂ lam G s₁ s₂ := by
  simp only [bivDiscreteEulerShift_apply]; rw [add_comm ((k₂ : ℂ)⁻¹ • _)]

/-- Terminating analytic difference equation in the second parameter `t₂` for `discreteAppellF4₁`
(`k₁, k₂ ≠ 0`, `∀ n, c₂ + n ≠ 0`). -/
theorem discreteAppellF4₁_diffEq_snd (a b c₁ c₂ t₁ t₂ : ℂ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, k₂ ≤ T₂ ∧ t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    DiscreteDiff.discreteTheta (fun s₂ ↦
        (k₂ : ℂ)⁻¹ * DiscreteDiff.discreteTheta
          (fun v ↦ discreteAppellF4₁ a b c₁ c₂ t₁ v k₁ k₂ x y) s₂ +
        (c₂ - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ s₂ k₁ k₂ x y) t₂ -
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y *
        DiscreteDiff.backShift (k₂ : ℂ) (fun s₂ ↦
          bivDiscreteEulerShift k₁ k₂ a (bivDiscreteEulerShift k₁ k₂ b
            (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y)) t₁ s₂) t₂ = 0 := by
  have hterm' : (∃ T₂ T₁ : ℕ, k₂ ≤ T₂ ∧ t₂ = (T₂ : ℂ) ∧ t₁ = (T₁ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) := by
    rcases hterm with ⟨T₁, T₂, h2, ht1, ht2⟩ | h | h
    · exact Or.inl ⟨T₂, T₁, h2, ht2, ht1⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h := discreteAppellF4₁_diffEq_fst a b c₂ c₁ t₂ t₁ hk₂ hk₁ hc₂ hterm' y x
  simp only [discreteAppellF4₁_swap a b c₂ c₁] at h
  have hshift : (fun s₂ ↦ bivDiscreteEulerShift k₂ k₁ a
      (bivDiscreteEulerShift k₂ k₁ b (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ v u k₁ k₂ x y))
      s₂ t₁) = fun s₂ ↦ bivDiscreteEulerShift k₁ k₂ a
        (bivDiscreteEulerShift k₁ k₂ b (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y))
        t₁ s₂ := by
    ext s₂
    have hb : bivDiscreteEulerShift k₂ k₁ b
        (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ v u k₁ k₂ x y) =
        fun v u ↦ bivDiscreteEulerShift k₁ k₂ b
          (fun u' v' ↦ discreteAppellF4₁ a b c₁ c₂ u' v' k₁ k₂ x y) u v := by
      ext v u; exact bivDiscreteEulerShift_swap k₁ k₂ b _ u v
    rw [hb, bivDiscreteEulerShift_swap k₁ k₂ a _ t₁ s₂]
  rw [hshift] at h; exact h

private lemma three_add_nat_ne_zero (n : ℕ) : (3 : ℂ) + (n : ℂ) ≠ 0 := by
  intro hn
  have h := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Non-vacuity witness showing the hypotheses of `discreteAppellF4₁_diffEq_fst` are jointly
inhabited and `discreteAppellF4₁` is non-constant at `(1, 2, 3, 4, 1, 1, 1, 1, 1 / 5, 1 / 7)`. -/
theorem discreteAppellF4₁_diffEq_witness :
    DiscreteDiff.discreteTheta (fun s₁ ↦
        (1 : ℂ)⁻¹ * DiscreteDiff.discreteTheta
          (fun u ↦ discreteAppellF4₁ 1 2 3 4 u 1 1 1 (1 / 5) (1 / 7)) s₁ +
        (3 - 1) * discreteAppellF4₁ 1 2 3 4 s₁ 1 1 1 (1 / 5) (1 / 7)) 1 -
      (1 : ℂ) * (-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-1) * (1 / 5) *
        DiscreteDiff.backShift (1 : ℂ) (fun s₁ ↦
          bivDiscreteEulerShift 1 1 1 (bivDiscreteEulerShift 1 1 2
            (fun u v ↦ discreteAppellF4₁ 1 2 3 4 u v 1 1 (1 / 5) (1 / 7))) s₁ 1) 1 = 0 ∧
      discreteAppellF4₁ 1 2 3 4 1 1 1 1 (1 / 5) (1 / 7) ≠ 1 := by
  have heq := discreteAppellF4₁_diffEq_fst 1 2 3 4 1 1 (k₁ := 1) (k₂ := 1) (by decide) (by decide)
    three_add_nat_ne_zero (Or.inl ⟨1, 1, le_rfl, by norm_num, by norm_num⟩) (1 / 5) (1 / 7)
  simp only [Nat.cast_one] at heq; refine ⟨heq, ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 1) (T₂ := 1) 1 2 3 4 (by decide) (by decide)
    (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-! ### 3. Difference-Differential Equations for `F₄⁽²⁾` -/

/-- Formal `MvPowerSeries (Fin 2) ℂ` difference-differential equation in the first coordinate
for `discreteAppellF4₂Series` (`k ≠ 0`, `∀ n, c₁ + n ≠ 0`). -/
theorem discreteAppellF4₂Series_diffEq_fst (a b c₁ c₂ t : ℂ) {k : ℕ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    MvPowerSeries.coordEulerOp (0 : Fin 2)
        (MvPowerSeries.coordEulerOp (0 : Fin 2) (discreteAppellF4₂Series a b c₁ c₂ t k) +
          (c₁ - 1) • discreteAppellF4₂Series a b c₁ c₂ t k) -
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) • (MvPowerSeries.X 0 *
        DiscreteDiff.backShift (k : ℂ) (fun s ↦
          (k : ℂ)⁻¹ • seriesDiscreteTheta (fun u ↦ (k : ℂ)⁻¹ • seriesDiscreteTheta
              (fun v ↦ discreteAppellF4₂Series a b c₁ c₂ v k) u +
            b • discreteAppellF4₂Series a b c₁ c₂ u k) s +
          a • ((k : ℂ)⁻¹ • seriesDiscreteTheta
              (fun v ↦ discreteAppellF4₂Series a b c₁ c₂ v k) s +
            b • discreteAppellF4₂Series a b c₁ c₂ s k)) t) = 0 := by
  ext nu; simp only [MvPowerSeries.coeff_zero, map_sub, map_add, MvPowerSeries.coeff_coordEulerOp,
    MvPowerSeries.coeff_smul, coeff_X_mul_fin2]
  cases hm : nu 0 with
  | zero => simp [hm]
  | succ p =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      DiscreteDiff.backShift_apply, map_add, MvPowerSeries.coeff_smul, coeff_seriesDiscreteTheta,
      coeff_discreteAppellF4₂Series, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero, hm, Nat.add_sub_cancel]
    rw [discreteTheta_twice_F4₂Coeff a b c₁ c₂ hk p (nu 1) (t - k)]
    have hstep := discreteAppellF4₂Coeff_succ_left a b c₂ t k p (nu 1) (hc₁ p)
    push_cast; linear_combination hstep

/-- Formal `MvPowerSeries (Fin 2) ℂ` difference-differential equation in the second coordinate
for `discreteAppellF4₂Series` (`k ≠ 0`, `∀ n, c₂ + n ≠ 0`). -/
theorem discreteAppellF4₂Series_diffEq_snd (a b c₁ c₂ t : ℂ) {k : ℕ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    MvPowerSeries.coordEulerOp (1 : Fin 2)
        (MvPowerSeries.coordEulerOp (1 : Fin 2) (discreteAppellF4₂Series a b c₁ c₂ t k) +
          (c₂ - 1) • discreteAppellF4₂Series a b c₁ c₂ t k) -
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) • (MvPowerSeries.X 1 *
        DiscreteDiff.backShift (k : ℂ) (fun s ↦
          (k : ℂ)⁻¹ • seriesDiscreteTheta (fun u ↦ (k : ℂ)⁻¹ • seriesDiscreteTheta
              (fun v ↦ discreteAppellF4₂Series a b c₁ c₂ v k) u +
            b • discreteAppellF4₂Series a b c₁ c₂ u k) s +
          a • ((k : ℂ)⁻¹ • seriesDiscreteTheta
              (fun v ↦ discreteAppellF4₂Series a b c₁ c₂ v k) s +
            b • discreteAppellF4₂Series a b c₁ c₂ s k)) t) = 0 := by
  ext nu; simp only [MvPowerSeries.coeff_zero, map_sub, map_add, MvPowerSeries.coeff_coordEulerOp,
    MvPowerSeries.coeff_smul, coeff_X_mul_fin2]
  cases hn : nu 1 with
  | zero => simp [hn]
  | succ q =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      DiscreteDiff.backShift_apply, map_add, MvPowerSeries.coeff_smul, coeff_seriesDiscreteTheta,
      coeff_discreteAppellF4₂Series, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero, hn, Nat.add_sub_cancel]
    rw [discreteTheta_twice_F4₂Coeff a b c₁ c₂ hk (nu 0) q (t - k)]
    have hstep := discreteAppellF4₂Coeff_succ_right a b c₁ t k (nu 0) q (hc₂ q)
    push_cast; linear_combination hstep

private lemma bivFinsetSum_F4₂_diffEq_fst (a b c₁ c₂ t : ℂ)
    {k M₀ : ℕ} (hk : k ≠ 0) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hvan : ∀ n, discreteAppellF4₂Coeff a b c₁ c₂ t k (M₀ + 1) n = 0) (x y : ℂ) :
    let P : ℂ → ℂ → ℂ → ℂ := fun s u v ↦ ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (M₀ + 1),
      discreteAppellF4₂Coeff a b c₁ c₂ s k m n * u ^ m * v ^ n
    x * deriv (fun u ↦ u * deriv (fun v ↦ P t v y) u + (c₁ - 1) * P t u y) x -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x *
        DiscreteDiff.backShift (k : ℂ) (fun s ↦ (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦
            (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) u + b * P u x y) s +
          a * ((k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) s + b * P s x y))
          t = 0 := by
  intro P
  have hlhs_inner : (fun u ↦ u * deriv (fun v ↦ P t v y) u + (c₁ - 1) * P t u y) =
      fun u ↦ ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (M₀ + 1),
        (((m : ℂ) + c₁ - 1) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n) * u ^ m * y ^ n := by
    ext u; dsimp only [P]; rw [bivariateFinsetSum_mul_deriv_fst]
    rw [← one_mul (∑ m ∈ range (M₀ + 1), _)]
    exact bivFinsetSum_lin_comb 1 (c₁ - 1) _ _ _ u y fun m n ↦ by ring
  rw [hlhs_inner, bivariateFinsetSum_mul_deriv_fst]
  have hrhs1 : ∀ u, (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) u + b * P u x y =
      ∑ m ∈ range (M₀ + 1), ∑ n ∈ range (M₀ + 1),
        (((m : ℂ) + n + b) * discreteAppellF4₂Coeff a b c₁ c₂ u k m n) * x ^ m * y ^ n := by
    intro u; dsimp only [P]; rw [discreteTheta_bivariateFinsetSum]
    exact bivFinsetSum_lin_comb _ _ _ _ _ x y fun m n ↦ by
      simpa only [one_mul] using discreteTheta_const_mul_F4₂Coeff a b c₁ c₂ hk m n 1 b u
  rw [DiscreteDiff.backShift_apply]; simp_rw [hrhs1]; rw [discreteTheta_bivariateFinsetSum]
  rw [bivFinsetSum_lin_comb (k : ℂ)⁻¹ a _ _
    (fun m n ↦ (a + m + n) * (b + m + n) * discreteAppellF4₂Coeff a b c₁ c₂ (t - k) k m n)
    x y (fun m n ↦ by
      have hc := discreteTheta_const_mul_F4₂Coeff a b c₁ c₂ hk m n ((m : ℂ) + n + b) a (t - k)
      linear_combination hc), bivFinsetSum_mul_shift]
  refine bivFinsetSum_diff_shift_match
    (fun m n ↦ (m : ℂ) * (((m : ℂ) + c₁ - 1) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n))
    (fun m n ↦ (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) *
      ((a + m + n) * (b + m + n) * discreteAppellF4₂Coeff a b c₁ c₂ (t - k) k m n))
    x y (fun n ↦ by simp) (fun n ↦ by
      have hstep := discreteAppellF4₂Coeff_succ_left a b c₂ t k M₀ n (hc₁ M₀)
      rw [hvan n, mul_zero] at hstep; linear_combination -hstep)
    (fun p n ↦ by
      have hstep := discreteAppellF4₂Coeff_succ_left a b c₂ t k p n (hc₁ p)
      push_cast; linear_combination hstep)

/-- Terminating analytic difference-differential equation in the first coordinate `x` for
`discreteAppellF4₂` (`k ≠ 0`, `∀ n, c₁ + n ≠ 0`). -/
theorem discreteAppellF4₂_diffEq_fst (a b c₁ c₂ t : ℂ) {k : ℕ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, k ≤ T ∧ t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    x * deriv (fun u ↦ u * deriv (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t k v y) u +
        (c₁ - 1) * discreteAppellF4₂ a b c₁ c₂ t k u y) x -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x *
        DiscreteDiff.backShift (k : ℂ) (fun s ↦
          (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦
            (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
              (fun v ↦ discreteAppellF4₂ a b c₁ c₂ v k x y) u +
            b * discreteAppellF4₂ a b c₁ c₂ u k x y) s +
          a * ((k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
              (fun v ↦ discreteAppellF4₂ a b c₁ c₂ v k x y) s +
            b * discreteAppellF4₂ a b c₁ c₂ s k x y)) t = 0 := by
  rcases hterm with ⟨T, hkT, rfl⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · let F : ℂ → ℂ := fun s ↦ discreteAppellF4₂ a b c₁ c₂ s k x y
    let P : ℂ → ℂ → ℂ → ℂ := fun s u v ↦ ∑ m ∈ range (T + 1), ∑ n ∈ range (T + 1),
      discreteAppellF4₂Coeff a b c₁ c₂ s k m n * u ^ m * v ^ n
    have hFP_all : ∀ u v, discreteAppellF4₂ a b c₁ c₂ (T : ℂ) k u v = P (T : ℂ) u v := fun u v ↦
      discreteAppellF4₂_eq_sum_of_t_natCast a b c₁ c₂ hk rfl u v
    have hFP : ∀ n ≤ T, F (n : ℂ) = P (n : ℂ) x y := fun n _ ↦
      discreteAppellF4₂_eq_sum_of_support (fun _ _ _ ↦
        discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le a b c₁ c₂ hk rfl (by omega)) x y
    have hR1 := discreteTheta_eq_of_natCast_le F (fun v ↦ P v x y) hFP
    have hR2 : DiscreteDiff.backShift (k : ℂ) (fun s ↦
        (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦
          (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta F u + b * F u) s +
        a * ((k : ℂ)⁻¹ * DiscreteDiff.discreteTheta F s + b * F s)) (T : ℂ) =
        DiscreteDiff.backShift (k : ℂ) (fun s ↦
          (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦
            (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) u + b * P u x y) s +
          a * ((k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) s +
            b * P s x y)) (T : ℂ) := by
      rw [DiscreteDiff.backShift_apply, DiscreteDiff.backShift_apply, ← Nat.cast_sub hkT]
      have hmid : ∀ n ≤ T, (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta F (n : ℂ) + b * F (n : ℂ) =
          (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) (n : ℂ) +
            b * P (n : ℂ) x y := fun n hn ↦ by rw [hR1 n hn, hFP n hn]
      rw [discreteTheta_eq_of_natCast_le
          (fun u ↦ (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta F u + b * F u)
          (fun u ↦ (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ P v x y) u + b * P u x y)
          hmid (T - k) (Nat.sub_le T k), hR1 (T - k) (Nat.sub_le T k), hFP (T - k) (Nat.sub_le T k)]
    simp_rw [hFP_all]; rw [show (fun v ↦ discreteAppellF4₂ a b c₁ c₂ v k x y) = F from rfl, hR2]
    exact bivFinsetSum_F4₂_diffEq_fst a b c₁ c₂ (T : ℂ) hk hc₁
      (fun n ↦ discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le a b c₁ c₂ hk rfl (by omega)) x y
  · simp_rw [show ∀ s u v, discreteAppellF4₂ a b c₁ c₂ s k u v =
        ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
          discreteAppellF4₂Coeff a b c₁ c₂ s k m n * u ^ m * v ^ n from
      fun s u v ↦ discreteAppellF4₂_eq_sum_of_a_neg_natCast b c₁ c₂ s ha u v]
    exact bivFinsetSum_F4₂_diffEq_fst a b c₁ c₂ t hk hc₁
      (fun n ↦ discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast b c₁ c₂ t ha (by omega)) x y
  · simp_rw [show ∀ s u v, discreteAppellF4₂ a b c₁ c₂ s k u v =
        ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
          discreteAppellF4₂Coeff a b c₁ c₂ s k m n * u ^ m * v ^ n from
      fun s u v ↦ discreteAppellF4₂_eq_sum_of_b_neg_natCast a c₁ c₂ s hb u v]
    exact bivFinsetSum_F4₂_diffEq_fst a b c₁ c₂ t hk hc₁
      (fun n ↦ discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast a c₁ c₂ t hb (by omega)) x y

/-- Terminating analytic difference-differential equation in the second coordinate `y` for
`discreteAppellF4₂` (`k ≠ 0`, `∀ n, c₂ + n ≠ 0`). -/
theorem discreteAppellF4₂_diffEq_snd (a b c₁ c₂ t : ℂ) {k : ℕ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, k ≤ T ∧ t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    y * deriv (fun v ↦ v * deriv (fun w ↦ discreteAppellF4₂ a b c₁ c₂ t k x w) v +
        (c₂ - 1) * discreteAppellF4₂ a b c₁ c₂ t k x v) y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * y *
        DiscreteDiff.backShift (k : ℂ) (fun s ↦
          (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦
            (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
              (fun v ↦ discreteAppellF4₂ a b c₁ c₂ v k x y) u +
            b * discreteAppellF4₂ a b c₁ c₂ u k x y) s +
          a * ((k : ℂ)⁻¹ * DiscreteDiff.discreteTheta
              (fun v ↦ discreteAppellF4₂ a b c₁ c₂ v k x y) s +
            b * discreteAppellF4₂ a b c₁ c₂ s k x y)) t = 0 := by
  have h := discreteAppellF4₂_diffEq_fst a b c₂ c₁ t hk hc₂ hterm y x
  simp only [discreteAppellF4₂_swap a b c₂ c₁] at h; exact h

/-- Non-vacuity witness showing the hypotheses of `discreteAppellF4₂_diffEq_fst` are jointly
inhabited and `discreteAppellF4₂` is non-constant at `(1, 2, 3, 4, 1, 1, 1 / 5, 1 / 7)`. -/
theorem discreteAppellF4₂_diffEq_witness :
    (1 / 5 : ℂ) * deriv (fun u ↦
        u * deriv (fun v ↦ discreteAppellF4₂ 1 2 3 4 1 1 v (1 / 7)) u +
        (3 - 1) * discreteAppellF4₂ 1 2 3 4 1 1 u (1 / 7)) (1 / 5) -
      (-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-1) * (1 / 5) *
        DiscreteDiff.backShift (1 : ℂ) (fun s ↦
          (1 : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦
            (1 : ℂ)⁻¹ * DiscreteDiff.discreteTheta
              (fun v ↦ discreteAppellF4₂ 1 2 3 4 v 1 (1 / 5) (1 / 7)) u +
            2 * discreteAppellF4₂ 1 2 3 4 u 1 (1 / 5) (1 / 7)) s +
          1 * ((1 : ℂ)⁻¹ * DiscreteDiff.discreteTheta
              (fun v ↦ discreteAppellF4₂ 1 2 3 4 v 1 (1 / 5) (1 / 7)) s +
            2 * discreteAppellF4₂ 1 2 3 4 s 1 (1 / 5) (1 / 7))) 1 = 0 ∧
      discreteAppellF4₂ 1 2 3 4 1 1 (1 / 5) (1 / 7) ≠ 1 := by
  have heq := discreteAppellF4₂_diffEq_fst 1 2 3 4 1 (by decide) three_add_nat_ne_zero
    (Or.inl ⟨1, le_rfl, by norm_num⟩) (1 / 5) (1 / 7)
  simp only [Nat.cast_one] at heq; refine ⟨heq, ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_t_natCast (T := 1) 1 2 3 4 (by decide) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-! ### 4. Euler--Gamma Integral Representations and Divergence Counterexample -/

private lemma exists_finset_collapse_of_integral_hyps (b c₁ c₂ t₁ t₂ : ℂ) {k : ℕ} (hk : k ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (a x y : ℂ) :
    ∃ M N : ℕ,
      (∀ u : ℝ, ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
          kampeDeFeriet ![b] (fun i : Fin k ↦ (-t₁ + i) / k)
            (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
            ((-k : ℂ) ^ k * (u : ℂ) * x) ((-k : ℂ) ^ k * (u : ℂ) * y) =
        ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
          ∑ p ∈ range M, ∑ q ∈ range N,
            kampeDeFerietCoeff ![b] (fun i : Fin k ↦ (-t₁ + i) / k)
              (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂] p q *
              ((u : ℂ) * ((-k : ℂ) ^ k * x)) ^ p * ((u : ℂ) * ((-k : ℂ) ^ k * y)) ^ q) ∧
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k k x y =
        ∑ p ∈ range M, ∑ q ∈ range N,
          discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k k p q * x ^ p * y ^ q := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  suffices h : ∃ M N : ℕ,
      (∀ u v : ℂ, kampeDeFeriet ![b] (fun i : Fin k ↦ (-t₁ + i) / k)
          (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂] u v =
        ∑ p ∈ range M, ∑ q ∈ range N,
          kampeDeFerietCoeff ![b] (fun i : Fin k ↦ (-t₁ + i) / k)
            (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂] p q * u ^ p * v ^ q) ∧
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k k x y =
        ∑ p ∈ range M, ∑ q ∈ range N,
          discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k k p q * x ^ p * y ^ q by
    rcases h with ⟨M, N, hK, hF⟩; refine ⟨M, N, fun u ↦ ?_, hF⟩
    rw [hK]; congr 1; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rcases hterm with ⟨T₁, T₂, ht₁, ht₂⟩ | ⟨L, hb⟩
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hdiv_eq : ∀ T : ℕ, ∀ t : ℂ, t = (T : ℂ) →
        (-t + ((T % k : ℕ) : ℂ)) / (k : ℂ) = -((T / k : ℕ) : ℂ) := fun T t ht ↦ by
      have hdiv : (k : ℂ) * ((T / k : ℕ) : ℂ) + ((T % k : ℕ) : ℂ) = (T : ℂ) := by
        exact_mod_cast Nat.div_add_mod T k
      rw [ht]; field_simp [hk0]; linear_combination hdiv
    refine ⟨T₁ / k + 1, T₂ / k + 1, fun u v ↦
      kampeDeFeriet_eq_sum_of_b_c_neg_natCast ![b] ![] ![c₁] ![c₂]
        (i₀ := ⟨T₁ % k, Nat.mod_lt T₁ hkpos⟩) (j₀ := ⟨T₂ % k, Nat.mod_lt T₂ hkpos⟩)
        (M := T₁ / k) (N := T₂ / k) (hdiv_eq T₁ t₁ ht₁) (hdiv_eq T₂ t₂ ht₂) u v, ?_⟩
    refine discreteAppellF4₁_eq_sum_of_support (fun p q h ↦ h.elim
      (fun hp ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast a b c₁ c₂ t₂ ht₁ ?_)
      (fun hq ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast a b c₁ c₂ t₁ ht₂ ?_)) x y
    · have := Nat.mod_lt T₁ hkpos; have := Nat.div_add_mod T₁ k
      have := Nat.mul_le_mul_right k hp; nlinarith
    · have := Nat.mod_lt T₂ hkpos; have := Nat.div_add_mod T₂ k
      have := Nat.mul_le_mul_right k hq; nlinarith
  · exact ⟨L + 1, L + 1, fun u v ↦ kampeDeFeriet_eq_sum_of_a_neg_natCast (k₀ := 0) (L := L)
        (fun i : Fin k ↦ (-t₁ + i) / k) (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
        (by simpa using hb) u v,
      discreteAppellF4₁_eq_sum_of_b_neg_natCast a c₁ c₂ t₁ t₂ hb x y⟩

/-- Integrability of the first Euler--Gamma kernel for `discreteAppellF4₁` on `Set.Ioi (0 : ℝ)`
when `k ≠ 0`, `0 < a.re`, and parameters terminate via `t₁, t₂ : ℕ` or `b = -L`. -/
theorem integrableOn_discreteAppellF4₁_kernel_fst {a b : ℂ} (c₁ c₂ t₁ t₂ : ℂ) {k : ℕ}
    (hk : k ≠ 0) (ha : 0 < a.re)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦
      ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
        kampeDeFeriet ![b] (fun i : Fin k ↦ (-t₁ + i) / k)
          (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
          ((-k : ℂ) ^ k * (u : ℂ) * x) ((-k : ℂ) ^ k * (u : ℂ) * y)) (Set.Ioi 0) := by
  obtain ⟨M, N, hK, _⟩ := exists_finset_collapse_of_integral_hyps b c₁ c₂ t₁ t₂ hk hterm a x y
  rw [show (fun u : ℝ ↦ _) = _ from funext hK]
  exact Complex.integrableOn_exp_neg_mul_cpow_mul_finset_sum ha M N _ _ _

/-- Euler--Gamma integral representation of `discreteAppellF4₁` with `k₁ = k₂ = k ≠ 0`, `0 < a.re`,
and terminating parameters (`t₁, t₂ : ℕ` or `b = -L`). -/
theorem discreteAppellF4₁_eq_integral_fst {a b : ℂ} (c₁ c₂ t₁ t₂ : ℂ) {k : ℕ}
    (hk : k ≠ 0) (ha : 0 < a.re)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k k x y =
      (Complex.Gamma a)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
          kampeDeFeriet ![b] (fun i : Fin k ↦ (-t₁ + i) / k)
            (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
            ((-k : ℂ) ^ k * (u : ℂ) * x) ((-k : ℂ) ^ k * (u : ℂ) * y) := by
  obtain ⟨M, N, hK, hF⟩ := exists_finset_collapse_of_integral_hyps b c₁ c₂ t₁ t₂ hk hterm a x y
  simp_rw [hK]
  rw [Complex.integral_exp_neg_mul_cpow_mul_finset_sum ha M N, ← mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos ha), one_mul, hF]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  rw [discreteAppellF4₁Coeff_split, kampeDeFerietCoeff_def, kampeDeFerietCoeff_def]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_pow, ← pow_mul, div_eq_mul_inv]
  have hpow : (-k : ℂ) ^ (k * p) * (-k : ℂ) ^ (k * q) = (-k : ℂ) ^ ((p + q) * k) := by
    rw [← pow_add]; congr 1; ring
  rw [← hpow]; ring

/-- Integrability of the second Euler--Gamma kernel for `discreteAppellF4₁` on `Set.Ioi (0 : ℝ)`
when `k ≠ 0`, `0 < b.re`, and parameters terminate via `t₁, t₂ : ℕ` or `a = -L`. -/
theorem integrableOn_discreteAppellF4₁_kernel_snd (a : ℂ) {b : ℂ} (c₁ c₂ t₁ t₂ : ℂ) {k : ℕ}
    (hk : k ≠ 0) (hb : 0 < b.re)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)))
    (x y : ℂ) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦
      ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (b - 1) *
        kampeDeFeriet ![a] (fun i : Fin k ↦ (-t₁ + i) / k)
          (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
          ((-k : ℂ) ^ k * (u : ℂ) * x) ((-k : ℂ) ^ k * (u : ℂ) * y)) (Set.Ioi 0) :=
  integrableOn_discreteAppellF4₁_kernel_fst c₁ c₂ t₁ t₂ hk hb hterm x y

/-- Second Euler--Gamma integral representation of `discreteAppellF4₁` with `k₁ = k₂ = k ≠ 0`,
`0 < b.re`, and terminating parameters (`t₁, t₂ : ℕ` or `a = -L`). -/
theorem discreteAppellF4₁_eq_integral_snd (a : ℂ) {b : ℂ} (c₁ c₂ t₁ t₂ : ℂ) {k : ℕ}
    (hk : k ≠ 0) (hb : 0 < b.re)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)))
    (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k k x y =
      (Complex.Gamma b)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (b - 1) *
          kampeDeFeriet ![a] (fun i : Fin k ↦ (-t₁ + i) / k)
            (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
            ((-k : ℂ) ^ k * (u : ℂ) * x) ((-k : ℂ) ^ k * (u : ℂ) * y) := by
  rw [discreteAppellF4₁_symm]; exact discreteAppellF4₁_eq_integral_fst c₁ c₂ t₁ t₂ hk hb hterm x y

/-- Concrete non-vacuity evaluation witness for `discreteAppellF4₁_eq_integral_fst` at
`(a, b, c₁, c₂, t₁, t₂, k, x, y) = (1, -1, 1, 1, 1, 1, 1, 1 / 2, 1 / 3)`. -/
theorem discreteAppellF4₁_eq_integral_witness :
    (Complex.Gamma 1)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((1 : ℂ) - 1) *
          kampeDeFeriet ![(-1 : ℂ)] (fun i : Fin 1 ↦ (-(1 : ℂ) + i) / 1)
            (fun i : Fin 1 ↦ (-(1 : ℂ) + i) / 1) ![] ![1] ![1]
            ((-1 : ℂ) ^ 1 * (u : ℂ) * (1 / 2)) ((-1 : ℂ) ^ 1 * (u : ℂ) * (1 / 3)) =
      (1 / 6 : ℂ) := by
  have hint := discreteAppellF4₁_eq_integral_fst (a := 1) (b := -1) 1 1 1 1 (k := 1)
    (by decide) (by simp) (Or.inr ⟨1, by norm_num⟩) (1 / 2) (1 / 3)
  simp only [Nat.cast_one] at hint
  rw [← hint, discreteAppellF4₁_eq_sum_of_b_neg_natCast (L := 1) 1 1 1 1 1 (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

private lemma integral_kernel_half_term_norm_eq (p : ℕ) :
    ‖kampeDeFerietCoeff ![(1 : ℂ)] (fun i : Fin 1 ↦ (-(1 / 2 : ℂ) + i) / 1)
        (fun i : Fin 1 ↦ (-(0 : ℂ) + i) / 1) ![] ![1] ![1] p 0 *
        ((-1 : ℂ) ^ 1 * (20 : ℂ) * (1 / 10)) ^ p * ((-1 : ℂ) ^ 1 * (20 : ℂ) * 0) ^ 0‖ =
      (‖(ascPochhammer ℂ p).eval (-1 / 2 : ℂ)‖ / (p ! : ℝ)) * (2 : ℝ) ^ p := by
  have hp_ne : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have h1 : (ascPochhammer ℂ p).eval (1 : ℂ) = (p ! : ℂ) := ascPochhammer_eval_one (S := ℂ) p
  have hterm : kampeDeFerietCoeff ![(1 : ℂ)] (fun i : Fin 1 ↦ (-(1 / 2 : ℂ) + i) / 1)
      (fun i : Fin 1 ↦ (-(0 : ℂ) + i) / 1) ![] ![1] ![1] p 0 *
      ((-1 : ℂ) ^ 1 * (20 : ℂ) * (1 / 10)) ^ p * ((-1 : ℂ) ^ 1 * (20 : ℂ) * 0) ^ 0 =
      ((ascPochhammer ℂ p).eval (-1 / 2 : ℂ) / (p ! : ℂ)) * (-2 : ℂ) ^ p := by
    simp only [kampeDeFerietCoeff_def, add_zero, Fin.prod_univ_one, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Fin.val_zero, ascPochhammer_zero, eval_one, Nat.factorial_zero,
      Nat.cast_one, mul_one, one_mul, pow_zero, div_one, h1]
    rw [show -(1 / 2 : ℂ) + (0 : ℕ) = -1 / 2 by simp; ring,
      show (-1 : ℂ) ^ 1 * (20 : ℂ) * (1 / 10 : ℂ) = (-2 : ℂ) by norm_num]
    field_simp [hp_ne]
  rw [hterm, norm_mul, norm_div, Complex.norm_natCast, norm_pow]; congr 2; norm_num

/-- Erratum counterexample for the Euler--Gamma integral representation: at
`(a, b, c₁, c₂, t₁, t₂, k, x, y, u) = (1, 1, 1, 1, 1 / 2, 0, 1, 1 / 10, 0, 20)`
(inside Horn's domain), the Kampé de Fériet integrand series is not summable. -/
theorem not_summable_integral_kernel_at_half :
    ¬ Summable (fun pq : ℕ × ℕ ↦
      kampeDeFerietCoeff ![(1 : ℂ)] (fun i : Fin 1 ↦ (-(1 / 2 : ℂ) + i) / 1)
        (fun i : Fin 1 ↦ (-(0 : ℂ) + i) / 1) ![] ![1] ![1] pq.1 pq.2 *
        ((-1 : ℂ) ^ 1 * (20 : ℂ) * (1 / 10)) ^ pq.1 *
        ((-1 : ℂ) ^ 1 * (20 : ℂ) * 0) ^ pq.2) := by
  let T : ℕ → ℝ := fun p ↦
    ‖kampeDeFerietCoeff ![(1 : ℂ)] (fun i : Fin 1 ↦ (-(1 / 2 : ℂ) + i) / 1)
      (fun i : Fin 1 ↦ (-(0 : ℂ) + i) / 1) ![] ![1] ![1] p 0 *
      ((-1 : ℂ) ^ 1 * (20 : ℂ) * (1 / 10)) ^ p * ((-1 : ℂ) ^ 1 * (20 : ℂ) * 0) ^ 0‖
  have hne : (ascPochhammer ℂ 2).eval (-1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
    have hre := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re] at hre
    have h2 : (2 * j : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * j : ℝ) = 1)
    omega
  have hpos : 0 < T 2 := by
    dsimp only [T]; rw [integral_kernel_half_term_norm_eq]
    exact mul_pos (div_pos (norm_pos_iff.mpr hne) (by positivity)) (by positivity)
  have hstep : ∀ p ≥ 2, T p ≤ T (p + 1) := fun p hp ↦ by
    dsimp only [T]
    rw [integral_kernel_half_term_norm_eq p, integral_kernel_half_term_norm_eq (p + 1),
      ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      pow_succ]
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [show (-1 / 2 : ℂ) + (p : ℂ) = (((p : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hratio : 1 ≤ ((p : ℝ) - 1 / 2) * 2 / ((p : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hp_fac_pos : (0 : ℝ) < (p ! : ℝ) := Nat.cast_pos.mpr p.factorial_pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    calc (‖(ascPochhammer ℂ p).eval (-1 / 2 : ℂ)‖ / (p ! : ℝ)) * (2 : ℝ) ^ p
        ≤ (‖(ascPochhammer ℂ p).eval (-1 / 2 : ℂ)‖ / (p ! : ℝ)) * (2 : ℝ) ^ p *
            (((p : ℝ) - 1 / 2) * 2 / ((p : ℝ) + 1)) := le_mul_of_one_le_right (by positivity) hratio
      _ = ‖(ascPochhammer ℂ p).eval (-1 / 2 : ℂ)‖ * ((p : ℝ) - 1 / 2) /
            (((p : ℝ) + 1) * (p ! : ℝ)) * ((2 : ℝ) ^ p * 2) := by
          field_simp [hp_fac_pos.ne', hp1_pos.ne']
  have hge2 : ∀ m : ℕ, T 2 ≤ T (2 + m) := fun m ↦ by
    induction m with | zero => simp | succ m ih => exact ih.trans (hstep (2 + m) (by omega))
  intro hs
  have hs_row := hs.comp_injective (i := fun p : ℕ ↦ (p, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  have ht := hs_row.tendsto_atTop_zero.norm; rw [norm_zero] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht (gt_mem_nhds hpos))
  exact not_lt.mpr (hge2 N) (hN (2 + N) (by omega))

end Papers.arxiv_2402_18931
