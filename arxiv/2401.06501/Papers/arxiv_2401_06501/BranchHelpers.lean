module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.ConvergenceAndLimits

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Box-Polynomial Truncations and Analytic Power-Series Helpers

Shared polynomial-truncation identities (`b₁, b₂ ∈ -ℕ` and mixed cases, built on
`discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁`, `discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂`,
`discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁`, `discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂`) and
analytic power-series differentiation helpers on `‖x‖ + ‖y‖ < 1` for the discrete Appell
functions $\mathcal{F}_2^{(1)}$ and $\mathcal{F}_2^{(2)}$ (`arXiv:2401.06501v1`), proved under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Filter Polynomial

/-! ### Section 1: Box-Polynomial Truncations for `b₁, b₂ ∈ -ℕ` and Mixed Parameters -/

private lemma ascPochhammer_neg_natCast_eq_zero_of_lt {N k : ℕ} (hlt : N < k) :
    (ascPochhammer ℂ k).eval (-(N : ℂ)) = 0 := by
  rw [ascPochhammer_eval_eq_zero_iff]
  exact ⟨N, hlt, by simp⟩

/-- When `b₁ = -(M : ℂ)` and `M < p.1`, `discreteAppellF2₁Term` vanishes. -/
theorem discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) {p : ℕ × ℕ} (hm : M < p.1) :
    discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0 := by
  simp [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hm]

/-- When `b₂ = -(N : ℂ)` and `N < p.2`, `discreteAppellF2₁Term` vanishes. -/
theorem discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) {p : ℕ × ℕ} (hn : N < p.2) :
    discreteAppellF2₁Term a b₁ (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0 := by
  simp [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hn]

/-- When `b₁ = -(M : ℂ)` and `M < p.1`, `discreteAppellF2₂Term` vanishes. -/
theorem discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (x y : ℂ) {p : ℕ × ℕ} (hm : M < p.1) :
    discreteAppellF2₂Term a (-(M : ℂ)) b₂ c₁ c₂ t k x y p = 0 := by
  simp [discreteAppellF2₂Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hm]

/-- When `b₂ = -(N : ℂ)` and `N < p.2`, `discreteAppellF2₂Term` vanishes. -/
theorem discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (x y : ℂ) {p : ℕ × ℕ} (hn : N < p.2) :
    discreteAppellF2₂Term a b₁ (-(N : ℂ)) c₁ c₂ t k x y p = 0 := by
  simp [discreteAppellF2₂Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hn]

private lemma tsum_prod_eq_sum_box' {f : ℕ × ℕ → ℂ} (M N : ℕ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 → f p = 0) :
    (∑' p : ℕ × ℕ, f p) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1), f (m, n) := by
  rw [tsum_eq_sum (s := Finset.range (M + 1) ×ˢ Finset.range (N + 1)), Finset.sum_product]
  intro p hp
  apply hsupp
  simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hp
  by_cases h1 : M < p.1
  · exact Or.inl h1
  · exact Or.inr (Nat.lt_of_succ_le (hp (Nat.lt_succ_of_le (Nat.le_of_not_lt h1))))

/-- Finite-sum representation of `ℱ₂⁽¹⁾` over `range (M + 1) × range (N + 1)` from any box
support hypothesis `M < p.1 ∨ N < p.2 → term = 0`. -/
theorem discreteAppellF2₁_eq_sum_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ M N : ℕ) (x y : ℂ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
  rw [discreteAppellF2₁_def]
  exact tsum_prod_eq_sum_box' M N hsupp

/-- Finite-sum representation of `ℱ₂⁽²⁾` over `range (M + 1) × range (N + 1)` from any box
support hypothesis `M < p.1 ∨ N < p.2 → term = 0`. -/
theorem discreteAppellF2₂_eq_sum_of_box (a b₁ b₂ c₁ c₂ t : ℂ) (k M N : ℕ) (x y : ℂ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p = 0) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y (m, n) := by
  rw [discreteAppellF2₂_def]
  exact tsum_prod_eq_sum_box' M N hsupp

/-- Finite-sum representation of `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)` for arbitrary
complex `a, t₁, t₂, x, y` and arbitrary `k₁, k₂ : ℕ`. -/
theorem discreteAppellF2₁_eq_sum_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) :=
  discreteAppellF2₁_eq_sum_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ M N x y fun _ h ↦
    h.elim (fun hm ↦ discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm)
      (fun hn ↦ discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn)

/-- Finite-sum representation of `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_eq_sum_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (t₂ + 1),
        discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y (m, n) := by
  refine discreteAppellF2₁_eq_sum_of_box a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ M t₂ x y ?_
  rintro ⟨m, n⟩ (hm | hn)
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y hm
  · have hlt : t₂ < n * k₂ := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hk₂)
    simp [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk₂ hlt]

/-- Finite-sum representation of `ℱ₂⁽¹⁾` when `t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_eq_sum_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y (m, n) := by
  refine discreteAppellF2₁_eq_sum_of_box a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ t₁ N x y ?_
  rintro ⟨m, n⟩ (hm | hn)
  · have hlt : t₁ < m * k₁ := lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m hk₁)
    simp [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk₁ hlt]
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ a b₁ N c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y hn

/-- Finite-sum representation of `ℱ₂⁽²⁾` when `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)` for arbitrary
complex `a, t, x, y` and arbitrary `k : ℕ`. -/
theorem discreteAppellF2₂_eq_sum_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x y (m, n) :=
  discreteAppellF2₂_eq_sum_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k M N x y fun _ h ↦
    h.elim (fun hm ↦ discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm)
      (fun hn ↦ discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn)

/-! ### Section 2: Univariate Power-Series Calculus on Open Disks -/

private lemma mul_pow_le_of_lt {r r' : ℝ} (hr0 : 0 ≤ r) (hrr' : r < r') :
    ∃ C > 0, ∀ m : ℕ, (m : ℝ) * r ^ (m - 1) ≤ C * r' ^ m := by
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
  have hratio : r / r' < 1 := (div_lt_one hr'0).mpr hrr'
  have hratio0 : 0 ≤ r / r' := div_nonneg hr0 hr'0.le
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) * (r / r') ^ (m - 1)) atTop (nhds 0) := by
    by_cases hrz : r = 0
    · simp only [hrz, zero_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hm0 : m - 1 ≠ 0 := by omega
      simp [zero_pow hm0]
    · have hp : 0 < r / r' := div_pos (lt_of_le_of_ne hr0 (Ne.symm hrz)) hr'0
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * (r / r') ^ m) atTop (nhds 0) :=
        tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_nonneg hratio0])
      have h2 := h1.const_mul ((r / r')⁻¹)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_eq : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
      calc
        (r / r')⁻¹ * ((m : ℝ) * (r / r') ^ m) =
            (r / r')⁻¹ * ((m : ℝ) * (r / r') ^ (m - 1 + 1)) := by rw [← hm_eq]
        _ = (m : ℝ) * (r / r') ^ (m - 1) := by rw [pow_succ']; field_simp [hp.ne']
  obtain ⟨N, hN⟩ := (hlim.eventually (Metric.ball_mem_nhds 0 one_pos)).exists_forall_of_atTop
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) * (r / r') ^ (m - 1)
  let C₀ : ℝ := max 1 ((Finset.range (N + 1)).sup' hne f) + 1
  have hC₀ : 0 < C₀ := by
    have : (1 : ℝ) ≤ max 1 ((Finset.range (N + 1)).sup' hne f) := le_max_left _ _
    linarith
  let M : ℝ := max 1 (1 / r')
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀ * M, mul_pos hC₀ hM, fun m ↦ ?_⟩
  have hbd : f m ≤ C₀ := by
    by_cases hm : m < N + 1
    · have hle : f m ≤ (Finset.range (N + 1)).sup' hne f :=
        Finset.le_sup' f (Finset.mem_range.mpr hm)
      linarith [le_max_right (1 : ℝ) ((Finset.range (N + 1)).sup' hne f)]
    · have hlt := hN m (by omega)
      rw [Real.dist_eq, sub_zero, abs_lt] at hlt
      have h1 : (1 : ℝ) ≤ max 1 ((Finset.range (N + 1)).sup' hne f) := le_max_left _ _
      dsimp only [f]
      linarith
  have hrw : (m : ℝ) * r ^ (m - 1) = f m * r' ^ (m - 1) := by
    dsimp only [f]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr'0.ne')]
  have hrp : r' ^ (m - 1) ≤ M * r' ^ m := by
    by_cases hm : m = 0
    · subst hm; simp [M]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hm_eq : m = m - 1 + 1 := (Nat.sub_add_cancel hm1).symm
      have hpow : r' ^ (m - 1) = (1 / r') * r' ^ m := by
        calc
          r' ^ (m - 1) = (1 / r') * r' ^ (m - 1 + 1) := by
            rw [pow_succ']; field_simp [hr'0.ne']
          _ = (1 / r') * r' ^ m := by rw [← hm_eq]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr'0.le _)
  calc
    (m : ℝ) * r ^ (m - 1) = f m * r' ^ (m - 1) := hrw
    _ ≤ C₀ * r' ^ (m - 1) := mul_le_mul_of_nonneg_right hbd (pow_nonneg hr'0.le _)
    _ ≤ C₀ * (M * r' ^ m) := mul_le_mul_of_nonneg_left hrp hC₀.le
    _ = C₀ * M * r' ^ m := by ring

private lemma summable_tsum_pow_of_lt {c : ℕ → ℂ} {R r : ℝ}
    (hc : ∀ ρ ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * ρ ^ m))
    (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m) := by
  obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
  refine (hc r' ⟨hr'0, hr'R⟩).of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrr'.le m) (norm_nonneg _)

private lemma summable_mul_pow_sub_one_of_lt {c : ℕ → ℂ} {R r : ℝ}
    (hc : ∀ ρ ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * ρ ^ m))
    (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun m : ℕ ↦ (m : ℝ) * ‖c m‖ * r ^ (m - 1)) := by
  obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
  obtain ⟨C, _, hC⟩ := mul_pow_le_of_lt hr0 hrr'
  refine ((hc r' ⟨hr'0, hr'R⟩).mul_left C).of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
  calc
    (m : ℝ) * ‖c m‖ * r ^ (m - 1) = ‖c m‖ * ((m : ℝ) * r ^ (m - 1)) := by ring
    _ ≤ ‖c m‖ * (C * r' ^ m) := mul_le_mul_of_nonneg_left (hC m) (norm_nonneg _)
    _ = C * (‖c m‖ * r' ^ m) := by ring

/-- Termwise complex derivative of a power series `u ↦ ∑' m, c m * u ^ m` on `Metric.ball 0 R`. -/
theorem hasDerivAt_tsum_pow (c : ℕ → ℂ) {R : ℝ} (_hR : 0 < R)
    (hc : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m))
    {x : ℂ} (hx : ‖x‖ < R) :
    HasDerivAt (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m)
      (∑' m : ℕ, (m : ℂ) * c m * x ^ (m - 1)) x := by
  have hx' : x ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hx
  let f : ℕ → ℂ → ℂ := fun N u ↦ ∑ m ∈ Finset.range N, c m * u ^ m
  let f' : ℕ → ℂ → ℂ := fun N u ↦ ∑ m ∈ Finset.range N, (m : ℂ) * c m * u ^ (m - 1)
  have hderiv : ∀ N : ℕ, ∀ u ∈ Metric.ball (0 : ℂ) R, HasDerivAt (f N) (f' N u) u := by
    intro N u _
    have hs : HasDerivAt (fun v ↦ ∑ m ∈ Finset.range N, c m * v ^ m)
        (∑ m ∈ Finset.range N, c m * ((m : ℂ) * u ^ (m - 1))) u := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      exact (hasDerivAt_pow m u).const_mul (c m)
    refine hs.congr_deriv ?_
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have htend : ∀ u ∈ Metric.ball (0 : ℂ) R,
      Tendsto (fun N ↦ f N u) atTop (nhds (∑' m : ℕ, c m * u ^ m)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hsum : Summable (fun m : ℕ ↦ c m * u ^ m) := by
      refine .of_norm ?_
      refine (summable_tsum_pow_of_lt hc (norm_nonneg u) hu).of_nonneg_of_le
        (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      simp [norm_pow]
    exact hsum.hasSum.tendsto_sum_nat
  have hunif : TendstoLocallyUniformlyOn f'
      (fun u ↦ ∑' m : ℕ, (m : ℂ) * c m * u ^ (m - 1)) atTop (Metric.ball (0 : ℂ) R) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨y, hyK, hy_max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      have hyR : ‖y‖ < R := by simpa [Metric.mem_ball] using hK_sub hyK
      have hsu : Summable (fun m : ℕ ↦ (m : ℝ) * ‖c m‖ * ‖y‖ ^ (m - 1)) :=
        summable_mul_pow_sub_one_of_lt hc (norm_nonneg y) hyR
      exact tendstoUniformlyOn_tsum_nat (s := K) hsu fun m u hu ↦ by
        have hle : ‖u‖ ≤ ‖y‖ := hy_max hu
        simp only [norm_mul, Complex.norm_natCast, norm_pow]
        have hm1 : ‖u‖ ^ (m - 1) ≤ ‖y‖ ^ (m - 1) :=
          pow_le_pow_left₀ (norm_nonneg u) hle _
        exact mul_le_mul_of_nonneg_left hm1 (by positivity)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact tendstoUniformlyOn_empty
  exact hasDerivAt_of_tendstoLocallyUniformlyOn Metric.isOpen_ball hunif
    (Filter.Eventually.of_forall hderiv) htend hx'

/-- Analyticity (`DifferentiableOn ℂ`) of a power series on `Metric.ball 0 R`. -/
theorem differentiableOn_tsum_pow (c : ℕ → ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) :
    DifferentiableOn ℂ (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m) (Metric.ball 0 R) :=
  fun _ hx ↦
    (hasDerivAt_tsum_pow c hR hc (by simpa [Metric.mem_ball] using hx)).differentiableAt
      |>.differentiableWithinAt

/-- `ContDiffAt ℂ ⊤` for a power series inside `Metric.ball 0 R`. -/
private lemma contDiffAt_tsum_pow (c : ℕ → ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m))
    {x : ℂ} (hx : ‖x‖ < R) :
    ContDiffAt ℂ ⊤ (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m) x :=
  ((differentiableOn_tsum_pow c hR hc).contDiffOn Metric.isOpen_ball).contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hx))

private lemma descFactorial_succ_succ (m k : ℕ) :
    (m + 1).descFactorial (k + 1) = (m + 1) * m.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Finset.prod_range_succ']
  simp [Nat.succ_sub_succ_eq_sub, mul_comm]

private lemma summable_descFactorial_mul_pow_sub_of_lt (k : ℕ) :
    ∀ {c : ℕ → ℂ} {R r : ℝ},
      (∀ ρ ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * ρ ^ m)) →
      0 ≤ r → r < R →
      Summable (fun m : ℕ ↦ (m.descFactorial k : ℝ) * ‖c m‖ * r ^ (m - k)) := by
  induction k with
  | zero =>
      intro c R r hc hr0 hrR
      simpa using summable_tsum_pow_of_lt hc hr0 hrR
  | succ k ih =>
      intro c R r hc hr0 hrR
      let c' : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * c (m + 1)
      have hc' : ∀ ρ ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c' m‖ * ρ ^ m) := by
        intro ρ ⟨hρ0, hρR⟩
        have hsub := summable_mul_pow_sub_one_of_lt hc hρ0.le hρR
        refine (hsub.comp_injective Nat.succ_injective).congr fun m ↦ ?_
        simp only [c', Function.comp_apply, Nat.succ_eq_add_one, norm_mul,
          Complex.norm_natCast, Nat.add_sub_cancel]
      have hshift := ih hc' hr0 hrR
      rw [← summable_nat_add_iff 1]
      refine hshift.congr fun m ↦ ?_
      simp only [c', norm_mul, Complex.norm_natCast, descFactorial_succ_succ, Nat.cast_mul,
        Nat.succ_sub_succ_eq_sub]
      ring

/-- Iterated `k`-th complex derivative of a power series `u ↦ ∑' m, c m * u ^ m` inside
`Metric.ball 0 R`. -/
theorem iteratedDeriv_tsum_pow (c : ℕ → ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m))
    (k : ℕ) :
    ∀ {x : ℂ}, ‖x‖ < R →
      iteratedDeriv k (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m) x =
        ∑' m : ℕ, (m.descFactorial k : ℂ) * c m * x ^ (m - k) := by
  induction k generalizing c with
  | zero =>
      intro x _
      simp
  | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ']
      let c' : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * c (m + 1)
      have hc' : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c' m‖ * r ^ m) := by
        intro r ⟨hr0, hrR⟩
        have hsub := summable_mul_pow_sub_one_of_lt hc hr0.le hrR
        refine (hsub.comp_injective Nat.succ_injective).congr fun m ↦ ?_
        simp only [c', Function.comp_apply, Nat.succ_eq_add_one, norm_mul,
          Complex.norm_natCast, Nat.add_sub_cancel]
      have hev : deriv (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m) =ᶠ[nhds x]
          (fun u : ℂ ↦ ∑' m : ℕ, c' m * u ^ m) := by
        have hx' : x ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hx
        filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with u hu
        rw [Metric.mem_ball, dist_zero_right] at hu
        rw [(hasDerivAt_tsum_pow c hR hc hu).deriv]
        have hsum : Summable (fun m : ℕ ↦ (m : ℂ) * c m * u ^ (m - 1)) := by
          refine .of_norm ?_
          refine (summable_mul_pow_sub_one_of_lt hc (norm_nonneg u) hu).of_nonneg_of_le
            (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
          simp [norm_pow]
        rw [hsum.tsum_eq_zero_add]
        simp [c', mul_assoc]
      rw [hev.iteratedDeriv_eq, ih c' hc' hx]
      have hsum_succ : Summable
          (fun m : ℕ ↦ (m.descFactorial (k + 1) : ℂ) * c m * x ^ (m - (k + 1))) := by
        refine .of_norm ?_
        refine (summable_descFactorial_mul_pow_sub_of_lt (k + 1) hc
          (norm_nonneg x) hx).of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
        simp [norm_pow]
      symm
      rw [hsum_succ.tsum_eq_zero_add]
      simp only [Nat.descFactorial_of_lt (Nat.zero_lt_succ k), Nat.cast_zero, zero_mul, zero_add]
      refine tsum_congr fun m ↦ ?_
      simp only [c', descFactorial_succ_succ, Nat.cast_mul, Nat.succ_sub_succ_eq_sub]
      ring

private lemma contDiffAt_cpow_slitPlane (z : ℂ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ z) x :=
  (DifferentiableOn.contDiffOn
    (fun _ hu ↦ ((hasDerivAt_id _).cpow_const hu).differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane).contDiffAt (Complex.isOpen_slitPlane.mem_nhds hx)

/-- Iterated `r`-th derivative of a complex power `u ^ z` multiplied by a convergent power series
on `Complex.slitPlane ∩ Metric.ball 0 R`. -/
theorem iteratedDeriv_cpow_mul_tsum_pow (c : ℕ → ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m))
    (z : ℂ) (r : ℕ) {x : ℂ} (hx_slit : x ∈ Complex.slitPlane) (hx : ‖x‖ < R) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ z * ∑' m : ℕ, c m * u ^ m) x =
      ∑' m : ℕ, c m * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ m) x := by
  have hcont_pow : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ z) x :=
    contDiffAt_cpow_slitPlane z hx_slit
  have hcont_ser : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m) x :=
    contDiffAt_tsum_pow c hR hc hx
  have hleib : iteratedDeriv r (fun u : ℂ ↦ u ^ z * ∑' m : ℕ, c m * u ^ m) x =
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) *
        iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
        iteratedDeriv (r - s) (fun u : ℂ ↦ ∑' m : ℕ, c m * u ^ m) x :=
    iteratedDeriv_mul (hcont_pow.of_le le_top) (hcont_ser.of_le le_top)
  rw [hleib]
  have hsum : ∀ s ∈ Finset.range (r + 1),
      Summable (fun m : ℕ ↦ (r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
        ((m.descFactorial (r - s) : ℂ) * c m * x ^ (m - (r - s)))) := by
    intro s _
    refine .mul_left _ ?_
    refine .of_norm ?_
    refine (summable_descFactorial_mul_pow_sub_of_lt (r - s) hc (norm_nonneg x) hx).of_nonneg_of_le
      (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
    simp [norm_pow]
  have hrhs_term : ∀ m : ℕ,
      c m * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ m) x =
        ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
          ((m.descFactorial (r - s) : ℂ) * c m * x ^ (m - (r - s))) := by
    intro m
    have hcont_m : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ m) x :=
      (contDiffAt_id.pow m).of_le le_top
    have hm_leib : iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ m) x =
        ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) *
          iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
          iteratedDeriv (r - s) (fun u : ℂ ↦ u ^ m) x :=
      iteratedDeriv_mul (hcont_pow.of_le le_top) (hcont_m.of_le le_top)
    rw [hm_leib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [iteratedDeriv_pow]
    ring
  simp_rw [iteratedDeriv_tsum_pow c hR hc _ hx, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  exact tsum_congr fun m ↦ (hrhs_term m).symm

/-! ### Section 3: Bivariate Analytic Power-Series Operators and Derivatives -/

private lemma summable_finset_sum_nat' {ι α : Type*} [NormedAddCommGroup α]
    (s : Finset ι) {f : ι → ℕ → α} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun d ↦ ∑ i ∈ s, f i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_tsum_snd_of_summable_prod {g : ℕ × ℕ → ℝ} (hg0 : ∀ p, 0 ≤ g p)
    (hg : Summable g) : Summable (fun m : ℕ ↦ ∑' n : ℕ, g (m, n)) := by
  refine summable_of_sum_range_le (c := ∑' p : ℕ × ℕ, g p)
    (fun m ↦ tsum_nonneg fun n ↦ hg0 (m, n)) (fun N ↦ ?_)
  have hcol : ∀ m : ℕ, Summable (fun n : ℕ ↦ g (m, n)) := fun m ↦
    hg.comp_injective fun a b h ↦ by simpa using h
  rw [← Summable.tsum_finsetSum (fun m _ ↦ hcol m)]
  refine (summable_finset_sum_nat' (Finset.range N) (fun m _ ↦ hcol m)).tsum_le_of_sum_le
    fun s ↦ ?_
  calc
    ∑ n ∈ s, ∑ m ∈ Finset.range N, g (m, n) =
        ∑ p ∈ Finset.range N ×ˢ s, g p := by
      rw [Finset.sum_product_right]
    _ ≤ ∑' p : ℕ × ℕ, g p := hg.sum_le_tsum _ fun p _ ↦ hg0 p

private lemma summable_finset_sum' {ι α : Type*} [NormedAddCommGroup α]
    (s : Finset ι) {f : ι → (ℕ × ℕ) → α} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma descFactorial_mul_pow_sub_le_of_pos (k : ℕ) :
    ∀ {r r' : ℝ}, 0 < r → r < r' →
      ∃ C > 0, ∀ m : ℕ, (m.descFactorial k : ℝ) * r ^ (m - k) ≤ C * r' ^ m := by
  induction k with
  | zero =>
      intro r r' hr_pos hrr'
      refine ⟨1, one_pos, fun m ↦ ?_⟩
      simpa using pow_le_pow_left₀ hr_pos.le hrr'.le m
  | succ k ih =>
      intro r r' hr_pos hrr'
      obtain ⟨r₁, hrr₁, hr₁r'⟩ := exists_between hrr'
      have hr₁_pos : 0 < r₁ := lt_trans hr_pos hrr₁
      obtain ⟨C₂, hC₂, hle₂⟩ := ih hr_pos hrr₁
      obtain ⟨C₁, hC₁, hle₁⟩ := mul_pow_le_of_lt hr₁_pos.le hr₁r'
      refine ⟨r⁻¹ * C₂ * r₁ * C₁,
        mul_pos (mul_pos (mul_pos (inv_pos.mpr hr_pos) hC₂) hr₁_pos) hC₁, fun m ↦ ?_⟩
      by_cases hm : m < k + 1
      · rw [Nat.descFactorial_of_lt hm, Nat.cast_zero, zero_mul]
        exact mul_nonneg (mul_pos (mul_pos (mul_pos (inv_pos.mpr hr_pos) hC₂) hr₁_pos) hC₁).le
          (pow_nonneg (lt_trans hr₁_pos hr₁r').le m)
      · have hkm : k + 1 ≤ m := Nat.le_of_not_lt hm
        have hdesc : (m.descFactorial (k + 1) : ℝ) =
            (m.descFactorial k : ℝ) * ((m - k : ℕ) : ℝ) := by
          rw [Nat.descFactorial_succ, mul_comm, Nat.cast_mul]
        have hm_sub : m - k = (m - (k + 1)) + 1 := by omega
        have hpow : r ^ (m - (k + 1)) = r⁻¹ * r ^ (m - k) := by
          rw [hm_sub, pow_succ']; field_simp [hr_pos.ne']
        have hmk_le : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
        have hm1 : r₁ ^ m = r₁ * r₁ ^ (m - 1) := by
          have h1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']
        have hpart1 : r⁻¹ * ((m - k : ℕ) : ℝ) ≤ r⁻¹ * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hmk_le (inv_nonneg.mpr hr_pos.le)
        have hstep1 : r⁻¹ * ((m - k : ℕ) : ℝ) * ((m.descFactorial k : ℝ) * r ^ (m - k)) ≤
            r⁻¹ * (m : ℝ) * (C₂ * r₁ ^ m) :=
          mul_le_mul hpart1 (hle₂ m) (by positivity) (by positivity)
        have hstep2 : r⁻¹ * C₂ * r₁ * ((m : ℝ) * r₁ ^ (m - 1)) ≤
            r⁻¹ * C₂ * r₁ * (C₁ * r' ^ m) :=
          mul_le_mul_of_nonneg_left (hle₁ m) (mul_pos (mul_pos (inv_pos.mpr hr_pos) hC₂) hr₁_pos).le
        calc
          (m.descFactorial (k + 1) : ℝ) * r ^ (m - (k + 1)) =
              r⁻¹ * ((m - k : ℕ) : ℝ) * ((m.descFactorial k : ℝ) * r ^ (m - k)) := by
            rw [hdesc, hpow]; ring
          _ ≤ r⁻¹ * (m : ℝ) * (C₂ * r₁ ^ m) := hstep1
          _ = r⁻¹ * C₂ * r₁ * ((m : ℝ) * r₁ ^ (m - 1)) := by
            rw [hm1]; ring
          _ ≤ r⁻¹ * C₂ * r₁ * (C₁ * r' ^ m) := hstep2
          _ = (r⁻¹ * C₂ * r₁ * C₁) * r' ^ m := by ring

private lemma descFactorial_mul_pow_sub_le_of_lt (k : ℕ) {r r' : ℝ} (hr0 : 0 ≤ r)
    (hrr' : r < r') :
    ∃ C > 0, ∀ m : ℕ, (m.descFactorial k : ℝ) * r ^ (m - k) ≤ C * r' ^ m := by
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
  by_cases hrz : r = 0
  · subst hrz
    refine ⟨((k.factorial : ℝ) + 1) / r' ^ k, by positivity, fun m ↦ ?_⟩
    by_cases hmk : m = k
    · subst hmk
      simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hr'0.ne')]
      linarith
    · have hzero : (m.descFactorial k : ℝ) * (0 : ℝ) ^ (m - k) = 0 := by
        by_cases hlt : m < k
        · simp [Nat.descFactorial_of_lt hlt]
        · have hne : m - k ≠ 0 := by omega
          simp [zero_pow hne]
      rw [hzero]
      positivity
  · exact descFactorial_mul_pow_sub_le_of_pos k (lt_of_le_of_ne hr0 (Ne.symm hrz)) hrr'

/-- Summability of `w p.1 p.2 * x ^ p.1 * y ^ p.2` and its norm when `‖x‖ + ‖y‖ < 1`. -/
theorem summable_norm_bivariate (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2 * x ^ p.1 * y ^ p.2‖) := by
  refine (hw ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y) hxy).congr fun p ↦ ?_
  simp [norm_pow]

/-- Summability of `w p.1 p.2 * x ^ p.1 * y ^ p.2` when `‖x‖ + ‖y‖ < 1`. -/
theorem summable_bivariate (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ w p.1 p.2 * x ^ p.1 * y ^ p.2) :=
  (summable_norm_bivariate w hw hxy).of_norm

private lemma bivariate_slice_x_summable (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {y : ℂ} (_hy : ‖y‖ < 1) :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 - ‖y‖),
      Summable (fun m : ℕ ↦ ‖∑' n : ℕ, w m n * y ^ n‖ * r ^ m) := by
  intro r ⟨hr0, hrR⟩
  have hsum_prod : Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * ‖y‖ ^ p.2) :=
    hw r ‖y‖ hr0.le (norm_nonneg y) (by linarith)
  have htsum : Summable (fun m : ℕ ↦ ∑' n : ℕ, ‖w m n‖ * r ^ m * ‖y‖ ^ n) :=
    summable_tsum_snd_of_summable_prod (fun p ↦ by positivity) hsum_prod
  refine htsum.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
  have hrow : Summable (fun n : ℕ ↦ ‖w m n * y ^ n‖) := by
    have hrow_r0 : Summable (fun n : ℕ ↦ ‖w m n‖ * r ^ m * ‖y‖ ^ n) :=
      hsum_prod.comp_injective (i := fun n : ℕ ↦ (m, n)) fun a b h ↦ by simpa using h
    have hrow_r' := hrow_r0.mul_left ((r ^ m)⁻¹)
    refine hrow_r'.congr fun n ↦ ?_
    have hrpm : r ^ m ≠ 0 := pow_ne_zero m hr0.ne'
    simp only [norm_mul, norm_pow]
    field_simp [hrpm]
  have hle : ‖∑' n : ℕ, w m n * y ^ n‖ ≤ ∑' n : ℕ, ‖w m n‖ * ‖y‖ ^ n := by
    refine (norm_tsum_le_tsum_norm hrow).trans_eq ?_
    exact tsum_congr fun n ↦ by simp [norm_pow]
  calc
    ‖∑' n : ℕ, w m n * y ^ n‖ * r ^ m ≤
        (∑' n : ℕ, ‖w m n‖ * ‖y‖ ^ n) * r ^ m :=
      mul_le_mul_of_nonneg_right hle (pow_nonneg hr0.le m)
    _ = ∑' n : ℕ, ‖w m n‖ * r ^ m * ‖y‖ ^ n := by
      rw [← tsum_mul_right]
      exact tsum_congr fun n ↦ by ring

private lemma bivariate_eq_tsum_x (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * y ^ p.2) =
      ∑' m : ℕ, (∑' n : ℕ, w m n * y ^ n) * x ^ m := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ w p.1 p.2 * x ^ p.1 * y ^ p.2) :=
    summable_bivariate w hw hxy
  rw [hsum.tsum_prod' (fun m ↦ hsum.comp_injective fun a b h ↦ by simpa using h)]
  refine tsum_congr fun m ↦ ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun n ↦ by ring

/-- Differentiability in `x` of a bivariate analytic power series on `‖x‖ + ‖y‖ < 1`. -/
theorem differentiableAt_bivariate_x (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    DifferentiableAt ℂ (fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) x := by
  have hy : ‖y‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg x)) hxy
  have hR : 0 < 1 - ‖y‖ := sub_pos.mpr hy
  have hxR : x ∈ Metric.ball (0 : ℂ) (1 - ‖y‖) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hev : (fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) =ᶠ[nhds x]
      (fun u ↦ ∑' m : ℕ, (∑' n : ℕ, w m n * y ^ n) * u ^ m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact bivariate_eq_tsum_x w hw (by linarith)
  have hdiff : DifferentiableAt ℂ
      (fun u ↦ ∑' m : ℕ, (∑' n : ℕ, w m n * y ^ n) * u ^ m) x :=
    (hasDerivAt_tsum_pow (fun m ↦ ∑' n : ℕ, w m n * y ^ n) hR
      (bivariate_slice_x_summable w hw hy) (by linarith)).differentiableAt
  exact hdiff.congr_of_eventuallyEq hev

/-- Differentiability in `y` of a bivariate analytic power series on `‖x‖ + ‖y‖ < 1`. -/
theorem differentiableAt_bivariate_y (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    DifferentiableAt ℂ (fun v ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) y := by
  have hw_swap : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.2 p.1‖ * r ^ p.1 * s ^ p.2) := by
    intro r s hr hs hrs
    exact (hw s r hs hr (by linarith)).prod_symm.congr fun p ↦ by simp only [Prod.swap]; ring
  have hd := differentiableAt_bivariate_x (fun n m ↦ w m n) hw_swap (x := y) (y := x)
    (by linarith)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- Summability of the `r`-th `x`-derivative double series on `‖x‖ + ‖y‖ < 1`. -/
theorem summable_norm_iteratedDeriv_bivariate_x (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (k : ℕ) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
      ‖(p.1.descFactorial k : ℂ) * w p.1 p.2 * x ^ (p.1 - k) * y ^ p.2‖) := by
  obtain ⟨r', hxr', hr'y⟩ := exists_between (by linarith : ‖x‖ < 1 - ‖y‖)
  obtain ⟨C, _, hC⟩ := descFactorial_mul_pow_sub_le_of_lt k (norm_nonneg x) hxr'
  refine ((hw r' ‖y‖ (le_trans (norm_nonneg x) hxr'.le) (norm_nonneg y)
    (by linarith)).mul_left C).of_nonneg_of_le (fun p ↦ norm_nonneg _) (fun p ↦ ?_)
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  have h1 : ‖w p.1 p.2‖ * ((p.1.descFactorial k : ℝ) * ‖x‖ ^ (p.1 - k)) ≤
      ‖w p.1 p.2‖ * (C * r' ^ p.1) :=
    mul_le_mul_of_nonneg_left (hC p.1) (norm_nonneg _)
  calc
    (p.1.descFactorial k : ℝ) * ‖w p.1 p.2‖ * ‖x‖ ^ (p.1 - k) * ‖y‖ ^ p.2 =
        ‖w p.1 p.2‖ * ((p.1.descFactorial k : ℝ) * ‖x‖ ^ (p.1 - k)) * ‖y‖ ^ p.2 := by ring
    _ ≤ ‖w p.1 p.2‖ * (C * r' ^ p.1) * ‖y‖ ^ p.2 :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg y) _)
    _ = C * (‖w p.1 p.2‖ * r' ^ p.1 * ‖y‖ ^ p.2) := by ring

/-- Termwise `r`-th `x`-derivative of a bivariate analytic power series on `‖x‖ + ‖y‖ < 1`. -/
theorem iteratedDeriv_bivariate_x (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (r : ℕ) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r (fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) x =
      ∑' p : ℕ × ℕ, (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2 := by
  have hy : ‖y‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg x)) hxy
  have hR : 0 < 1 - ‖y‖ := sub_pos.mpr hy
  have hxR : x ∈ Metric.ball (0 : ℂ) (1 - ‖y‖) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hev : (fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) =ᶠ[nhds x]
      (fun u ↦ ∑' m : ℕ, (∑' n : ℕ, w m n * y ^ n) * u ^ m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact bivariate_eq_tsum_x w hw (by linarith)
  rw [hev.iteratedDeriv_eq, iteratedDeriv_tsum_pow (fun m ↦ ∑' n : ℕ, w m n * y ^ n) hR
    (bivariate_slice_x_summable w hw hy) r (by linarith)]
  have hsum : Summable (fun p : ℕ × ℕ ↦
      (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) :=
    (summable_norm_iteratedDeriv_bivariate_x w hw r hxy).of_norm
  rw [hsum.tsum_prod' (fun m ↦ hsum.comp_injective fun a b h ↦ by simpa using h)]
  refine tsum_congr fun m ↦ ?_
  rw [← tsum_mul_left, ← tsum_mul_right]
  exact tsum_congr fun n ↦ by ring

/-- Termwise `r`-th `y`-derivative of a bivariate analytic power series on `‖x‖ + ‖y‖ < 1`. -/
theorem iteratedDeriv_bivariate_y (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (r : ℕ) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r (fun v ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) y =
      ∑' p : ℕ × ℕ, (p.2.descFactorial r : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ (p.2 - r) := by
  have hw_swap : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.2 p.1‖ * r ^ p.1 * s ^ p.2) := by
    intro r s hr hs hrs
    exact (hw s r hs hr (by linarith)).prod_symm.congr fun p ↦ by simp only [Prod.swap]; ring
  have hcon : (fun v ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) =
      (fun v ↦ ∑' p : ℕ × ℕ, w p.2 p.1 * v ^ p.1 * x ^ p.2) := by
    ext v
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  rw [hcon, iteratedDeriv_bivariate_x (fun n m ↦ w m n) hw_swap r (by linarith),
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- Termwise Euler `θ = x ∂/∂x` operator on a bivariate analytic power series on `‖x‖ + ‖y‖ < 1`. -/
theorem eulerThetaX_bivariate (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    x * deriv (fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) x =
      ∑' p : ℕ × ℕ, (p.1 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2 := by
  have h1 := iteratedDeriv_bivariate_x w hw 1 hxy
  rw [iteratedDeriv_one] at h1
  rw [h1]
  have hsum : Summable (fun p : ℕ × ℕ ↦
      (p.1.descFactorial 1 : ℂ) * w p.1 p.2 * x ^ (p.1 - 1) * y ^ p.2) :=
    (summable_norm_iteratedDeriv_bivariate_x w hw 1 hxy).of_norm
  rw [← hsum.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  cases m with
  | zero => simp
  | succ m =>
      simp only [Nat.descFactorial_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      rw [pow_succ']
      ring

/-- Termwise Euler `φ = y ∂/∂y` operator on a bivariate analytic power series on `‖x‖ + ‖y‖ < 1`. -/
theorem eulerPhiY_bivariate (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    y * deriv (fun v ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) y =
      ∑' p : ℕ × ℕ, (p.2 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2 := by
  have hw_swap : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.2 p.1‖ * r ^ p.1 * s ^ p.2) := by
    intro r s hr hs hrs
    exact (hw s r hs hr (by linarith)).prod_symm.congr fun p ↦ by simp only [Prod.swap]; ring
  have hcon : (fun v ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) =
      (fun v ↦ ∑' p : ℕ × ℕ, w p.2 p.1 * v ^ p.1 * x ^ p.2) := by
    ext v
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  rw [hcon, eulerThetaX_bivariate (fun n m ↦ w m n) hw_swap (by linarith),
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- Multiplying bivariate coefficients by a linear polynomial `(α + β * m + γ * n)` preserves
absolute convergence on `r + s < 1`. -/
theorem bivariate_mul_linear_hw (α β γ : ℂ) (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2)) :
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦
        ‖(α + β * (p.1 : ℂ) + γ * (p.2 : ℂ)) * w p.1 p.2‖ * r ^ p.1 * s ^ p.2) := by
  intro r s hr hs hrs
  obtain ⟨r', hrr', hr's⟩ := exists_between (by linarith : r < 1 - s)
  obtain ⟨s', hss', hr's'⟩ := exists_between (by linarith : s < 1 - r')
  obtain ⟨C₁, hC₁pos, hC₁⟩ := descFactorial_mul_pow_sub_le_of_lt 1 hr hrr'
  obtain ⟨C₂, hC₂pos, hC₂⟩ := descFactorial_mul_pow_sub_le_of_lt 1 hs hss'
  have hr'0 : 0 ≤ r' := le_trans hr hrr'.le
  have hs'0 : 0 ≤ s' := le_trans hs hss'.le
  have h1 : Summable (fun p : ℕ × ℕ ↦ ‖α‖ * (‖w p.1 p.2‖ * r' ^ p.1 * s' ^ p.2)) :=
    (hw r' s' hr'0 hs'0 (by linarith)).mul_left ‖α‖
  have h2 : Summable (fun p : ℕ × ℕ ↦ (‖β‖ * r * C₁) * (‖w p.1 p.2‖ * r' ^ p.1 * s' ^ p.2)) :=
    (hw r' s' hr'0 hs'0 (by linarith)).mul_left (‖β‖ * r * C₁)
  have h3 : Summable (fun p : ℕ × ℕ ↦ (‖γ‖ * s * C₂) * (‖w p.1 p.2‖ * r' ^ p.1 * s' ^ p.2)) :=
    (hw r' s' hr'0 hs'0 (by linarith)).mul_left (‖γ‖ * s * C₂)
  refine ((h1.add h2).add h3).of_nonneg_of_le (fun p ↦ by positivity) (fun ⟨m, n⟩ ↦ ?_)
  have hm_bd : (m : ℝ) * r ^ m ≤ (r * C₁) * r' ^ m := by
    cases m with
    | zero => simp only [CharP.cast_eq_zero, pow_zero, mul_one]; positivity
    | succ m =>
        have hm1 : ((m + 1 : ℕ) : ℝ) * r ^ m ≤ C₁ * r' ^ (m + 1) := by
          simpa using hC₁ (m + 1)
        calc
          ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) = r * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
            rw [pow_succ']; ring
          _ ≤ r * (C₁ * r' ^ (m + 1)) := mul_le_mul_of_nonneg_left hm1 hr
          _ = r * C₁ * r' ^ (m + 1) := by ring
  have hn_bd : (n : ℝ) * s ^ n ≤ (s * C₂) * s' ^ n := by
    cases n with
    | zero => simp only [CharP.cast_eq_zero, pow_zero, mul_one]; positivity
    | succ n =>
        have hn1 : ((n + 1 : ℕ) : ℝ) * s ^ n ≤ C₂ * s' ^ (n + 1) := by
          simpa using hC₂ (n + 1)
        calc
          ((n + 1 : ℕ) : ℝ) * s ^ (n + 1) = s * (((n + 1 : ℕ) : ℝ) * s ^ n) := by
            rw [pow_succ']; ring
          _ ≤ s * (C₂ * s' ^ (n + 1)) := mul_le_mul_of_nonneg_left hn1 hs
          _ = s * C₂ * s' ^ (n + 1) := by ring
  have hrpow : r ^ m ≤ r' ^ m := pow_le_pow_left₀ hr hrr'.le m
  have hspow : s ^ n ≤ s' ^ n := pow_le_pow_left₀ hs hss'.le n
  have hnorm_lin : ‖α + β * (m : ℂ) + γ * (n : ℂ)‖ ≤
      ‖α‖ + ‖β‖ * (m : ℝ) + ‖γ‖ * (n : ℝ) := by
    calc
      ‖α + β * (m : ℂ) + γ * (n : ℂ)‖ ≤ ‖α + β * (m : ℂ)‖ + ‖γ * (n : ℂ)‖ :=
        norm_add_le _ _
      _ ≤ ‖α‖ + ‖β * (m : ℂ)‖ + ‖γ * (n : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖α‖ + ‖β‖ * (m : ℝ) + ‖γ‖ * (n : ℝ) := by
        simp only [norm_mul, Complex.norm_natCast]
  have hw0 : 0 ≤ ‖w m n‖ := norm_nonneg _
  have hr'm0 : 0 ≤ r' ^ m := pow_nonneg hr'0 m
  have hs'n0 : 0 ≤ s' ^ n := pow_nonneg hs'0 n
  have hterm1 : ‖α‖ * (‖w m n‖ * r ^ m * s ^ n) ≤ ‖α‖ * (‖w m n‖ * r' ^ m * s' ^ n) := by
    gcongr
  have hterm2 : ‖β‖ * ‖w m n‖ * ((m : ℝ) * r ^ m) * s ^ n ≤
      ‖β‖ * ‖w m n‖ * (r * C₁ * r' ^ m) * s' ^ n := by
    have h2a : ‖β‖ * ‖w m n‖ * ((m : ℝ) * r ^ m) ≤ ‖β‖ * ‖w m n‖ * (r * C₁ * r' ^ m) :=
      mul_le_mul_of_nonneg_left hm_bd (by positivity)
    exact mul_le_mul h2a hspow (pow_nonneg hs n) (by positivity)
  have hterm3 : ‖γ‖ * ‖w m n‖ * r ^ m * ((n : ℝ) * s ^ n) ≤
      ‖γ‖ * ‖w m n‖ * r' ^ m * (s * C₂ * s' ^ n) := by
    have h3a : ‖γ‖ * ‖w m n‖ * r ^ m ≤ ‖γ‖ * ‖w m n‖ * r' ^ m :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    exact mul_le_mul h3a hn_bd (by positivity) (by positivity)
  calc
    ‖(α + β * (m : ℂ) + γ * (n : ℂ)) * w m n‖ * r ^ m * s ^ n =
        ‖α + β * (m : ℂ) + γ * (n : ℂ)‖ * ‖w m n‖ * r ^ m * s ^ n := by
      rw [norm_mul]
    _ ≤ (‖α‖ + ‖β‖ * (m : ℝ) + ‖γ‖ * (n : ℝ)) * ‖w m n‖ * r ^ m * s ^ n := by
      gcongr
    _ = ‖α‖ * (‖w m n‖ * r ^ m * s ^ n) + ‖β‖ * ‖w m n‖ * ((m : ℝ) * r ^ m) * s ^ n +
          ‖γ‖ * ‖w m n‖ * r ^ m * ((n : ℝ) * s ^ n) := by ring
    _ ≤ ‖α‖ * (‖w m n‖ * r' ^ m * s' ^ n) + ‖β‖ * ‖w m n‖ * (r * C₁ * r' ^ m) * s' ^ n +
          ‖γ‖ * ‖w m n‖ * r' ^ m * (s * C₂ * s' ^ n) := by
      linarith
    _ = ‖α‖ * (‖w m n‖ * r' ^ m * s' ^ n) + (‖β‖ * r * C₁) * (‖w m n‖ * r' ^ m * s' ^ n) +
          (‖γ‖ * s * C₂) * (‖w m n‖ * r' ^ m * s' ^ n) := by ring

/-- Action of a first-order Euler linear operator `α F + β (x ∂_x F) + γ (y ∂_y F)` on a
bivariate analytic power series for `‖x‖ + ‖y‖ < 1`. -/
theorem bivariate_eulerLin_eq (α β γ : ℂ) (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    α * (∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        β * (x * deriv (fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) x) +
        γ * (y * deriv (fun v ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) y) =
      ∑' p : ℕ × ℕ, ((α + β * (p.1 : ℂ) + γ * (p.2 : ℂ)) * w p.1 p.2) * x ^ p.1 * y ^ p.2 := by
  rw [eulerThetaX_bivariate w hw hxy, eulerPhiY_bivariate w hw hxy]
  have hw1 : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖(p.1 : ℂ) * w p.1 p.2‖ * r ^ p.1 * s ^ p.2) :=
    fun r s hr hs hrs ↦ (bivariate_mul_linear_hw 0 1 0 w hw r s hr hs hrs).congr fun p ↦ by
      simp
  have hw2 : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖(p.2 : ℂ) * w p.1 p.2‖ * r ^ p.1 * s ^ p.2) :=
    fun r s hr hs hrs ↦ (bivariate_mul_linear_hw 0 0 1 w hw r s hr hs hrs).congr fun p ↦ by
      simp
  have hsum : Summable (fun p : ℕ × ℕ ↦ w p.1 p.2 * x ^ p.1 * y ^ p.2) :=
    summable_bivariate w hw hxy
  have hsum1 : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2) :=
    summable_bivariate (fun m n ↦ (m : ℂ) * w m n) hw1 hxy
  have hsum2 : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2) :=
    summable_bivariate (fun m n ↦ (n : ℂ) * w m n) hw2 hxy
  have h012 : HasSum
      (fun p : ℕ × ℕ ↦ α * (w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        β * ((p.1 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        γ * ((p.2 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2))
      (α * (∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        β * (∑' p : ℕ × ℕ, (p.1 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        γ * (∑' p : ℕ × ℕ, (p.2 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2)) :=
    ((hsum.hasSum.mul_left α).add (hsum1.hasSum.mul_left β)).add (hsum2.hasSum.mul_left γ)
  have hsum_rhs : HasSum
      (fun p : ℕ × ℕ ↦ ((α + β * (p.1 : ℂ) + γ * (p.2 : ℂ)) * w p.1 p.2) * x ^ p.1 * y ^ p.2)
      (α * (∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        β * (∑' p : ℕ × ℕ, (p.1 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2) +
        γ * (∑' p : ℕ × ℕ, (p.2 : ℂ) * w p.1 p.2 * x ^ p.1 * y ^ p.2)) :=
    h012.congr_fun fun p ↦ by ring
  exact hsum_rhs.tsum_eq.symm

/-- Weighted `x`-derivative of `u ^ z` times a bivariate analytic power series on
`Complex.slitPlane ∩ {‖x‖ + ‖y‖ < 1}`. -/
theorem iteratedDeriv_cpow_mul_bivariate_x (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (z : ℂ) (r : ℕ) {x y : ℂ} (hx_slit : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun u : ℂ ↦ u ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) x =
      ∑' p : ℕ × ℕ,
        w p.1 p.2 * y ^ p.2 * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ p.1) x := by
  have hy : ‖y‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg x)) hxy
  have hR : 0 < 1 - ‖y‖ := sub_pos.mpr hy
  have hxR : x ∈ Metric.ball (0 : ℂ) (1 - ‖y‖) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hev : (fun u : ℂ ↦ u ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2) =ᶠ[nhds x]
      (fun u : ℂ ↦ u ^ z * ∑' m : ℕ, (∑' n : ℕ, w m n * y ^ n) * u ^ m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [bivariate_eq_tsum_x w hw (by linarith)]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_cpow_mul_tsum_pow (fun m ↦ ∑' n : ℕ, w m n * y ^ n)
    hR (bivariate_slice_x_summable w hw hy) z r hx_slit (by linarith)]
  have hcont_pow : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ z) x :=
    contDiffAt_cpow_slitPlane z hx_slit
  have hsum_term : ∀ p : ℕ × ℕ,
      w p.1 p.2 * y ^ p.2 * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ p.1) x =
        ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
          ((p.1.descFactorial (r - s) : ℂ) * w p.1 p.2 * x ^ (p.1 - (r - s)) * y ^ p.2) := by
    rintro ⟨m, n⟩
    have hcont_m : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ m) x :=
      (contDiffAt_id.pow m).of_le le_top
    have hm_leib : iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ m) x =
        ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) *
          iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
          iteratedDeriv (r - s) (fun u : ℂ ↦ u ^ m) x :=
      iteratedDeriv_mul (hcont_pow.of_le le_top) (hcont_m.of_le le_top)
    dsimp only
    rw [hm_leib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [iteratedDeriv_pow]
    ring
  have hsum_prod : Summable (fun p : ℕ × ℕ ↦
      w p.1 p.2 * y ^ p.2 * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ p.1) x) := by
    have h_each : ∀ s ∈ Finset.range (r + 1), Summable (fun p : ℕ × ℕ ↦
        (r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
          ((p.1.descFactorial (r - s) : ℂ) * w p.1 p.2 * x ^ (p.1 - (r - s)) * y ^ p.2)) :=
      fun s _ ↦
        ((summable_norm_iteratedDeriv_bivariate_x w hw (r - s) hxy).of_norm).mul_left _
    exact (summable_finset_sum' (Finset.range (r + 1)) h_each).congr fun p ↦ (hsum_term p).symm
  rw [hsum_prod.tsum_prod' (fun m ↦ hsum_prod.comp_injective fun a b h ↦ by simpa using h)]
  refine tsum_congr fun m ↦ ?_
  have hrow : Summable (fun n : ℕ ↦ w m n * y ^ n) := by
    let r₀ : ℝ := (1 - ‖y‖) / 2
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
    have hr₀y : r₀ + ‖y‖ < 1 := by dsimp [r₀]; linarith
    have hsum_r := hw r₀ ‖y‖ hr₀.le (norm_nonneg y) hr₀y
    have hcol : Summable (fun n : ℕ ↦ ‖w m n‖ * r₀ ^ m * ‖y‖ ^ n) :=
      hsum_r.comp_injective (i := fun n : ℕ ↦ (m, n)) fun a b h ↦ by simpa using h
    have hcol' : Summable (fun n : ℕ ↦ ‖w m n * y ^ n‖) := by
      refine (hcol.mul_left ((r₀ ^ m)⁻¹)).congr fun n ↦ ?_
      have hrpm : r₀ ^ m ≠ 0 := pow_ne_zero m hr₀.ne'
      simp only [norm_mul, norm_pow]
      field_simp [hrpm]
    exact hcol'.of_norm
  exact (hrow.hasSum.mul_right (iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ m) x)).tsum_eq.symm

/-- Weighted `y`-derivative of `v ^ z` times a bivariate analytic power series on
`Complex.slitPlane ∩ {‖x‖ + ‖y‖ < 1}`. -/
theorem iteratedDeriv_cpow_mul_bivariate_y (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (z : ℂ) (r : ℕ) {x y : ℂ} (hy_slit : y ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v : ℂ ↦ v ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) y =
      ∑' p : ℕ × ℕ,
        w p.1 p.2 * x ^ p.1 * iteratedDeriv r (fun v : ℂ ↦ v ^ z * v ^ p.2) y := by
  have hw_swap : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.2 p.1‖ * r ^ p.1 * s ^ p.2) := by
    intro r s hr hs hrs
    exact (hw s r hs hr (by linarith)).prod_symm.congr fun p ↦ by simp only [Prod.swap]; ring
  have hcon : (fun v : ℂ ↦ v ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * x ^ p.1 * v ^ p.2) =
      (fun v : ℂ ↦ v ^ z * ∑' p : ℕ × ℕ, w p.2 p.1 * v ^ p.1 * x ^ p.2) := by
    ext v
    congr 1
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  rw [hcon, iteratedDeriv_cpow_mul_bivariate_x (fun n m ↦ w m n) hw_swap z r hy_slit (by linarith),
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

private def antidiagEquiv : ((d : ℕ) × Finset.antidiagonal d) ≃ ℕ × ℕ where
  toFun q := q.2.1
  invFun p := ⟨p.1 + p.2, p, Finset.mem_antidiagonal.mpr rfl⟩
  left_inv q := by
    rcases q with ⟨d, ⟨⟨m, n⟩, hm⟩⟩
    have h : m + n = d := Finset.mem_antidiagonal.mp hm
    subst h
    rfl
  right_inv _ := rfl

private lemma tsum_antidiag_of_prod {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] [T3Space α] {f : ℕ × ℕ → α} (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) = ∑' d : ℕ, ∑ q ∈ Finset.antidiagonal d, f q := by
  rw [← antidiagEquiv.tsum_eq]
  have hf' : Summable (fun c ↦ f (antidiagEquiv c)) := (antidiagEquiv.summable_iff).mpr hf
  rw [hf'.tsum_sigma' fun b ↦ (Finset.antidiagonal b).summable _]
  refine tsum_congr fun d ↦ ?_
  exact Finset.tsum_subtype' (Finset.antidiagonal d) f

private lemma summable_antidiag_of_prod {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Summable (fun d : ℕ ↦ ∑ q ∈ Finset.antidiagonal d, f q) := by
  have hf' : Summable (f ∘ antidiagEquiv) := (antidiagEquiv.summable_iff).mpr hf
  refine hf'.sigma.congr fun d ↦ ?_
  exact Finset.tsum_subtype' (Finset.antidiagonal d) f

private lemma summable_prod_of_antidiag {f : ℕ × ℕ → ℝ} (hf0 : ∀ p, 0 ≤ f p)
    (hd : Summable (fun d : ℕ ↦ ∑ q ∈ Finset.antidiagonal d, f q)) : Summable f := by
  rw [← antidiagEquiv.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ hf0 _)).mpr ⟨fun d ↦
    (Finset.antidiagonal d).summable _, ?_⟩
  exact hd.congr fun d ↦ (Finset.tsum_subtype' (Finset.antidiagonal d) f).symm

/-- Weighted `x`-derivative of `u ^ z` times a diagonal bivariate analytic power series
`u ↦ ∑' p, w p.1 p.2 * u ^ p.1 * (u * y) ^ p.2` on `Complex.slitPlane ∩ {‖x‖ + ‖x * y‖ < 1}`. -/
theorem iteratedDeriv_cpow_mul_bivariate_diag_x (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (z : ℂ) (r : ℕ) {x y : ℂ} (hx_slit : x ∈ Complex.slitPlane)
    (hxy : ‖x‖ + ‖x * y‖ < 1) :
    iteratedDeriv r
        (fun u : ℂ ↦ u ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * (u * y) ^ p.2) x =
      ∑' p : ℕ × ℕ,
        w p.1 p.2 * y ^ p.2 * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (p.1 + p.2)) x := by
  let R : ℝ := 1 / (1 + ‖y‖)
  have h1y : 0 < 1 + ‖y‖ := by positivity
  have hR : 0 < R := by positivity
  have hxR : ‖x‖ < R := by
    rw [lt_div_iff₀ h1y]
    simpa [norm_mul, mul_add] using hxy
  let c : ℕ → ℂ := fun d ↦ ∑ q ∈ Finset.antidiagonal d, w q.1 q.2 * y ^ q.2
  have hc : ∀ ρ ∈ Set.Ioo (0 : ℝ) R, Summable (fun d : ℕ ↦ ‖c d‖ * ρ ^ d) := by
    intro ρ ⟨hρ0, hρR⟩
    have hρ_sum : ρ + ρ * ‖y‖ < 1 := by
      have : ρ * (1 + ‖y‖) < 1 := (lt_div_iff₀ h1y).mp hρR
      linarith
    have hsum_prod : Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * ρ ^ p.1 * (ρ * ‖y‖) ^ p.2) :=
      hw ρ (ρ * ‖y‖) hρ0.le (by positivity) hρ_sum
    have hsum_d : Summable (fun d : ℕ ↦
        ∑ q ∈ Finset.antidiagonal d, ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ρ ^ d) := by
      refine (summable_antidiag_of_prod hsum_prod).congr fun d ↦ ?_
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
      rw [← hq', mul_pow, pow_add]
      ring
    refine hsum_d.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_)
    have hle : ‖c d‖ ≤ ∑ q ∈ Finset.antidiagonal d, ‖w q.1 q.2‖ * ‖y‖ ^ q.2 := by
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun q _ ↦ by simp [norm_pow]
    calc
      ‖c d‖ * ρ ^ d ≤ (∑ q ∈ Finset.antidiagonal d, ‖w q.1 q.2‖ * ‖y‖ ^ q.2) * ρ ^ d :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg hρ0.le d)
      _ = ∑ q ∈ Finset.antidiagonal d, ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ρ ^ d :=
        Finset.sum_mul _ _ _
  have hev : (fun u : ℂ ↦ u ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * (u * y) ^ p.2) =ᶠ[nhds x]
      (fun u : ℂ ↦ u ^ z * ∑' d : ℕ, c d * u ^ d) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hxR) : x ∈ Metric.ball 0 R)] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_sum : ‖u‖ + ‖u * y‖ < 1 := by
      have : ‖u‖ * (1 + ‖y‖) < 1 := (lt_div_iff₀ h1y).mp hu
      simpa [norm_mul, mul_add] using this
    congr 1
    have hsum_u : Summable (fun p : ℕ × ℕ ↦ w p.1 p.2 * u ^ p.1 * (u * y) ^ p.2) :=
      ((hw ‖u‖ ‖u * y‖ (norm_nonneg u) (norm_nonneg _) hu_sum).congr fun p ↦ by
        simp [norm_pow]).of_norm
    rw [tsum_antidiag_of_prod hsum_u]
    refine tsum_congr fun d ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
    rw [← hq', pow_add, mul_pow]
    ring
  rw [hev.iteratedDeriv_eq, iteratedDeriv_cpow_mul_tsum_pow c hR hc z r hx_slit hxR]
  have hcont_pow : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ z) x :=
    contDiffAt_cpow_slitPlane z hx_slit
  have hsum_rhs : Summable (fun p : ℕ × ℕ ↦
      w p.1 p.2 * y ^ p.2 * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (p.1 + p.2)) x) := by
    have hsum_d : Summable (fun d : ℕ ↦
        ∑ q ∈ Finset.antidiagonal d,
          ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ‖iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ d) x‖) := by
      have hle_sum : ∀ s ∈ Finset.range (r + 1), Summable (fun d : ℕ ↦
          ∑ q ∈ Finset.antidiagonal d,
            ‖(r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x‖ *
              (d.descFactorial (r - s) : ℝ) * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ‖x‖ ^ (d - (r - s))) := by
        intro s _
        obtain ⟨ρ, hxρ, hρR⟩ := exists_between hxR
        obtain ⟨C, _, hC⟩ := descFactorial_mul_pow_sub_le_of_lt (r - s) (norm_nonneg x) hxρ
        let K := ‖(r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x‖
        have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg x) hxρ.le
        have hρ_sum : ρ + ρ * ‖y‖ < 1 := by
          have : ρ * (1 + ‖y‖) < 1 := (lt_div_iff₀ h1y).mp hρR
          linarith
        have hsum_prod : Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * ρ ^ p.1 * (ρ * ‖y‖) ^ p.2) :=
          hw ρ (ρ * ‖y‖) hρ0 (by positivity) hρ_sum
        have hsum_d0 : Summable (fun d : ℕ ↦
            ∑ q ∈ Finset.antidiagonal d, (K * C) * (‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ρ ^ d)) := by
          refine (summable_antidiag_of_prod (hsum_prod.mul_left (K * C))).congr fun d ↦ ?_
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq' : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
          rw [← hq', mul_pow, pow_add]
          ring
        refine hsum_d0.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_)
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have h1 : K * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 *
              ((d.descFactorial (r - s) : ℝ) * ‖x‖ ^ (d - (r - s))) ≤
            K * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * (C * ρ ^ d) :=
          mul_le_mul_of_nonneg_left (hC d) (by positivity)
        calc
          K * (d.descFactorial (r - s) : ℝ) * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ‖x‖ ^ (d - (r - s)) =
              K * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 *
                ((d.descFactorial (r - s) : ℝ) * ‖x‖ ^ (d - (r - s))) := by ring
          _ ≤ K * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * (C * ρ ^ d) := h1
          _ = (K * C) * (‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ρ ^ d) := by ring
      refine (summable_finset_sum_nat' (Finset.range (r + 1)) hle_sum).of_nonneg_of_le
        (fun d ↦ by positivity) (fun d ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hcont_d : ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ d) x := (contDiffAt_id.pow d).of_le le_top
      have hd_leib : iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ d) x =
          ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) *
            iteratedDeriv s (fun u : ℂ ↦ u ^ z) x *
            iteratedDeriv (r - s) (fun u : ℂ ↦ u ^ d) x :=
        iteratedDeriv_mul (hcont_pow.of_le le_top) (hcont_d.of_le le_top)
      rw [hd_leib]
      have hnorm : ‖∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) *
            iteratedDeriv s (fun u : ℂ ↦ u ^ z) x * iteratedDeriv (r - s) (fun u : ℂ ↦ u ^ d) x‖ ≤
          ∑ s ∈ Finset.range (r + 1),
            ‖(r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x‖ *
              (d.descFactorial (r - s) : ℝ) * ‖x‖ ^ (d - (r - s)) := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [iteratedDeriv_pow]
        simp [norm_pow, mul_assoc]
      calc
        ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ‖∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) *
              iteratedDeriv s (fun u : ℂ ↦ u ^ z) x * iteratedDeriv (r - s) (fun u : ℂ ↦ u ^ d) x‖ ≤
            ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * (∑ s ∈ Finset.range (r + 1),
              ‖(r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x‖ *
                (d.descFactorial (r - s) : ℝ) * ‖x‖ ^ (d - (r - s))) := by
          gcongr
        _ = ∑ s ∈ Finset.range (r + 1),
              ‖(r.choose s : ℂ) * iteratedDeriv s (fun u : ℂ ↦ u ^ z) x‖ *
                (d.descFactorial (r - s) : ℝ) * ‖w q.1 q.2‖ * ‖y‖ ^ q.2 * ‖x‖ ^ (d - (r - s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum_norm : Summable (fun p : ℕ × ℕ ↦
        ‖w p.1 p.2 * y ^ p.2 * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (p.1 + p.2)) x‖) := by
      refine summable_prod_of_antidiag (fun p ↦ norm_nonneg _) ?_
      refine hsum_d.congr fun d ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
      simp only [hq', norm_mul, norm_pow]
    exact hsum_norm.of_norm
  rw [tsum_antidiag_of_prod hsum_rhs]
  refine tsum_congr fun d ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
  rw [hq']

/-- Weighted `y`-derivative of `v ^ z` times a diagonal bivariate analytic power series
`v ↦ ∑' p, w p.1 p.2 * (x * v) ^ p.1 * v ^ p.2` on `Complex.slitPlane ∩ {‖x * y‖ + ‖y‖ < 1}`. -/
theorem iteratedDeriv_cpow_mul_bivariate_diag_y (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (z : ℂ) (r : ℕ) {x y : ℂ} (hy_slit : y ∈ Complex.slitPlane)
    (hxy : ‖x * y‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v : ℂ ↦ v ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * (x * v) ^ p.1 * v ^ p.2) y =
      ∑' p : ℕ × ℕ,
        w p.1 p.2 * x ^ p.1 * iteratedDeriv r (fun v : ℂ ↦ v ^ z * v ^ (p.1 + p.2)) y := by
  have hw_swap : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.2 p.1‖ * r ^ p.1 * s ^ p.2) := by
    intro r s hr hs hrs
    exact (hw s r hs hr (by linarith)).prod_symm.congr fun p ↦ by simp only [Prod.swap]; ring
  have hcon : (fun v : ℂ ↦ v ^ z * ∑' p : ℕ × ℕ, w p.1 p.2 * (x * v) ^ p.1 * v ^ p.2) =
      (fun v : ℂ ↦ v ^ z * ∑' p : ℕ × ℕ, w p.2 p.1 * v ^ p.1 * (v * x) ^ p.2) := by
    ext v
    congr 1
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    exact tsum_congr fun p ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  have hxy' : ‖y‖ + ‖y * x‖ < 1 := by simpa [mul_comm x y, add_comm] using hxy
  rw [hcon, iteratedDeriv_cpow_mul_bivariate_diag_x (fun n m ↦ w m n) hw_swap z r hy_slit hxy',
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]

private def eulerLinBiv (α β γ : ℂ) (G : ℂ → ℂ → ℂ) (u v : ℂ) : ℂ :=
  α * G u v + β * (u * deriv (fun s ↦ G s v) u) + γ * (v * deriv (fun t ↦ G u t) v)

private lemma eulerLinBiv_def (α β γ : ℂ) (G : ℂ → ℂ → ℂ) (u v : ℂ) :
    eulerLinBiv α β γ G u v =
      α * G u v + β * (u * deriv (fun s ↦ G s v) u) + γ * (v * deriv (fun t ↦ G u t) v) := rfl

/-- Commutation of two first-order Euler linear operators on a bivariate analytic power series
for `‖x‖ + ‖y‖ < 1`. -/
theorem bivariate_eulerLin_comm (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ * r ^ p.1 * s ^ p.2))
    (F : ℂ → ℂ → ℂ)
    (hF : ∀ u v : ℂ, ‖u‖ + ‖v‖ < 1 → F u v = ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * v ^ p.2)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    let L : ℂ → ℂ → ℂ → (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ :=
      fun α β γ G u v ↦ α * G u v + β * (u * deriv (fun s ↦ G s v) u) +
        γ * (v * deriv (fun t ↦ G u t) v)
    L α₁ β₁ γ₁ (L α₂ β₂ γ₂ F) x y = L α₂ β₂ γ₂ (L α₁ β₁ γ₁ F) x y := by
  intro L
  have hL_eq : L = eulerLinBiv := rfl
  rw [hL_eq]
  let w2 : ℕ → ℕ → ℂ := fun m n ↦ (α₂ + β₂ * (m : ℂ) + γ₂ * (n : ℂ)) * w m n
  let w1 : ℕ → ℕ → ℂ := fun m n ↦ (α₁ + β₁ * (m : ℂ) + γ₁ * (n : ℂ)) * w m n
  have hw2 := bivariate_mul_linear_hw α₂ β₂ γ₂ w hw
  have hw1 := bivariate_mul_linear_hw α₁ β₁ γ₁ w hw
  have eval_comp : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) (w' : ℕ → ℕ → ℂ),
      (∀ m n, w' m n = (a₂ + b₂ * (m : ℂ) + c₂ * (n : ℂ)) * w m n) →
      (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
        Summable (fun p : ℕ × ℕ ↦ ‖w' p.1 p.2‖ * r ^ p.1 * s ^ p.2)) →
      eulerLinBiv a₁ b₁ c₁ (eulerLinBiv a₂ b₂ c₂ F) x y =
        ∑' p : ℕ × ℕ, ((a₁ + b₁ * (p.1 : ℂ) + c₁ * (p.2 : ℂ)) *
          (a₂ + b₂ * (p.1 : ℂ) + c₂ * (p.2 : ℂ)) * w p.1 p.2) * x ^ p.1 * y ^ p.2 := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ w' hw'_eq hw'
    have hy : ‖y‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg x)) hxy
    have hx : ‖x‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg y)) hxy
    have hL2_eq : ∀ u v : ℂ, ‖u‖ + ‖v‖ < 1 →
        eulerLinBiv a₂ b₂ c₂ F u v = ∑' p : ℕ × ℕ, w' p.1 p.2 * u ^ p.1 * v ^ p.2 := by
      intro u v huv
      have hvu : ‖v‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg u)) huv
      have hu : ‖u‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg v)) huv
      have hevx : (fun s ↦ F s v) =ᶠ[nhds u]
          (fun s ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * s ^ p.1 * v ^ p.2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (by rw [Metric.mem_ball, dist_zero_right]; linarith : u ∈ Metric.ball 0 (1 - ‖v‖))]
          with s hs
        rw [Metric.mem_ball, dist_zero_right] at hs
        exact hF s v (by linarith)
      have hevy : (fun t ↦ F u t) =ᶠ[nhds v]
          (fun t ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * t ^ p.2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (by rw [Metric.mem_ball, dist_zero_right]; linarith : v ∈ Metric.ball 0 (1 - ‖u‖))]
          with t ht
        rw [Metric.mem_ball, dist_zero_right] at ht
        exact hF u t (by linarith)
      rw [eulerLinBiv_def, hF u v huv, hevx.deriv_eq, hevy.deriv_eq,
        bivariate_eulerLin_eq a₂ b₂ c₂ w hw huv]
      exact tsum_congr fun p ↦ by rw [hw'_eq]
    have hevx2 : (fun s ↦ eulerLinBiv a₂ b₂ c₂ F s y) =ᶠ[nhds x]
        (fun s ↦ ∑' p : ℕ × ℕ, w' p.1 p.2 * s ^ p.1 * y ^ p.2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; linarith : x ∈ Metric.ball 0 (1 - ‖y‖))]
        with s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      exact hL2_eq s y (by linarith)
    have hevy2 : (fun t ↦ eulerLinBiv a₂ b₂ c₂ F x t) =ᶠ[nhds y]
        (fun t ↦ ∑' p : ℕ × ℕ, w' p.1 p.2 * x ^ p.1 * t ^ p.2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; linarith : y ∈ Metric.ball 0 (1 - ‖x‖))]
        with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact hL2_eq x t (by linarith)
    rw [eulerLinBiv_def, hL2_eq x y hxy, hevx2.deriv_eq, hevy2.deriv_eq,
      bivariate_eulerLin_eq a₁ b₁ c₁ w' hw' hxy]
    exact tsum_congr fun p ↦ by rw [hw'_eq]; ring
  rw [eval_comp α₁ β₁ γ₁ α₂ β₂ γ₂ w2 (fun _ _ ↦ rfl) hw2,
    eval_comp α₂ β₂ γ₂ α₁ β₁ γ₁ w1 (fun _ _ ↦ rfl) hw1]
  exact tsum_congr fun p ↦ by ring

/-! ### Section 4: Discrete Appell Analytic Coefficient and Operator Wrappers -/

/-- Bivariate power-series summability of `discreteAppellF2₁Term ... 1 1` on `r + s < 1`
under `ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁` and `ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`. -/
theorem discreteAppellF2₁_coeff_hw (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂) :
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦
        ‖discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p‖ * r ^ p.1 * s ^ p.2) := by
  intro r s hr hs hrs
  have hrsC : ‖(r : ℂ)‖ + ‖(s : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs] using hrs
  refine (summable_norm_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hrsC).congr
    fun p ↦ ?_
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]

/-- Bivariate power-series summability of `discreteAppellF2₂Term ... 1 1` on `r + s < 1`
under `ht : k = 0 ∨ ∃ n : ℕ, t = n`. -/
theorem discreteAppellF2₂_coeff_hw (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) :
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s < 1 →
      Summable (fun p : ℕ × ℕ ↦
        ‖discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p‖ * r ^ p.1 * s ^ p.2) := by
  intro r s hr hs hrs
  have hrsC : ‖(r : ℂ)‖ + ‖(s : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs] using hrs
  refine (summable_norm_discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k ht hrsC).congr fun p ↦ ?_
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]

/-- Power-series expansion of `discreteAppellF2₁` using `discreteAppellF2₁Term ... 1 1`. -/
theorem discreteAppellF2₁_eq_tsum_one (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ,
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p * x ^ p.1 * y ^ p.2 := by
  rw [discreteAppellF2₁_def]
  exact tsum_congr fun p ↦ by simp only [discreteAppellF2₁Term_def, one_pow, mul_one]

/-- Power-series expansion of `discreteAppellF2₂` using `discreteAppellF2₂Term ... 1 1`. -/
theorem discreteAppellF2₂_eq_tsum_one (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      ∑' p : ℕ × ℕ, discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p * x ^ p.1 * y ^ p.2 := by
  rw [discreteAppellF2₂_def]
  exact tsum_congr fun p ↦ by simp only [discreteAppellF2₂Term_def, one_pow, mul_one]

/-- Action of `α F + β θ F + γ φ F` on `discreteAppellF2₁` inside `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_eulerLin_of_summable (α β γ : ℂ)
    (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    α * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        β * eulerThetaX (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y +
        γ * eulerPhiY (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ∑' p : ℕ × ℕ,
        ((α + β * (p.1 : ℂ) + γ * (p.2 : ℂ)) *
          discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p) * x ^ p.1 * y ^ p.2 := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)
  have hw := discreteAppellF2₁_coeff_hw a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
  have hfun : ∀ u v : ℂ, discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v =
      ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * v ^ p.2 := fun u v ↦
    discreteAppellF2₁_eq_tsum_one a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v
  simp_rw [hfun, eulerThetaX_def, eulerPhiY_def]
  exact bivariate_eulerLin_eq α β γ w hw hxy

/-- Action of `α F + β θ F + γ φ F` on `discreteAppellF2₂` inside `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_eulerLin_of_summable (α β γ : ℂ)
    (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (ht : k = 0 ∨ ∃ n : ℕ, t = n)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    α * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y +
        β * eulerThetaX (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v) x y +
        γ * eulerPhiY (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v) x y =
      ∑' p : ℕ × ℕ,
        ((α + β * (p.1 : ℂ) + γ * (p.2 : ℂ)) *
          discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p) * x ^ p.1 * y ^ p.2 := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n)
  have hw := discreteAppellF2₂_coeff_hw a b₁ b₂ c₁ c₂ t k ht
  have hfun : ∀ u v : ℂ, discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v =
      ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * v ^ p.2 := fun u v ↦
    discreteAppellF2₂_eq_tsum_one a b₁ b₂ c₁ c₂ t k u v
  simp_rw [hfun, eulerThetaX_def, eulerPhiY_def]
  exact bivariate_eulerLin_eq α β γ w hw hxy

/-- Commutation of first-order Euler linear operators on `discreteAppellF2₁` for `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_eulerLin_comm_of_summable (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ)
    (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    let L : ℂ → ℂ → ℂ → (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ :=
      fun α β γ G u v ↦ α * G u v + β * eulerThetaX G u v + γ * eulerPhiY G u v
    L α₁ β₁ γ₁ (L α₂ β₂ γ₂ (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v)) x y =
      L α₂ β₂ γ₂ (L α₁ β₁ γ₁
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v)) x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)
  have hw := discreteAppellF2₁_coeff_hw a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
  have hF : ∀ u v : ℂ, ‖u‖ + ‖v‖ < 1 →
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v =
        ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * v ^ p.2 := fun u v _ ↦
    discreteAppellF2₁_eq_tsum_one a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v
  simpa only [eulerThetaX_def, eulerPhiY_def] using
    bivariate_eulerLin_comm α₁ β₁ γ₁ α₂ β₂ γ₂ w hw
      (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) hF hxy

/-- Commutation of first-order Euler linear operators on `discreteAppellF2₂` for `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_eulerLin_comm_of_summable (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ)
    (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (ht : k = 0 ∨ ∃ n : ℕ, t = n)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    let L : ℂ → ℂ → ℂ → (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ :=
      fun α β γ G u v ↦ α * G u v + β * eulerThetaX G u v + γ * eulerPhiY G u v
    L α₁ β₁ γ₁ (L α₂ β₂ γ₂ (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v)) x y =
      L α₂ β₂ γ₂ (L α₁ β₁ γ₁ (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v)) x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n)
  have hw := discreteAppellF2₂_coeff_hw a b₁ b₂ c₁ c₂ t k ht
  have hF : ∀ u v : ℂ, ‖u‖ + ‖v‖ < 1 →
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v =
        ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * v ^ p.2 := fun u v _ ↦
    discreteAppellF2₂_eq_tsum_one a b₁ b₂ c₁ c₂ t k u v
  simpa only [eulerThetaX_def, eulerPhiY_def] using
    bivariate_eulerLin_comm α₁ β₁ γ₁ α₂ β₂ γ₂ w hw
      (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v) hF hxy

end Papers.arxiv_2401_06501

end
