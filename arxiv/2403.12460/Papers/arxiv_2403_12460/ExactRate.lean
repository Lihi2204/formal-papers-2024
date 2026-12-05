module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12460.PrimalDual

/-!
# Exact- and Noisy-Data Convergence Rates under the Benchmark Source Condition

Primal-dual Lyapunov rate constant $\eta$, $O((n + 1)^{-1})$ exact-data mean-square convergence
rate, and $O(\delta)$ noisy-data convergence rate under linear a priori stopping rules for the
benchmark source condition $x^\dagger - x_0 = A^* \lambda^\dagger$, formalizing the second half of
Section 3 of Qinian Jin and Liuhong Chen, *"Stochastic variance reduced gradient method for linear
ill-posed inverse problems"* (`main.tex`, `arXiv:2403.12460v1`),
under standard Lean axioms.

## Main declarations

- **Rate constant $\eta$ and $O((n + 1)^{-1})$ exact-data convergence rate**: `svrgRateEta`,
  `svrgRateEta_def`, `svrgRateEta_pos`, `expect_norm_svrgOuter_sub_sq_le_div_succ`.
- **Noisy-data rate constant $C_1$ and $O(\delta)$ stopping-rule convergence rates**:
  `svrgRateConst`, `svrgRateConst_def`, `svrgRateConst_pos`, `svrgRateConst_nonneg`,
  `svrgRateConst_eq`, `expect_norm_svrgOuter_noisy_sub_sq_le`,
  `expect_norm_svrgOuter_noisy_sub_sq_le_of_scaling`,
  `expect_norm_svrgOuter_floor_inv_sub_sq_le`,
  `eventually_expect_norm_svrgOuter_sub_sq_le_of_tendsto_mul`,
  `eventually_expect_norm_svrgOuter_sub_sq_le_of_isTheta`,
  `isBigO_expect_norm_svrgOuter_sub_sq_of_isTheta`.

## Source correspondence

- Section 3 (Lemma 3.3, equation `(3.4)` `\label{SVRG.9}`, lines 641–696):
  $O((n + 1)^{-1})$ mean-square error bound for exact-data SVRG iterates under the benchmark source
  condition.
- Section 3 (Theorem 3.4, lines 700–734): non-asymptotic noisy mean-square
  error bound, explicit seven-parameter rate constant $C_1$, and $O(\delta)$ convergence rate under
  stopping rules $n_\delta = \lfloor \delta^{-1} \rfloor$, $n_\delta \sim \delta^{-1}$, and
  $n_\delta = \Theta(\delta^{-1})$.

## Formalization Notes

1. **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279)**: variance bounds use
   `maxSqOpNorm A` ($\max_i \|A_i\|^2$).
2. **Factor of $2$ in the noisy mean-square bound (`\label{svrg.thm}`, lines 724–731)**: combining
   $\mathbb{E}[\|x_n^\delta - x^\dagger\|^2] \le 2 \mathbb{E}[\|x_n^\delta - x_n\|^2] +
   2 \mathbb{E}[\|x_n - x^\dagger\|^2]$ with the exact-data rate and data-stability bounds gives
   $\frac{\|x_0 - x^\dagger\|^2 + \eta \|\lambda^\dagger\|^2}{\gamma_0 \eta (n + 1)} +
   2 C_0 n \delta^2$, retaining the factor $2$ omitted on line 730.
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

section RateConst

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Primal-dual Lyapunov coupling parameter
$\eta = \min\{\frac{1 - \gamma_1 L}{\gamma_1},
\frac{2 \gamma_0 - \gamma_0^2 \|A\|^2 - 2 m \gamma_1^2 L / N}{\gamma_0^2 + 2 m \gamma_1^2 / N}\}$
with $L = \max_i \|A_i\|^2$. -/
noncomputable def svrgRateEta [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (γ₀ γ₁ : ℝ) : ℝ :=
  min ((1 - γ₁ * maxSqOpNorm A) / γ₁)
    ((2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
        2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) /
      (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)))

theorem svrgRateEta_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (γ₀ γ₁ : ℝ) :
    svrgRateEta A m γ₀ γ₁ =
      min ((1 - γ₁ * maxSqOpNorm A) / γ₁)
        ((2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
            2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) /
          (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ))) := by rfl

/-- `svrgRateEta A m γ₀ γ₁` is strictly positive whenever `γ₀ > 0`, `γ₁ > 0`, and the step-size
inequalities hold. -/
theorem svrgRateEta_pos [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) :
    0 < svrgRateEta A m γ₀ γ₁ := by
  rw [svrgRateEta_def]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hden : 0 < γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ₀) (by positivity)
  exact lt_min (div_pos hL₁ hγ₁) (div_pos hL₀ hden)

end RateConst

section ExactConvergenceRate

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Exact-data $O((n + 1)^{-1})$ mean-square convergence rate
$\mathbb{E}[\|x_n - x^\dagger\|^2] \le
\frac{\|x_0 - x^\dagger\|^2 + \eta \|\lambda^\dagger\|^2}{2 \gamma_0 \eta (n + 1)}$
under $A x^\dagger = y$ and the benchmark source condition $x^\dagger - x_0 = A^* \lambda^\dagger$.
-/
theorem expect_norm_svrgOuter_sub_sq_le_div_succ [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {x₀ xdag : X} {lamdag : PiLp 2 Y} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag) (n : ℕ) :
    ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      (‖x₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamdag‖ ^ 2) /
        (2 * γ₀ * svrgRateEta A m γ₀ γ₁ * ((n : ℝ) + 1)) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let η := svrgRateEta A m γ₀ γ₁
  have hη_pos : 0 < η := svrgRateEta_pos hγ₀ hγ₁ hL₁ hL₀
  let E_err : ℕ → ℝ := fun l ↦ ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ l ω - xdag‖ ^ 2 ∂sampleMeasure N
  let E_lam : ℕ → ℝ :=
    fun l ↦ ∫ ω, ‖svrgDualOuter A y m γ₀ γ₁ x₀ l ω - lamdag‖ ^ 2 ∂sampleMeasure N
  let Δ : ℕ → ℝ := fun l ↦ E_err l + η * E_lam l
  have hlyap (l : ℕ) : 2 * γ₀ * η * E_err l ≤ Δ l - Δ (l + 1) := by
    have hp := expect_norm_svrgOuter_sub_sol_sq_succ_le hxdag m γ₀ γ₁ x₀ l
    have hd := mul_le_mul_of_nonneg_left
      (expect_norm_svrgDualOuter_sub_sq_succ_le hxdag hsc m γ₀ γ₁ l) hη_pos.le
    have hη_le₁ : η ≤ (1 - γ₁ * maxSqOpNorm A) / γ₁ := by
      dsimp only [η]; rw [svrgRateEta_def]; exact min_le_left _ _
    have hη_le₀ : η ≤
        (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
            2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) /
          (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)) := by
      dsimp only [η]; rw [svrgRateEta_def]; exact min_le_right _ _
    have hc₁_le : η * (2 * γ₁ ^ 2 / (N : ℝ)) ≤
        2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ) :=
      (mul_le_mul_of_nonneg_right hη_le₁ (by positivity)).trans_eq (by field_simp [hγ₁.ne', hN.ne'])
    have hc₀_le : η * (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)) ≤
        2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) :=
      (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ₀) (by positivity))).mp hη_le₀
    have hsum_r_nn : 0 ≤ ∑ k ∈ Finset.range m,
        ∫ ω, ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ l k ω) - y‖ ^ 2 ∂sampleMeasure N :=
      Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hrn_nn : 0 ≤ ∫ ω, ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ l ω) - y‖ ^ 2 ∂sampleMeasure N :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_e_nn : 0 ≤ ∑ k ∈ Finset.range m,
        ∫ ω, ‖svrgInner A y m γ₀ γ₁ x₀ l k ω - xdag‖ ^ 2 ∂sampleMeasure N :=
      Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hterm_r₁ := mul_le_mul_of_nonneg_right hc₁_le hsum_r_nn
    have hterm_r₀ := mul_le_mul_of_nonneg_right hc₀_le hrn_nn
    have hterm_e := mul_nonneg hη_pos.le (mul_nonneg (by positivity : 0 ≤ 2 * γ₁ / (N : ℝ))
      hsum_e_nn)
    dsimp only [Δ, E_err, E_lam]; linarith
  have hsum_lyap : 2 * γ₀ * η * (∑ l ∈ Finset.range (n + 1), E_err l) ≤ Δ 0 - Δ (n + 1) := by
    induction n with
    | zero => simpa using hlyap 0
    | succ k ih => rw [Finset.sum_range_succ, mul_add]; have hk := hlyap (k + 1); linarith
  have hΔ_nn : 0 ≤ Δ (n + 1) := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hη_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
  have hΔ₀ : Δ 0 = ‖x₀ - xdag‖ ^ 2 + η * ‖lamdag‖ ^ 2 := by simp [Δ, E_err, E_lam]
  have hanti := expect_norm_svrgOuter_sub_sol_sq_antitone hxdag hγ₁ hL₁ hL₀ x₀
  have hlower : ((n : ℝ) + 1) * E_err n ≤ ∑ l ∈ Finset.range (n + 1), E_err l := by
    calc
      ((n : ℝ) + 1) * E_err n = ∑ _l ∈ Finset.range (n + 1), E_err n := by simp [nsmul_eq_mul]
      _ ≤ ∑ l ∈ Finset.range (n + 1), E_err l :=
        Finset.sum_le_sum fun l hl ↦ hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have hprod_le : (2 * γ₀ * η * ((n : ℝ) + 1)) * E_err n ≤ ‖x₀ - xdag‖ ^ 2 + η * ‖lamdag‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 2 * γ₀ * η)
    linarith [show (2 * γ₀ * η * ((n : ℝ) + 1)) * E_err n =
      2 * γ₀ * η * (((n : ℝ) + 1) * E_err n) by ring]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hprod_le)

end ExactConvergenceRate

section NoisyConvergenceRate

/-- Explicit noisy-data convergence rate constant $C_1$ defined purely from the seven scalar
parameters $\gamma_0$, $\gamma_1$, $\|A\|$, $L$, the ratio $m / N$, $\|x_0 - x^\dagger\|$, and
$\|\lambda^\dagger\|$. -/
noncomputable def svrgRateConst (γ₀ γ₁ normA L ratio normInit normDual : ℝ) : ℝ :=
  let η₀ := min ((1 - γ₁ * L) / γ₁)
    ((2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) / (γ₀ ^ 2 + 2 * ratio * γ₁ ^ 2))
  let C₀ := γ₀ ^ 2 / (2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) +
    ratio * γ₁ / (2 * (1 - γ₁ * L))
  (normInit ^ 2 + η₀ * normDual ^ 2) / (γ₀ * η₀) + 2 * C₀

theorem svrgRateConst_def (γ₀ γ₁ normA L ratio normInit normDual : ℝ) :
    svrgRateConst γ₀ γ₁ normA L ratio normInit normDual =
      let η₀ := min ((1 - γ₁ * L) / γ₁)
        ((2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) / (γ₀ ^ 2 + 2 * ratio * γ₁ ^ 2))
      let C₀ := γ₀ ^ 2 / (2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) +
        ratio * γ₁ / (2 * (1 - γ₁ * L))
      (normInit ^ 2 + η₀ * normDual ^ 2) / (γ₀ * η₀) + 2 * C₀ := by rfl

/-- `svrgRateConst` is strictly positive whenever `γ₀ > 0`, `γ₁ > 0`, `ratio ≥ 0`, and the two
step-size denominators are strictly positive. -/
theorem svrgRateConst_pos {γ₀ γ₁ normA L ratio : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hratio : 0 ≤ ratio) (hL₁ : 0 < 1 - γ₁ * L)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) (normInit normDual : ℝ) :
    0 < svrgRateConst γ₀ γ₁ normA L ratio normInit normDual := by
  rw [svrgRateConst_def]
  let η₀ := min ((1 - γ₁ * L) / γ₁)
    ((2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) / (γ₀ ^ 2 + 2 * ratio * γ₁ ^ 2))
  have hη₀ : 0 < η₀ := lt_min (div_pos hL₁ hγ₁)
    (div_pos hL₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ₀) (by positivity)))
  have ht₁ : 0 ≤ (normInit ^ 2 + η₀ * normDual ^ 2) / (γ₀ * η₀) :=
    div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hη₀.le (sq_nonneg _))) (mul_pos hγ₀ hη₀).le
  have ht₂ : 0 < γ₀ ^ 2 / (2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) :=
    div_pos (sq_pos_of_pos hγ₀) hL₀
  have ht₃ : 0 ≤ ratio * γ₁ / (2 * (1 - γ₁ * L)) := by positivity
  dsimp only [η₀] at ht₁ ⊢
  linarith

/-- `svrgRateConst` is nonnegative whenever `γ₀ > 0`, `γ₁ > 0`, `ratio ≥ 0`, and the two
step-size denominators are strictly positive. -/
theorem svrgRateConst_nonneg {γ₀ γ₁ normA L ratio : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hratio : 0 ≤ ratio) (hL₁ : 0 < 1 - γ₁ * L)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * normA ^ 2 - 2 * ratio * γ₁ ^ 2 * L) (normInit normDual : ℝ) :
    0 ≤ svrgRateConst γ₀ γ₁ normA L ratio normInit normDual := by
  exact (svrgRateConst_pos hγ₀ hγ₁ hratio hL₁ hL₀ normInit normDual).le

section RateConstBridge

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Evaluation of `svrgRateConst` on `‖piLp2 A‖`, `maxSqOpNorm A`, and `(m : ℝ) / (N : ℝ)` in
terms of `svrgRateEta` and `svrgStabilityConst`. -/
theorem svrgRateConst_eq [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (γ₀ γ₁ normInit normDual : ℝ) :
    svrgRateConst γ₀ γ₁ ‖piLp2 A‖ (maxSqOpNorm A) ((m : ℝ) / (N : ℝ)) normInit normDual =
      (normInit ^ 2 + svrgRateEta A m γ₀ γ₁ * normDual ^ 2) / (γ₀ * svrgRateEta A m γ₀ γ₁) +
      2 * svrgStabilityConst A m γ₀ γ₁ := by
  rw [svrgRateConst_def, svrgRateEta_def, svrgStabilityConst_def]
  have h₁ : 2 * ((m : ℝ) / (N : ℝ)) * γ₁ ^ 2 * maxSqOpNorm A =
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) := by ring
  have h₂ : 2 * ((m : ℝ) / (N : ℝ)) * γ₁ ^ 2 = 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ) := by ring
  have h₃ : (m : ℝ) / (N : ℝ) * γ₁ / (2 * (1 - γ₁ * maxSqOpNorm A)) =
      (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) := by
    rw [div_mul_eq_mul_div, div_div]; congr 1; ring
  dsimp only; rw [h₁, h₂, h₃]

end RateConstBridge

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Non-asymptotic noisy-data mean-square error bound
$\mathbb{E}[\|x_n^\delta - x^\dagger\|^2] \le
\frac{\|x_0 - x^\dagger\|^2 + \eta \|\lambda^\dagger\|^2}{\gamma_0 \eta (n + 1)} + 2 C_0 n \delta^2$
at arbitrary epoch $n \ge 0$ under $\|y^\delta - y\| \le \delta$, $A x^\dagger = y$, and
$x^\dagger - x_0 = A^* \lambda^\dagger$. -/
theorem expect_norm_svrgOuter_noisy_sub_sq_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {x₀ xdag : X} {lamdag : PiLp 2 Y} {m : ℕ} {δ γ₀ γ₁ : ℝ}
    (hyδ : ‖yδ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag) (n : ℕ) :
    ∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      (‖x₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamdag‖ ^ 2) /
        (γ₀ * svrgRateEta A m γ₀ γ₁ * ((n : ℝ) + 1)) +
      2 * svrgStabilityConst A m γ₀ γ₁ * (n : ℝ) * δ ^ 2 := by
  have hint_lhs : Integrable (fun ω ↦ ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A yδ m γ₀ γ₁ x₀ n).comp fun z ↦ ‖z - xdag‖ ^ 2)
  have hint₁ : Integrable
      (fun ω ↦ 2 * ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2)
      (sampleMeasure N) := (DependsOnFinset.integrable
    (((dependsOnFinset_svrgOuter A yδ m γ₀ γ₁ x₀ n).comp₂
      (dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n) (· - ·)).comp fun z ↦ ‖z‖ ^ 2)).const_mul 2
  have hint₂ : Integrable (fun ω ↦ 2 * ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2)
      (sampleMeasure N) := (DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun z ↦ ‖z - xdag‖ ^ 2)).const_mul 2
  have hpnt (ω : SamplePath N) :
      ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ≤
        2 * ‖svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω‖ ^ 2 +
          2 * ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 := by
    let a := svrgOuter A yδ m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ x₀ n ω
    let b := svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag
    have hrew : svrgOuter A yδ m γ₀ γ₁ x₀ n ω - xdag = a + b := by dsimp only [a, b]; abel
    rw [hrew]
    have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hmono := integral_mono hint_lhs (hint₁.add hint₂) hpnt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul] at hmono
  have hstab := expect_norm_svrgOuter_sub_sq_le hyδ hγ₀ hγ₁ hL₁ hL₀ x₀ n
  have hexact := expect_norm_svrgOuter_sub_sq_le_div_succ hγ₀ hγ₁ hL₁ hL₀ hxdag hsc n
  have htwo : 2 * ((‖x₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamdag‖ ^ 2) /
      (2 * γ₀ * svrgRateEta A m γ₀ γ₁ * ((n : ℝ) + 1))) =
      (‖x₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamdag‖ ^ 2) /
        (γ₀ * svrgRateEta A m γ₀ γ₁ * ((n : ℝ) + 1)) := by
    have hη : 0 < svrgRateEta A m γ₀ γ₁ := svrgRateEta_pos hγ₀ hγ₁ hL₁ hL₀
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hγ₀.ne', hη.ne', hn.ne']
  linarith

/-- Non-asymptotic $O(\delta)$ mean-square error bound under a two-sided linear stopping rule
$c_1 \le (n_\delta + 1) \delta$ and $n_\delta \delta \le c_2$ with $c_1 > 0$. -/
theorem expect_norm_svrgOuter_noisy_sub_sq_le_of_scaling [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y yδ : PiLp 2 Y} {x₀ xdag : X} {lamdag : PiLp 2 Y}
    {m nδ : ℕ} {δ γ₀ γ₁ c₁ c₂ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag)
    (hc₁ : 0 < c₁) (hlow : c₁ ≤ ((nδ : ℝ) + 1) * δ) (hupp : (nδ : ℝ) * δ ≤ c₂) :
    ∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ x₀ nδ ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      max c₁⁻¹ c₂ *
        svrgRateConst γ₀ γ₁ ‖piLp2 A‖ (maxSqOpNorm A)
          ((m : ℝ) / (N : ℝ)) ‖x₀ - xdag‖ ‖lamdag‖ * δ := by
  have hn_pos : (0 : ℝ) < (nδ : ℝ) + 1 := by positivity
  have hδ : 0 < δ := (mul_pos_iff_of_pos_left hn_pos).mp (hc₁.trans_le hlow)
  have hη : 0 < svrgRateEta A m γ₀ γ₁ := svrgRateEta_pos hγ₀ hγ₁ hL₁ hL₀
  let K := (‖x₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamdag‖ ^ 2) / (γ₀ * svrgRateEta A m γ₀ γ₁)
  let B := 2 * svrgStabilityConst A m γ₀ γ₁
  have hK_nn : 0 ≤ K := div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hη.le (sq_nonneg _)))
    (mul_pos hγ₀ hη).le
  have hB_nn : 0 ≤ B := mul_nonneg zero_le_two (svrgStabilityConst_nonneg hγ₁.le hL₁ hL₀)
  have hbase := expect_norm_svrgOuter_noisy_sub_sq_le hyδ hγ₀ hγ₁ hL₁ hL₀ hxdag hsc nδ
  have hdiv : (‖x₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamdag‖ ^ 2) /
      (γ₀ * svrgRateEta A m γ₀ γ₁ * ((nδ : ℝ) + 1)) = K / ((nδ : ℝ) + 1) := by
    dsimp only [K]; rw [div_div]
  rw [hdiv] at hbase
  have ht₁ : K / ((nδ : ℝ) + 1) ≤ max c₁⁻¹ c₂ * K * δ := by
    rw [div_le_iff₀ hn_pos]
    have h₁ : 1 ≤ c₁⁻¹ * (((nδ : ℝ) + 1) * δ) := (inv_mul_cancel₀ hc₁.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc₁.le))
    have h₂ : c₁⁻¹ * (((nδ : ℝ) + 1) * δ) ≤ max c₁⁻¹ c₂ * (((nδ : ℝ) + 1) * δ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hn_pos hδ).le
    linarith [mul_le_mul_of_nonneg_left (h₁.trans h₂) hK_nn]
  have ht₂ : B * (nδ : ℝ) * δ ^ 2 ≤ max c₁⁻¹ c₂ * B * δ := by
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hupp.trans (le_max_right c₁⁻¹ c₂)) hδ.le) hB_nn
    linarith
  rw [svrgRateConst_eq]
  change _ ≤ max c₁⁻¹ c₂ * (K + B) * δ
  linarith

/-- Non-asymptotic $O(\delta)$ mean-square convergence rate for the concrete stopping rule
$n_\delta = \lfloor \delta^{-1} \rfloor$, valid for every $\delta > 0$. -/
theorem expect_norm_svrgOuter_floor_inv_sub_sq_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {x₀ xdag : X} {lamdag : PiLp 2 Y} {m : ℕ} {δ γ₀ γ₁ : ℝ}
    (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag) :
    ∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ x₀ ⌊δ⁻¹⌋₊ ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      svrgRateConst γ₀ γ₁ ‖piLp2 A‖ (maxSqOpNorm A)
        ((m : ℝ) / (N : ℝ)) ‖x₀ - xdag‖ ‖lamdag‖ * δ := by
  have hlow : (1 : ℝ) ≤ ((⌊δ⁻¹⌋₊ : ℝ) + 1) * δ := (inv_mul_cancel₀ hδ.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one δ⁻¹).le hδ.le)
  have hupp : (⌊δ⁻¹⌋₊ : ℝ) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hδ.le)) hδ.le).trans_eq
      (inv_mul_cancel₀ hδ.ne')
  simpa using expect_norm_svrgOuter_noisy_sub_sq_le_of_scaling hyδ hγ₀ hγ₁ hL₁ hL₀ hxdag hsc
    zero_lt_one hlow hupp

/-- Eventual $O(\delta)$ mean-square error bound as $\delta \to 0^+$ under the asymptotic stopping
rule $n_\delta \delta \to 1$ ($n_\delta \sim \delta^{-1}$). -/
theorem eventually_expect_norm_svrgOuter_sub_sq_le_of_tendsto_mul [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {yδ : ℝ → PiLp 2 Y} {x₀ xdag : X}
    {lamdag : PiLp 2 Y} {m : ℕ} {γ₀ γ₁ : ℝ} {nδ : ℝ → ℕ}
    (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag)
    (hnδ : Filter.Tendsto (fun δ : ℝ ↦ (nδ δ : ℝ) * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∫ ω, ‖svrgOuter A (yδ δ) m γ₀ γ₁ x₀ (nδ δ) ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
        2 * svrgRateConst γ₀ γ₁ ‖piLp2 A‖ (maxSqOpNorm A)
          ((m : ℝ) / (N : ℝ)) ‖x₀ - xdag‖ ‖lamdag‖ * δ := by
  have hev := hnδ.eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [self_mem_nhdsWithin, hev] with δ hδ hIoo
  have hδ_pos : 0 < δ := hδ
  have h := expect_norm_svrgOuter_noisy_sub_sq_le_of_scaling (hyδ δ hδ_pos) hγ₀ hγ₁ hL₁ hL₀
    hxdag hsc (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [hIoo.1]) hIoo.2.le
  rwa [show max (1 / 2 : ℝ)⁻¹ 2 = 2 by norm_num] at h

/-- Eventual $O(\delta)$ mean-square error bound as $\delta \to 0^+$ for any stopping rule of order
$n_\delta = \Theta(\delta^{-1})$. -/
theorem eventually_expect_norm_svrgOuter_sub_sq_le_of_isTheta [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {yδ : ℝ → PiLp 2 Y} {x₀ xdag : X}
    {lamdag : PiLp 2 Y} {m : ℕ} {γ₀ γ₁ : ℝ} {nδ : ℝ → ℕ}
    (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag)
    (hnδ : (fun δ : ℝ ↦ (nδ δ : ℝ)) =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹)) :
    ∃ C₁ > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∫ ω, ‖svrgOuter A (yδ δ) m γ₀ γ₁ x₀ (nδ δ) ω - xdag‖ ^ 2 ∂sampleMeasure N ≤ C₁ * δ := by
  obtain ⟨c₂, _, hc₂⟩ := Asymptotics.isBigO_iff'.mp hnδ.1
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := Asymptotics.isBigO_iff''.mp hnδ.2
  have hL₀' : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * ((m : ℝ) / (N : ℝ)) * γ₁ ^ 2 * maxSqOpNorm A := by
    convert hL₀ using 1; ring
  have hC_pos := svrgRateConst_pos hγ₀ hγ₁ (by positivity) hL₁ hL₀' ‖x₀ - xdag‖ ‖lamdag‖
  refine ⟨max c₁⁻¹ c₂ * svrgRateConst γ₀ γ₁ ‖piLp2 A‖
    (maxSqOpNorm A) ((m : ℝ) / (N : ℝ)) ‖x₀ - xdag‖ ‖lamdag‖,
    mul_pos (lt_max_of_lt_left (inv_pos.mpr hc₁_pos)) hC_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc₁, hc₂] with δ hδ hc₁δ hc₂δ
  have hδ_pos : 0 < δ := hδ
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hc₁δ hc₂δ
  have hlow : c₁ ≤ ((nδ δ : ℝ) + 1) * δ := by
    have h₁ : c₁ ≤ (nδ δ : ℝ) * δ :=
      (by field_simp [hδ_pos.ne'] : c₁ = c₁ * δ⁻¹ * δ).trans_le
        (mul_le_mul_of_nonneg_right hc₁δ hδ_pos.le)
    linarith
  have hupp : (nδ δ : ℝ) * δ ≤ c₂ :=
    (mul_le_mul_of_nonneg_right hc₂δ hδ_pos.le).trans_eq (by field_simp [hδ_pos.ne'])
  exact expect_norm_svrgOuter_noisy_sub_sq_le_of_scaling (hyδ δ hδ_pos) hγ₀ hγ₁ hL₁ hL₀
    hxdag hsc hc₁_pos hlow hupp

/-- Landau big-$O$ formulation $\mathbb{E}[\|x_{n_\delta}^\delta - x^\dagger\|^2] = O(\delta)$ as
$\delta \to 0^+$ for any stopping rule $n_\delta = \Theta(\delta^{-1})$. -/
theorem isBigO_expect_norm_svrgOuter_sub_sq_of_isTheta [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {yδ : ℝ → PiLp 2 Y} {x₀ xdag : X}
    {lamdag : PiLp 2 Y} {m : ℕ} {γ₀ γ₁ : ℝ} {nδ : ℝ → ℕ}
    (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag)
    (hnδ : (fun δ : ℝ ↦ (nδ δ : ℝ)) =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹)) :
    (fun δ : ℝ ↦ ∫ ω, ‖svrgOuter A (yδ δ) m γ₀ γ₁ x₀ (nδ δ) ω - xdag‖ ^ 2 ∂sampleMeasure N)
      =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  obtain ⟨C₁, _, hC₁⟩ := eventually_expect_norm_svrgOuter_sub_sq_le_of_isTheta hyδ hγ₀ hγ₁ hL₁
    hL₀ hxdag hsc hnδ
  refine Asymptotics.IsBigO.of_bound C₁ ?_
  filter_upwards [self_mem_nhdsWithin, hC₁] with δ hδ hle
  have hδ_pos : 0 < δ := hδ
  rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), id_eq,
    Real.norm_of_nonneg hδ_pos.le]

end NoisyConvergenceRate

end Papers.arxiv_2403_12460
