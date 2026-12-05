module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Analysis of error
   propagation in the RK3GL2 method", arXiv:2408.07186, https://arxiv.org/abs/2408.07186.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07186.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-Step Error Propagation and RK3 Increment Derivative

Formalization of Section 2.3 and the Appendix of J. S. C. Prentice,
*Analysis of error propagation in the RK3GL2 method* (`arXiv:2408.07186`):
- Mean-value linearization of the one-step global error recurrence
  $\Delta_{k+1} = \varepsilon_{k+1} + \alpha_k \Delta_k$ with $\alpha_k = 1 + h_k F_y(x_k, \xi_k)$.
- Explicit unrolled global error expressions for $\Delta_1, \Delta_2, \Delta_3, \Delta_4$.
- General finite-product expansion
  $\Delta_n = \sum_{j=1}^n \left(\prod_{k=j}^{n-1} \alpha_k\right) \varepsilon_j$ and its
  inverted-end-factor form
  $\Delta_n = \sum_{j=1}^n \left(\frac{1}{\alpha_n} \prod_{k=j}^n \alpha_k\right) \varepsilon_j$.
- Classical order-$r$ global error accumulation $\Delta_n = \overline{\beta}(b - a) h^r$ when
  $\alpha_k = 1$, $\varepsilon_j = \beta_j h^{r+1}$, and $n h = b - a$.
- Chain-rule partial derivatives with respect to $y$ for Ralston's 3-stage explicit RK3 stages
  and increment function $F(x, y)$, together with an explicit discrepancy witness for the
  Appendix formula.

## Main declarations
- `exists_oneStep_mvt_factor`: MVT existence of $\xi_k$ and linearized step recurrence for
  $\Delta_{k+1}$.
- `oneStepGlobalError_one`, `oneStepGlobalError_two`, `oneStepGlobalError_three`,
  `oneStepGlobalError_four`: explicit unrolled expansions of $\Delta_1, \Delta_2, \Delta_3$,
  and $\Delta_4$.
- `oneStepGlobalError_eq_sum_prod`, `oneStepGlobalError_eq_sum_inv_prod`: general product and
  inverse-terminal-factor formulas for $\Delta_n$.
- `oneStepGlobalError_order_r_accumulation`: classical order-$r$ accumulation identity.
- `hasDerivAt_rk3Stage2`, `hasDerivAt_rk3Stage3`, `hasDerivAt_rk3Increment`,
  `hasDerivAt_mul_rk3Increment`: exact chain-rule derivatives of the RK3 stages, increment $F$,
  and scaled increment $h F$ with respect to $y$.
- `appendix_formula_discrepancy_witness`: explicit evaluation showing the Appendix formula for
  $F_y(x, y)$ differs from `rk3IncrementDerivY`.

## Source correspondence
- `RK4GL2_error_prop.tex` (`arXiv:2408.07186`):
  - Section 2.3 (lines 146–180): `exists_oneStep_mvt_factor`, `oneStepGlobalError_one`,
    `oneStepGlobalError_two`, `oneStepGlobalError_three`, `oneStepGlobalError_four`.
  - Section 2.3 (lines 185–188): `oneStepGlobalError_eq_sum_prod`,
    `oneStepGlobalError_eq_sum_inv_prod`.
  - Section 2.3 (lines 201–209): `oneStepGlobalError_order_r_accumulation`.
  - Appendix (lines 523–540): `hasDerivAt_rk3Stage2`, `hasDerivAt_rk3Stage3`,
    `hasDerivAt_rk3Increment`, `hasDerivAt_mul_rk3Increment`,
    `appendix_formula_discrepancy_witness`.

## Formalization Notes
- In the Appendix of `RK4GL2_error_prop.tex` (lines 534–540), the formula displayed for
  $F_y(x, y)$ multiplies every $f_y$ occurrence by an extra factor of $h$ (computing
  $\partial_y (h F(x, y))$ rather than $\partial_y F(x, y)$) and evaluates the inner $f_y$ in the
  third term at $x + 3h/4$ instead of $x + h/2$. `hasDerivAt_rk3Increment` establishes the exact
  derivative `rk3IncrementDerivY`, and `appendix_formula_discrepancy_witness` exhibits the
  discrepancy at $f(x, y) = x y$, $x = 0$, $y = 0$ for both $h = 1$ ($5/8 \neq 11/16$) and
  $h = 2$ ($2 \neq 5$).
-/

public section

namespace Papers.arxiv_2408_07186

/-! ### Section 2.3: Mean-Value Step Linearization -/

/-- By Lagrange's mean value theorem applied to `z ↦ F (x k) (x (k + 1) - x k) z` between
`y k` and `w k`, there exists `ξ` strictly between `y k` and `w k` (or equal to `y k` when
`w k = y k`) such that `Δ_{k+1} = ε_{k+1} + (1 + h_k F_y(x_k, h_k, ξ)) Δ_k`. -/
theorem exists_oneStep_mvt_factor {F Fy : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {k : ℕ}
    (hw : w (k + 1) = oneStepUpdate F (x k) (x (k + 1) - x k) (w k))
    (hF : ∀ z : ℝ, HasDerivAt (F (x k) (x (k + 1) - x k)) (Fy (x k) (x (k + 1) - x k) z) z) :
    ∃ ξ : ℝ,
      ((w k ≠ y k → ξ ∈ Set.Ioo (min (y k) (w k)) (max (y k) (w k))) ∧
        (w k = y k → ξ = y k)) ∧
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k +
          (1 + (x (k + 1) - x k) * Fy (x k) (x (k + 1) - x k) ξ) * oneStepGlobalError w y k := by
  have hstep := oneStepGlobalError_succ_eq_sub_add_mul (y := y) hw
  by_cases hwy : w k = y k
  · refine ⟨y k, ⟨fun hne ↦ (hne hwy).elim, fun _ ↦ rfl⟩, ?_⟩
    rw [hstep]
    simp [oneStepGlobalError_apply, hwy]
  · rcases lt_trichotomy (y k) (w k) with hyw | heq | hwy_lt
    · have hcont : ContinuousOn (F (x k) (x (k + 1) - x k)) (Set.Icc (y k) (w k)) :=
        fun z _ ↦ (hF z).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Set.Ioo (y k) (w k),
          HasDerivAt (F (x k) (x (k + 1) - x k)) (Fy (x k) (x (k + 1) - x k) z) z :=
        fun z _ ↦ hF z
      obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
        exists_hasDerivAt_eq_slope (F (x k) (x (k + 1) - x k))
          (Fy (x k) (x (k + 1) - x k)) hyw hcont hdiff
      have hne : w k - y k ≠ 0 := sub_ne_zero.mpr hwy
      have hdiff_val :
          F (x k) (x (k + 1) - x k) (w k) - F (x k) (x (k + 1) - x k) (y k) =
            Fy (x k) (x (k + 1) - x k) ξ * (w k - y k) := by
        rw [hξ_slope]
        field_simp [hne]
      refine ⟨ξ, ⟨fun _ ↦ ?_, fun heq' ↦ (hwy heq').elim⟩, ?_⟩
      · rwa [min_eq_left (le_of_lt hyw), max_eq_right (le_of_lt hyw)]
      · rw [hstep, hdiff_val, oneStepGlobalError_apply]
        ring
    · exact (hwy heq.symm).elim
    · have hcont : ContinuousOn (F (x k) (x (k + 1) - x k)) (Set.Icc (w k) (y k)) :=
        fun z _ ↦ (hF z).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Set.Ioo (w k) (y k),
          HasDerivAt (F (x k) (x (k + 1) - x k)) (Fy (x k) (x (k + 1) - x k) z) z :=
        fun z _ ↦ hF z
      obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
        exists_hasDerivAt_eq_slope (F (x k) (x (k + 1) - x k))
          (Fy (x k) (x (k + 1) - x k)) hwy_lt hcont hdiff
      have hne : y k - w k ≠ 0 := sub_ne_zero.mpr (Ne.symm hwy)
      have hdiff_val :
          F (x k) (x (k + 1) - x k) (w k) - F (x k) (x (k + 1) - x k) (y k) =
            Fy (x k) (x (k + 1) - x k) ξ * (w k - y k) := by
        have h1 :
            F (x k) (x (k + 1) - x k) (y k) - F (x k) (x (k + 1) - x k) (w k) =
              Fy (x k) (x (k + 1) - x k) ξ * (y k - w k) := by
          rw [hξ_slope]
          field_simp [hne]
        linarith
      refine ⟨ξ, ⟨fun _ ↦ ?_, fun heq' ↦ (hwy heq').elim⟩, ?_⟩
      · rwa [min_eq_right (le_of_lt hwy_lt), max_eq_left (le_of_lt hwy_lt)]
      · rw [hstep, hdiff_val, oneStepGlobalError_apply]
        ring

/-! ### Section 2.3: Explicit Unrolled Global Errors `Δ_1, Δ_2, Δ_3, Δ_4` -/

/-- Explicit global error `Δ_1 = ε_1` at the first grid step when `w_0 = y_0`. -/
theorem oneStepGlobalError_one {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {α : ℕ → ℝ}
    (h0 : w 0 = y 0)
    (hrec : ∀ k < 1,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k) :
    oneStepGlobalError w y 1 = oneStepLocalError F x y 0 := by
  rw [hrec 0 (by omega)]
  simp [oneStepGlobalError_apply, h0]

/-- Explicit global error `Δ_2 = ε_2 + α_1 ε_1` at the second grid step when `w_0 = y_0`. -/
theorem oneStepGlobalError_two {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {α : ℕ → ℝ}
    (h0 : w 0 = y 0)
    (hrec : ∀ k < 2,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k) :
    oneStepGlobalError w y 2 =
      oneStepLocalError F x y 1 + α 1 * oneStepLocalError F x y 0 := by
  have h1 := oneStepGlobalError_one h0 (fun k hk ↦ hrec k (by omega))
  rw [hrec 1 (by omega), h1]

/-- Explicit global error `Δ_3 = ε_3 + α_2 ε_2 + α_2 α_1 ε_1` at the third grid step when
`w_0 = y_0`. -/
theorem oneStepGlobalError_three {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {α : ℕ → ℝ}
    (h0 : w 0 = y 0)
    (hrec : ∀ k < 3,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k) :
    oneStepGlobalError w y 3 =
      oneStepLocalError F x y 2 + α 2 * oneStepLocalError F x y 1 +
        α 2 * α 1 * oneStepLocalError F x y 0 := by
  have h2 := oneStepGlobalError_two h0 (fun k hk ↦ hrec k (by omega))
  rw [hrec 2 (by omega), h2]
  ring

/-- Explicit global error `Δ_4 = ε_4 + α_3 ε_3 + α_3 α_2 ε_2 + α_3 α_2 α_1 ε_1` at the fourth
grid step when `w_0 = y_0`. -/
theorem oneStepGlobalError_four {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {α : ℕ → ℝ}
    (h0 : w 0 = y 0)
    (hrec : ∀ k < 4,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k) :
    oneStepGlobalError w y 4 =
      oneStepLocalError F x y 3 + α 3 * oneStepLocalError F x y 2 +
        α 3 * α 2 * oneStepLocalError F x y 1 +
        α 3 * α 2 * α 1 * oneStepLocalError F x y 0 := by
  have h3 := oneStepGlobalError_three h0 (fun k hk ↦ hrec k (by omega))
  rw [hrec 3 (by omega), h3]
  ring

/-! ### Section 2.3: General Product Expansion and Order-`r` Accumulation -/

private lemma oneStepGlobalError_eq_sum_prod_aux {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ}
    {α : ℕ → ℝ} (h0 : w 0 = y 0) :
    ∀ n : ℕ,
      (∀ k < n,
        oneStepGlobalError w y (k + 1) =
          oneStepLocalError F x y k + α k * oneStepGlobalError w y k) →
      oneStepGlobalError w y n =
        ∑ j ∈ Finset.Icc 1 n, (∏ k ∈ Finset.Icc j (n - 1), α k) * oneStepLocalError F x y (j - 1)
  | 0, _ => by
      simp [oneStepGlobalError_apply, h0]
  | n + 1, hrec => by
      have ih := oneStepGlobalError_eq_sum_prod_aux h0 n (fun k hk ↦ hrec k (by omega))
      rw [hrec n (Nat.lt_succ_self n), ih]
      have hIcc_top : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_mem : n + 1 ∉ Finset.Icc 1 n := by
        simp
      rw [hIcc_top, Finset.sum_insert hnot_mem, Nat.add_sub_cancel]
      have hemp : Finset.Icc (n + 1) n = ∅ := by
        ext k
        simp
      rw [hemp, Finset.prod_empty, one_mul]
      refine congrArg (oneStepLocalError F x y n + ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hn1 : 1 ≤ n := by omega
      have hIcc_prod : Finset.Icc j n = insert n (Finset.Icc j (n - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_mem_prod : n ∉ Finset.Icc j (n - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc_prod, Finset.prod_insert hnot_mem_prod]
      ring

/-- General finite-product expansion of the global error `Δ_n` after `n ≥ 1` steps:
`Δ_n = ∑_{j=1}^n (∏_{k=j}^{n-1} α_k) ε_j`. -/
theorem oneStepGlobalError_eq_sum_prod {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {α : ℕ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (h0 : w 0 = y 0)
    (hrec : ∀ k < n,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k) :
    oneStepGlobalError w y n =
      ∑ j ∈ Finset.Icc 1 n,
        (∏ k ∈ Finset.Icc j (n - 1), α k) * oneStepLocalError F x y (j - 1) := by
  have _ := hn
  exact oneStepGlobalError_eq_sum_prod_aux h0 n hrec

/-- Inverted-terminal-factor form of the global error expansion when `α_n ≠ 0`:
`Δ_n = ∑_{j=1}^n ((1 / α_n) ∏_{k=j}^n α_k) ε_j`. -/
theorem oneStepGlobalError_eq_sum_inv_prod {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {α : ℕ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (h0 : w 0 = y 0) (hα : α n ≠ 0)
    (hrec : ∀ k < n,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k) :
    oneStepGlobalError w y n =
      ∑ j ∈ Finset.Icc 1 n,
        ((1 / α n) * ∏ k ∈ Finset.Icc j n, α k) * oneStepLocalError F x y (j - 1) := by
  rw [oneStepGlobalError_eq_sum_prod hn h0 hrec]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hIcc_prod : Finset.Icc j n = insert n (Finset.Icc j (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_mem : n ∉ Finset.Icc j (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc_prod, Finset.prod_insert hnot_mem]
  congr 1
  field_simp [hα]

/-- Classical order-`r` global error accumulation: when `α_k = 1` for all `k < n`, `n ≠ 0`,
`ε_j = β_j h^{r+1}` for `1 ≤ j ≤ n`, and `n h = b - a`, the global error satisfies
`Δ_n = ((1 / n) ∑_{j=1}^n β_j) (b - a) h^r`. -/
theorem oneStepGlobalError_order_r_accumulation {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ}
    {α β : ℕ → ℝ} {n r : ℕ} {h a b : ℝ} (hn : n ≠ 0) (h0 : w 0 = y 0)
    (hrec : ∀ k < n,
      oneStepGlobalError w y (k + 1) =
        oneStepLocalError F x y k + α k * oneStepGlobalError w y k)
    (hα : ∀ k < n, α k = 1)
    (hloc : ∀ j ∈ Finset.Icc 1 n, oneStepLocalError F x y (j - 1) = β j * h ^ (r + 1))
    (hstep : (n : ℝ) * h = b - a) :
    oneStepGlobalError w y n = ((1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, β j) * (b - a) * h ^ r := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [oneStepGlobalError_eq_sum_prod hn1 h0 hrec]
  have hsum :
      ∑ j ∈ Finset.Icc 1 n,
          (∏ k ∈ Finset.Icc j (n - 1), α k) * oneStepLocalError F x y (j - 1) =
        (∑ j ∈ Finset.Icc 1 n, β j) * h ^ (r + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hprod : ∏ k ∈ Finset.Icc j (n - 1), α k = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact hα k (by omega)
    rw [hprod, one_mul, hloc j hj]
  rw [hsum, ← hstep, pow_succ']
  field_simp [hn_real]

/-! ### Appendix: Chain-Rule Derivatives of Ralston's RK3 Stages and Increment -/

/-- Exact derivative with respect to `y` of the second RK3 stage `rk3Stage2 f h x` at `y`:
`∂_y [f(x + h/2, y + (h/2) f(x, y))] = f_y(x + h/2, y + (h/2) k_1/h) (1 + (h/2) f_y(x, y))`. -/
theorem hasDerivAt_rk3Stage2 {f fy : ℝ → ℝ → ℝ}
    (hf : ∀ t z : ℝ, HasDerivAt (f t) (fy t z) z) (h x y : ℝ) :
    HasDerivAt (rk3Stage2 f h x)
      (fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) * (1 + (h / 2) * fy x y)) y := by
  have hfn : rk3Stage2 f h x = fun z ↦ f (x + h / 2) (z + (h / 2) * f x z) :=
    funext fun z ↦ rk3Stage2_apply f h x z
  rw [hfn, rk3Stage1_apply]
  have hinner : HasDerivAt (fun z ↦ z + (h / 2) * f x z) (1 + (h / 2) * fy x y) y :=
    (hasDerivAt_id y).add ((hf x y).const_mul (h / 2))
  exact (hf (x + h / 2) (y + (h / 2) * f x y)).comp y hinner

/-- Exact derivative with respect to `y` of the third RK3 stage `rk3Stage3 f h x` at `y`:
`∂_y [f(x + 3h/4, y + (3h/4) rk3Stage2 f h x y)]`. -/
theorem hasDerivAt_rk3Stage3 {f fy : ℝ → ℝ → ℝ}
    (hf : ∀ t z : ℝ, HasDerivAt (f t) (fy t z) z) (h x y : ℝ) :
    HasDerivAt (rk3Stage3 f h x)
      (fy (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) *
        (1 + (3 * h / 4) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) *
          (1 + (h / 2) * fy x y))) y := by
  have hfn : rk3Stage3 f h x = fun z ↦ f (x + 3 * h / 4) (z + (3 * h / 4) * rk3Stage2 f h x z) :=
    funext fun z ↦ rk3Stage3_apply f h x z
  rw [hfn]
  have hstage2 := hasDerivAt_rk3Stage2 hf h x y
  have hinner :
      HasDerivAt (fun z ↦ z + (3 * h / 4) * rk3Stage2 f h x z)
        (1 + (3 * h / 4) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) *
          (1 + (h / 2) * fy x y)) y := by
    rw [mul_assoc]
    exact (hasDerivAt_id y).add (hstage2.const_mul (3 * h / 4))
  exact (hf (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y)).comp y hinner

/-- Exact chain-rule partial derivative `∂_y F(x, y) = rk3IncrementDerivY f fy h x y` of Ralston's
3-stage RK3 increment function `rk3Increment f h x` with respect to `y`. -/
theorem hasDerivAt_rk3Increment {f fy : ℝ → ℝ → ℝ}
    (hf : ∀ t z : ℝ, HasDerivAt (f t) (fy t z) z) (h x y : ℝ) :
    HasDerivAt (rk3Increment f h x) (rk3IncrementDerivY f fy h x y) y := by
  have hfn :
      rk3Increment f h x =
        fun z ↦ (2 / 9) * rk3Stage1 f x z + (3 / 9) * rk3Stage2 f h x z +
          (4 / 9) * rk3Stage3 f h x z :=
    funext fun z ↦ rk3Increment_apply f h x z
  have hs1 : HasDerivAt (rk3Stage1 f x) (fy x y) y := by
    have h1 : rk3Stage1 f x = f x := funext fun z ↦ rk3Stage1_apply f x z
    rw [h1]
    exact hf x y
  have hs2 := hasDerivAt_rk3Stage2 hf h x y
  have hs3 := hasDerivAt_rk3Stage3 hf h x y
  have hs1' := hs1.const_mul (2 / 9)
  have hs2' :
      HasDerivAt (fun z ↦ (3 / 9) * rk3Stage2 f h x z)
        ((3 / 9) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) * (1 + (h / 2) * fy x y)) y := by
    rw [mul_assoc]
    exact hs2.const_mul (3 / 9)
  have hs3' :
      HasDerivAt (fun z ↦ (4 / 9) * rk3Stage3 f h x z)
        ((4 / 9) * fy (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) *
          (1 + (3 * h / 4) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) *
            (1 + (h / 2) * fy x y))) y := by
    rw [mul_assoc]
    exact hs3.const_mul (4 / 9)
  rw [hfn, rk3IncrementDerivY_apply]
  exact (hs1'.add hs2').add hs3'

/-- Exact derivative with respect to `y` of the scaled RK3 increment `z ↦ h * rk3Increment f h x z`,
which equals `h * rk3IncrementDerivY f fy h x y`. -/
theorem hasDerivAt_mul_rk3Increment {f fy : ℝ → ℝ → ℝ}
    (hf : ∀ t z : ℝ, HasDerivAt (f t) (fy t z) z) (h x y : ℝ) :
    HasDerivAt (fun z ↦ h * rk3Increment f h x z) (h * rk3IncrementDerivY f fy h x y) y :=
  (hasDerivAt_rk3Increment hf h x y).const_mul h

/-- Explicit witness demonstrating the discrepancy between the exact partial derivative
`rk3IncrementDerivY f fy h x y` and the formula printed in the Appendix of `RK4GL2_error_prop.tex`
for `f(x, y) = x y`, `f_y(x, y) = x`, `x = 0`, `y = 0`:
- At `h = 1`, `rk3IncrementDerivY f fy 1 0 0 = 5 / 8` whereas the Appendix expression evaluates to
  `11 / 16` (`5 / 8 ≠ 11 / 16`), reflecting the inner evaluation point `x + 3h/4` instead of
  `x + h/2` in the third term.
- At `h = 2`, `rk3IncrementDerivY f fy 2 0 0 = 2` whereas the Appendix expression evaluates to
  `5` (`2 ≠ 5`), reflecting in addition the extra factor of `h`. -/
theorem appendix_formula_discrepancy_witness :
    let f : ℝ → ℝ → ℝ := fun t z ↦ t * z
    let fy : ℝ → ℝ → ℝ := fun t _ ↦ t
    let appendixExpr (h x y : ℝ) : ℝ :=
      let k1 := h * f x y
      let k2 := h * f (x + h / 2) (y + k1 / 2)
      (2 / 9) * (h * fy x y) +
        (3 / 9) * (h * fy (x + h / 2) (y + k1 / 2)) * (1 + h * fy x y / 2) +
        (4 / 9) * (h * fy (x + 3 * h / 4) (y + 3 * k2 / 4)) *
          (1 + (3 / 4) * (h * fy (x + 3 * h / 4) (y + k1 / 2)) * (1 + h * fy x y / 2))
    (∀ t z : ℝ, HasDerivAt (f t) (fy t z) z) ∧
      rk3IncrementDerivY f fy 1 0 0 = 5 / 8 ∧
      appendixExpr 1 0 0 = 11 / 16 ∧
      rk3IncrementDerivY f fy 1 0 0 ≠ appendixExpr 1 0 0 ∧
      rk3IncrementDerivY f fy 2 0 0 = 2 ∧
      appendixExpr 2 0 0 = 5 ∧
      rk3IncrementDerivY f fy 2 0 0 ≠ appendixExpr 2 0 0 := by
  intro f fy appendixExpr
  have h1_exact : rk3IncrementDerivY f fy 1 0 0 = 5 / 8 := by
    simp only [rk3IncrementDerivY_apply, f, fy]
    norm_num
  have h1_app : appendixExpr 1 0 0 = 11 / 16 := by
    simp only [appendixExpr, f, fy]
    norm_num
  have h1_ne : rk3IncrementDerivY f fy 1 0 0 ≠ appendixExpr 1 0 0 := by
    intro h
    rw [h1_exact, h1_app] at h
    norm_num at h
  have h2_exact : rk3IncrementDerivY f fy 2 0 0 = 2 := by
    simp only [rk3IncrementDerivY_apply, f, fy]
    norm_num
  have h2_app : appendixExpr 2 0 0 = 5 := by
    simp only [appendixExpr, f, fy]
    norm_num
  have h2_ne : rk3IncrementDerivY f fy 2 0 0 ≠ appendixExpr 2 0 0 := by
    intro h
    rw [h2_exact, h2_app] at h
    norm_num at h
  exact ⟨fun t z ↦ by simpa [f, fy] using (hasDerivAt_id z).const_mul t,
    h1_exact, h1_app, h1_ne, h2_exact, h2_app, h2_ne⟩

end Papers.arxiv_2408_07186
