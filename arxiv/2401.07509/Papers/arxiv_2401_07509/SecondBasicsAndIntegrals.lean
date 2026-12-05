module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07509.Foundations
public import Papers.arxiv_2401_07509.Operators
public import Papers.arxiv_2401_07509.FirstIntegrals

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic

/-!
# Symmetries, Humbert Limits, Difference Equations, and Integrals for `ℱ₃⁽²⁾`

This module formalizes the foundational properties, difference-differential equations, Humbert
degeneration limits, and all five integral representations of the second discrete Appell function
`ℱ₃⁽²⁾` from Section 6 (Theorem 6.1 and preceding results) of Dwivedi and Sahai
(`arXiv:2401.07509`, 2024-01-15):

1. **Symmetries and operator actions**: parameter symmetries `(a₁, b₁, x) ↔ (a₂, b₂, y)`,
   `a₁ ↔ b₁`, `a₂ ↔ b₂`, finite polynomial expansion, and the termwise actions of `Θ_t`, `θ`,
   and `φ` on `ℱ₃⁽²⁾` in the terminating discrete regime `t = N : ℕ`, `k ≥ 1`.
2. **Humbert degeneration limits**:
   - `lim_{ε → 0} ℱ₃⁽²⁾(a₁, a₂, b₁, 1/ε; c; N, k, x, ε y) = Ξ₁⁽²⁾(a₁, a₂, b₁; c; N, k, x, y)`,
   - `lim_{ε → 0} ℱ₃⁽²⁾(a₁, 1/ε, b₁, 1/ε; c; N, k, x, ε² y) = Ξ₂⁽²⁾(a₁, b₁; c; N, k, x, y)`.
3. **Difference-differential equations**: for `c ∉ -ℕ`, `k ≥ 1`, and `t = N : ℕ`,
   - `[θ ((1/k) Θ_t + c - 1) - (-1)^k (-t)_k x ρ_t^k (a₁ + θ)(b₁ + θ)] ℱ₃⁽²⁾ = 0`,
   - `[φ ((1/k) Θ_t + c - 1) - (-1)^k (-t)_k y ρ_t^k (a₂ + φ)(b₂ + φ)] ℱ₃⁽²⁾ = 0`.
4. **All five integral representations**:
   - the 2D simplex Beta integral over `simplex2D` (`0 < b₁.re`, `0 < b₂.re`,
     `0 < (c - b₁ - b₂).re`),
   - the four Gamma-Laplace integrals over `(0, ∞)` in `a₁`, `a₂`, `b₁`, and `b₂`.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `discreteF3Second_swap`, `discreteF3Second_symm_a1_b1`, `discreteF3Second_symm_a2_b2`:
  parameter symmetries of `ℱ₃⁽²⁾`.
* `discreteF3Second_eq_sum_sub_one`, `discreteF3Second_eq_sum_poly`,
  `thetaDiffOp_discreteF3Second`, `eulerOp_left_discreteF3Second`,
  `eulerOp_right_discreteF3Second`: finite-sum expansion and operator actions in the terminating
  regime.
* `tendsto_discreteF3Second_discreteXi1Second`, `tendsto_discreteF3Second_discreteXi2Second`:
  Humbert degeneration limits for `ℱ₃⁽²⁾`.
* `discreteF3Second_diff_eq₁`, `discreteF3Second_diff_eq₂`: difference-differential equations
  satisfied by `ℱ₃⁽²⁾`.
* `discreteF3Second_eq_simplex_integral`, `discreteF3Second_eq_laplace_a1`,
  `discreteF3Second_eq_laplace_a2`, `discreteF3Second_eq_laplace_b1`,
  `discreteF3Second_eq_laplace_b2`: all five integral representations.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15, Section 6):
  - Humbert degeneration limits (eqs. (6.3)–(6.5)):
    `tendsto_discreteF3Second_discreteXi1Second`, `tendsto_discreteF3Second_discreteXi2Second`.
  - Difference-differential equations (line 679 `\nonumber` and eq. (6.6)):
    `discreteF3Second_diff_eq₁`, `discreteF3Second_diff_eq₂`.
  - Subsection "Integral representations", Theorem 6.1 (lines 696–727, eq. (6.7)):
    `discreteF3Second_eq_simplex_integral`, `discreteF3Second_eq_laplace_a1`,
    `discreteF3Second_eq_laplace_a2`, `discreteF3Second_eq_laplace_b1`,
    `discreteF3Second_eq_laplace_b2`.
  - Note: in the simplex integral display of Theorem 6.1, the Kampé de Fériet superscript prints
    `2` instead of `1` on the third list while the list literally contains `[a₂]`; our
    `kampeDeFeriet` parameter list `[a₂]` matches the displayed list.

## Formalization Notes

None (the terminating parameter `t = N : ℕ` reflects the Section 2 convergence erratum documented
in `Foundations.lean` and `README.md#formalization-notes`, and `0 < b₁.re`, `0 < b₂.re`,
`0 < (c - b₁ - b₂).re`,
`0 < a₁.re`, `0 < a₂.re` are the standard convergence conditions for Euler's Beta and Gamma
integrals).
-/

public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2401_07509

/-! ### 1. Symmetries and Operator Actions on `ℱ₃⁽²⁾` -/

/-- Symmetry of the second discrete Appell function under swapping `(a₁, b₁, x) ↔ (a₂, b₂, y)`. -/
theorem discreteF3Second_swap
    (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c t k x y =
      discreteF3Second a₂ a₁ b₂ b₁ c t k y x := by
  rw [discreteF3Second_def, discreteF3Second_def]
  refine (Equiv.prodComm ℕ ℕ).tsum_eq
      (fun p ↦ discreteF3SecondTerm a₁ a₂ b₁ b₂ c t k x y p) |>.symm.trans
    (tsum_congr fun ⟨n, m⟩ ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, discreteF3SecondTerm_def, Nat.add_comm]
  ring

/-- Symmetry of the second discrete Appell function under swapping `a₁ ↔ b₁`. -/
theorem discreteF3Second_symm_a1_b1
    (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c t k x y =
      discreteF3Second b₁ a₂ a₁ b₂ c t k x y := by
  rw [discreteF3Second_def, discreteF3Second_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3SecondTerm_def]
  ring

/-- Symmetry of the second discrete Appell function under swapping `a₂ ↔ b₂`. -/
theorem discreteF3Second_symm_a2_b2
    (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c t k x y =
      discreteF3Second a₁ b₂ b₁ a₂ c t k x y := by
  rw [discreteF3Second_def, discreteF3Second_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3SecondTerm_def]
  ring

/-- In the terminating discrete regime with `1 ≤ N` and `k ≠ 0`, `ℱ₃⁽²⁾` evaluated at `N - 1`
is supported on `range (N + 1) ×ˢ range (N + 1)`. -/
theorem discreteF3Second_eq_sum_sub_one
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) (hN : 1 ≤ N) :
    discreteF3Second a₁ a₂ b₁ b₂ c ((N : ℂ) - 1) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        discreteF3SecondTerm a₁ a₂ b₁ b₂ c ((N : ℂ) - 1) k x y p := by
  have hcast : ((N : ℂ) - 1) = ((N - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcast, discreteF3Second_eq_sum_of_nat _ _ _ _ _ (N - 1) k hk]
  refine Finset.sum_subset
    (Finset.product_subset_product (Finset.range_mono (by omega)) (Finset.range_mono (by omega)))
    ?_
  intro p _ hp
  exact discreteF3SecondTerm_eq_zero_of_nat_of_not_mem _ _ _ _ _ (N - 1) k hk x y hp

/-- Finite bivariate polynomial representation of `ℱ₃⁽²⁾` in `(u, v)` when `t = N : ℕ` and
`k ≠ 0`. -/
theorem discreteF3Second_eq_sum_poly
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (u v : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ))) * u ^ p.1 * v ^ p.2 := by
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3SecondTerm_def]

/-- Termwise action of the discrete Euler difference operator `Θ_t` on `ℱ₃⁽²⁾` at `t = N : ℕ`
for `k ≠ 0`. -/
theorem thetaDiffOp_discreteF3Second
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    thetaDiffOp (fun w ↦ discreteF3Second a₁ a₂ b₁ b₂ c w k x y) (N : ℂ) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (((p.1 + p.2) * k : ℕ) : ℂ) *
          discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
  by_cases hN : N = 0
  · subst hN
    simp [thetaDiffOp_apply]
  · have hge1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [thetaDiffOp_apply, discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
      discreteF3Second_eq_sum_sub_one _ _ _ _ _ N k hk x y hge1,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hact := thetaDiffOp_neg_one_pow_poch ((m + n) * k) (N : ℂ)
    rw [thetaDiffOp_apply] at hact
    simp only [discreteF3SecondTerm_def]
    set R := poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n
    set Q := poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)
    calc
      (N : ℂ) * (R * (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) / Q *
            x ^ m * y ^ n -
          R * (-1 : ℂ) ^ ((m + n) * k) * poch (-((N : ℂ) - 1)) ((m + n) * k) / Q *
            x ^ m * y ^ n)
          = R * ((N : ℂ) * ((-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) -
              (-1 : ℂ) ^ ((m + n) * k) * poch (-((N : ℂ) - 1)) ((m + n) * k))) / Q *
            x ^ m * y ^ n := by ring
      _ = R * ((((m + n) * k : ℕ) : ℂ) *
            ((-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k))) / Q *
            x ^ m * y ^ n := by rw [hact]
      _ = (((m + n) * k : ℕ) : ℂ) *
            (R * (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) / Q *
              x ^ m * y ^ n) := by ring

/-- Termwise action of the Euler differential operator `θ = x d/dx` on `ℱ₃⁽²⁾` at `t = N : ℕ`
for `k ≠ 0`. -/
theorem eulerOp_left_discreteF3Second
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    eulerOp (fun u ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y) x =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.1 : ℂ) * discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
  rw [funext fun u ↦ discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk u y,
    eulerOp_finset_sum_bivariate_left]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3SecondTerm_def]; ring

/-- Termwise action of the Euler differential operator `φ = y d/dy` on `ℱ₃⁽²⁾` at `t = N : ℕ`
for `k ≠ 0`. -/
theorem eulerOp_right_discreteF3Second
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    eulerOp (fun v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x v) y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.2 : ℂ) * discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
  rw [funext fun v ↦ discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk x v,
    eulerOp_finset_sum_bivariate_right]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3SecondTerm_def]; ring

/-! ### 2. Humbert Degeneration Limits for `ℱ₃⁽²⁾` -/

private lemma tendsto_pow_mul_poch_inv (n : ℕ) :
    Tendsto (fun ε : ℂ ↦ ε ^ n * poch ε⁻¹ n) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  have hfn : ∀ᶠ ε : ℂ in 𝓝[≠] (0 : ℂ),
      ε ^ n * poch ε⁻¹ n = ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [poch_eq_prod_range, show ε ^ n = ∏ _j ∈ Finset.range n, ε by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hε]
  rw [tendsto_congr' hfn]
  have hcont : Continuous fun ε : ℂ ↦ ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε) := by fun_prop
  simpa using (hcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

/-- Humbert degeneration limit from `ℱ₃⁽²⁾` to `Ξ₁⁽²⁾` as `ε → 0`:
`lim_{ε → 0} ℱ₃⁽²⁾(a₁, a₂, b₁, 1/ε; c; N, k, x, ε y) = Ξ₁⁽²⁾(a₁, a₂, b₁; c; N, k, x, y)`. -/
theorem tendsto_discreteF3Second_discreteXi1Second
    (a₁ a₂ b₁ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteF3Second a₁ a₂ b₁ ε⁻¹ c (N : ℂ) k x (ε * y))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (discreteXi1Second a₁ a₂ b₁ c (N : ℂ) k x y)) := by
  simp_rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
    discreteXi1Second_eq_sum_of_nat _ _ _ _ N k hk]
  refine tendsto_finsetSum _ fun ⟨m, n⟩ _ ↦ ?_
  have hterm : ∀ ε : ℂ,
      discreteF3SecondTerm a₁ a₂ b₁ ε⁻¹ c (N : ℂ) k x (ε * y) (m, n) =
        (ε ^ n * poch ε⁻¹ n) *
          discreteXi1SecondTerm a₁ a₂ b₁ c (N : ℂ) k x y (m, n) := by
    intro ε; simp only [discreteF3SecondTerm_def, discreteXi1SecondTerm_def, mul_pow]; ring
  simp_rw [hterm]
  simpa using (tendsto_pow_mul_poch_inv n).mul_const
    (discreteXi1SecondTerm a₁ a₂ b₁ c (N : ℂ) k x y (m, n))

/-- Humbert degeneration limit from `ℱ₃⁽²⁾` to `Ξ₂⁽²⁾` as `ε → 0`:
`lim_{ε → 0} ℱ₃⁽²⁾(a₁, 1/ε, b₁, 1/ε; c; N, k, x, ε² y) = Ξ₂⁽²⁾(a₁, b₁; c; N, k, x, y)`. -/
theorem tendsto_discreteF3Second_discreteXi2Second
    (a₁ b₁ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteF3Second a₁ ε⁻¹ b₁ ε⁻¹ c (N : ℂ) k x (ε ^ 2 * y))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (discreteXi2Second a₁ b₁ c (N : ℂ) k x y)) := by
  simp_rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
    discreteXi2Second_eq_sum_of_nat _ _ _ N k hk]
  refine tendsto_finsetSum _ fun ⟨m, n⟩ _ ↦ ?_
  have hterm : ∀ ε : ℂ,
      discreteF3SecondTerm a₁ ε⁻¹ b₁ ε⁻¹ c (N : ℂ) k x (ε ^ 2 * y) (m, n) =
        ((ε ^ n * poch ε⁻¹ n) * (ε ^ n * poch ε⁻¹ n)) *
          discreteXi2SecondTerm a₁ b₁ c (N : ℂ) k x y (m, n) := by
    intro ε
    simp only [discreteF3SecondTerm_def, discreteXi2SecondTerm_def, mul_pow, pow_two]; ring
  simp_rw [hterm]
  have hsq : Tendsto (fun ε : ℂ ↦ (ε ^ n * poch ε⁻¹ n) * (ε ^ n * poch ε⁻¹ n))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 * 1)) :=
    (tendsto_pow_mul_poch_inv n).mul (tendsto_pow_mul_poch_inv n)
  simpa using hsq.mul_const (discreteXi2SecondTerm a₁ b₁ c (N : ℂ) k x y (m, n))

/-! ### 3. Difference-Differential Equations for `ℱ₃⁽²⁾` -/

/-- First difference-differential equation satisfied by `ℱ₃⁽²⁾` in the terminating discrete
regime (`c ∉ -ℕ`, `k ≠ 0`, `t = N : ℕ`):
`[θ ((1/k) Θ_t + c - 1) - (-1)^k (-t)_k x ρ_t^k (a₁ + θ)(b₁ + θ)] ℱ₃⁽²⁾ = 0`. -/
theorem discreteF3Second_diff_eq₁
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k : ℕ) (hk : k ≠ 0) :
    let F : ℂ → ℂ → ℂ → ℂ := fun w u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c w k u v
    let L₁ : ℂ → ℂ := fun u ↦
      (1 / (k : ℂ)) * thetaDiffOp (fun w ↦ F w u y) (N : ℂ) + (c - 1) * F (N : ℂ) u y
    let R₁ : ℂ → ℂ → ℂ := fun w u ↦ b₁ * F w u y + eulerOp (fun z ↦ F w z y) u
    let R₂ : ℂ → ℂ := fun w ↦ a₁ * R₁ w x + eulerOp (fun u ↦ R₁ w u) x
    eulerOp L₁ x - (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * x * (rhoOp^[k] R₂) (N : ℂ) = 0 := by
  intro F L₁ R₁ R₂
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  let coeff : ℕ → ℕ × ℕ → ℂ := fun M p ↦
    poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(M : ℂ)) ((p.1 + p.2) * k) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ))
  have hLHS : eulerOp L₁ x =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        ((p.1 : ℂ) * (c + (p.1 : ℂ) + (p.2 : ℂ) - 1)) *
          discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
    have hL₁_fn : L₁ = fun u ↦ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (((p.1 : ℂ) + (p.2 : ℂ) + c - 1) * coeff N p) * u ^ p.1 * y ^ p.2 := by
      ext u
      dsimp only [L₁, F]
      rw [thetaDiffOp_discreteF3Second _ _ _ _ _ N k hk u y,
        discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk u y,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
      simp only [discreteF3SecondTerm_def, coeff]
      push_cast; field_simp [hkC]; ring
    rw [hL₁_fn, eulerOp_finset_sum_bivariate_left]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def, coeff]; ring
  by_cases hNk : N < k
  · have hpoch0 : poch (-(N : ℂ)) k = 0 := poch_neg_nat_eq_zero_of_lt hNk
    rw [hpoch0, mul_zero, zero_mul, zero_mul, sub_zero, hLHS]
    refine Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      have hlt : N < (m + 1 + n) * k := by nlinarith
      simp [discreteF3SecondTerm_def, poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNk
    set M : ℕ := N - k
    have hM_cast : (N : ℂ) - (k : ℂ) = (M : ℂ) := by rw [Nat.cast_sub hNk]
    have hR₂ : (rhoOp^[k] R₂) (N : ℂ) =
        ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (a₁ + (p.1 : ℂ)) * (b₁ + (p.1 : ℂ)) *
            discreteF3SecondTerm a₁ a₂ b₁ b₂ c (M : ℂ) k x y p := by
      rw [rhoOp_iter, hM_cast]
      let G₁ : ℂ → ℂ → ℂ := fun u v ↦ F (M : ℂ) u v
      have hG₁ : ∀ u v : ℂ, G₁ u v =
          ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), coeff M p * u ^ p.1 * v ^ p.2 :=
        fun u v ↦ discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c M k hk u v
      let G₂ : ℂ → ℂ → ℂ := fun u v ↦ b₁ * G₁ u v + eulerOp (fun z ↦ G₁ z v) u
      have hG₂ : ∀ u v : ℂ, G₂ u v =
          ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
            ((b₁ + (p.1 : ℂ)) * coeff M p) * u ^ p.1 * v ^ p.2 := fun u v ↦ by
        simpa [G₂] using affineEulerOp_finset_sum_bivariate
          (Finset.range (M + 1) ×ˢ Finset.range (M + 1)) (coeff M) G₁ hG₁ b₁ 1 0 u v
      have haff₂ := affineEulerOp_finset_sum_bivariate
        (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
        (fun p ↦ (b₁ + (p.1 : ℂ)) * coeff M p) G₂ hG₂ a₁ 1 0 x y
      have hR₂_eq : R₂ (M : ℂ) = a₁ * G₂ x y + 1 * eulerOp (fun u ↦ G₂ u y) x +
          0 * eulerOp (fun v ↦ G₂ x v) y := by
        simp only [R₂, G₂, G₁, one_mul, zero_mul, add_zero]; rfl
      rw [hR₂_eq, haff₂]
      refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
      simp only [discreteF3SecondTerm_def, coeff]; ring
    rw [hLHS, hR₂, Finset.mul_sum, sub_eq_zero]
    conv_lhs => rw [Finset.sum_product, Finset.sum_range_succ']
    have hzero_row : ∑ n ∈ Finset.range (N + 1),
        ((((0, n).1 : ℕ) : ℂ) * (c + (((0, n).1 : ℕ) : ℂ) + (((0, n).2 : ℕ) : ℂ) - 1)) *
          discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y (0, n) = 0 := by simp
    rw [hzero_row, add_zero, ← Finset.sum_product']
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hMk : M + k = N := Nat.sub_add_cancel hNk
    have hLHS_trunc :
        (∑ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
          ((((p.1 + 1, p.2).1 : ℕ) : ℂ) *
            (c + (((p.1 + 1, p.2).1 : ℕ) : ℂ) + (((p.1 + 1, p.2).2 : ℕ) : ℂ) - 1)) *
            discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y (p.1 + 1, p.2)) =
        ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (((p.1 + 1 : ℕ) : ℂ) * (c + ((p.1 + 1 : ℕ) : ℂ) + (p.2 : ℂ) - 1)) *
            discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y (p.1 + 1, p.2) := by
      symm
      refine Finset.sum_subset (Finset.product_subset_product
        (Finset.range_mono (by omega)) (Finset.range_mono (by omega))) ?_
      rintro ⟨m, n⟩ _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      have hlt : N < (m + 1 + n) * k := by rcases hp with hm | hn <;> nlinarith
      simp [discreteF3SecondTerm_def, poch_neg_nat_mul_eq_zero hlt]
    rw [hLHS_trunc]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def]
    have hpoch_c : poch c (m + 1 + n) = poch c (m + n) * (c + ((m + n : ℕ) : ℂ)) := by
      rw [show m + 1 + n = (m + n) + 1 by omega, poch_succ_right]
    have hpoch_t : poch (-(N : ℂ)) ((m + 1 + n) * k) =
        poch (-(N : ℂ)) k * poch (-(M : ℂ)) ((m + n) * k) := by
      rw [show (m + 1 + n) * k = k + (m + n) * k by ring, poch_add]
      congr 2; rw [← hM_cast]; ring
    have hpow_neg : (-1 : ℂ) ^ ((m + 1 + n) * k) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) := by
      rw [show (m + 1 + n) * k = k + (m + n) * k by ring, pow_add]
    have hfac : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hc_ne : c + ((m + n : ℕ) : ℂ) ≠ 0 := hc (m + n)
    have hpc_ne : poch c (m + n) ≠ 0 := hc.poch_ne_zero (m + n)
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmfac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcmn_eq : c + ((m + 1 : ℕ) : ℂ) + (n : ℂ) - 1 = c + ((m + n : ℕ) : ℂ) := by
      push_cast; ring
    rw [poch_succ_right a₁ m, poch_succ_right b₁ m, hpoch_c, hpoch_t, hpow_neg, hfac,
      pow_succ', hcmn_eq]
    set P := poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
      poch (-(M : ℂ)) ((m + n) * k) * x ^ m * y ^ n
    set Q := poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)
    have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero hpc_ne hmfac_ne) hnfac_ne
    have hden : Q * (c + ((m + n : ℕ) : ℂ)) * ((m + 1 : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hQ hc_ne) hm1_ne
    calc
      ((m + 1 : ℕ) : ℂ) * (c + ((m + n : ℕ) : ℂ)) *
          (poch a₁ m * (a₁ + ↑m) * poch a₂ n * (poch b₁ m * (b₁ + ↑m)) * poch b₂ n *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k)) *
            (poch (-(N : ℂ)) k * poch (-(M : ℂ)) ((m + n) * k)) /
            (poch c (m + n) * (c + ((m + n : ℕ) : ℂ)) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) *
              (n ! : ℂ)) * (x * x ^ m) * y ^ n)
          = ((m + 1 : ℕ) : ℂ) * (c + ((m + n : ℕ) : ℂ)) *
              (((a₁ + ↑m) * (b₁ + ↑m) * (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * x * P) /
                (Q * (c + ((m + n : ℕ) : ℂ)) * ((m + 1 : ℕ) : ℂ))) := by
            simp only [P, Q]; ring
      _ = (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * x * ((a₁ + ↑m) * (b₁ + ↑m) * (P / Q)) := by
            field_simp [hc_ne, hm1_ne, hQ, hden]
      _ = _ := by
            simp only [P, Q]; ring

/-- Second difference-differential equation satisfied by `ℱ₃⁽²⁾` in the terminating discrete
regime (`c ∉ -ℕ`, `k ≠ 0`, `t = N : ℕ`):
`[φ ((1/k) Θ_t + c - 1) - (-1)^k (-t)_k y ρ_t^k (a₂ + φ)(b₂ + φ)] ℱ₃⁽²⁾ = 0`. -/
theorem discreteF3Second_diff_eq₂
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k : ℕ) (hk : k ≠ 0) :
    let F : ℂ → ℂ → ℂ → ℂ := fun w u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c w k u v
    let L₂ : ℂ → ℂ := fun v ↦
      (1 / (k : ℂ)) * thetaDiffOp (fun w ↦ F w x v) (N : ℂ) + (c - 1) * F (N : ℂ) x v
    let R₁ : ℂ → ℂ → ℂ := fun w v ↦ b₂ * F w x v + eulerOp (fun z ↦ F w x z) v
    let R₂ : ℂ → ℂ := fun w ↦ a₂ * R₁ w y + eulerOp (fun v ↦ R₁ w v) y
    eulerOp L₂ y - (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * y * (rhoOp^[k] R₂) (N : ℂ) = 0 := by
  have h1 := discreteF3Second_diff_eq₁ (a₁ := a₂) (a₂ := a₁) (b₁ := b₂) (b₂ := b₁)
    (c := c) (x := y) (y := x) hc N k hk
  have hswap : ∀ w u v : ℂ, discreteF3Second a₁ a₂ b₁ b₂ c w k u v =
      discreteF3Second a₂ a₁ b₂ b₁ c w k v u :=
    fun w u v ↦ discreteF3Second_swap a₁ a₂ b₁ b₂ c w k u v
  dsimp only at h1 ⊢
  simp_rw [hswap]
  exact h1

/-! ### 4. Integral Representations for `ℱ₃⁽²⁾` -/

private lemma kampeDeFeriet_shiftedDivList (B C D : List ℂ) (N k : ℕ) (hk : k ≠ 0)
    (z₁ z₂ : ℂ) :
    kampeDeFeriet (shiftedDivList (N : ℂ) k) B C D [] []
        ((-(k : ℂ)) ^ k * z₁) ((-(k : ℂ)) ^ k * z₂) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        ((B.map fun b ↦ poch b p.1).prod * (C.map fun c ↦ poch c p.2).prod *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          ((D.map fun d ↦ poch d (p.1 + p.2)).prod * (p.1 ! : ℂ) * (p.2 ! : ℂ))) *
          z₁ ^ p.1 * z₂ ^ p.2 := by
  rw [kampeDeFeriet_def, tsum_eq_sum (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [kampeDeFerietTerm_def, List.map_nil, List.prod_nil, mul_one]
    have hmn := neg_nat_pow_mul_prod_shiftedDivList (N : ℂ) k (m + n) hk
    rw [mul_pow, mul_pow]
    calc
      ((shiftedDivList (N : ℂ) k).map fun a ↦ poch a (m + n)).prod *
          (B.map fun b ↦ poch b m).prod * (C.map fun c ↦ poch c n).prod /
          (D.map fun d ↦ poch d (m + n)).prod *
          (((-(k : ℂ)) ^ k) ^ m * z₁ ^ m * (((-(k : ℂ)) ^ k) ^ n * z₂ ^ n) /
            ((m ! : ℂ) * (n ! : ℂ)))
          = (B.map fun b ↦ poch b m).prod * (C.map fun c ↦ poch c n).prod *
              (((-(k : ℂ)) ^ k) ^ (m + n) *
                ((shiftedDivList (N : ℂ) k).map fun a ↦ poch a (m + n)).prod) /
              ((D.map fun d ↦ poch d (m + n)).prod * (m ! : ℂ) * (n ! : ℂ)) *
              z₁ ^ m * z₂ ^ n := by rw [pow_add]; ring
      _ = _ := by rw [hmn]; ring
  · rintro ⟨m, n⟩ hp
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    have hlt : N < (m + n) * k := by
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
      rcases hp with hm | hn <;> nlinarith
    simp [kampeDeFerietTerm_def, prod_shiftedDivList_eq_zero_of_lt N k (m + n) hk hlt]

/-- Double Beta integral representation of `ℱ₃⁽²⁾` over the unit simplex `simplex2D`
(`u > 0, v > 0, u + v < 1`) for `0 < b₁.re`, `0 < b₂.re`, `0 < (c - b₁ - b₂).re`, in the
terminating discrete regime `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteF3Second_eq_simplex_integral
    {a₁ a₂ b₁ b₂ c x y : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re)
    (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      Complex.Gamma c / (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂)) *
        ∫ p : ℝ × ℝ in simplex2D,
          (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
            ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) *
            kampeDeFeriet (shiftedDivList (N : ℂ) k) [a₁] [a₂] [] [] []
              ((-(k : ℂ)) ^ k * (p.1 : ℂ) * x) ((-(k : ℂ)) ^ k * (p.2 : ℂ) * y) := by
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk]
  have hint_expand : ∀ p ∈ simplex2D,
      (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
        ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) *
        kampeDeFeriet (shiftedDivList (N : ℂ) k) [a₁] [a₂] [] [] []
          ((-(k : ℂ)) ^ k * (p.1 : ℂ) * x) ((-(k : ℂ)) ^ k * (p.2 : ℂ) * y) =
      ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (poch a₁ q.1 * poch a₂ q.2 * (-1 : ℂ) ^ ((q.1 + q.2) * k) *
          poch (-(N : ℂ)) ((q.1 + q.2) * k) / ((q.1 ! : ℂ) * (q.2 ! : ℂ)) *
          x ^ q.1 * y ^ q.2) *
          ((p.1 : ℂ) ^ (b₁ + (q.1 : ℂ) - 1) * (p.2 : ℂ) ^ (b₂ + (q.2 : ℂ) - 1) *
            ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1)) := by
    intro p hp
    have hkampe := kampeDeFeriet_shiftedDivList [a₁] [a₂] [] N k hk
      ((p.1 : ℂ) * x) ((p.2 : ℂ) * y)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, one_mul, ← mul_assoc] at hkampe
    rw [hkampe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hp1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.ne'
    have hp2 : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.2.1.ne'
    have hpow1 : (p.1 : ℂ) ^ (b₁ - 1) * (p.1 : ℂ) ^ m = (p.1 : ℂ) ^ (b₁ + (m : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hp1]; congr 1; ring
    have hpow2 : (p.2 : ℂ) ^ (b₂ - 1) * (p.2 : ℂ) ^ n = (p.2 : ℂ) ^ (b₂ + (n : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hp2]; congr 1; ring
    rw [mul_pow, mul_pow]
    calc
      (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
          ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) *
          (poch a₁ m * poch a₂ n * (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
            ((m ! : ℂ) * (n ! : ℂ)) * ((p.1 : ℂ) ^ m * x ^ m) * ((p.2 : ℂ) ^ n * y ^ n))
          = (poch a₁ m * poch a₂ n * (-1 : ℂ) ^ ((m + n) * k) *
              poch (-(N : ℂ)) ((m + n) * k) / ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) *
            (((p.1 : ℂ) ^ (b₁ - 1) * (p.1 : ℂ) ^ m) * ((p.2 : ℂ) ^ (b₂ - 1) * (p.2 : ℂ) ^ n) *
              ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1)) := by ring
      _ = _ := by rw [hpow1, hpow2]
  rw [setIntegral_congr_fun measurableSet_simplex2D hint_expand, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    rw [integral_const_mul, ← mul_assoc, mul_comm (Complex.Gamma c / _), mul_assoc,
      simplexBeta_poch_ratio hb₁ hb₂ hcb m n]
    simp only [discreteF3SecondTerm_def]; ring
  · intro ⟨m, n⟩ _
    have hb₁m : 0 < (b₁ + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb₂n : 0 < (b₂ + (n : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (integrableOn_simplex2D_beta hb₁m hb₂n hcb).const_mul _

/-- Gamma-Laplace integral representation of `ℱ₃⁽²⁾` in `a₁` for `0 < a₁.re`, in the terminating
discrete regime `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteF3Second_eq_laplace_a1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (ha₁ : 0 < a₁.re) (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma a₁)⁻¹ *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ - 1) *
            kampeDeFeriet (shiftedDivList (N : ℂ) k) [b₁] [a₂, b₂] [c] [] []
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) := by
  have hΓa₁ : Complex.Gamma a₁ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha₁
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk]
  have hint_expand : ∀ u ∈ Set.Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ - 1) *
        kampeDeFeriet (shiftedDivList (N : ℂ) k) [b₁] [a₂, b₂] [c] [] []
          ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
            (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) *
          ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ + (p.1 : ℂ) - 1)) := by
    intro u hu
    have hkampe := kampeDeFeriet_shiftedDivList [b₁] [a₂, b₂] [c] N k hk ((u : ℂ) * x) y
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, ← mul_assoc] at hkampe
    rw [hkampe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'
    have hpow : (u : ℂ) ^ (a₁ - 1) * (u : ℂ) ^ m = (u : ℂ) ^ (a₁ + (m : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ huC]; congr 1; ring
    rw [mul_pow]
    calc
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ - 1) *
          (poch b₁ m * poch a₂ n * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
            poch (-(N : ℂ)) ((m + n) * k) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * ((u : ℂ) ^ m * x ^ m) * y ^ n)
          = (poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
              poch (-(N : ℂ)) ((m + n) * k) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) *
            ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ (a₁ - 1) * (u : ℂ) ^ m)) := by ring
      _ = _ := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hint_expand, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    rw [integral_const_mul, gammaIntegral_add_nat ha₁ m]
    simp only [discreteF3SecondTerm_def]; field_simp [hΓa₁]
  · intro ⟨m, n⟩ _
    have ham : 0 < (a₁ + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (integrableOn_gammaIntegrand ham).const_mul _

/-- Gamma-Laplace integral representation of `ℱ₃⁽²⁾` in `a₂` for `0 < a₂.re`, in the terminating
discrete regime `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteF3Second_eq_laplace_a2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (ha₂ : 0 < a₂.re) (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma a₂)⁻¹ *
        ∫ v : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a₂ - 1) *
            kampeDeFeriet (shiftedDivList (N : ℂ) k) [a₁, b₁] [b₂] [c] [] []
              ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  have h1 := discreteF3Second_eq_laplace_a1 (a₁ := a₂) (a₂ := a₁) (b₁ := b₂) (b₂ := b₁)
    (c := c) (x := y) (y := x) ha₂ N k hk
  rw [discreteF3Second_swap a₁ a₂ b₁ b₂ c (N : ℂ) k x y, h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  congr 1
  rw [kampeDeFeriet_def, kampeDeFeriet_def]
  refine ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm.trans (tsum_congr fun ⟨n, m⟩ ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, kampeDeFerietTerm_def, List.map_nil,
    List.prod_nil, List.map_cons, List.prod_cons, Nat.add_comm]
  ring

/-- Gamma-Laplace integral representation of `ℱ₃⁽²⁾` in `b₁` for `0 < b₁.re`, in the terminating
discrete regime `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteF3Second_eq_laplace_b1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hb₁ : 0 < b₁.re) (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma b₁)⁻¹ *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet (shiftedDivList (N : ℂ) k) [a₁] [a₂, b₂] [c] [] []
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) := by
  rw [discreteF3Second_symm_a1_b1]
  exact discreteF3Second_eq_laplace_a1 hb₁ N k hk

/-- Gamma-Laplace integral representation of `ℱ₃⁽²⁾` in `b₂` for `0 < b₂.re`, in the terminating
discrete regime `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteF3Second_eq_laplace_b2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hb₂ : 0 < b₂.re) (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma b₂)⁻¹ *
        ∫ v : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-v) : ℂ) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet (shiftedDivList (N : ℂ) k) [a₁, b₁] [a₂] [c] [] []
              ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  rw [discreteF3Second_symm_a2_b2]
  exact discreteF3Second_eq_laplace_a2 hb₂ N k hk

end Papers.arxiv_2401_07509
