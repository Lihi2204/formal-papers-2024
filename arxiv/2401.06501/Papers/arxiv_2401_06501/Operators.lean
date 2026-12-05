module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Papers.arxiv_2401_06501.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Difference-Differential Operators and Finite-Sum Reductions for Discrete Appell Series

Euler differential operators, lattice-locality lemmas for canonical `fwdDiff`,
`DiscreteDiff.backShift`, and `DiscreteDiff.discreteTheta`, shifted operators, finite-sum
termination reductions, and bivariate polynomial calculus for the discrete analogues of the Appell
function $F_2$ (`arXiv:2401.06501v1`), proved under standard Lean axioms.

## Main declarations

- **Difference and differential operators**:
  `eulerThetaX`, `eulerPhiY`, `backShift_one_iter`,
  `eulerShiftThetaPhi`, `eulerShiftTheta`, `eulerShiftPhi`, `discreteShiftTheta`,
  `discreteShiftTheta₁₂`, `discreteShiftTheta₁₂_def`, `discreteShiftTheta₁`,
  `discreteShiftTheta₁_def`, `discreteShiftTheta₂`, `discreteShiftTheta₂_def`,
  Euler linearity lemmas, and discrete lattice locality lemmas for canonical `fwdDiff (1 : ℂ)`,
  `DiscreteDiff.backShift (1 : ℂ)`, and `DiscreteDiff.discreteTheta`.
- **Finite-sum termination reductions**:
  `summable_discreteAppellF2₁Term_of_nat`, `discreteAppellF2₁_eq_sum_box`,
  `discreteAppellF2₁_eq_sum_range`, `discreteAppellF2₁_eq_sum_of_neg_nat_a`,
  `summable_discreteAppellF2₂Term_of_nat`, `discreteAppellF2₂_eq_sum_box`,
  `discreteAppellF2₂_eq_sum_range`, `discreteAppellF2₂_eq_sum_of_neg_nat_a`,
  `discreteHumbertPsi1₁_eq_sum_range`, `discreteHumbertPsi2₁_eq_sum_range`,
  `discreteHumbertPsi1₂_eq_sum_range`, `discreteHumbertPsi2₂_eq_sum_range`,
  `kampeDeFeriet_eq_sum_range_of_mem_A`, `kampeDeFeriet_eq_sum_range_of_mem_BC`.
- **Bivariate polynomial calculus**:
  `differentiableAt_bivariate_sum_x`, `differentiableAt_bivariate_sum_y`,
  `eulerThetaX_sum_pow`, `eulerPhiY_sum_pow`, `iteratedDeriv_bivariate_sum_x`,
  `iteratedDeriv_bivariate_sum_y`.

## Source correspondence

- Section 2.1, `main.tex` lines 139–142: `DiscreteDiff.backShift`, `DiscreteDiff.discreteTheta`,
  `discreteShiftTheta`, `discreteShiftTheta₁`, `discreteShiftTheta₂`, `discreteShiftTheta₁₂`, and
  `backShift_one_iter`.
- Section 3, `main.tex` line 306: `fwdDiff`, `eulerThetaX`, `eulerPhiY`.

## Notes

None for the definitions and identities formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Difference and Differential Operators -/

/-- First-variable Euler differential operator `θ F(x, y) = x ∂F/∂x (x, y)`. -/
def eulerThetaX (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ := x * deriv (fun u ↦ F u y) x

/-- Unfolding identity for `eulerThetaX`. -/
theorem eulerThetaX_def (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerThetaX F x y = x * deriv (fun u ↦ F u y) x := by rfl

/-- Second-variable Euler differential operator `φ F(x, y) = y ∂F/∂y (x, y)`. -/
def eulerPhiY (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ := y * deriv (fun v ↦ F x v) y

/-- Unfolding identity for `eulerPhiY`. -/
theorem eulerPhiY_def (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerPhiY F x y = y * deriv (fun v ↦ F x v) y := by rfl

/-- Iterating the unit backward shift `r` times shifts the argument by `-r`. -/
theorem backShift_one_iter (f : ℂ → ℂ) (r : ℕ) (t : ℂ) :
    (DiscreteDiff.backShift (1 : ℂ))^[r] f t = f (t - r) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', DiscreteDiff.backShift_apply, ih]; push_cast; ring_nf

/-- Additivity of `eulerThetaX` on functions differentiable in the first variable. -/
theorem eulerThetaX_add {F G : ℂ → ℂ → ℂ} {x y : ℂ}
    (hF : DifferentiableAt ℂ (fun u ↦ F u y) x) (hG : DifferentiableAt ℂ (fun u ↦ G u y) x) :
    eulerThetaX (fun u v ↦ F u v + G u v) x y = eulerThetaX F x y + eulerThetaX G x y := by
  simp only [eulerThetaX_def, deriv_fun_add hF hG, mul_add]

/-- Subtraction law for `eulerThetaX` on functions differentiable in the first variable. -/
theorem eulerThetaX_sub {F G : ℂ → ℂ → ℂ} {x y : ℂ}
    (hF : DifferentiableAt ℂ (fun u ↦ F u y) x) (hG : DifferentiableAt ℂ (fun u ↦ G u y) x) :
    eulerThetaX (fun u v ↦ F u v - G u v) x y = eulerThetaX F x y - eulerThetaX G x y := by
  simp only [eulerThetaX_def, deriv_fun_sub hF hG, mul_sub]

/-- Scalar homogeneity of `eulerThetaX`. -/
theorem eulerThetaX_const_mul (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerThetaX (fun u v ↦ c * F u v) x y = c * eulerThetaX F x y := by
  simp only [eulerThetaX_def, deriv_const_mul_field]; ring

/-- Additivity of `eulerPhiY` on functions differentiable in the second variable. -/
theorem eulerPhiY_add {F G : ℂ → ℂ → ℂ} {x y : ℂ}
    (hF : DifferentiableAt ℂ (fun v ↦ F x v) y) (hG : DifferentiableAt ℂ (fun v ↦ G x v) y) :
    eulerPhiY (fun u v ↦ F u v + G u v) x y = eulerPhiY F x y + eulerPhiY G x y := by
  simp only [eulerPhiY_def, deriv_fun_add hF hG, mul_add]

/-- Subtraction law for `eulerPhiY` on functions differentiable in the second variable. -/
theorem eulerPhiY_sub {F G : ℂ → ℂ → ℂ} {x y : ℂ}
    (hF : DifferentiableAt ℂ (fun v ↦ F x v) y) (hG : DifferentiableAt ℂ (fun v ↦ G x v) y) :
    eulerPhiY (fun u v ↦ F u v - G u v) x y = eulerPhiY F x y - eulerPhiY G x y := by
  simp only [eulerPhiY_def, deriv_fun_sub hF hG, mul_sub]

/-- Scalar homogeneity of `eulerPhiY`. -/
theorem eulerPhiY_const_mul (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerPhiY (fun u v ↦ c * F u v) x y = c * eulerPhiY F x y := by
  simp only [eulerPhiY_def, deriv_const_mul_field]; ring

/-- Pointwise locality of `DiscreteDiff.backShift 1` at `t - 1`. -/
private lemma backShift_eq_of_local {f g : ℂ → ℂ} {t : ℂ} (h : f (t - 1) = g (t - 1)) :
    DiscreteDiff.backShift (1 : ℂ) f t = DiscreteDiff.backShift (1 : ℂ) g t := by
  simpa only [DiscreteDiff.backShift_apply] using h

/-- Pointwise locality of `DiscreteDiff.discreteTheta` at `t` and `t - 1`. -/
private lemma discreteTheta_eq_of_local {f g : ℂ → ℂ} {t : ℂ} (h0 : f t = g t)
    (h1 : f (t - 1) = g (t - 1)) :
    DiscreteDiff.discreteTheta f t = DiscreteDiff.discreteTheta g t := by
  simp [DiscreteDiff.discreteTheta_apply, h0, h1]

/-- Lattice locality of `DiscreteDiff.backShift 1` on `{0, ..., t}` for `1 ≤ t`. -/
theorem backShift_eq_of_nat_le {f g : ℂ → ℂ} {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ n : ℕ, n ≤ t → f (n : ℂ) = g (n : ℂ)) :
    DiscreteDiff.backShift (1 : ℂ) f (t : ℂ) = DiscreteDiff.backShift (1 : ℂ) g (t : ℂ) := by
  have hcast : ((t : ℂ) - 1) = ((t - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub ht, Nat.cast_one]
  rw [DiscreteDiff.backShift_apply, DiscreteDiff.backShift_apply, hcast]
  exact h (t - 1) (Nat.sub_le t 1)

/-- Lattice locality of iterated `DiscreteDiff.backShift 1` on `{0, ..., t}` for `r ≤ t`. -/
theorem backShift_iter_eq_of_nat_le {f g : ℂ → ℂ} {r t : ℕ} (hrt : r ≤ t)
    (h : ∀ n : ℕ, n ≤ t → f (n : ℂ) = g (n : ℂ)) :
    (DiscreteDiff.backShift (1 : ℂ))^[r] f (t : ℂ) =
      (DiscreteDiff.backShift (1 : ℂ))^[r] g (t : ℂ) := by
  have hcast : ((t : ℂ) - r) = ((t - r : ℕ) : ℂ) := by rw [Nat.cast_sub hrt]
  rw [backShift_one_iter, backShift_one_iter, hcast]; exact h (t - r) (Nat.sub_le t r)

/-- Lattice locality of `DiscreteDiff.discreteTheta` on `{0, ..., t}` (including `t = 0`, where
`Θ_t` vanishes without referencing `f (-1)`). -/
theorem discreteTheta_eq_of_nat_le {f g : ℂ → ℂ} {t : ℕ}
    (h : ∀ n : ℕ, n ≤ t → f (n : ℂ) = g (n : ℂ)) :
    DiscreteDiff.discreteTheta f (t : ℂ) = DiscreteDiff.discreteTheta g (t : ℂ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [DiscreteDiff.discreteTheta_apply]
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    have hcast : ((t : ℂ) - 1) = ((t - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub ht1, Nat.cast_one]
    exact discreteTheta_eq_of_local (h t le_rfl) (by rw [hcast]; exact h (t - 1) (Nat.sub_le t 1))

/-- Lattice locality of `r`-fold iterated `fwdDiff 1` on `{0, ..., t + r}`. -/
theorem fwdDiff_iter_eq_of_nat_le {f g : ℂ → ℂ} {r t : ℕ}
    (h : ∀ n : ℕ, n ≤ t + r → f (n : ℂ) = g (n : ℂ)) :
    (fwdDiff (1 : ℂ))^[r] f (t : ℂ) = (fwdDiff (1 : ℂ))^[r] g (t : ℂ) := by
  induction r generalizing t with
  | zero => exact h t (by omega)
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff]
    have h0 : (fwdDiff (1 : ℂ))^[r] f (t : ℂ) = (fwdDiff (1 : ℂ))^[r] g (t : ℂ) :=
      ih fun n hn ↦ h n (by omega)
    have h1 : (fwdDiff (1 : ℂ))^[r] f ((t : ℂ) + 1) = (fwdDiff (1 : ℂ))^[r] g ((t : ℂ) + 1) := by
      rw [← Nat.cast_add_one]; exact ih fun n hn ↦ h n (by omega)
    rw [h0, h1]

/-! ### Section 2: Finite-Sum Reductions and Bivariate Polynomial Calculus -/

private lemma tsum_prod_eq_sum_box {f : ℕ × ℕ → ℂ} (M N : ℕ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 → f p = 0) :
    (∑' p : ℕ × ℕ, f p) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1), f (m, n) := by
  rw [tsum_eq_sum (s := Finset.range (M + 1) ×ˢ Finset.range (N + 1))]
  · exact Finset.sum_product (Finset.range (M + 1)) (Finset.range (N + 1)) f
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    exact hsupp p (by omega)

private lemma summable_prod_of_box {f : ℕ × ℕ → ℂ} (M N : ℕ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 → f p = 0) : Summable f := by
  refine summable_of_ne_finset_zero (s := Finset.range (M + 1) ×ˢ Finset.range (N + 1)) ?_
  intro p hp
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
  exact hsupp p (by omega)

private lemma poch_mul_zero_of_lt {t m k M : ℕ} (hk : 1 ≤ k) (hM : t ≤ M) (hm : M < m) :
    (ascPochhammer ℂ (m * k)).eval (-(t : ℂ)) = 0 :=
  ascPochhammer_neg_natCast_mul_eq_zero hk
    (lt_of_lt_of_le (lt_of_le_of_lt hM hm) (Nat.le_mul_of_pos_right m hk))

/-- For `t₁, t₂ : ℕ` and `k₁, k₂ ≥ 1`, `discreteAppellF2₁Term` is unconditionally summable. -/
theorem summable_discreteAppellF2₁Term_of_nat (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    Summable (discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y) := by
  refine summable_prod_of_box t₁ t₂ fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rcases h with hm | hn
  · rw [poch_mul_zero_of_lt hk₁ le_rfl hm]; simp
  · rw [poch_mul_zero_of_lt hk₂ le_rfl hn]; simp

/-- Finite-sum representation of `ℱ₂⁽¹⁾` over any box `M ≥ t₁`, `N ≥ t₂` when `k₁, k₂ ≥ 1`. -/
theorem discreteAppellF2₁_eq_sum_box (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ M N : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hM : t₁ ≤ M) (hN : t₂ ≤ N) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) := by
  rw [discreteAppellF2₁_def]
  refine tsum_prod_eq_sum_box M N fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rcases h with hm | hn
  · rw [poch_mul_zero_of_lt hk₁ hM hm]; simp
  · rw [poch_mul_zero_of_lt hk₂ hN hn]; simp

/-- Finite-sum representation of `ℱ₂⁽¹⁾` over `range (t₁ + 1) × range (t₂ + 1)`. -/
theorem discreteAppellF2₁_eq_sum_range (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) :=
  discreteAppellF2₁_eq_sum_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ t₁ t₂ hk₁ hk₂ le_rfl le_rfl x y

/-- Finite-sum representation of `ℱ₂⁽¹⁾` when `a = -(N : ℂ)` for arbitrary complex `t₁, t₂`. -/
theorem discreteAppellF2₁_eq_sum_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (x y : ℂ) :
    discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
  rw [discreteAppellF2₁_def]
  refine tsum_prod_eq_sum_box N N fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  have hlt : N < m + n := by omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt) with ⟨r, hr⟩
  rw [hr, ascPochhammer_eval_neg_natCast_of_lt (hr ▸ hlt)]; simp

/-- For `t : ℕ` and `k ≥ 1`, `discreteAppellF2₂Term` is unconditionally summable. -/
theorem summable_discreteAppellF2₂Term_of_nat (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) : Summable (discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k x y) := by
  refine summable_prod_of_box t t fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₂Term_def]
  rw [poch_mul_zero_of_lt hk le_rfl (by omega : t < m + n)]; simp

/-- Finite-sum representation of `ℱ₂⁽²⁾` over any box `M ≥ t`, `N ≥ t` when `k ≥ 1`. -/
theorem discreteAppellF2₂_eq_sum_box (a b₁ b₂ c₁ c₂ : ℂ) (t k M N : ℕ) (hk : 1 ≤ k)
    (hM : t ≤ M) (hN : t ≤ N) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k x y (m, n) := by
  rw [discreteAppellF2₂_def]
  refine tsum_prod_eq_sum_box M N fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₂Term_def]
  rw [poch_mul_zero_of_lt hk le_rfl (by omega : t < m + n)]; simp

/-- Finite-sum representation of `ℱ₂⁽²⁾` over `range (t + 1) × range (t + 1)`. -/
theorem discreteAppellF2₂_eq_sum_range (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k x y (m, n) :=
  discreteAppellF2₂_eq_sum_box a b₁ b₂ c₁ c₂ t k t t hk le_rfl le_rfl x y

/-- Finite-sum representation of `ℱ₂⁽²⁾` when `a = -(N : ℂ)` for arbitrary complex `t`. -/
theorem discreteAppellF2₂_eq_sum_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (x y : ℂ) :
    discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term (-(N : ℂ)) b₁ b₂ c₁ c₂ t k x y (m, n) := by
  rw [discreteAppellF2₂_def]
  refine tsum_prod_eq_sum_box N N fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₂Term_def]
  have hlt : N < m + n := by omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt) with ⟨r, hr⟩
  rw [hr, ascPochhammer_eval_neg_natCast_of_lt (hr ▸ hlt)]; simp

/-- Finite-sum representation of `ψ₁⁽¹⁾` over `range (t₁ + 1) × range (t₂ + 1)`. -/
theorem discreteHumbertPsi1₁_eq_sum_range (a b₁ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteHumbertPsi1₁ a b₁ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        discreteHumbertPsi1₁Term a b₁ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) := by
  rw [discreteHumbertPsi1₁_def]
  refine tsum_prod_eq_sum_box t₁ t₂ fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteHumbertPsi1₁Term_def]
  rcases h with hm | hn
  · rw [poch_mul_zero_of_lt hk₁ le_rfl hm]; simp
  · rw [poch_mul_zero_of_lt hk₂ le_rfl hn]; simp

/-- Finite-sum representation of `ψ₂⁽¹⁾` over `range (t₁ + 1) × range (t₂ + 1)`. -/
theorem discreteHumbertPsi2₁_eq_sum_range (a c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteHumbertPsi2₁ a c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        discreteHumbertPsi2₁Term a c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) := by
  rw [discreteHumbertPsi2₁_def]
  refine tsum_prod_eq_sum_box t₁ t₂ fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteHumbertPsi2₁Term_def]
  rcases h with hm | hn
  · rw [poch_mul_zero_of_lt hk₁ le_rfl hm]; simp
  · rw [poch_mul_zero_of_lt hk₂ le_rfl hn]; simp

/-- Finite-sum representation of `ψ₁⁽²⁾` over `range (t + 1) × range (t + 1)`. -/
theorem discreteHumbertPsi1₂_eq_sum_range (a b₁ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteHumbertPsi1₂ a b₁ c₁ c₂ (t : ℂ) k x y =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        discreteHumbertPsi1₂Term a b₁ c₁ c₂ (t : ℂ) k x y (m, n) := by
  rw [discreteHumbertPsi1₂_def]
  refine tsum_prod_eq_sum_box t t fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteHumbertPsi1₂Term_def]
  rw [poch_mul_zero_of_lt hk le_rfl (by omega : t < m + n)]; simp

/-- Finite-sum representation of `ψ₂⁽²⁾` over `range (t + 1) × range (t + 1)`. -/
theorem discreteHumbertPsi2₂_eq_sum_range (a c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteHumbertPsi2₂ a c₁ c₂ (t : ℂ) k x y =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        discreteHumbertPsi2₂Term a c₁ c₂ (t : ℂ) k x y (m, n) := by
  rw [discreteHumbertPsi2₂_def]
  refine tsum_prod_eq_sum_box t t fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteHumbertPsi2₂Term_def]
  rw [poch_mul_zero_of_lt hk le_rfl (by omega : t < m + n)]; simp

/-- Finite-sum reduction for `kampeDeFeriet` when `-(N : ℂ) ∈ A`. -/
theorem kampeDeFeriet_eq_sum_range_of_mem_A {A B C D E F : List ℂ} {N : ℕ}
    (hN : (-(N : ℂ)) ∈ A) (x y : ℂ) :
    kampeDeFeriet A B C D E F x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        kampeDeFerietTerm A B C D E F x y (m, n) := by
  rw [kampeDeFeriet_def]
  refine tsum_prod_eq_sum_box N N fun ⟨m, n⟩ h ↦ ?_
  simp only [kampeDeFerietTerm_def]
  have hlt : N < m + n := by omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt) with ⟨r, hr⟩
  have hzero : (0 : ℂ) ∈ A.map (fun α ↦ (ascPochhammer ℂ (m + n)).eval α) :=
    List.mem_map.mpr
      ⟨-(N : ℂ), hN, by rw [hr]; exact ascPochhammer_eval_neg_natCast_of_lt (hr ▸ hlt)⟩
  rw [List.prod_eq_zero hzero]; simp

/-- Finite-sum reduction for `kampeDeFeriet` when `-(M : ℂ) ∈ B` and `-(N : ℂ) ∈ C`. -/
theorem kampeDeFeriet_eq_sum_range_of_mem_BC {A B C D E F : List ℂ} {M N : ℕ}
    (hM : (-(M : ℂ)) ∈ B) (hN : (-(N : ℂ)) ∈ C) (x y : ℂ) :
    kampeDeFeriet A B C D E F x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        kampeDeFerietTerm A B C D E F x y (m, n) := by
  rw [kampeDeFeriet_def]
  refine tsum_prod_eq_sum_box M N fun ⟨m, n⟩ h ↦ ?_
  simp only [kampeDeFerietTerm_def]
  dsimp at h
  rcases h with hm | hn
  · have hzero : (0 : ℂ) ∈ B.map (fun β ↦ (ascPochhammer ℂ m).eval β) :=
      List.mem_map.mpr ⟨-(M : ℂ), hM, ascPochhammer_eval_neg_natCast_of_lt hm⟩
    rw [List.prod_eq_zero hzero]; simp
  · have hzero : (0 : ℂ) ∈ C.map (fun γ ↦ (ascPochhammer ℂ n).eval γ) :=
      List.mem_map.mpr ⟨-(N : ℂ), hN, ascPochhammer_eval_neg_natCast_of_lt hn⟩
    rw [List.prod_eq_zero hzero]; simp

/-- Any finite bivariate polynomial sum is differentiable in its first variable `x`. -/
theorem differentiableAt_bivariate_sum_x (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    DifferentiableAt ℂ (fun u ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, c m n * u ^ m * y ^ n) x := by fun_prop

/-- Any finite bivariate polynomial sum is differentiable in its second variable `y`. -/
theorem differentiableAt_bivariate_sum_y (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    DifferentiableAt ℂ (fun v ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, c m n * x ^ m * v ^ n) y := by fun_prop

/-- Action of `eulerThetaX` (`x ∂/∂x`) on a finite bivariate polynomial sum. -/
theorem eulerThetaX_sum_pow (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    eulerThetaX (fun u v ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, c m n * u ^ m * v ^ n) x y =
      ∑ m ∈ s₁, ∑ n ∈ s₂, (m : ℂ) * c m n * x ^ m * y ^ n := by
  rw [eulerThetaX_def, deriv_fun_sum fun m _ ↦ by fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [deriv_fun_sum fun n _ ↦ by fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [deriv_mul_const_field, deriv_const_mul_field, deriv_pow_field]
  cases m with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Action of `eulerPhiY` (`y ∂/∂y`) on a finite bivariate polynomial sum. -/
theorem eulerPhiY_sum_pow (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    eulerPhiY (fun u v ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, c m n * u ^ m * v ^ n) x y =
      ∑ m ∈ s₁, ∑ n ∈ s₂, (n : ℂ) * c m n * x ^ m * y ^ n := by
  rw [eulerPhiY_def, deriv_fun_sum fun m _ ↦ by fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [deriv_fun_sum fun n _ ↦ by fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [deriv_const_mul_field, deriv_pow_field]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Iterated `x`-derivative of a finite bivariate polynomial sum via `Nat.descFactorial`. -/
theorem iteratedDeriv_bivariate_sum_x (r : ℕ) (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    iteratedDeriv r (fun u ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, c m n * u ^ m * y ^ n) x =
      ∑ m ∈ s₁, ∑ n ∈ s₂, (m.descFactorial r : ℂ) * c m n * x ^ (m - r) * y ^ n := by
  rw [iteratedDeriv_fun_sum fun m _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_fun_sum fun n _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field, iteratedDeriv_pow]; ring

/-- Iterated `y`-derivative of a finite bivariate polynomial sum via `Nat.descFactorial`. -/
theorem iteratedDeriv_bivariate_sum_y (r : ℕ) (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    iteratedDeriv r (fun v ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, c m n * x ^ m * v ^ n) y =
      ∑ m ∈ s₁, ∑ n ∈ s₂, (n.descFactorial r : ℂ) * c m n * x ^ m * y ^ (n - r) := by
  rw [iteratedDeriv_fun_sum fun m _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_fun_sum fun n _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]; ring

/-! ### Section 3: Shifted Contiguous Differential and Difference Operators -/

/-- Shifted total Euler differential operator `(c + θ + φ) F(x, y)`. -/
def eulerShiftThetaPhi (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  c * F x y + eulerThetaX F x y + eulerPhiY F x y

/-- Unfolding identity for `eulerShiftThetaPhi`. -/
theorem eulerShiftThetaPhi_def (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerShiftThetaPhi c F x y = c * F x y + eulerThetaX F x y + eulerPhiY F x y := by rfl

@[simp, grind =]
theorem eulerShiftThetaPhi_apply (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerShiftThetaPhi c F x y = c * F x y + eulerThetaX F x y + eulerPhiY F x y := by rfl

/-- Shifted first-variable Euler differential operator `(c + θ) F(x, y)`. -/
def eulerShiftTheta (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  c * F x y + eulerThetaX F x y

/-- Unfolding identity for `eulerShiftTheta`. -/
theorem eulerShiftTheta_def (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerShiftTheta c F x y = c * F x y + eulerThetaX F x y := by rfl

@[simp, grind =]
theorem eulerShiftTheta_apply (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerShiftTheta c F x y = c * F x y + eulerThetaX F x y := by rfl

/-- Shifted second-variable Euler differential operator `(c + φ) F(x, y)`. -/
def eulerShiftPhi (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  c * F x y + eulerPhiY F x y

/-- Unfolding identity for `eulerShiftPhi`. -/
theorem eulerShiftPhi_def (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerShiftPhi c F x y = c * F x y + eulerPhiY F x y := by rfl

@[simp, grind =]
theorem eulerShiftPhi_apply (c : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    eulerShiftPhi c F x y = c * F x y + eulerPhiY F x y := by rfl

/-- Shifted univariate discrete Euler operator `(c + (1 / k) Θ_t) f(t)`. -/
def discreteShiftTheta (c : ℂ) (k : ℕ) (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  c * f t + (1 / (k : ℂ)) * DiscreteDiff.discreteTheta f t

/-- Unfolding identity for `discreteShiftTheta`. -/
theorem discreteShiftTheta_def (c : ℂ) (k : ℕ) (f : ℂ → ℂ) (t : ℂ) :
    discreteShiftTheta c k f t = c * f t + (1 / (k : ℂ)) * DiscreteDiff.discreteTheta f t := by
  rfl

@[simp, grind =]
theorem discreteShiftTheta_apply (c : ℂ) (k : ℕ) (f : ℂ → ℂ) (t : ℂ) :
    discreteShiftTheta c k f t = c * f t + (1 / (k : ℂ)) * DiscreteDiff.discreteTheta f t := by
  rfl

/-- Shifted bivariate discrete Euler operator
`(c + (1 / k₁) Θ_{t₁} + (1 / k₂) Θ_{t₂}) G(t₁, t₂)`. -/
def discreteShiftTheta₁₂ (c : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  c * G t₁ t₂ + (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun u₁ ↦ G u₁ t₂) t₁ +
    (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun u₂ ↦ G t₁ u₂) t₂

/-- Unfolding identity for `discreteShiftTheta₁₂`. -/
theorem discreteShiftTheta₁₂_def (c : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    discreteShiftTheta₁₂ c k₁ k₂ G t₁ t₂ =
      c * G t₁ t₂ + (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun u₁ ↦ G u₁ t₂) t₁ +
        (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun u₂ ↦ G t₁ u₂) t₂ := by rfl

@[simp, grind =]
theorem discreteShiftTheta₁₂_apply (c : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    discreteShiftTheta₁₂ c k₁ k₂ G t₁ t₂ =
      c * G t₁ t₂ + (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun u₁ ↦ G u₁ t₂) t₁ +
        (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun u₂ ↦ G t₁ u₂) t₂ := by rfl

/-- Shifted first-parameter discrete Euler operator `(c + (1 / k₁) Θ_{t₁}) G(t₁, t₂)`. -/
def discreteShiftTheta₁ (c : ℂ) (k₁ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  c * G t₁ t₂ + (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun u₁ ↦ G u₁ t₂) t₁

/-- Unfolding identity for `discreteShiftTheta₁`. -/
theorem discreteShiftTheta₁_def (c : ℂ) (k₁ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    discreteShiftTheta₁ c k₁ G t₁ t₂ =
      c * G t₁ t₂ + (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun u₁ ↦ G u₁ t₂) t₁ := by rfl

@[simp, grind =]
theorem discreteShiftTheta₁_apply (c : ℂ) (k₁ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    discreteShiftTheta₁ c k₁ G t₁ t₂ =
      c * G t₁ t₂ + (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun u₁ ↦ G u₁ t₂) t₁ := by rfl

/-- Shifted second-parameter discrete Euler operator `(c + (1 / k₂) Θ_{t₂}) G(t₁, t₂)`. -/
def discreteShiftTheta₂ (c : ℂ) (k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  c * G t₁ t₂ + (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun u₂ ↦ G t₁ u₂) t₂

/-- Unfolding identity for `discreteShiftTheta₂`. -/
theorem discreteShiftTheta₂_def (c : ℂ) (k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    discreteShiftTheta₂ c k₂ G t₁ t₂ =
      c * G t₁ t₂ + (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun u₂ ↦ G t₁ u₂) t₂ := by rfl

@[simp, grind =]
theorem discreteShiftTheta₂_apply (c : ℂ) (k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    discreteShiftTheta₂ c k₂ G t₁ t₂ =
      c * G t₁ t₂ + (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun u₂ ↦ G t₁ u₂) t₂ := by rfl

end Papers.arxiv_2401_06501

end
