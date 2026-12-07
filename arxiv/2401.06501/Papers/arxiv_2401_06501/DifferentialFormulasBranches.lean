module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.DifferentialFormulas

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Nat.Factorial.BigOperators
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Terminating Difference-Differential Branches for `ℱ₂⁽¹⁾`

Extension of `DifferentialFormulas.lean` covering the remaining terminating polynomial branches
(`a ∈ -ℕ`, `b₁, b₂ ∈ -ℕ`, and mixed `b₁ ∈ -ℕ` / `t₂ ∈ ℕ` or `t₁ ∈ ℕ` / `b₂ ∈ -ℕ`) for the
forward-difference, repaired all-order derivative, first-order Euler-operator, and weighted
`r`-th derivative formulas for `discreteAppellF2₁` in Section 3 (`main.tex` lines 308–338), proved
under standard Lean axioms.

## Main declarations

- **Forward-difference branches**: `discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_a`,
  `discreteAppellF2₁_fwdDiff_t₂_iter_of_neg_nat_a`,
  `discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b`,
  `discreteAppellF2₁_fwdDiff_t₂_iter_of_neg_nat_b`,
  `discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b₁_nat_t₂`,
  `discreteAppellF2₁_fwdDiff_t₂_iter_of_nat_t₁_neg_nat_b₂`.
- **Derivative and Euler-operator branches** (`x^r (∂/∂x)^r` / `y^r (∂/∂y)^r` forms):
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_a`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_b`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_b₁_nat_t₂`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_nat_t₁_neg_nat_b₂`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_a`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_b`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_b₁_nat_t₂`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_nat_t₁_neg_nat_b₂`, plus the corresponding
  `iteratedDeriv_{x,y}`, `eulerThetaX`, `eulerPhiY`, and weighted `iteratedDeriv_pow_*` branches.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators Topology
open Complex Polynomial

/-! ### Section 1: Internal Helpers and Box-Generic Reductions -/

private lemma discreteAppellF2₁Term_symm (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      discreteAppellF2₁Term a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₁Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₁_symm (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppellF2₁_def, discreteAppellF2₁_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ (discreteAppellF2₁Term_symm a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x p).symm

private lemma ascPochhammer_neg_natCast_eq_zero_of_lt {N k : ℕ} (hlt : N < k) :
    (ascPochhammer ℂ k).eval (-(N : ℂ)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt) with ⟨r, hr⟩
  rw [hr, ascPochhammer_eval_neg_natCast_of_lt (hr ▸ hlt)]

private lemma fallFact_shift_neg (m k r : ℕ) (t : ℂ) :
    (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (-t) *
        ((-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-(t - (r : ℂ)))) =
      (-1 : ℂ) ^ (m * k + r) * (ascPochhammer ℂ (m * k + r)).eval (-t) := by
  rw [add_comm (m * k) r, pow_add, ascPochhammer_eval_add_nat (-t) r (m * k),
    show -(t - (r : ℂ)) = -t + (r : ℂ) by ring]
  ring

private lemma poch_eval_sub_eq_prod (z : ℂ) (r : ℕ) :
    (ascPochhammer ℂ r).eval (z - (r : ℂ) + 1) =
      ∏ j ∈ Finset.range r, (z - (j : ℂ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ascPochhammer_succ_left, eval_mul, eval_X]
    have hcomp : ((ascPochhammer ℂ r).comp (X + 1)).eval (z - ((r + 1 : ℕ) : ℂ) + 1) =
        (ascPochhammer ℂ r).eval (z - (r : ℂ) + 1) := by
      rw [eval_comp, eval_add, eval_X, eval_one]; congr 1; push_cast; ring
    rw [hcomp, ih]
    have hfront : z - ((r + 1 : ℕ) : ℂ) + 1 = z - (r : ℂ) := by push_cast; ring
    rw [hfront, mul_comm]

private lemma iteratedDeriv_cpow_const_of_mem_slitPlane (z : ℂ) (r : ℕ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ z) x =
      (ascPochhammer ℂ r).eval (z - (r : ℂ) + 1) * x ^ (z - (r : ℂ)) := by
  rw [poch_eval_sub_eq_prod]
  suffices Set.EqOn (iteratedDeriv r (fun u : ℂ ↦ u ^ z))
      (fun u : ℂ ↦ (∏ j ∈ Finset.range r, (z - (j : ℂ))) * u ^ (z - (r : ℂ)))
      Complex.slitPlane from this hx
  induction r with
  | zero => intro u _; simp
  | succ r ih =>
    intro u hu
    have hderiv_eq : iteratedDeriv r (fun v : ℂ ↦ v ^ z) =ᶠ[𝓝 u]
        fun v : ℂ ↦ (∏ j ∈ Finset.range r, (z - (j : ℂ))) * v ^ (z - (r : ℂ)) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hu] with v hv
      exact ih hv
    rw [iteratedDeriv_succ, hderiv_eq.deriv_eq, deriv_const_mul_field,
      Complex.deriv_cpow_const hu, Finset.prod_range_succ]
    push_cast
    rw [show z - ((r : ℂ) + 1) = z - (r : ℂ) - 1 by ring]
    ring

private lemma iteratedDeriv_cpow_const_mul_pow_of_mem_slitPlane (z : ℂ) (m r : ℕ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ m) x =
      (ascPochhammer ℂ r).eval (z + (m : ℂ) - (r : ℂ) + 1) *
        x ^ (z + (m : ℂ) - (r : ℂ)) := by
  have heq : (fun u : ℂ ↦ u ^ z * u ^ m) =ᶠ[𝓝 x] fun u : ℂ ↦ u ^ (z + (m : ℂ)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
    rw [← Complex.cpow_natCast u m, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hu)]
  rw [heq.iteratedDeriv_eq, iteratedDeriv_cpow_const_of_mem_slitPlane (z + (m : ℂ)) r hx]

private lemma iteratedDeriv_cpow_const_mul_pow_add (z : ℂ) (m r : ℕ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ (z + (r : ℂ) - 1) * u ^ m) x =
      (ascPochhammer ℂ r).eval (z + (m : ℂ)) * x ^ (z - 1) * x ^ m := by
  have h1 := iteratedDeriv_cpow_const_mul_pow_of_mem_slitPlane (z + (r : ℂ) - 1) m r hx
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have harg : z + (r : ℂ) - 1 + (m : ℂ) - (r : ℂ) + 1 = z + (m : ℂ) := by ring
  have hexp : z + (r : ℂ) - 1 + (m : ℂ) - (r : ℂ) = (z - 1) + (m : ℂ) := by ring
  rw [harg, hexp, Complex.cpow_add _ _ hx0, Complex.cpow_natCast] at h1
  simpa only [mul_assoc] using h1

private lemma iteratedDeriv_cpow_sub_one_mul_pow (c : ℂ) (m r : ℕ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ (c - 1) * u ^ m) x =
      (ascPochhammer ℂ r).eval (c - (r : ℂ) + (m : ℂ)) * x ^ (c - (r : ℂ) - 1) * x ^ m := by
  have h1 := iteratedDeriv_cpow_const_mul_pow_of_mem_slitPlane (c - 1) m r hx
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have harg : c - 1 + (m : ℂ) - (r : ℂ) + 1 = c - (r : ℂ) + (m : ℂ) := by ring
  have hexp : c - 1 + (m : ℂ) - (r : ℂ) = (c - (r : ℂ) - 1) + (m : ℂ) := by ring
  rw [harg, hexp, Complex.cpow_add _ _ hx0, Complex.cpow_natCast] at h1
  simpa only [mul_assoc] using h1

private lemma iteratedDeriv_sum_cpow_mul_pow_bi (z : ℂ) (r M : ℕ) (w : ℕ → ℕ → ℂ)
    (d : ℕ → ℕ → ℕ) (s₂ : Finset ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ s₂,
        w m n * (u ^ z * u ^ (d m n))) x =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ s₂,
        w m n * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (d m n)) x := by
  have hfun : (fun u : ℂ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ s₂,
        w m n * (u ^ z * u ^ (d m n))) =
      ∑ m ∈ Finset.range (M + 1), fun u : ℂ ↦ ∑ n ∈ s₂, w m n * (u ^ z * u ^ (d m n)) := by
    ext u; simp only [Finset.sum_apply]
  have hterm : ∀ m n : ℕ, ContDiffAt ℂ r (fun u : ℂ ↦ w m n * (u ^ z * u ^ (d m n))) x :=
    fun m n ↦ AnalyticAt.contDiffAt <| analyticAt_const.mul
      ((analyticAt_id.cpow analyticAt_const hx).mul (analyticAt_id.pow (d m n)))
  rw [hfun, iteratedDeriv_sum (fun m _ ↦ ContDiffAt.sum fun n _ ↦ hterm m n)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_fun_sum (fun n _ ↦ hterm m n)]
  refine Finset.sum_congr rfl fun n _ ↦ iteratedDeriv_const_mul_field (w m n) _

private lemma ascPochhammer_eval_add_sub_nat (c : ℂ) (m r : ℕ)
    (hc : ∀ j : ℕ, c - (r : ℂ) + (j : ℂ) ≠ 0) :
    (ascPochhammer ℂ r).eval (c - (r : ℂ) + (m : ℂ)) / (ascPochhammer ℂ m).eval c =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c) /
        (ascPochhammer ℂ m).eval (c - (r : ℂ)) := by
  have hmul : (ascPochhammer ℂ r).eval (c - (r : ℂ)) * (ascPochhammer ℂ m).eval c =
      (ascPochhammer ℂ m).eval (c - (r : ℂ)) *
        (ascPochhammer ℂ r).eval (c - (r : ℂ) + (m : ℂ)) := by
    have h1 := ascPochhammer_eval_add_nat (c - (r : ℂ)) r m
    have h2 := ascPochhammer_eval_add_nat (c - (r : ℂ)) m r
    rw [Nat.add_comm r m, show c - (r : ℂ) + (r : ℂ) = c by ring] at h1
    exact h1.symm.trans h2
  have hcm0 : (ascPochhammer ℂ m).eval c ≠ 0 := by
    refine ascPochhammer_eval_ne_zero (fun j ↦ ?_) m
    have hj := hc (r + j)
    push_cast at hj
    rwa [show c - (r : ℂ) + ((r : ℂ) + (j : ℂ)) = c + (j : ℂ) by ring] at hj
  have hcrm0 : (ascPochhammer ℂ m).eval (c - (r : ℂ)) ≠ 0 :=
    ascPochhammer_eval_ne_zero hc m
  have hrefl : (ascPochhammer ℂ r).eval (c - (r : ℂ)) =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (1 - c) r
    have h1 : 1 - (1 - c) - (r : ℂ) = c - (r : ℂ) := by ring
    rw [h1] at h
    exact h
  rw [← hrefl, div_eq_div_iff hcm0 hcrm0]
  linear_combination hmul.symm

private lemma desc_div_factorial (m r : ℕ) :
    (((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ)) = 1 / (m.factorial : ℂ) := by
  have hnat : (m + r).descFactorial r * m.factorial = (m + r).factorial := by
    have h := Nat.factorial_mul_descFactorial (show r ≤ m + r by omega)
    rw [Nat.add_sub_cancel] at h
    linarith [h]
  have hfac : ((m + r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff hfac hmfac, one_mul]
  exact_mod_cast hnat

private lemma term_factor_add_b (b : ℂ) (m r : ℕ) :
    (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ r).eval (b + (m : ℂ)) =
      (ascPochhammer ℂ r).eval b * (ascPochhammer ℂ m).eval (b + (r : ℂ)) := by
  rw [← ascPochhammer_eval_add_nat b m r, add_comm m r, ascPochhammer_eval_add_nat]

private lemma f2₁_pow_b₁_term_match (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n r : ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
        iteratedDeriv r (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * u ^ m) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
  rw [iteratedDeriv_cpow_const_mul_pow_add b₁ m r hx]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]
  set A := (ascPochhammer ℂ (m + n)).eval a
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T₁ := (-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)
  set T₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)
  set D := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = ((A * B₂ * T₁ * T₂) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ r).eval (b₁ + (m : ℂ))) := by ring
    _ = ((A * B₂ * T₁ * T₂) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + (r : ℂ))) := by
        rw [term_factor_add_b b₁ m r]
    _ = _ := by ring

private lemma f2₁_pow_a_term_match (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n r : ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
        iteratedDeriv r (fun u ↦ u ^ (a + (r : ℂ) - 1) * u ^ (m + n)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁Term (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) (m, n) := by
  rw [iteratedDeriv_cpow_const_mul_pow_add a (m + n) r hx]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one, mul_pow, pow_add]
  set B₁ := (ascPochhammer ℂ m).eval b₁
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T₁ := (-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)
  set T₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)
  set D := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = ((B₁ * B₂ * T₁ * T₂) / D * y ^ n * x ^ (a - 1) * (x ^ m * x ^ n)) *
          ((ascPochhammer ℂ (m + n)).eval a *
            (ascPochhammer ℂ r).eval (a + ((m + n : ℕ) : ℂ))) := by ring
    _ = ((B₁ * B₂ * T₁ * T₂) / D * y ^ n * x ^ (a - 1) * (x ^ m * x ^ n)) *
          ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + (r : ℂ))) := by
        rw [term_factor_add_b a (m + n) r]
    _ = _ := by ring

private lemma f2₁_pow_c₁_term_match (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n r : ℕ)
    (hc₁ : ∀ j : ℕ, c₁ - (r : ℂ) + (j : ℂ) ≠ 0) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
        iteratedDeriv r (fun u ↦ u ^ (c₁ - 1) * u ^ m) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₁Term a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
  rw [iteratedDeriv_cpow_sub_one_mul_pow c₁ m r hx]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]
  set N' := (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
    (ascPochhammer ℂ n).eval b₂ *
    ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))
  set D := (ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = (N' / D * x ^ (c₁ - (r : ℂ) - 1) * x ^ m * y ^ n) *
          ((ascPochhammer ℂ r).eval (c₁ - (r : ℂ) + (m : ℂ)) / (ascPochhammer ℂ m).eval c₁) := by
        ring
    _ = (N' / D * x ^ (c₁ - (r : ℂ) - 1) * x ^ m * y ^ n) *
          ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) /
            (ascPochhammer ℂ m).eval (c₁ - (r : ℂ))) := by
        rw [ascPochhammer_eval_add_sub_nat c₁ m r hc₁]
    _ = _ := by ring

/-! #### Box-generic `fwdDiff_t₁_iter`, `iteratedDeriv_x`, and weighted `x`-derivative helpers -/

private lemma fwdDiff_iter_eq_of_le {f g : ℂ → ℂ} {r : ℕ} {t : ℂ}
    (h : ∀ j : ℕ, j ≤ r → f (t + j) = g (t + j)) :
    (fwdDiff (1 : ℂ))^[r] f t = (fwdDiff (1 : ℂ))^[r] g t := by
  induction r generalizing t with
  | zero => simpa using h 0 (le_refl 0)
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff]
    have h0 : (fwdDiff (1 : ℂ))^[r] f t = (fwdDiff (1 : ℂ))^[r] g t :=
      ih fun j hj ↦ h j (Nat.le_succ_of_le hj)
    have h1 : (fwdDiff (1 : ℂ))^[r] f (t + 1) = (fwdDiff (1 : ℂ))^[r] g (t + 1) := by
      refine ih fun j hj ↦ ?_
      rw [show t + 1 + (j : ℂ) = t + ((j + 1 : ℕ) : ℂ) by push_cast; ring]
      exact h (j + 1) (Nat.succ_le_succ hj)
    rw [h0, h1]

private lemma fwdDiff_iter_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (r : ℕ) (t : ℂ) :
    (fwdDiff (1 : ℂ))^[r] (fun u ↦ ∑ i ∈ s, f i u) t =
      ∑ i ∈ s, (fwdDiff (1 : ℂ))^[r] (f i) t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_succ_apply', fwdDiff]

private lemma fwdDiff_iter_const_mul (c : ℂ) (f : ℂ → ℂ) (r : ℕ) (t : ℂ) :
    (fwdDiff (1 : ℂ))^[r] (fun u ↦ c * f u) t = c * (fwdDiff (1 : ℂ))^[r] f t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← mul_sub,
      Function.iterate_succ_apply', fwdDiff]

private lemma fwdDiff_iter_neg_one_pow_ascPochhammer (m r : ℕ) (t : ℂ) :
    (fwdDiff (1 : ℂ))^[r] (fun u ↦ (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u)) t =
      if r ≤ m then
        (m.descFactorial r : ℂ) * (-1 : ℂ) ^ (m - r) *
          (ascPochhammer ℂ (m - r)).eval (-t)
      else 0 := by
  induction r generalizing m t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero =>
      have h0 : fwdDiff (1 : ℂ) (fun u ↦ (-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-u)) = 0 := by
        ext u; simp [fwdDiff]
      have hconst0 : (fwdDiff (1 : ℂ))^[r] (0 : ℂ → ℂ) t = 0 := by
        clear ih
        induction r generalizing t with
        | zero => rfl
        | succ r ih' =>
          rw [Function.iterate_succ_apply', fwdDiff, ih', ih', sub_self]
      rw [h0, hconst0]
      simp [show ¬(r + 1 ≤ 0) by omega]
    | succ m =>
      have hstep : fwdDiff (1 : ℂ)
          (fun u ↦ (-1 : ℂ) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (-u)) =
          fun u ↦ ((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u)) := by
        ext u; exact DiscreteDiff.fwdDiff_neg_one_pow_ascPochhammer m u
      rw [hstep, fwdDiff_iter_const_mul, ih m t]
      split_ifs with hrm hrm'
      · have hm : m + 1 - (r + 1) = m - r := by omega
        have hdf : (m + 1).descFactorial (r + 1) = (m + 1) * m.descFactorial r := by
          simpa [Nat.succ_eq_add_one] using Nat.succ_descFactorial_succ m r
        rw [hm, hdf]; push_cast; ring
      · omega
      · omega
      · simp

private lemma discreteAppellF2₁_fwdDiff_t₁_iter_of_box_lt (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₂ r M N : ℕ) (x y : ℂ) (hMr : M < r)
    (hsupp : ∀ j : ℕ, j ≤ r → ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ + (j : ℂ)) t₂ 1 k₂ x y p = 0)
    (hrhs : (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ = 0) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) t₁ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  let P : ℂ → ℂ := fun u₁ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y (m, n)
  have hloc : ∀ j : ℕ, j ≤ r →
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ + j) t₂ 1 k₂ x y = P (t₁ + j) := fun j hj ↦
    discreteAppellF2₁_eq_sum_of_box a b₁ b₂ c₁ c₂ (t₁ + j) t₂ 1 k₂ M N x y (hsupp j hj)
  rw [fwdDiff_iter_eq_of_le hloc]
  have hP0 : (fwdDiff (1 : ℂ))^[r] P t₁ = 0 := by
    dsimp [P]
    rw [fwdDiff_iter_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [fwdDiff_iter_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hsplit : (fun u₁ ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y (m, n)) =
        fun u₁ ↦ (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
            (ascPochhammer ℂ n).eval b₂ *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) *
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) := by
      ext u₁; simp [discreteAppellF2₁Term_def]; ring
    have hrm : ¬(r ≤ m) := by have := Finset.mem_range.mp hm; omega
    rw [hsplit, fwdDiff_iter_const_mul, fwdDiff_iter_neg_one_pow_ascPochhammer]
    simp [hrm]
  rw [hP0, hrhs]; simp

private lemma f2₁_shift_x_term_match (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n r : ℕ)
    (x y : ℂ) :
    ((m + r).descFactorial r : ℂ) *
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m + r, n) * x ^ m * y ^ n =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y (m, n) := by
  have ha : (ascPochhammer ℂ (m + r + n)).eval a =
      (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) := by
    rw [show m + r + n = r + (m + n) by omega, ascPochhammer_eval_add_nat]
  have hb₁ : (ascPochhammer ℂ (m + r)).eval b₁ =
      (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r) := by
    rw [add_comm m r, ascPochhammer_eval_add_nat]
  have hc₁ : (ascPochhammer ℂ (m + r)).eval c₁ =
      (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) := by
    rw [add_comm m r, ascPochhammer_eval_add_nat]
  have ht : (-1 : ℂ) ^ ((m + r) * k₁) * (ascPochhammer ℂ ((m + r) * k₁)).eval (-t₁) =
      (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-t₁) *
        ((-1 : ℂ) ^ (m * k₁) *
          (ascPochhammer ℂ (m * k₁)).eval (-(t₁ - ((r * k₁ : ℕ) : ℂ)))) := by
    rw [add_mul]; exact (fallFact_shift_neg m k₁ (r * k₁) t₁).symm
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]
  rw [ha, hb₁, hc₁, ht]
  set R := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) *
    ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)) *
    (ascPochhammer ℂ n).eval b₂ *
    ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-t₁) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ - ((r * k₁ : ℕ) : ℂ))))) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))
  set D := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) *
    (ascPochhammer ℂ n).eval c₂ * (n.factorial : ℂ)
  have hdf : (((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ)) *
      (R / D * x ^ m * y ^ n) = (1 / (m.factorial : ℂ)) * (R / D * x ^ m * y ^ n) := by
    rw [desc_div_factorial]
  calc
    _ = (((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ)) *
        (R / D * x ^ m * y ^ n) := by dsimp [R, D]; ring
    _ = (1 / (m.factorial : ℂ)) * (R / D * x ^ m * y ^ n) := hdf
    _ = _ := by dsimp [R, D]; ring

private lemma f2₁_bivariate_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ M N : ℕ) (y : ℂ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0) :
    (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) =
      fun u ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n) * u ^ m * y ^ n := by
  ext u
  rw [discreteAppellF2₁_eq_sum_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N u y]
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp [discreteAppellF2₁Term_def]
  · intro p hp
    have hterm : discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y p =
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p * u ^ p.1 * y ^ p.2 := by
      simp [discreteAppellF2₁Term_def]
    rw [hterm, hsupp p hp, zero_mul, zero_mul]

private lemma discreteAppellF2₁_fwdDiff_t₁_iter_of_box_le (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₂ r M N : ℕ) (x y : ℂ) (hrM : r ≤ M)
    (hsupp_lhs : ∀ j : ℕ, j ≤ r → ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ + (j : ℂ)) t₂ 1 k₂ x y p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M - r < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y p = 0) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) t₁ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  let base : ℕ → ℕ → ℂ := fun m n ↦
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  let P : ℂ → ℂ := fun u₁ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y (m, n)
  have hloc : ∀ j : ℕ, j ≤ r →
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ + j) t₂ 1 k₂ x y = P (t₁ + j) := fun j hj ↦
    discreteAppellF2₁_eq_sum_of_box a b₁ b₂ c₁ c₂ (t₁ + j) t₂ 1 k₂ M N x y (hsupp_lhs j hj)
  rw [fwdDiff_iter_eq_of_le hloc]
  have hP : (fwdDiff (1 : ℂ))^[r] P t₁ =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        if r ≤ m then base m n * ((m.descFactorial r : ℂ) * (-1 : ℂ) ^ (m - r) *
          (ascPochhammer ℂ (m - r)).eval (-t₁)) else 0 := by
    dsimp [P]
    rw [fwdDiff_iter_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fwdDiff_iter_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsplit : (fun u₁ ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y (m, n)) =
        fun u₁ ↦ base m n * ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) := by
      ext u₁; simp [base, discreteAppellF2₁Term_def]; ring
    rw [hsplit, fwdDiff_iter_const_mul, fwdDiff_iter_neg_one_pow_ascPochhammer]
    split_ifs <;> simp
  rw [hP, discreteAppellF2₁_eq_sum_of_box (a + r) (b₁ + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ (M - r) N
    x y hsupp_rhs, Finset.mul_sum]
  have hsplit_sum : ∀ f : ℕ → ℂ,
      (∑ m ∈ Finset.range (M + 1), f m) =
        (∑ m ∈ Finset.range r, f m) + ∑ m ∈ Finset.range (M - r + 1), f (m + r) := by
    intro f
    rw [show M + 1 = r + (M - r + 1) by omega, Finset.sum_range_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m r])
  rw [hsplit_sum]
  have hhead0 : (∑ m ∈ Finset.range r, ∑ n ∈ Finset.range (N + 1),
      if r ≤ m then base m n * ((m.descFactorial r : ℂ) * (-1 : ℂ) ^ (m - r) *
        (ascPochhammer ℂ (m - r)).eval (-t₁)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    have hrm : ¬(r ≤ m) := by have := Finset.mem_range.mp hm; omega
    simp [hrm]
  rw [hhead0, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hrm : r ≤ m + r := Nat.le_add_left r m
  dsimp only [base]
  simp only [hrm, ↓reduceIte, Nat.add_sub_cancel]
  have ha : (ascPochhammer ℂ (m + r + n)).eval a =
      (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) := by
    rw [show m + r + n = r + (m + n) by omega, ascPochhammer_eval_add_nat]
  have hb₁ : (ascPochhammer ℂ (m + r)).eval b₁ =
      (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r) := by
    rw [add_comm m r, ascPochhammer_eval_add_nat]
  have hc₁ : (ascPochhammer ℂ (m + r)).eval c₁ =
      (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) := by
    rw [add_comm m r, ascPochhammer_eval_add_nat]
  simp only [discreteAppellF2₁Term_def, mul_one, pow_add]
  rw [ha, hb₁, hc₁]
  set R := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) *
    ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)) *
    (ascPochhammer ℂ n).eval b₂ * ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-t₁)) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))
  set D := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) *
    (ascPochhammer ℂ n).eval c₂ * (n.factorial : ℂ)
  have hdf : (((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ)) *
      (R / D * (x ^ m * x ^ r) * y ^ n) =
      (1 / (m.factorial : ℂ)) * (R / D * (x ^ m * x ^ r) * y ^ n) := by
    rw [desc_div_factorial]
  calc
    _ = (((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ)) *
        (R / D * (x ^ m * x ^ r) * y ^ n) := by dsimp [R, D]; ring
    _ = (1 / (m.factorial : ℂ)) * (R / D * (x ^ m * x ^ r) * y ^ n) := hdf
    _ = _ := by dsimp [R, D]; ring

private lemma discreteAppellF2₁_iteratedDeriv_x_of_box_zero (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r M N : ℕ) (x y : ℂ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0)
    (hlhs : ∀ m n : ℕ, m ≤ M → n ≤ N → r ≤ m →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n) = 0)
    (hrhs : (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
      (ascPochhammer ℂ (r * k₁)).eval (-t₁) = 0) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  rw [f2₁_bivariate_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N y hsupp, iteratedDeriv_bivariate_sum_x]
  have hlhs0 : (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      (m.descFactorial r : ℂ) * discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n) *
        x ^ (m - r) * y ^ n) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
    rcases lt_or_ge m r with hmr | hrm
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]; simp
    · rw [hlhs m n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hrm]; simp
  rw [hlhs0]
  have hzero : (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
      (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁ = 0 := by
    rw [show (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
        (ascPochhammer ℂ (r * k₁)).eval (-t₁) =
      (-1 : ℂ) ^ (r * k₁) * ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
        (ascPochhammer ℂ (r * k₁)).eval (-t₁)) by ring, hrhs, mul_zero, zero_div]
  rw [hzero, zero_mul]

private lemma discreteAppellF2₁_iteratedDeriv_x_of_box_le (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r M N : ℕ) (x y : ℂ) (hrM : r ≤ M)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M - r < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
        (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y p = 0) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  rw [f2₁_bivariate_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N y hsupp_lhs,
    iteratedDeriv_bivariate_sum_x]
  rw [discreteAppellF2₁_eq_sum_of_box (a + r) (b₁ + r) b₂ (c₁ + r) c₂
    (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ (M - r) N x y hsupp_rhs, Finset.mul_sum]
  have hsplit : ∀ f : ℕ → ℂ,
      (∑ m ∈ Finset.range (M + 1), f m) =
        (∑ m ∈ Finset.range r, f m) + ∑ m ∈ Finset.range (M - r + 1), f (m + r) := by
    intro f
    rw [show M + 1 = r + (M - r + 1) by omega, Finset.sum_range_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m r])
  rw [hsplit]
  have hhead0 : (∑ m ∈ Finset.range r, ∑ n ∈ Finset.range (N + 1),
      (m.descFactorial r : ℂ) * discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n) *
        x ^ (m - r) * y ^ n) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]; simp
  rw [hhead0, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Nat.add_sub_cancel]
  exact f2₁_shift_x_term_match a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ m n r x y

private lemma discreteAppellF2₁_iteratedDeriv_cpow_sum_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r M N : ℕ) (z : ℂ) (d : ℕ → ℕ → ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) (g : ℂ → ℂ)
    (hg : ∀ u : ℂ, ∀ m n : ℕ, (g u) ^ n = y ^ n * u ^ (d m n - m))
    (hd : ∀ m n : ℕ, m ≤ d m n)
    (hsupp : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (g u) p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ z * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (g u)) x =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
          iteratedDeriv r (fun u ↦ u ^ z * u ^ (d m n)) x := by
  have hfun :
      (fun u ↦ u ^ z * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (g u)) =
        fun u ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
            (u ^ z * u ^ (d m n)) := by
    ext u
    rw [discreteAppellF2₁_eq_sum_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N u (g u) (hsupp u),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteAppellF2₁Term_def, one_pow, mul_one, hg u m n]
    have hpow : u ^ m * u ^ (d m n - m) = u ^ (d m n) := by
      rw [← pow_add, Nat.add_sub_of_le (hd m n)]
    rw [← hpow]
    ring
  rw [hfun, iteratedDeriv_sum_cpow_mul_pow_bi z r M _ d _ hx]

private lemma discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r M N : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y p = 0 := by
    intro u p hp
    have hterm : discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y p =
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p * u ^ p.1 * y ^ p.2 := by
      simp [discreteAppellF2₁Term_def]
    rw [hterm, hsupp_lhs p hp, zero_mul, zero_mul]
  rw [discreteAppellF2₁_iteratedDeriv_cpow_sum_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r M N
    (b₁ + (r : ℂ) - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hsupp_u]
  rw [discreteAppellF2₁_eq_sum_of_box a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N x y hsupp_rhs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ f2₁_pow_b₁_term_match a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ m n r hx y

private lemma discreteAppellF2₁_iteratedDeriv_pow_a_x_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r M N : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) := by
  have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y) p = 0 := by
    intro u p hp
    have hterm : discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y) p =
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p * u ^ p.1 * (u * y) ^ p.2 := by
      simp [discreteAppellF2₁Term_def]
    rw [hterm, hsupp_lhs p hp, zero_mul, zero_mul]
  rw [discreteAppellF2₁_iteratedDeriv_cpow_sum_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r M N
    (a + (r : ℂ) - 1) (fun m n ↦ m + n) hx y (fun u ↦ u * y)
    (fun u m n ↦ by rw [Nat.add_sub_cancel_left, mul_comm u y, mul_pow])
    (fun m n ↦ Nat.le_add_right m n) hsupp_u]
  rw [discreteAppellF2₁_eq_sum_of_box (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N x (x * y) hsupp_rhs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ f2₁_pow_a_term_match a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ m n r hx y

private lemma discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r M N : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y := by
  have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y p = 0 := by
    intro u p hp
    have hterm : discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y p =
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p * u ^ p.1 * y ^ p.2 := by
      simp [discreteAppellF2₁Term_def]
    rw [hterm, hsupp_lhs p hp, zero_mul, zero_mul]
  rw [discreteAppellF2₁_iteratedDeriv_cpow_sum_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r M N
    (c₁ - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hsupp_u]
  rw [discreteAppellF2₁_eq_sum_of_box a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ M N x y hsupp_rhs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    f2₁_pow_c₁_term_match a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ m n r hc₁ hx y

private lemma f2₁_supp_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    {p : ℕ × ℕ} (hp : L < p.1 ∨ L < p.2) :
    discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0 := by
  simp only [discreteAppellF2₁Term_def]
  rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp

private lemma f2₁_supp_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    {p : ℕ × ℕ} (hp : M < p.1 ∨ N < p.2) :
    discreteAppellF2₁Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0 := by
  rcases hp with hm | hn
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn

/-! ### Section 2: Terminating Forward-Difference Branches for `discreteAppellF2₁` -/

/-- Iterated forward-difference formula in `t₁` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)` with arbitrary
complex `b₁, b₂, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₂ : ℕ` (including `0`). -/
theorem discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₂ r : ℕ) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) t₁ =
      ((ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₁ * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (-(L : ℂ) + r) (b₁ + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  have hsupp_lhs : ∀ j : ℕ, j ≤ r → ∀ p : ℕ × ℕ, L < p.1 ∨ L < p.2 →
      discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ (t₁ + (j : ℂ)) t₂ 1 k₂ x y p = 0 := by
    intro _ _ p hp
    simp only [discreteAppellF2₁Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
  rcases lt_or_ge L r with hLr | hrL
  · exact discreteAppellF2₁_fwdDiff_t₁_iter_of_box_lt (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₂ r L L
      x y hLr hsupp_lhs (by rw [ascPochhammer_neg_natCast_eq_zero_of_lt hLr, zero_mul])
  · refine discreteAppellF2₁_fwdDiff_t₁_iter_of_box_le (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₂ r L L
      x y hrL hsupp_lhs fun p hp ↦ ?_
    simp only [discreteAppellF2₁Term_def]
    have hcast : -(L : ℂ) + (r : ℂ) = -((L - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrL]; ring
    rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - r < p.1 + p.2)]; simp

/-- Iterated forward-difference formula in `t₂` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)` with arbitrary
complex `b₁, b₂, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₁ : ℕ` (including `0`). -/
theorem discreteAppellF2₁_fwdDiff_t₂_iter_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ r : ℕ) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₂ ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ u₂ k₁ 1 x y) t₂ =
      ((ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₂ * y ^ r /
          (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (-(L : ℂ) + r) b₁ (b₂ + r) c₁ (c₂ + r) t₁ t₂ k₁ 1 x y := by
  have hfun : (fun u₂ ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ u₂ k₁ 1 x y) =
      fun u₂ ↦ discreteAppellF2₁ (-(L : ℂ)) b₂ b₁ c₂ c₁ u₂ t₁ 1 k₁ y x := by
    ext u₂; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ k₁ r y x,
    discreteAppellF2₁_symm]

/-- Iterated forward-difference formula in `t₁` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and
`b₂ = -(N : ℂ)` with arbitrary complex `a, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₂ : ℕ`. -/
theorem discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₂ r : ℕ) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ u₁ t₂ 1 k₂ x y) t₁ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval (-(M : ℂ)) * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) (-(N : ℂ)) (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  have hsupp_lhs : ∀ j : ℕ, j ≤ r → ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ (t₁ + (j : ℂ)) t₂ 1 k₂ x y p = 0 := by
    intro _ _ p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn
  rcases lt_or_ge M r with hMr | hrM
  · exact discreteAppellF2₁_fwdDiff_t₁_iter_of_box_lt a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₂
      r M N x y hMr hsupp_lhs (by rw [ascPochhammer_neg_natCast_eq_zero_of_lt hMr, mul_zero])
  · refine discreteAppellF2₁_fwdDiff_t₁_iter_of_box_le a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₂
      r M N x y hrM hsupp_lhs fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn

/-- Iterated forward-difference formula in `t₂` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and
`b₂ = -(N : ℂ)` with arbitrary complex `a, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₁ : ℕ`. -/
theorem discreteAppellF2₁_fwdDiff_t₂_iter_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ r : ℕ) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ u₂ k₁ 1 x y) t₂ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval (-(N : ℂ)) * y ^ r /
          (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ) + r) c₁ (c₂ + r) t₁ t₂ k₁ 1 x y := by
  have hfun : (fun u₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ u₂ k₁ 1 x y) =
      fun u₂ ↦ discreteAppellF2₁ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ u₂ t₁ 1 k₁ y x := by
    ext u₂; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₁ r y x,
    discreteAppellF2₁_symm]

/-- Mixed iterated forward-difference formula in `t₁` for `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and
`t₂ : ℕ` with `1 ≤ k₂` (arbitrary complex `a, b₂, c₁, c₂, t₁, x, y`). -/
theorem discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ : ℂ) (t₂ k₂ r : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y) t₁ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval (-(M : ℂ)) * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂ t₁ (t₂ : ℂ) 1 k₂ x y := by
  have hsupp_lhs : ∀ j : ℕ, j ≤ r → ∀ p : ℕ × ℕ, M < p.1 ∨ t₂ < p.2 →
      discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ (t₁ + (j : ℂ)) (t₂ : ℂ) 1 k₂ x y p = 0 := by
    intro _ _ p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · simp only [discreteAppellF2₁Term_def]
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk₂
        (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right p.2 hk₂))]; simp
  rcases lt_or_ge M r with hMr | hrM
  · exact discreteAppellF2₁_fwdDiff_t₁_iter_of_box_lt a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₂ r M
      t₂ x y hMr hsupp_lhs (by rw [ascPochhammer_neg_natCast_eq_zero_of_lt hMr, mul_zero])
  · refine discreteAppellF2₁_fwdDiff_t₁_iter_of_box_le a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₂ r M
      t₂ x y hrM hsupp_lhs fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · simp only [discreteAppellF2₁Term_def]
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk₂
        (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right p.2 hk₂))]; simp

/-- Mixed iterated forward-difference formula in `t₂` for `ℱ₂⁽¹⁾` when `t₁ : ℕ` with `1 ≤ k₁`
and `b₂ = -(N : ℂ)` (arbitrary complex `a, b₁, c₁, c₂, t₂, x, y`). -/
theorem discreteAppellF2₁_fwdDiff_t₂_iter_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ) (k₁ r : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₂ ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) u₂ k₁ 1 x y) t₂ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval (-(N : ℂ)) * y ^ r /
          (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (-(N : ℂ) + r) c₁ (c₂ + r) (t₁ : ℂ) t₂ k₁ 1 x y := by
  have hfun : (fun u₂ ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) u₂ k₁ 1 x y) =
      fun u₂ ↦ discreteAppellF2₁ a (-(N : ℂ)) b₁ c₂ c₁ u₂ (t₁ : ℂ) 1 k₁ y x := by
    ext u₂; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b₁_nat_t₂ a N b₁ c₂ c₁ t₂ t₁ k₁ r hk₁
    y x, discreteAppellF2₁_symm]

/-! ### Section 3: Terminating Derivative and Euler-Operator Branches for `discreteAppellF2₁` -/

/-- Repaired all-`r` `x`-derivative formula for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)` with arbitrary complex
`b₁, b₂, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₁, k₂ : ℕ`. -/
theorem discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ) :
    iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (-(L : ℂ) + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, L < p.1 ∨ L < p.2 →
      discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0 := by
    intro p hp
    simp only [discreteAppellF2₁Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
  rcases lt_or_ge L r with hLr | hrL
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_zero (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r
      L L x y hsupp_lhs (fun m n hm _ hrm ↦ absurd (le_trans hrm hm) (not_le_of_gt hLr)) ?_
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt hLr, zero_mul, zero_mul]
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_le (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r
      L L x y hrL hsupp_lhs fun p hp ↦ ?_
    simp only [discreteAppellF2₁Term_def]
    have hcast : -(L : ℂ) + (r : ℂ) = -((L - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrL]; ring
    rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - r < p.1 + p.2)]; simp

/-- Repaired all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (-(L : ℂ) + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_a]; ring

/-- First-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_eulerThetaX_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerThetaX (fun u v ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₁ * (-(L : ℂ)) * b₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x / c₁) *
        discreteAppellF2₁ (-(L : ℂ) + 1) (b₁ + 1) b₂ (c₁ + 1) c₂
          (t₁ - (k₁ : ℂ)) t₂ k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1
    x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Repaired all-`r` `x`-derivative formula for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`
with arbitrary complex `a, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₁, k₂ : ℕ`. -/
theorem discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ) :
    iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) (-(N : ℂ)) (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ 1 1 p = 0 := by
    intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn
  rcases lt_or_ge M r with hMr | hrM
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_zero a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂
      k₁ k₂ r M N x y hsupp_lhs (fun m n hm _ hrm ↦ absurd (le_trans hrm hm) (not_le_of_gt hMr)) ?_
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt hMr, mul_zero, zero_mul]
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_le a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂
      k₁ k₂ r M N x y hrM hsupp_lhs fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn

/-- Repaired all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)`,
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_b (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) (-(N : ℂ)) (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_b]; ring

/-- First-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)`, `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_eulerThetaX_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerThetaX
        (fun u v ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₁ * a * (-(M : ℂ)) * (ascPochhammer ℂ k₁).eval (-t₁) * x / c₁) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ) + 1) (-(N : ℂ)) (c₁ + 1) c₂
          (t₁ - (k₁ : ℂ)) t₂ k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ 1
    x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Mixed repaired all-`r` `x`-derivative formula for `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ`
with `1 ≤ k₂` (arbitrary complex `a, b₂, c₁, c₂, t₁, x, y` and arbitrary `k₁ : ℕ`). -/
theorem discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ : ℂ) (t₂ k₁ k₂ r : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ t₂ < p.2 →
      discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ 1 1 p = 0 := by
    intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · simp only [discreteAppellF2₁Term_def]
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk₂
        (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right p.2 hk₂))]; simp
  rcases lt_or_ge M r with hMr | hrM
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_zero a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ)
      k₁ k₂ r M t₂ x y hsupp_lhs (fun m n hm _ hrm ↦ absurd (le_trans hrm hm) (not_le_of_gt hMr)) ?_
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt hMr, mul_zero, zero_mul]
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_le a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ)
      k₁ k₂ r M t₂ x y hrM hsupp_lhs fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    rcases hp with hm | hn
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
    · simp only [discreteAppellF2₁Term_def]
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk₂
        (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right p.2 hk₂))]; simp

/-- Mixed all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ`
with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ : ℂ) (t₂ k₁ k₂ r : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₂]; ring

/-- Mixed first-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ`
with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_eulerThetaX_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    eulerThetaX
        (fun u v ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₁ * a * (-(M : ℂ)) * (ascPochhammer ℂ k₁).eval (-t₁) * x / c₁) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ) + 1) b₂ (c₁ + 1) c₂
          (t₁ - (k₁ : ℂ)) (t₂ : ℂ) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂
    k₁ k₂ 1 hk₂ x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Mixed repaired all-`r` `x`-derivative formula for `ℱ₂⁽¹⁾` when `t₁ : ℕ` with `1 ≤ k₁` and
`b₂ = -(N : ℂ)` (arbitrary complex `a, b₁, c₁, c₂, t₂, x, y` and arbitrary `k₂ : ℕ`). -/
theorem discreteAppellF2₁_iteratedDeriv_x_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ r : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) (-(N : ℂ)) (c₁ + r) c₂
          ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, t₁ < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ 1 1 p = 0 := by
    intro p hp
    rcases hp with hm | hn
    · simp only [discreteAppellF2₁Term_def]
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁
        (lt_of_lt_of_le hm (Nat.le_mul_of_pos_right p.1 hk₁))]; simp
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn
  rcases lt_or_ge t₁ (r * k₁) with hlt | hle
  · refine discreteAppellF2₁_iteratedDeriv_x_of_box_zero a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂
      k₁ k₂ r t₁ N x y hsupp_lhs (fun m n _ _ hrm ↦ ?_) ?_
    · simp only [discreteAppellF2₁Term_def]
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁
        (lt_of_lt_of_le hlt (Nat.mul_le_mul_right k₁ hrm))]; simp
    · rw [ascPochhammer_neg_natCast_eq_zero_of_lt hlt, mul_zero]
  · have hr_le : r ≤ t₁ := le_trans (Nat.le_mul_of_pos_right r hk₁) hle
    refine discreteAppellF2₁_iteratedDeriv_x_of_box_le a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂
      k₁ k₂ r t₁ N x y hr_le hsupp_lhs fun p hp ↦ ?_
    rcases hp with hm | hn
    · have hlt2 : t₁ - r * k₁ < p.1 * k₁ := by
        have h1 : r + p.1 > t₁ := by omega
        have h2 : r * k₁ + p.1 * k₁ = (r + p.1) * k₁ := by ring
        have h3 : (r + p.1) * k₁ ≥ r + p.1 := Nat.le_mul_of_pos_right _ hk₁
        omega
      simp only [discreteAppellF2₁Term_def]
      rw [← Nat.cast_sub hle, ascPochhammer_neg_natCast_mul_eq_zero hk₁ hlt2]; simp
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ _ _ hn

/-- Mixed all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽¹⁾` when `t₁ : ℕ` (`1 ≤ k₁`) and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ r : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) (-(N : ℂ)) (c₁ + r) c₂
          ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_x_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂ k₁ k₂ r hk₁]; ring

/-- Mixed first-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽¹⁾` when `t₁ : ℕ` (`1 ≤ k₁`) and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_eulerThetaX_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    eulerThetaX
        (fun u v ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₁ * a * b₁ * (ascPochhammer ℂ k₁).eval (-(t₁ : ℂ)) * x / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) (-(N : ℂ)) (c₁ + 1) c₂
          ((t₁ : ℂ) - (k₁ : ℂ)) t₂ k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂
    k₁ k₂ 1 hk₁ x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Repaired all-`r` `y`-derivative formula for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ) :
    iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (-(L : ℂ) + r) b₁ (b₂ + r) c₁ (c₂ + r)
          t₁ (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ discreteAppellF2₁ (-(L : ℂ)) b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r y x,
    discreteAppellF2₁_symm]

/-- Repaired all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (-(L : ℂ) + r) b₁ (b₂ + r) c₁ (c₂ + r)
          t₁ (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_y_of_neg_nat_a]; ring

/-- First-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_eulerPhiY_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerPhiY (fun u v ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₂ * (-(L : ℂ)) * b₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y / c₂) *
        discreteAppellF2₁ (-(L : ℂ) + 1) b₁ (b₂ + 1) c₁ (c₂ + 1)
          t₁ (t₂ - (k₂ : ℂ)) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1
    x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-- Repaired all-`r` `y`-derivative formula for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ) :
    iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(N : ℂ)) *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ) + r) c₁ (c₂ + r)
          t₁ (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ discreteAppellF2₁ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₂ k₁ r y x,
    discreteAppellF2₁_symm]

/-- Repaired all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)`,
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_b (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(N : ℂ)) *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ) + r) c₁ (c₂ + r)
          t₁ (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_y_of_neg_nat_b]; ring

/-- First-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)`, `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_eulerPhiY_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerPhiY
        (fun u v ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₂ * a * (-(N : ℂ)) * (ascPochhammer ℂ k₂).eval (-t₂) * y / c₂) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-(N : ℂ) + 1) c₁ (c₂ + 1)
          t₁ (t₂ - (k₂ : ℂ)) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ 1
    x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-- Mixed repaired all-`r` `y`-derivative formula for `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ`
with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_iteratedDeriv_y_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ : ℂ) (t₂ k₁ k₂ r : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-(t₂ : ℂ)) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (b₂ + r) c₁ (c₂ + r)
          t₁ ((t₂ : ℂ) - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x v) =
      fun v ↦ discreteAppellF2₁ a b₂ (-(M : ℂ)) c₂ c₁ (t₂ : ℂ) t₁ k₂ k₁ v x := by
    ext v; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_iteratedDeriv_x_of_nat_t₁_neg_nat_b₂ a b₂ M c₂ c₁ t₂ t₁ k₂ k₁ r hk₂
    y x, discreteAppellF2₁_symm]

/-- Mixed all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ`
with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ : ℂ) (t₂ k₁ k₂ r : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-(t₂ : ℂ)) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (b₂ + r) c₁ (c₂ + r)
          t₁ ((t₂ : ℂ) - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_y_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₂]; ring

/-- Mixed first-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` and `t₂ : ℕ`
with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_eulerPhiY_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    eulerPhiY
        (fun u v ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₂ * a * b₂ * (ascPochhammer ℂ k₂).eval (-(t₂ : ℂ)) * y / c₂) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ)) (b₂ + 1) c₁ (c₂ + 1)
          t₁ ((t₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂
    k₁ k₂ 1 hk₂ x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-- Mixed repaired all-`r` `y`-derivative formula for `ℱ₂⁽¹⁾` when `t₁ : ℕ` (`1 ≤ k₁`) and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_y_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ r : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(N : ℂ)) *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (-(N : ℂ) + r) c₁ (c₂ + r)
          (t₁ : ℂ) (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x v) =
      fun v ↦ discreteAppellF2₁ a (-(N : ℂ)) b₁ c₂ c₁ t₂ (t₁ : ℂ) k₂ k₁ v x := by
    ext v; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_iteratedDeriv_x_of_neg_nat_b₁_nat_t₂ a N b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hk₁
    y x, discreteAppellF2₁_symm]

/-- Mixed all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽¹⁾` when `t₁ : ℕ` (`1 ≤ k₁`) and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ r : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(N : ℂ)) *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (-(N : ℂ) + r) c₁ (c₂ + r)
          (t₁ : ℂ) (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_y_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂ k₁ k₂ r hk₁]; ring

/-- Mixed first-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽¹⁾` when `t₁ : ℕ` (`1 ≤ k₁`) and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_eulerPhiY_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    eulerPhiY
        (fun u v ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₂ * a * (-(N : ℂ)) * (ascPochhammer ℂ k₂).eval (-t₂) * y / c₂) *
        discreteAppellF2₁ (a + 1) b₁ (-(N : ℂ) + 1) c₁ (c₂ + 1)
          (t₁ : ℂ) (t₂ - (k₂ : ℂ)) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂
    k₁ k₂ 1 hk₁ x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-! ### Section 4: Terminating Weighted `iteratedDeriv` Branches for `discreteAppellF2₁` -/

/-- Weighted `x`-derivative formula in `b₁` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) *
          discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₁ (-(L : ℂ)) (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  exact discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r
    L L hx y (fun _ hp ↦ f2₁_supp_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 hp)
    (fun _ hp ↦ f2₁_supp_neg_nat_a L (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y hp)

/-- Weighted `x`-derivative formula in `b₁` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (-(M : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      x ^ (-(M : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(M : ℂ)) *
        discreteAppellF2₁ a (-(M : ℂ) + r) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rcases lt_or_ge M r with hMr | hrM
  · rw [discreteAppellF2₁_iteratedDeriv_cpow_sum_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂
      r M N (-(M : ℂ) + (r : ℂ) - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) (fun u _ hp ↦ f2₁_supp_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u y hp)]
    have hlhs0 : (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
          iteratedDeriv r (fun u ↦ u ^ (-(M : ℂ) + (r : ℂ) - 1) * u ^ m) x) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [iteratedDeriv_cpow_const_mul_pow_add (-(M : ℂ)) m r hx]
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hcast : -(M : ℂ) + (m : ℂ) = -((M - m : ℕ) : ℂ) := by
        rw [Nat.cast_sub hm_le]; ring
      rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : M - m < r)]; simp
    rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hMr]; simp
  · refine discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂
      k₁ k₂ r M N hx y (fun _ hp ↦ f2₁_supp_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ 1 1 hp)
      fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    exact f2₁_supp_neg_nat_b a (M - r) N c₁ c₂ t₁ t₂ k₁ k₂ x y (by omega)

/-- Weighted `y`-derivative formula in `b₂` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₂_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
          discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      y ^ (b₂ - 1) * (ascPochhammer ℂ r).eval b₂ *
        discreteAppellF2₁ (-(L : ℂ)) b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hy x,
    discreteAppellF2₁_symm]

/-- Weighted `y`-derivative formula in `b₂` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₂_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (-(N : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      y ^ (-(N : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(N : ℂ)) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ) + r) c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (-(N : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ v ^ (-(N : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₁ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₂ k₁ r hy x,
    discreteAppellF2₁_symm]

/-- Weighted `x`-derivative formula in `a` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (-(L : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) x =
      x ^ (-(L : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(L : ℂ)) *
        discreteAppellF2₁ (-(L : ℂ) + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) := by
  rcases lt_or_ge L r with hLr | hrL
  · rw [discreteAppellF2₁_iteratedDeriv_cpow_sum_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r L L
      (-(L : ℂ) + (r : ℂ) - 1) (fun m n ↦ m + n) hx y (fun u ↦ u * y)
      (fun u m n ↦ by rw [Nat.add_sub_cancel_left, mul_comm u y, mul_pow])
      (fun m n ↦ Nat.le_add_right m n)
      (fun u _ hp ↦ f2₁_supp_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y) hp)]
    have hlhs0 : (∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
        discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 y (m, n) *
          iteratedDeriv r (fun u ↦ u ^ (-(L : ℂ) + (r : ℂ) - 1) * u ^ (m + n)) x) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rcases le_or_gt (m + n) L with hmnL | hLmn
      · rw [iteratedDeriv_cpow_const_mul_pow_add (-(L : ℂ)) (m + n) r hx]
        have hcast : -(L : ℂ) + ((m + n : ℕ) : ℂ) = -((L - (m + n) : ℕ) : ℂ) := by
          rw [Nat.cast_sub hmnL]; ring
        rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - (m + n) < r)]; simp
      · simp only [discreteAppellF2₁Term_def]
        rw [ascPochhammer_neg_natCast_eq_zero_of_lt hLmn]; simp
    rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hLr]; simp
  · refine discreteAppellF2₁_iteratedDeriv_pow_a_x_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r
      L L hx y (fun _ hp ↦ f2₁_supp_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 hp) fun p hp ↦ ?_
    simp only [discreteAppellF2₁Term_def]
    have hcast : -(L : ℂ) + (r : ℂ) = -((L - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrL]; ring
    rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - r < p.1 + p.2)]; simp

/-- Weighted `x`-derivative formula in `a` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) :=
  discreteAppellF2₁_iteratedDeriv_pow_a_x_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂
    k₁ k₂ r M N hx y (fun _ hp ↦ f2₁_supp_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ 1 1 hp)
    (fun _ hp ↦ f2₁_supp_neg_nat_b (a + r) M N c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) hp)

/-- Weighted `y`-derivative formula in `a` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (-(L : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) y =
      y ^ (-(L : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(L : ℂ)) *
        discreteAppellF2₁ (-(L : ℂ) + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x * y) y := by
  have hfun : (fun v ↦ v ^ (-(L : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) =
      fun v ↦ v ^ (-(L : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v (v * x) := by
    ext v; rw [discreteAppellF2₁_symm, mul_comm x v]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_a_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hy x,
    discreteAppellF2₁_symm, mul_comm y x]

/-- Weighted `y`-derivative formula in `a` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ (x * y) y := by
  have hfun : (fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) =
      fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t₂ t₁ k₂ k₁ v (v * x) := by
    ext v; rw [discreteAppellF2₁_symm, mul_comm x v]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_a_x_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₂ k₁ r hy x,
    discreteAppellF2₁_symm, mul_comm y x]

/-- Weighted `x`-derivative formula in `c₁` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y :=
  discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r
    L L hc₁ hx y (fun _ hp ↦ f2₁_supp_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 hp)
    (fun _ hp ↦ f2₁_supp_neg_nat_a L b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y hp)

/-- Weighted `x`-derivative formula in `c₁` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y :=
  discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂
    k₁ k₂ r M N hc₁ hx y (fun _ hp ↦ f2₁_supp_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ 1 1 hp)
    (fun _ hp ↦ f2₁_supp_neg_nat_b a M N (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y hp)

/-- Weighted `y`-derivative formula in `c₂` for `ℱ₂⁽¹⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₂_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ (c₂ - r) t₁ t₂ k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₁ (-(L : ℂ)) b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hc₂
    hy x, discreteAppellF2₁_symm]
  ring

/-- Weighted `y`-derivative formula in `c₂` for `ℱ₂⁽¹⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₂_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ (c₂ - r) t₁ t₂ k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₁ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₂ k₁ r hc₂
    hy x, discreteAppellF2₁_symm]
  ring

end Papers.arxiv_2401_06501

end
