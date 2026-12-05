module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2401_06501.Operators

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Difference and Differential Formulae for Discrete Appell Functions

Higher-order forward-difference formulas in $t_1, t_2$, first-order Euler-operator identities,
repaired all-order derivative formulas, explicit $r = 2$ counterexamples to the higher-order
Euler-operator claims, and weighted $r$-th derivative identities for the discrete Appell
functions $\mathcal{F}_2^{(1)}$ and $\mathcal{F}_2^{(2)}$ (`arXiv:2401.06501v1`), proved under
standard Lean axioms.

## Main declarations

- **Section 3 difference and Euler-operator identities for `discreteAppellF2₁`**:
  `discreteAppellF2₁_fwdDiff_t₁_iter`, `discreteAppellF2₁_fwdDiff_t₂_iter`,
  `discreteAppellF2₁_eulerThetaX`, `discreteAppellF2₁_eulerPhiY`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x`, `discreteAppellF2₁_iteratedDeriv_x`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_y`, `discreteAppellF2₁_iteratedDeriv_y`,
  `discreteAppellF2₁_eulerThetaX_sq_counterexample`,
  `discreteAppellF2₁_eulerPhiY_sq_counterexample`.
- **Section 3 weighted `iteratedDeriv r` identities for `discreteAppellF2₁`**:
  `discreteAppellF2₁_iteratedDeriv_pow_b₁_x`, `discreteAppellF2₁_iteratedDeriv_pow_b₂_y`,
  `discreteAppellF2₁_iteratedDeriv_pow_a_x`, `discreteAppellF2₁_iteratedDeriv_pow_a_y`,
  `discreteAppellF2₁_iteratedDeriv_pow_c₁_x`, `discreteAppellF2₁_iteratedDeriv_pow_c₂_y`.
- **Section 6.2 Euler-operator, repaired all-order, and weighted identities for
  `discreteAppellF2₂`**:
  `discreteAppellF2₂_eulerThetaX`, `discreteAppellF2₂_eulerPhiY`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_x`, `discreteAppellF2₂_iteratedDeriv_x`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_y`, `discreteAppellF2₂_iteratedDeriv_y`,
  `discreteAppellF2₂_eulerThetaX_sq_counterexample`,
  `discreteAppellF2₂_eulerPhiY_sq_counterexample`,
  `discreteAppellF2₂_iteratedDeriv_pow_b₁_x`, `discreteAppellF2₂_iteratedDeriv_pow_b₂_y`,
  `discreteAppellF2₂_iteratedDeriv_pow_a_x`, `discreteAppellF2₂_iteratedDeriv_pow_a_y`,
  `discreteAppellF2₂_iteratedDeriv_pow_c₁_x`, `discreteAppellF2₂_iteratedDeriv_pow_c₂_y`.

## Source correspondence

- Section 3, `main.tex` lines 308–338 (`\label{4.1}`–`\label{e3.10}`):
  `discreteAppellF2₁_fwdDiff_t₁_iter`, `discreteAppellF2₁_fwdDiff_t₂_iter`,
  `discreteAppellF2₁_eulerThetaX`, `discreteAppellF2₁_eulerPhiY`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x`, `discreteAppellF2₁_mul_pow_iteratedDeriv_y`,
  `discreteAppellF2₁_iteratedDeriv_pow_b₁_x`, `discreteAppellF2₁_iteratedDeriv_pow_b₂_y`,
  `discreteAppellF2₁_iteratedDeriv_pow_a_x`, `discreteAppellF2₁_iteratedDeriv_pow_a_y`,
  `discreteAppellF2₁_iteratedDeriv_pow_c₁_x`, `discreteAppellF2₁_iteratedDeriv_pow_c₂_y`.
- Section 6.2, `main.tex` lines 694–718:
  `discreteAppellF2₂_eulerThetaX`, `discreteAppellF2₂_eulerPhiY`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_x`, `discreteAppellF2₂_mul_pow_iteratedDeriv_y`,
  `discreteAppellF2₂_iteratedDeriv_pow_b₁_x`, `discreteAppellF2₂_iteratedDeriv_pow_b₂_y`,
  `discreteAppellF2₂_iteratedDeriv_pow_a_x`, `discreteAppellF2₂_iteratedDeriv_pow_a_y`,
  `discreteAppellF2₂_iteratedDeriv_pow_c₁_x`, `discreteAppellF2₂_iteratedDeriv_pow_c₂_y`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators Topology
open Complex Polynomial

/-! ### Internal Symmetry, Pochhammer, and Complex-Power Derivative Helpers -/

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

private lemma discreteAppellF2₂Term_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p =
      discreteAppellF2₂Term a b₂ b₁ c₂ c₁ t k y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₂Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₂_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k y x := by
  rw [discreteAppellF2₂_def, discreteAppellF2₂_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ (discreteAppellF2₂Term_symm a b₂ b₁ c₂ c₁ t k y x p).symm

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

private lemma iteratedDeriv_sum_cpow_mul_pow (z : ℂ) (r M : ℕ) (w : ℕ → ℕ → ℂ) (d : ℕ → ℕ)
    (s₂ : Finset ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ s₂,
        w m n * (u ^ z * u ^ (d m + n))) x =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ s₂,
        w m n * iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (d m + n)) x := by
  have hfun : (fun u : ℂ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ s₂,
        w m n * (u ^ z * u ^ (d m + n))) =
      ∑ m ∈ Finset.range (M + 1), fun u : ℂ ↦ ∑ n ∈ s₂, w m n * (u ^ z * u ^ (d m + n)) := by
    ext u; simp only [Finset.sum_apply]
  have hterm : ∀ m n : ℕ, ContDiffAt ℂ r (fun u : ℂ ↦ w m n * (u ^ z * u ^ (d m + n))) x :=
    fun m n ↦ AnalyticAt.contDiffAt <| analyticAt_const.mul
      ((analyticAt_id.cpow analyticAt_const hx).mul (analyticAt_id.pow (d m + n)))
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

/-! ### Section 1: Difference and Differential Formulae for `discreteAppellF2₁` -/

private lemma discreteAppellF2₁_fwdDiff_t₁_step (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₂ : ℕ)
    (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    fwdDiff (1 : ℂ) (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y) (t₁ : ℂ) =
      (a * b₁ * x / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ : ℂ) (t₂ : ℂ) 1 k₂ x y := by
  let P : ℂ → ℂ := fun u₁ ↦ ∑ m ∈ Finset.range (t₁ + 2), ∑ n ∈ Finset.range (t₂ + 1),
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y (m, n)
  have hloc : ∀ n₀ ≤ t₁ + 1,
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ (n₀ : ℂ) (t₂ : ℂ) 1 k₂ x y = P (n₀ : ℂ) := fun n₀ hn₀ ↦
    discreteAppellF2₁_eq_sum_box a b₁ b₂ c₁ c₂ n₀ t₂ 1 k₂ (t₁ + 1) t₂ le_rfl hk₂ hn₀ le_rfl x y
  have hfwd : fwdDiff (1 : ℂ)
      (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y) (t₁ : ℂ) =
      fwdDiff (1 : ℂ) P (t₁ : ℂ) := by
    simp only [fwdDiff, hloc t₁ (by omega)]
    rw [← Nat.cast_add_one, hloc (t₁ + 1) le_rfl]
  have hP : fwdDiff (1 : ℂ) P (t₁ : ℂ) =
      ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        (a * b₁ * x / c₁) *
          discreteAppellF2₁Term (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ : ℂ) (t₂ : ℂ) 1 k₂ x y
            (m, n) := by
    have hPsum : fwdDiff (1 : ℂ) P (t₁ : ℂ) =
        ∑ m ∈ Finset.range (t₁ + 2), ∑ n ∈ Finset.range (t₂ + 1),
          fwdDiff (1 : ℂ) (fun u₁ ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y
            (m, n)) (t₁ : ℂ) := by
      simp only [P, fwdDiff, Finset.sum_sub_distrib]
    rw [hPsum]
    have hsplit : ∀ m : ℕ,
        (∑ n ∈ Finset.range (t₂ + 1),
          fwdDiff (1 : ℂ) (fun u₁ ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y
            (m, n)) (t₁ : ℂ)) =
        ∑ n ∈ Finset.range (t₂ + 1),
          ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
              (ascPochhammer ℂ n).eval b₂ *
              ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n *
          fwdDiff (1 : ℂ) (fun u₁ ↦ (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) (t₁ : ℂ) := by
      intro m
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [fwdDiff, discreteAppellF2₁Term_def, mul_one]; ring
    simp_rw [hsplit]
    rw [Finset.sum_range_succ']
    have hzero : (∑ n ∈ Finset.range (t₂ + 1),
        ((ascPochhammer ℂ (0 + n)).eval a * (ascPochhammer ℂ 0).eval b₁ *
            (ascPochhammer ℂ n).eval b₂ *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
          ((ascPochhammer ℂ 0).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            ((0 : ℕ).factorial : ℂ) * (n.factorial : ℂ)) * x ^ 0 * y ^ n *
        fwdDiff (1 : ℂ) (fun u₁ ↦ (-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-u₁)) (t₁ : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp [fwdDiff]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [DiscreteDiff.fwdDiff_neg_one_pow_ascPochhammer m (t₁ : ℂ)]
    have hm1n : m + 1 + n = (m + n) + 1 := by omega
    simp only [discreteAppellF2₁Term_def, hm1n, ascPochhammer_eval_succ_left, Nat.factorial_succ,
      pow_succ, mul_one]
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    set R := (ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval (b₁ + 1) *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))
    set D := (ascPochhammer ℂ m).eval (c₁ + 1) * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)
    have hfrac : (a * b₁ * R * ((m + 1 : ℕ) : ℂ)) / (((m + 1 : ℕ) : ℂ) * (c₁ * D)) =
        (a * b₁ / c₁) * (R / D) := by
      rw [mul_comm (((m + 1 : ℕ) : ℂ)) (c₁ * D), mul_div_mul_right _ _ hm0]; ring
    calc
      _ = ((a * b₁ * R * ((m + 1 : ℕ) : ℂ)) / (((m + 1 : ℕ) : ℂ) * (c₁ * D))) *
          (x * x ^ m * y ^ n) := by dsimp [R, D]; push_cast; ring
      _ = (a * b₁ / c₁) * (R / D) * (x * x ^ m * y ^ n) := by rw [hfrac]
      _ = _ := by dsimp [R, D]; ring
  rw [hfwd, hP]
  simp_rw [← Finset.mul_sum]
  rw [discreteAppellF2₁_eq_sum_range (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ t₁ t₂ 1 k₂ le_rfl hk₂ x y]

/-- Iterated forward-difference formula in `t₁` for `discreteAppellF2₁` (`\label{4.1}`):
`Δ_{t₁}^r ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, 1, k₂, x, y) =`
`((a)_r (b₁)_r x^r / (c₁)_r) ℱ₂⁽¹⁾(a + r, b₁ + r, b₂; c₁ + r, c₂; t₁, t₂, 1, k₂, x, y)`. -/
theorem discreteAppellF2₁_fwdDiff_t₁_iter (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₂ r : ℕ)
    (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y) (t₁ : ℂ) =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (t₁ : ℂ) (t₂ : ℂ) 1 k₂ x y := by
  induction r generalizing a b₁ c₁ t₁ with
  | zero => simp
  | succ r ih =>
    have hloc (n₀ : ℕ) :
        (fwdDiff (1 : ℂ))^[r]
            (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y) (n₀ : ℂ) =
          ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
              (ascPochhammer ℂ r).eval c₁) *
            discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (n₀ : ℂ) (t₂ : ℂ) 1 k₂ x y :=
      ih a b₁ c₁ n₀
    rw [Function.iterate_succ_apply']
    have hfwd :
        fwdDiff (1 : ℂ) ((fwdDiff (1 : ℂ))^[r]
            (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ (t₂ : ℂ) 1 k₂ x y)) (t₁ : ℂ) =
          ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
              (ascPochhammer ℂ r).eval c₁) *
            fwdDiff (1 : ℂ) (fun u₁ ↦
              discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ u₁ (t₂ : ℂ) 1 k₂ x y) (t₁ : ℂ) := by
      simp only [fwdDiff, hloc t₁]
      rw [← Nat.cast_add_one, hloc (t₁ + 1), mul_sub]
    rw [hfwd, discreteAppellF2₁_fwdDiff_t₁_step (a + r) (b₁ + r) b₂ (c₁ + r) c₂ t₁ t₂ k₂ hk₂ x y,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ,
      show a + ((r + 1 : ℕ) : ℂ) = a + (r : ℂ) + 1 by push_cast; ring,
      show b₁ + ((r + 1 : ℕ) : ℂ) = b₁ + (r : ℂ) + 1 by push_cast; ring,
      show c₁ + ((r + 1 : ℕ) : ℂ) = c₁ + (r : ℂ) + 1 by push_cast; ring,
      show (a + (r : ℂ)) * (b₁ + (r : ℂ)) * x / (c₁ + (r : ℂ)) =
        ((a + (r : ℂ)) * (b₁ + (r : ℂ)) * x) / (c₁ + (r : ℂ)) by ring]
    set pa := (ascPochhammer ℂ r).eval a
    set pb₁ := (ascPochhammer ℂ r).eval b₁
    set pc₁ := (ascPochhammer ℂ r).eval c₁
    set F := discreteAppellF2₁ (a + (r : ℂ) + 1) (b₁ + (r : ℂ) + 1) b₂ (c₁ + (r : ℂ) + 1) c₂
      (t₁ : ℂ) (t₂ : ℂ) 1 k₂ x y
    calc
      _ = (pa * pb₁ * x ^ r / pc₁) * (((a + (r : ℂ)) * (b₁ + (r : ℂ)) * x) / (c₁ + (r : ℂ))) *
          F := by ring
      _ = ((pa * (a + (r : ℂ))) * (pb₁ * (b₁ + (r : ℂ))) * (x ^ r * x) /
          (pc₁ * (c₁ + (r : ℂ)))) * F := by rw [div_mul_div_comm]; ring
      _ = _ := by rfl

/-- Iterated forward-difference formula in `t₂` for `discreteAppellF2₁` (`\label{e32}`):
`Δ_{t₂}^r ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, 1, x, y) =`
`((a)_r (b₂)_r y^r / (c₂)_r) ℱ₂⁽¹⁾(a + r, b₁, b₂ + r; c₁, c₂ + r; t₁, t₂, k₁, 1, x, y)`. -/
theorem discreteAppellF2₁_fwdDiff_t₂_iter (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ r : ℕ)
    (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) u₂ k₁ 1 x y) (t₂ : ℂ) =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ * y ^ r /
          (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (b₂ + r) c₁ (c₂ + r) (t₁ : ℂ) (t₂ : ℂ) k₁ 1 x y := by
  have hfun : (fun u₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) u₂ k₁ 1 x y) =
      fun u₂ ↦ discreteAppellF2₁ a b₂ b₁ c₂ c₁ u₂ (t₁ : ℂ) 1 k₁ y x := by
    ext u₂; exact discreteAppellF2₁_symm a b₁ b₂ c₁ c₂ (t₁ : ℂ) u₂ k₁ 1 x y
  rw [hfun, discreteAppellF2₁_fwdDiff_t₁_iter a b₂ b₁ c₂ c₁ t₂ t₁ k₁ r hk₁ y x,
    discreteAppellF2₁_symm]

/-- Repaired all-`r` `x`-derivative formula for `discreteAppellF2₁` (corresponding to the `r`-th
derivative operator `x^r (∂/∂x)^r` in `main.tex` lines 319–321). -/
theorem discreteAppellF2₁_iteratedDeriv_x (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y := by
  have hfun : (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u y) =
      fun u ↦ ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
            (ascPochhammer ℂ n).eval b₂ *
            ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ))) * u ^ m * y ^ n := by
    ext u
    rw [discreteAppellF2₁_eq_sum_range a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ u y]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp [discreteAppellF2₁Term_def]
  rw [hfun, iteratedDeriv_bivariate_sum_x]
  rcases lt_or_ge t₁ (r * k₁) with hlt | hle
  · have hpoch0 : (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) = 0 := by
      have hrk : r * k₁ ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hrk with ⟨q, hq⟩
      rw [hq]; exact ascPochhammer_eval_neg_natCast_of_lt (hq ▸ hlt)
    have hlhs0 : ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        (m.descFactorial r : ℂ) *
          (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
              (ascPochhammer ℂ n).eval b₂ *
              ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
              ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ))) * x ^ (m - r) * y ^ n = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rcases lt_or_ge m r with hmr | hrm
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]; simp
      · have hm_lt : t₁ < m * k₁ := lt_of_lt_of_le hlt (Nat.mul_le_mul_right k₁ hrm)
        rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁ hm_lt]; simp
    rw [hlhs0, hpoch0]; simp
  · have hrk_le : r ≤ t₁ := le_trans (Nat.le_mul_of_pos_right r hk₁) hle
    have hrhs_fin :
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
            ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y =
          ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
            discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
              ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y (m, n) := by
      rw [show (t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ) = ((t₁ - r * k₁ : ℕ) : ℂ) by rw [Nat.cast_sub hle]]
      exact discreteAppellF2₁_eq_sum_box (a + r) (b₁ + r) b₂ (c₁ + r) c₂
        (t₁ - r * k₁) t₂ k₁ k₂ t₁ t₂ hk₁ hk₂ (Nat.sub_le t₁ (r * k₁)) le_rfl x y
    rw [hrhs_fin, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ f : ℕ → ℂ,
        (∑ m ∈ Finset.range (t₁ + 1), f m) =
          (∑ m ∈ Finset.range r, f m) + ∑ m ∈ Finset.range (t₁ - r + 1), f (m + r) := by
      intro f
      rw [show t₁ + 1 = r + (t₁ - r + 1) by omega, Finset.sum_range_add]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m r])
    rw [hsplit]
    have hhead0 : (∑ m ∈ Finset.range r, ∑ n ∈ Finset.range (t₂ + 1),
        (m.descFactorial r : ℂ) *
          (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
              (ascPochhammer ℂ n).eval b₂ *
              ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
              ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ))) *
          x ^ (m - r) * y ^ n) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]; simp
    rw [hhead0, zero_add]
    have htail_rhs : (∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
            (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
            ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y (m, n)) =
        ∑ m ∈ Finset.range (t₁ - r + 1), ∑ n ∈ Finset.range (t₂ + 1),
          ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
              (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
            discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
              ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y (m, n) := by
      rw [show t₁ + 1 = (t₁ - r + 1) + r by omega, Finset.sum_range_add]
      have hdrop : (∑ i ∈ Finset.range r, ∑ n ∈ Finset.range (t₂ + 1),
          ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
              (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
            discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
              ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y (t₁ - r + 1 + i, n)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
        have hcast : ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) = ((t₁ - r * k₁ : ℕ) : ℂ) := by
          rw [Nat.cast_sub hle]
        have hlt2 : t₁ - r * k₁ < (t₁ - r + 1 + i) * k₁ := by
          have h1 : r + (t₁ - r + 1 + i) > t₁ := by omega
          have h2 : r * k₁ + (t₁ - r + 1 + i) * k₁ = (r + (t₁ - r + 1 + i)) * k₁ := by ring
          have h3 : (r + (t₁ - r + 1 + i)) * k₁ ≥ r + (t₁ - r + 1 + i) :=
            Nat.le_mul_of_pos_right _ hk₁
          omega
        simp only [discreteAppellF2₁Term_def]
        rw [hcast, ascPochhammer_neg_natCast_mul_eq_zero hk₁ hlt2]; simp
      rw [hdrop, add_zero]
    rw [htail_rhs]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hm_sub : m + r - r = m := Nat.add_sub_cancel m r
    have ha : (ascPochhammer ℂ (m + r + n)).eval a =
        (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) := by
      rw [show m + r + n = r + (m + n) by omega, ascPochhammer_eval_add_nat]
    have hb₁ : (ascPochhammer ℂ (m + r)).eval b₁ =
        (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r) := by
      rw [add_comm m r, ascPochhammer_eval_add_nat]
    have hc₁ : (ascPochhammer ℂ (m + r)).eval c₁ =
        (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) := by
      rw [add_comm m r, ascPochhammer_eval_add_nat]
    have ht : (-1 : ℂ) ^ ((m + r) * k₁) * (ascPochhammer ℂ ((m + r) * k₁)).eval (-(t₁ : ℂ)) =
        (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) *
          ((-1 : ℂ) ^ (m * k₁) *
            (ascPochhammer ℂ (m * k₁)).eval (-((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)))) := by
      rw [add_mul]
      exact (fallFact_shift_neg m k₁ (r * k₁) (t₁ : ℂ)).symm
    simp only [discreteAppellF2₁Term_def]
    rw [hm_sub, ha, hb₁, hc₁, ht]
    set pa := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r)
    set pb₁ := (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)
    set pb₂ := (ascPochhammer ℂ n).eval b₂
    set pt₁ := (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) *
        (ascPochhammer ℂ (m * k₁)).eval (-((t₁ : ℂ) - ((r * k₁ : ℂ)))))
    set pt₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ))
    set pc₁ := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r)
    set pc₂ := (ascPochhammer ℂ n).eval c₂
    calc
      _ = ((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ) *
          (pa * pb₁ * pb₂ * pt₁ * pt₂ / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            push_cast; ring
      _ = (1 / (m.factorial : ℂ)) *
          (pa * pb₁ * pb₂ * pt₁ * pt₂ / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            rw [desc_div_factorial]
      _ = _ := by dsimp [pa, pb₁, pb₂, pt₁, pt₂, pc₁, pc₂]; push_cast; ring

/-- Repaired all-`r` formula in `x` (corresponding to `main.tex` lines 319–321 with `x^r (∂/∂x)^r`
in place of the misstated `θ^r`). -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_x (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-(t₁ : ℂ)) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          ((t₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (t₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_x a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₁ hk₂ x y]; ring

/-- First-order Euler operator `θ = x ∂/∂x` on `discreteAppellF2₁` (`r = 1` of `main.tex`
lines 319–321). -/
theorem discreteAppellF2₁_eulerThetaX (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    eulerThetaX (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₁ * a * b₁ * (ascPochhammer ℂ k₁).eval (-(t₁ : ℂ)) * x / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂
          ((t₁ : ℂ) - (k₁ : ℂ)) (t₂ : ℂ) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_x a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 hk₁ hk₂ x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Repaired all-`r` `y`-derivative formula for `discreteAppellF2₁` (corresponding to `main.tex`
lines 322–324). -/
theorem discreteAppellF2₁_iteratedDeriv_y (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    iteratedDeriv r (fun v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-(t₂ : ℂ)) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (b₂ + r) c₁ (c₂ + r)
          (t₁ : ℂ) ((t₂ : ℂ) - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) =
      fun v ↦ discreteAppellF2₁ a b₂ b₁ c₂ c₁ (t₂ : ℂ) (t₁ : ℂ) k₂ k₁ v x := by
    ext v; exact discreteAppellF2₁_symm a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v
  rw [hfun, discreteAppellF2₁_iteratedDeriv_x a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hk₂ hk₁ y x,
    discreteAppellF2₁_symm]

/-- Repaired all-`r` formula in `y` (`y^r (∂/∂y)^r`, `main.tex` lines 322–324, `\label{e34}`). -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_y (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-(t₂ : ℂ)) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (b₂ + r) c₁ (c₂ + r)
          (t₁ : ℂ) ((t₂ : ℂ) - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_y a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₁ hk₂ x y]; ring

/-- First-order Euler operator `φ = y ∂/∂y` on `discreteAppellF2₁` (`r = 1` of `main.tex`
lines 322–324). -/
theorem discreteAppellF2₁_eulerPhiY (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    eulerPhiY (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₂ * a * b₂ * (ascPochhammer ℂ k₂).eval (-(t₂ : ℂ)) * y / c₂) *
        discreteAppellF2₁ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1)
          (t₁ : ℂ) ((t₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_y a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 hk₁ hk₂ x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

private lemma discreteAppellF2₁_two_two_eval (x y : ℂ) :
    discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 x y =
      1 + 2 * x + 2 * y + 2 * x ^ 2 + 8 * x * y + 2 * y ^ 2 +
        12 * x ^ 2 * y + 12 * x * y ^ 2 + 24 * x ^ 2 * y ^ 2 := by
  rw [discreteAppellF2₁_eq_sum_range 1 1 1 1 1 2 2 1 1 le_rfl le_rfl x y]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    discreteAppellF2₁Term_def, Nat.cast_ofNat, mul_one, ascPochhammer_zero,
    ascPochhammer_one, ascPochhammer_succ_eval, eval_one, eval_X, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one]
  norm_num; ring

/-- Counterexample at `r = 2` refuting the printed `θ^2` formula in Section 3 (`main.tex` lines
319–321) inside the classical convergence disk `‖x‖ + ‖y‖ = 1 / 2 < 1`: for
`a = b₁ = b₂ = c₁ = c₂ = 1`, `t₁ = t₂ = 2`, `k₁ = k₂ = 1`, `x = y = 1 / 4`,
`θ^2 ℱ₂⁽¹⁾ = 45 / 16 ≠ 13 / 16`, with both sides terminating cleanly as polynomials
(`t₁ - 2 = 0 ∈ ℕ`). -/
theorem discreteAppellF2₁_eulerThetaX_sq_counterexample :
    (‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1) ∧
      (fun F : ℂ → ℂ → ℂ ↦ eulerThetaX F)^[2]
          (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v) (1 / 4) (1 / 4) ≠
        ((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
            (ascPochhammer ℂ (2 * 1)).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) ^ 2 /
            (ascPochhammer ℂ 2).eval 1) *
          discreteAppellF2₁ (1 + (2 : ℕ)) (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1
            (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) ((2 : ℕ) : ℂ) 1 1 (1 / 4) (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  have hF : (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v) =
      fun u v ↦ 1 + 2 * u + 2 * v + 2 * u ^ 2 + 8 * u * v + 2 * v ^ 2 +
        12 * u ^ 2 * v + 12 * u * v ^ 2 + 24 * u ^ 2 * v ^ 2 := by
    ext u v; exact discreteAppellF2₁_two_two_eval u v
  have h1 : eulerThetaX (fun u v ↦ 1 + 2 * u + 2 * v + 2 * u ^ 2 + 8 * u * v + 2 * v ^ 2 +
      12 * u ^ 2 * v + 12 * u * v ^ 2 + 24 * u ^ 2 * v ^ 2) =
      fun u v ↦ u * (2 + 4 * u + 8 * v + 24 * u * v + 12 * v ^ 2 + 48 * u * v ^ 2) := by
    ext u v
    rw [eulerThetaX_def]
    have hd : HasDerivAt
        (fun z : ℂ ↦ 1 + 2 * z + 2 * v + 2 * z ^ 2 + 8 * z * v + 2 * v ^ 2 +
          12 * z ^ 2 * v + 12 * z * v ^ 2 + 24 * z ^ 2 * v ^ 2)
        (2 + 4 * u + 8 * v + 24 * u * v + 12 * v ^ 2 + 48 * u * v ^ 2) u := by
      have hd1 :=
        ((((((((hasDerivAt_const u (1 : ℂ)).add ((hasDerivAt_id u).const_mul (2 : ℂ))).add
          (hasDerivAt_const u (2 * v))).add ((hasDerivAt_pow 2 u).const_mul (2 : ℂ))).add
          (((hasDerivAt_id u).const_mul (8 : ℂ)).mul_const v)).add
          (hasDerivAt_const u (2 * v ^ 2))).add
          ((((hasDerivAt_pow 2 u).const_mul (12 : ℂ)).mul_const v))).add
          (((hasDerivAt_id u).const_mul (12 : ℂ)).mul_const (v ^ 2))).add
          (((hasDerivAt_pow 2 u).const_mul (24 : ℂ)).mul_const (v ^ 2))
      convert hd1 using 1
      · ext z; simp
      · norm_num; ring
    rw [hd.deriv]
  have h2 : eulerThetaX (fun u v ↦
      u * (2 + 4 * u + 8 * v + 24 * u * v + 12 * v ^ 2 + 48 * u * v ^ 2)) (1 / 4) (1 / 4) =
      (45 / 16 : ℂ) := by
    rw [eulerThetaX_def]
    have hd : HasDerivAt
        (fun z : ℂ ↦ z * (2 + 4 * z + 8 * (1 / 4 : ℂ) + 24 * z * (1 / 4 : ℂ) +
          12 * (1 / 4 : ℂ) ^ 2 + 48 * z * (1 / 4 : ℂ) ^ 2))
        (45 / 4 : ℂ) (1 / 4) := by
      have hd1 :=
        (hasDerivAt_id (1 / 4 : ℂ)).mul
          (((((hasDerivAt_const (1 / 4 : ℂ) (2 : ℂ)).add
            ((hasDerivAt_id (1 / 4 : ℂ)).const_mul (4 : ℂ))).add
            (hasDerivAt_const (1 / 4 : ℂ) (8 * (1 / 4 : ℂ)))).add
            (((hasDerivAt_id (1 / 4 : ℂ)).const_mul (24 : ℂ)).mul_const (1 / 4 : ℂ))).add
            (hasDerivAt_const (1 / 4 : ℂ) (12 * (1 / 4 : ℂ) ^ 2)) |>.add
            (((hasDerivAt_id (1 / 4 : ℂ)).const_mul (48 : ℂ)).mul_const ((1 / 4 : ℂ) ^ 2)))
      convert hd1 using 1
      · ext z; simp
      · simp; norm_num
    rw [hd.deriv]; norm_num
  have hshift : (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) = ((0 : ℕ) : ℂ) := by norm_num
  have hrhs0 : discreteAppellF2₁ (1 + (2 : ℕ)) (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1
      ((0 : ℕ) : ℂ) ((2 : ℕ) : ℂ) 1 1 (1 / 4) (1 / 4) = (13 / 4 : ℂ) := by
    rw [discreteAppellF2₁_eq_sum_range (1 + (2 : ℕ)) (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1
      0 2 1 1 le_rfl le_rfl (1 / 4) (1 / 4)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      discreteAppellF2₁Term_def, Nat.cast_zero, Nat.cast_ofNat, mul_one,
      ascPochhammer_zero, ascPochhammer_one, ascPochhammer_succ_eval, eval_one, eval_X,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one]
    norm_num
  have hpoch : (ascPochhammer ℂ (2 * 1)).eval (-((2 : ℕ) : ℂ)) = (2 : ℂ) := by
    simp only [mul_one, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
  have hpoch1 : (ascPochhammer ℂ 2).eval (1 : ℂ) = (2 : ℂ) := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
  rw [Function.iterate_succ_apply', Function.iterate_one, hF, h1, h2, hshift, hrhs0, hpoch,
    hpoch1]
  norm_num

/-- Counterexample at `r = 2` refuting the printed `φ^2` formula in Section 3 (`main.tex` lines
322–324) at `a = b₁ = b₂ = c₁ = c₂ = 1`, `t₁ = t₂ = 2`, `k₁ = k₂ = 1`, `x = y = 1 / 4`. -/
theorem discreteAppellF2₁_eulerPhiY_sq_counterexample :
    (‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1) ∧
      (fun F : ℂ → ℂ → ℂ ↦ eulerPhiY F)^[2]
          (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v) (1 / 4) (1 / 4) ≠
        ((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
            (ascPochhammer ℂ (2 * 1)).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) ^ 2 /
            (ascPochhammer ℂ 2).eval 1) *
          discreteAppellF2₁ (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1 (1 + (2 : ℕ))
            ((2 : ℕ) : ℂ) (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 1 (1 / 4) (1 / 4) := by
  have hsym : (fun F : ℂ → ℂ → ℂ ↦ eulerPhiY F)^[2]
      (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v) (1 / 4) (1 / 4) =
      (fun F : ℂ → ℂ → ℂ ↦ eulerThetaX F)^[2]
        (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v) (1 / 4) (1 / 4) := by
    have hF : (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v) =
        fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 v u := by
      ext u v; exact discreteAppellF2₁_symm 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v
    have hstep1 : ∀ G : ℂ → ℂ → ℂ,
        eulerPhiY (fun u v ↦ G v u) = fun u v ↦ eulerThetaX G v u := by
      intro G; ext u v; simp [eulerPhiY_def, eulerThetaX_def]
    have hstep1' : ∀ G : ℂ → ℂ → ℂ,
        eulerPhiY G = fun u v ↦ eulerThetaX (fun a b ↦ G b a) v u := by
      intro G
      have hG : G = fun u v ↦ (fun a b ↦ G b a) v u := rfl
      conv_lhs => rw [hG]
      exact hstep1 (fun a b ↦ G b a)
    change eulerPhiY (eulerPhiY (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v))
        (1 / 4) (1 / 4) =
      eulerThetaX (eulerThetaX (fun u v ↦ discreteAppellF2₁ 1 1 1 1 1 (2 : ℕ) (2 : ℕ) 1 1 u v))
        (1 / 4) (1 / 4)
    rw [hF, hstep1, hstep1', hF]
  rw [hsym]
  have hc := discreteAppellF2₁_eulerThetaX_sq_counterexample
  refine ⟨hc.1, ?_⟩
  rw [discreteAppellF2₁_symm (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1 (1 + (2 : ℕ))
    ((2 : ℕ) : ℂ) (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 1 (1 / 4) (1 / 4)]
  exact hc.2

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

private lemma discreteAppellF2₁_iteratedDeriv_cpow_sum (a b₁ b₂ c₁ c₂ : ℂ)
    (t₁ t₂ k₁ k₂ r : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (z : ℂ) (d : ℕ → ℕ → ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) (g : ℂ → ℂ)
    (hg : ∀ u : ℂ, ∀ m n : ℕ, (g u) ^ n = y ^ n * u ^ (d m n - m))
    (hd : ∀ m n : ℕ, m ≤ d m n) :
    iteratedDeriv r
        (fun u ↦ u ^ z * discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u (g u)) x =
      ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ 1 y (m, n) *
          iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (d m n)) x := by
  have hfun : (fun u ↦ u ^ z *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u (g u)) =
      fun u ↦ ∑ m ∈ Finset.range (t₁ + 1), ∑ n ∈ Finset.range (t₂ + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ 1 y (m, n) *
          (u ^ z * u ^ (d m n)) := by
    ext u
    rw [discreteAppellF2₁_eq_sum_range a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ u (g u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : u ^ d m n = u ^ m * u ^ (d m n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (hd m n)]
    simp only [discreteAppellF2₁Term_def, one_pow, mul_one, hg u m n, hpow]
    ring
  rw [hfun]
  exact iteratedDeriv_sum_cpow_mul_pow_bi z r t₁
    (fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ 1 y (m, n))
    d (Finset.range (t₂ + 1)) hx

private lemma discreteAppellF2₂_iteratedDeriv_cpow_sum (a b₁ b₂ c₁ c₂ : ℂ)
    (t k r : ℕ) (hk : 1 ≤ k) (z : ℂ) (d : ℕ → ℕ → ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) (g : ℂ → ℂ)
    (hg : ∀ u : ℂ, ∀ m n : ℕ, (g u) ^ n = y ^ n * u ^ (d m n - m))
    (hd : ∀ m n : ℕ, m ≤ d m n) :
    iteratedDeriv r
        (fun u ↦ u ^ z * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u (g u)) x =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k 1 y (m, n) *
          iteratedDeriv r (fun u : ℂ ↦ u ^ z * u ^ (d m n)) x := by
  have hfun : (fun u ↦ u ^ z *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u (g u)) =
      fun u ↦ ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k 1 y (m, n) *
          (u ^ z * u ^ (d m n)) := by
    ext u
    rw [discreteAppellF2₂_eq_sum_range a b₁ b₂ c₁ c₂ t k hk u (g u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : u ^ d m n = u ^ m * u ^ (d m n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (hd m n)]
    simp only [discreteAppellF2₂Term_def, one_pow, mul_one, hg u m n, hpow]
    ring
  rw [hfun]
  exact iteratedDeriv_sum_cpow_mul_pow_bi z r t
    (fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k 1 y (m, n))
    d (Finset.range (t + 1)) hx

private lemma term_factor_add_b (b : ℂ) (m r : ℕ) :
    (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ r).eval (b + (m : ℂ)) =
      (ascPochhammer ℂ r).eval b * (ascPochhammer ℂ m).eval (b + (r : ℂ)) := by
  rw [← ascPochhammer_eval_add_nat b m r, add_comm m r, ascPochhammer_eval_add_nat]

/-- Weighted `x`-derivative formula in `b₁` (`\label{4.14}`, `main.tex` lines 325–326):
`(∂/∂x)^r [x^{b₁ + r - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, y)] =`
`x^{b₁ - 1} (b₁)_r ℱ₂⁽¹⁾(a, b₁ + r, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, y)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₁_x (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_cpow_sum a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₁ hk₂
    (b₁ + (r : ℂ) - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ m _ ↦ by simp) (fun _ _ ↦ le_rfl)]
  rw [discreteAppellF2₁_eq_sum_range a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_cpow_const_mul_pow_add b₁ m r hx]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]
  set A := (ascPochhammer ℂ (m + n)).eval a
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T₁ := (-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))
  set T₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ))
  set D := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = ((A * B₂ * T₁ * T₂) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ r).eval (b₁ + (m : ℂ))) := by ring
    _ = ((A * B₂ * T₁ * T₂) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + (r : ℂ))) := by
        rw [term_factor_add_b b₁ m r]
    _ = _ := by ring

/-- Weighted `y`-derivative formula in `b₂` (`\label{e3.6}`, `main.tex` lines 327–328):
`(∂/∂y)^r [y^{b₂ + r - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, y)] =`
`y^{b₂ - 1} (b₂)_r ℱ₂⁽¹⁾(a, b₁, b₂ + r; c₁, c₂; t₁, t₂, k₁, k₂, x, y)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₂_y (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) y =
      y ^ (b₂ - 1) * (ascPochhammer ℂ r).eval b₂ *
        discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) =
      fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₂ b₁ c₂ c₁ (t₂ : ℂ) (t₁ : ℂ) k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_b₁_x a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hk₂ hk₁ hy x,
    discreteAppellF2₁_symm]

/-- Weighted `x`-derivative formula in `a` (`main.tex` lines 329–330):
`(∂/∂x)^r [x^{a + r - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, x y)] =`
`x^{a - 1} (a)_r ℱ₂⁽¹⁾(a + r, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, x y)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_x (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x (x * y) := by
  rw [discreteAppellF2₁_iteratedDeriv_cpow_sum a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₁ hk₂
    (a + (r : ℂ) - 1) (fun m n ↦ m + n) hx y (fun u ↦ u * y)
    (fun u m n ↦ by rw [Nat.add_sub_cancel_left, mul_comm u y, mul_pow])
    (fun m n ↦ Nat.le_add_right m n)]
  rw [discreteAppellF2₁_eq_sum_range (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x (x * y),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_cpow_const_mul_pow_add a (m + n) r hx]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one, mul_pow, pow_add]
  set B₁ := (ascPochhammer ℂ m).eval b₁
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T₁ := (-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))
  set T₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ))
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

/-- Weighted `y`-derivative formula in `a` (`main.tex` lines 331–332):
`(∂/∂y)^r [y^{a + r - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x y, y)] =`
`y^{a - 1} (a)_r ℱ₂⁽¹⁾(a + r, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x y, y)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_y (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ (x * y) y := by
  have hfun : (fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ (x * v) v) =
      fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₂ b₁ c₂ c₁ (t₂ : ℂ) (t₁ : ℂ) k₂ k₁ v (v * x) := by
    ext v; rw [discreteAppellF2₁_symm, mul_comm x v]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_a_x a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hk₂ hk₁ hy x,
    discreteAppellF2₁_symm, mul_comm y x]

/-- Weighted `x`-derivative formula in `c₁` (`main.tex` lines 333–334):
`(∂/∂x)^r [x^{c₁ - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, y)] =`
`(-1)^r (1 - c₁)_r x^{c₁ - r - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁ - r, c₂; t₁, t₂, k₁, k₂, x, y)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₁_x (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ (c₁ - r) c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_cpow_sum a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r hk₁ hk₂
    (c₁ - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ m _ ↦ by simp) (fun _ _ ↦ le_rfl)]
  rw [discreteAppellF2₁_eq_sum_range a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_cpow_sub_one_mul_pow c₁ m r hx]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]
  set N := (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
    (ascPochhammer ℂ n).eval b₂ *
    ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))
  set D := (ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = (N / D * x ^ (c₁ - (r : ℂ) - 1) * x ^ m * y ^ n) *
          ((ascPochhammer ℂ r).eval (c₁ - (r : ℂ) + (m : ℂ)) / (ascPochhammer ℂ m).eval c₁) := by
        ring
    _ = (N / D * x ^ (c₁ - (r : ℂ) - 1) * x ^ m * y ^ n) *
          ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) /
            (ascPochhammer ℂ m).eval (c₁ - (r : ℂ))) := by
        rw [ascPochhammer_eval_add_sub_nat c₁ m r hc₁]
    _ = _ := by ring

/-- Weighted `y`-derivative formula in `c₂` (`\label{e3.10}`, `main.tex` lines 335–336):
`(∂/∂y)^r [y^{c₂ - 1} ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂; t₁, t₂, k₁, k₂, x, y)] =`
`(-1)^r y^{c₂ - r - 1} (1 - c₂)_r ℱ₂⁽¹⁾(a, b₁, b₂; c₁, c₂ - r; t₁, t₂, k₁, k₂, x, y)`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₂_y (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ r : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - r) (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x v) =
      fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₁ a b₂ b₁ c₂ c₁ (t₂ : ℂ) (t₁ : ℂ) k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_c₁_x a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r hk₂ hk₁ hc₂ hy x,
    discreteAppellF2₁_symm]
  ring

/-! ### Section 2: Differential Formulae for `discreteAppellF2₂` -/

/-- Repaired all-`r` `x`-derivative formula for `discreteAppellF2₂` (corresponding to `main.tex`
lines 702–703). -/
theorem discreteAppellF2₂_iteratedDeriv_x (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u y) =
      fun u ↦ ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
            (ascPochhammer ℂ n).eval b₂ *
            ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ))) * u ^ m * y ^ n := by
    ext u
    rw [discreteAppellF2₂_eq_sum_range a b₁ b₂ c₁ c₂ t k hk u y]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp [discreteAppellF2₂Term_def]
  rw [hfun, iteratedDeriv_bivariate_sum_x]
  rcases lt_or_ge t (r * k) with hlt | hle
  · have hpoch0 : (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) = 0 := by
      have hrk : r * k ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hrk with ⟨q, hq⟩
      rw [hq]; exact ascPochhammer_eval_neg_natCast_of_lt (hq ▸ hlt)
    have hlhs0 : ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        (m.descFactorial r : ℂ) *
          (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
              (ascPochhammer ℂ n).eval b₂ *
              ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ))) * x ^ (m - r) * y ^ n = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rcases lt_or_ge m r with hmr | hrm
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]; simp
      · have hmn_lt : t < (m + n) * k :=
          lt_of_lt_of_le hlt (Nat.mul_le_mul_right k (le_trans hrm (Nat.le_add_right m n)))
        rw [ascPochhammer_neg_natCast_mul_eq_zero hk hmn_lt]; simp
    rw [hlhs0, hpoch0]; simp
  · have hrk_le : r ≤ t := le_trans (Nat.le_mul_of_pos_right r hk) hle
    have hrhs_fin :
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
            ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y =
          ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
            discreteAppellF2₂Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
              ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y (m, n) := by
      rw [show (t : ℂ) - ((r * k : ℕ) : ℂ) = ((t - r * k : ℕ) : ℂ) by rw [Nat.cast_sub hle]]
      exact discreteAppellF2₂_eq_sum_box (a + r) (b₁ + r) b₂ (c₁ + r) c₂
        (t - r * k) k t t hk (Nat.sub_le t (r * k)) (Nat.sub_le t (r * k)) x y
    rw [hrhs_fin, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ f : ℕ → ℂ,
        (∑ m ∈ Finset.range (t + 1), f m) =
          (∑ m ∈ Finset.range r, f m) + ∑ m ∈ Finset.range (t - r + 1), f (m + r) := by
      intro f
      rw [show t + 1 = r + (t - r + 1) by omega, Finset.sum_range_add]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m r])
    rw [hsplit]
    have hhead0 : (∑ m ∈ Finset.range r, ∑ n ∈ Finset.range (t + 1),
        (m.descFactorial r : ℂ) *
          (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
              (ascPochhammer ℂ n).eval b₂ *
              ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ))) *
          x ^ (m - r) * y ^ n) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]; simp
    rw [hhead0, zero_add]
    have htail_rhs : (∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
            (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF2₂Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
            ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y (m, n)) =
        ∑ m ∈ Finset.range (t - r + 1), ∑ n ∈ Finset.range (t + 1),
          ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
              (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
            discreteAppellF2₂Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
              ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y (m, n) := by
      have hsplit2 : ∀ f : ℕ → ℂ, (∑ m ∈ Finset.range (t + 1), f m) =
          (∑ m ∈ Finset.range (t - r + 1), f m) + ∑ i ∈ Finset.range r, f (t - r + 1 + i) :=
        fun f ↦ by rw [show t + 1 = (t - r + 1) + r by omega, Finset.sum_range_add]
      have hdrop : (∑ i ∈ Finset.range r, ∑ n ∈ Finset.range (t + 1),
          ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
              (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) / (ascPochhammer ℂ r).eval c₁) *
            discreteAppellF2₂Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
              ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y (t - r + 1 + i, n)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
        have hcast : ((t : ℂ) - ((r * k : ℕ) : ℂ)) = ((t - r * k : ℕ) : ℂ) := by
          rw [Nat.cast_sub hle]
        have hlt2 : t - r * k < (t - r + 1 + i + n) * k := by
          have h1 : r + (t - r + 1 + i + n) > t := by omega
          have h2 : r * k + (t - r + 1 + i + n) * k = (r + (t - r + 1 + i + n)) * k := by ring
          have h3 : (r + (t - r + 1 + i + n)) * k ≥ r + (t - r + 1 + i + n) :=
            Nat.le_mul_of_pos_right _ hk
          omega
        simp only [discreteAppellF2₂Term_def]
        rw [hcast, ascPochhammer_neg_natCast_mul_eq_zero hk hlt2]; simp
      rw [hsplit2, hdrop, add_zero]
    rw [htail_rhs]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hm_sub : m + r - r = m := Nat.add_sub_cancel m r
    have ha : (ascPochhammer ℂ (m + r + n)).eval a =
        (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) := by
      rw [show m + r + n = r + (m + n) by omega, ascPochhammer_eval_add_nat]
    have hb₁ : (ascPochhammer ℂ (m + r)).eval b₁ =
        (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r) := by
      rw [add_comm m r, ascPochhammer_eval_add_nat]
    have hc₁ : (ascPochhammer ℂ (m + r)).eval c₁ =
        (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) := by
      rw [add_comm m r, ascPochhammer_eval_add_nat]
    have ht : (-1 : ℂ) ^ ((m + r + n) * k) *
          (ascPochhammer ℂ ((m + r + n) * k)).eval (-(t : ℂ)) =
        (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) *
          ((-1 : ℂ) ^ ((m + n) * k) *
            (ascPochhammer ℂ ((m + n) * k)).eval (-((t : ℂ) - ((r * k : ℕ) : ℂ)))) := by
      rw [show (m + r + n) * k = (m + n) * k + r * k by ring]
      exact (fallFact_shift_neg (m + n) k (r * k) (t : ℂ)).symm
    simp only [discreteAppellF2₂Term_def]
    rw [hm_sub, ha, hb₁, hc₁, ht]
    set pa := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r)
    set pb₁ := (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)
    set pb₂ := (ascPochhammer ℂ n).eval b₂
    set pt := (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) *
      ((-1 : ℂ) ^ ((m + n) * k) *
        (ascPochhammer ℂ ((m + n) * k)).eval (-((t : ℂ) - ((r * k : ℕ) : ℂ))))
    set pc₁ := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r)
    set pc₂ := (ascPochhammer ℂ n).eval c₂
    calc
      _ = ((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ) *
          (pa * pb₁ * pb₂ * pt / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by ring
      _ = (1 / (m.factorial : ℂ)) *
          (pa * pb₁ * pb₂ * pt / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            rw [desc_div_factorial]
      _ = _ := by dsimp [pa, pb₁, pb₂, pt, pc₁, pc₂]; push_cast; ring

/-- Repaired all-`r` formula in `x` (`x^r (∂/∂x)^r`, `main.tex` lines 702–703). -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_x (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_x a b₁ b₂ c₁ c₂ t k r hk x y]; ring

/-- First-order Euler operator `θ = x ∂/∂x` on `discreteAppellF2₂` (`r = 1` of `main.tex`
lines 702–703). -/
theorem discreteAppellF2₂_eulerThetaX (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerThetaX (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y =
      ((-1 : ℂ) ^ k * a * b₁ * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x / c₁) *
        discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_x a b₁ b₂ c₁ c₂ t k 1 hk x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Repaired all-`r` `y`-derivative formula for `discreteAppellF2₂` (`main.tex` lines 704–705). -/
theorem discreteAppellF2₂_iteratedDeriv_y (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    iteratedDeriv r (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (a + r) b₁ (b₂ + r) c₁ (c₂ + r)
          ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) =
      fun v ↦ discreteAppellF2₂ a b₂ b₁ c₂ c₁ (t : ℂ) k v x := by
    ext v; exact discreteAppellF2₂_symm a b₁ b₂ c₁ c₂ (t : ℂ) k x v
  rw [hfun, discreteAppellF2₂_iteratedDeriv_x a b₂ b₁ c₂ c₁ t k r hk y x, discreteAppellF2₂_symm]

/-- Repaired all-`r` formula in `y` (`y^r (∂/∂y)^r`, `main.tex` lines 704–705). -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_y (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    y ^ r * iteratedDeriv r (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k)).eval (-(t : ℂ)) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (a + r) b₁ (b₂ + r) c₁ (c₂ + r)
          ((t : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_y a b₁ b₂ c₁ c₂ t k r hk x y]; ring

/-- First-order Euler operator `φ = y ∂/∂y` on `discreteAppellF2₂` (`r = 1` of `main.tex`
lines 704–705). -/
theorem discreteAppellF2₂_eulerPhiY (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerPhiY (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y =
      ((-1 : ℂ) ^ k * a * b₂ * (ascPochhammer ℂ k).eval (-(t : ℂ)) * y / c₂) *
        discreteAppellF2₂ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) ((t : ℂ) - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_y a b₁ b₂ c₁ c₂ t k 1 hk x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

private lemma discreteAppellF2₂_two_eval (x y : ℂ) :
    discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 x y =
      1 + 2 * x + 2 * y + 2 * x ^ 2 + 4 * x * y + 2 * y ^ 2 := by
  rw [discreteAppellF2₂_eq_sum_range 1 1 1 1 1 2 1 le_rfl x y]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    discreteAppellF2₂Term_def, Nat.cast_ofNat, mul_one, ascPochhammer_zero,
    ascPochhammer_one, ascPochhammer_succ_eval, eval_one, eval_X, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one]
  norm_num; ring

/-- Counterexample at `r = 2` refuting the printed `θ^2` formula in Section 6.2 (`main.tex` lines
702–703) inside `‖x‖ + ‖y‖ = 1 / 2 < 1`: for `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 2`, `k = 1`,
`x = y = 1 / 4`, `θ^2 ℱ₂⁽²⁾ = 5 / 4 ≠ 1 / 4`, with both sides terminating cleanly as polynomials
(`t - 2 = 0 ∈ ℕ`). -/
theorem discreteAppellF2₂_eulerThetaX_sq_counterexample :
    (‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1) ∧
      (fun F : ℂ → ℂ → ℂ ↦ eulerThetaX F)^[2]
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v) (1 / 4) (1 / 4) ≠
        ((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
            (ascPochhammer ℂ (2 * 1)).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) ^ 2 /
            (ascPochhammer ℂ 2).eval 1) *
          discreteAppellF2₂ (1 + (2 : ℕ)) (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1
            (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 (1 / 4) (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  have hF : (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v) =
      fun u v ↦ 1 + 2 * u + 2 * v + 2 * u ^ 2 + 4 * u * v + 2 * v ^ 2 := by
    ext u v; exact discreteAppellF2₂_two_eval u v
  have h1 : eulerThetaX (fun u v ↦ 1 + 2 * u + 2 * v + 2 * u ^ 2 + 4 * u * v + 2 * v ^ 2) =
      fun u v ↦ u * (2 + 4 * u + 4 * v) := by
    ext u v
    rw [eulerThetaX_def]
    have hd : HasDerivAt
        (fun z : ℂ ↦ 1 + 2 * z + 2 * v + 2 * z ^ 2 + 4 * z * v + 2 * v ^ 2)
        (2 + 4 * u + 4 * v) u := by
      have hd1 :=
        (((((hasDerivAt_const u (1 : ℂ)).add ((hasDerivAt_id u).const_mul (2 : ℂ))).add
          (hasDerivAt_const u (2 * v))).add
          (((hasDerivAt_pow 2 u).const_mul (2 : ℂ)))).add
          (((hasDerivAt_id u).const_mul (4 : ℂ)).mul_const v)).add
          (hasDerivAt_const u (2 * v ^ 2))
      convert hd1 using 1
      · ext z; simp
      · norm_num; ring
    rw [hd.deriv]
  have h2 : eulerThetaX (fun u v ↦ u * (2 + 4 * u + 4 * v)) (1 / 4) (1 / 4) = (5 / 4 : ℂ) := by
    rw [eulerThetaX_def]
    have hd : HasDerivAt (fun z : ℂ ↦ z * (2 + 4 * z + 4 * (1 / 4 : ℂ)))
        (1 * (2 + 4 * (1 / 4 : ℂ) + 4 * (1 / 4 : ℂ)) + (1 / 4 : ℂ) * (0 + 4 * 1 + 0))
        (1 / 4) :=
      (hasDerivAt_id (1 / 4 : ℂ)).mul
        (((hasDerivAt_const (1 / 4 : ℂ) (2 : ℂ)).add
          ((hasDerivAt_id (1 / 4 : ℂ)).const_mul (4 : ℂ))).add
          (hasDerivAt_const (1 / 4 : ℂ) (4 * (1 / 4 : ℂ))))
    rw [hd.deriv]; norm_num
  have hshift : (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) = ((0 : ℕ) : ℂ) := by norm_num
  have hrhs0 : discreteAppellF2₂ (1 + (2 : ℕ)) (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1
      ((0 : ℕ) : ℂ) 1 (1 / 4) (1 / 4) = 1 := by
    rw [discreteAppellF2₂_eq_sum_range (1 + (2 : ℕ)) (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1
      0 1 le_rfl (1 / 4) (1 / 4)]
    simp [discreteAppellF2₂Term_def]
  have hpoch : (ascPochhammer ℂ (2 * 1)).eval (-((2 : ℕ) : ℂ)) = (2 : ℂ) := by
    simp only [mul_one, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    norm_num
  have hpoch1 : (ascPochhammer ℂ 2).eval (1 : ℂ) = (2 : ℂ) := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    norm_num
  rw [Function.iterate_succ_apply', Function.iterate_one, hF, h1, h2, hshift, hrhs0, hpoch,
    hpoch1]
  norm_num

/-- Counterexample at `r = 2` refuting the printed `φ^2` formula in Section 6.2 (`main.tex` lines
704–705) at `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 2`, `k = 1`, `x = y = 1 / 4`. -/
theorem discreteAppellF2₂_eulerPhiY_sq_counterexample :
    (‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1) ∧
      (fun F : ℂ → ℂ → ℂ ↦ eulerPhiY F)^[2]
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v) (1 / 4) (1 / 4) ≠
        ((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
            (ascPochhammer ℂ (2 * 1)).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) ^ 2 /
            (ascPochhammer ℂ 2).eval 1) *
          discreteAppellF2₂ (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1 (1 + (2 : ℕ))
            (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 (1 / 4) (1 / 4) := by
  have hsym : (fun F : ℂ → ℂ → ℂ ↦ eulerPhiY F)^[2]
      (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v) (1 / 4) (1 / 4) =
      (fun F : ℂ → ℂ → ℂ ↦ eulerThetaX F)^[2]
        (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v) (1 / 4) (1 / 4) := by
    have hF : (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v) =
        fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 v u := by
      ext u v; exact discreteAppellF2₂_symm 1 1 1 1 1 (2 : ℕ) 1 u v
    have hstep1 : ∀ G : ℂ → ℂ → ℂ,
        eulerPhiY (fun u v ↦ G v u) = fun u v ↦ eulerThetaX G v u := by
      intro G; ext u v; simp [eulerPhiY_def, eulerThetaX_def]
    have hstep1' : ∀ G : ℂ → ℂ → ℂ,
        eulerPhiY G = fun u v ↦ eulerThetaX (fun a b ↦ G b a) v u := by
      intro G
      have hG : G = fun u v ↦ (fun a b ↦ G b a) v u := rfl
      conv_lhs => rw [hG]
      exact hstep1 (fun a b ↦ G b a)
    change eulerPhiY (eulerPhiY (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v))
        (1 / 4) (1 / 4) =
      eulerThetaX (eulerThetaX (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 (2 : ℕ) 1 u v))
        (1 / 4) (1 / 4)
    rw [hF, hstep1, hstep1', hF]
  rw [hsym]
  have hc := discreteAppellF2₂_eulerThetaX_sq_counterexample
  refine ⟨hc.1, ?_⟩
  rw [discreteAppellF2₂_symm (1 + (2 : ℕ)) 1 (1 + (2 : ℕ)) 1 (1 + (2 : ℕ))
    (((2 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 (1 / 4) (1 / 4)]
  exact hc.2

/-- Weighted `x`-derivative formula in `b₁` for `discreteAppellF2₂` (`main.tex` lines 706–707):
`(∂/∂x)^r [x^{b₁ + r - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x, y)] =`
`x^{b₁ - 1} (b₁)_r ℱ₂⁽²⁾(a, b₁ + r, b₂; c₁, c₂; t, k, x, y)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₁_x (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₂ a (b₁ + r) b₂ c₁ c₂ (t : ℂ) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_cpow_sum a b₁ b₂ c₁ c₂ t k r hk
    (b₁ + (r : ℂ) - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ m _ ↦ by simp) (fun _ _ ↦ le_rfl)]
  rw [discreteAppellF2₂_eq_sum_range a (b₁ + r) b₂ c₁ c₂ t k hk x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_cpow_const_mul_pow_add b₁ m r hx]
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one]
  set A := (ascPochhammer ℂ (m + n)).eval a
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T := (-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))
  set D := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = ((A * B₂ * T) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ r).eval (b₁ + (m : ℂ))) := by ring
    _ = ((A * B₂ * T) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + (r : ℂ))) := by
        rw [term_factor_add_b b₁ m r]
    _ = _ := by ring

/-- Weighted `y`-derivative formula in `b₂` for `discreteAppellF2₂` (`main.tex` lines 708–709):
`(∂/∂y)^r [y^{b₂ + r - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x, y)] =`
`y^{b₂ - 1} (b₂)_r ℱ₂⁽²⁾(a, b₁, b₂ + r; c₁, c₂; t, k, x, y)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₂_y (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) y =
      y ^ (b₂ - 1) * (ascPochhammer ℂ r).eval b₂ *
        discreteAppellF2₂ a b₁ (b₂ + r) c₁ c₂ (t : ℂ) k x y := by
  have hfun : (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) =
      fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₂ a b₂ b₁ c₂ c₁ (t : ℂ) k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_b₁_x a b₂ b₁ c₂ c₁ t k r hk hy x,
    discreteAppellF2₂_symm]

/-- Weighted `x`-derivative formula in `a` for `discreteAppellF2₂` (`main.tex` lines 710–711):
`(∂/∂x)^r [x^{a + r - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x, x y)] =`
`x^{a - 1} (a)_r ℱ₂⁽²⁾(a + r, b₁, b₂; c₁, c₂; t, k, x, x y)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_x (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ (t : ℂ) k x (x * y) := by
  rw [discreteAppellF2₂_iteratedDeriv_cpow_sum a b₁ b₂ c₁ c₂ t k r hk
    (a + (r : ℂ) - 1) (fun m n ↦ m + n) hx y (fun u ↦ u * y)
    (fun u m n ↦ by rw [Nat.add_sub_cancel_left, mul_comm u y, mul_pow])
    (fun m n ↦ Nat.le_add_right m n)]
  rw [discreteAppellF2₂_eq_sum_range (a + r) b₁ b₂ c₁ c₂ t k hk x (x * y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_cpow_const_mul_pow_add a (m + n) r hx]
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one, mul_pow, pow_add]
  set B₁ := (ascPochhammer ℂ m).eval b₁
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T := (-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))
  set D := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = ((B₁ * B₂ * T) / D * y ^ n * x ^ (a - 1) * (x ^ m * x ^ n)) *
          ((ascPochhammer ℂ (m + n)).eval a *
            (ascPochhammer ℂ r).eval (a + ((m + n : ℕ) : ℂ))) := by ring
    _ = ((B₁ * B₂ * T) / D * y ^ n * x ^ (a - 1) * (x ^ m * x ^ n)) *
          ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + (r : ℂ))) := by
        rw [term_factor_add_b a (m + n) r]
    _ = _ := by ring

/-- Weighted `y`-derivative formula in `a` for `discreteAppellF2₂` (`main.tex` lines 712–713):
`(∂/∂y)^r [y^{a + r - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x y, y)] =`
`y^{a - 1} (a)_r ℱ₂⁽²⁾(a + r, b₁, b₂; c₁, c₂; t, k, x y, y)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_y (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ (t : ℂ) k (x * y) y := by
  have hfun : (fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k (x * v) v) =
      fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₂ a b₂ b₁ c₂ c₁ (t : ℂ) k v (v * x) := by
    ext v; rw [discreteAppellF2₂_symm, mul_comm x v]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_a_x a b₂ b₁ c₂ c₁ t k r hk hy x,
    discreteAppellF2₂_symm, mul_comm y x]

/-- Weighted `x`-derivative formula in `c₁` for `discreteAppellF2₂` (`main.tex` lines 714–715):
`(∂/∂x)^r [x^{c₁ - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x, y)] =`
`(-1)^r (1 - c₁)_r x^{c₁ - r - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁ - r, c₂; t, k, x, y)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₁_x (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₂ a b₁ b₂ (c₁ - r) c₂ (t : ℂ) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_cpow_sum a b₁ b₂ c₁ c₂ t k r hk
    (c₁ - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ m _ ↦ by simp) (fun _ _ ↦ le_rfl)]
  rw [discreteAppellF2₂_eq_sum_range a b₁ b₂ (c₁ - r) c₂ t k hk x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_cpow_sub_one_mul_pow c₁ m r hx]
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one]
  set N := (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
    (ascPochhammer ℂ n).eval b₂ *
    ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))
  set D := (ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = (N / D * x ^ (c₁ - (r : ℂ) - 1) * x ^ m * y ^ n) *
          ((ascPochhammer ℂ r).eval (c₁ - (r : ℂ) + (m : ℂ)) / (ascPochhammer ℂ m).eval c₁) := by
        ring
    _ = (N / D * x ^ (c₁ - (r : ℂ) - 1) * x ^ m * y ^ n) *
          ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) /
            (ascPochhammer ℂ m).eval (c₁ - (r : ℂ))) := by
        rw [ascPochhammer_eval_add_sub_nat c₁ m r hc₁]
    _ = _ := by ring

/-- Weighted `y`-derivative formula in `c₂` for `discreteAppellF2₂` (`main.tex` lines 716–717):
`(∂/∂y)^r [y^{c₂ - 1} ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂; t, k, x, y)] =`
`(-1)^r y^{c₂ - r - 1} (1 - c₂)_r ℱ₂⁽²⁾(a, b₁, b₂; c₁, c₂ - r; t, k, x, y)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₂_y (a b₁ b₂ c₁ c₂ : ℂ) (t k r : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - r) (t : ℂ) k x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x v) =
      fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₂ a b₂ b₁ c₂ c₁ (t : ℂ) k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_c₁_x a b₂ b₁ c₂ c₁ t k r hk hc₂ hy x,
    discreteAppellF2₂_symm]
  ring

end Papers.arxiv_2401_06501

end
