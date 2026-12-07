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
# Terminating and Analytic Differential Branches for `ℱ₂⁽²⁾`

Extension of `DifferentialFormulas.lean` covering the remaining valid terminating branches
(`a ∈ -ℕ` and `b₁, b₂ ∈ -ℕ`), zero-step branches (`k = 0`), and convergent analytic branches on
`‖x‖ + ‖y‖ < 1` (and diagonal domains `‖x‖ + ‖x * y‖ < 1`, `‖x * y‖ + ‖y‖ < 1`) for the
repaired all-order derivative, first-order Euler-operator, and weighted `r`-th derivative formulas
for `discreteAppellF2₂` in Section 6.2 (`main.tex` lines 694–718), proved under standard Lean
axioms.

## Main declarations

- **Derivative and Euler-operator branches** (including `x^r (∂/∂x)^r` / `y^r (∂/∂y)^r` forms):
  `discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_a`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_neg_nat_a`,
  `discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_b`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_neg_nat_b`,
  `discreteAppellF2₂_iteratedDeriv_x_of_summable`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_summable`,
  `discreteAppellF2₂_iteratedDeriv_y_of_neg_nat_a`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_neg_nat_a`,
  `discreteAppellF2₂_iteratedDeriv_y_of_neg_nat_b`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_neg_nat_b`,
  `discreteAppellF2₂_iteratedDeriv_y_of_summable`,
  `discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_summable`, plus the corresponding `eulerThetaX`,
  `eulerPhiY`, and weighted `iteratedDeriv_pow_{b₁_x, b₂_y, a_x, a_y, c₁_x, c₂_y}` branches.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators Topology
open Complex Polynomial

/-! ### Section 1: Internal Helpers and Box-Generic Reductions -/

private lemma discreteAppellF2₂Term_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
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

private lemma tsum_prod_shift_fst {f : ℕ × ℕ → ℂ} (r : ℕ)
    (hzero : ∀ m n : ℕ, m < r → f (m, n) = 0) :
    (∑' p : ℕ × ℕ, f p) = ∑' p : ℕ × ℕ, f (p.1 + r, p.2) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + r, p.2)) := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  refine (hinj.tsum_eq ?_).symm
  rintro ⟨m, n⟩ hm
  have hne : f (m, n) ≠ 0 := hm
  have hge : r ≤ m := by
    by_contra hlt
    push Not at hlt
    exact hne (hzero m n hlt)
  exact ⟨(m - r, n), Prod.ext (Nat.sub_add_cancel hge) rfl⟩

private lemma discreteAppellF2₂_iteratedDeriv_x_of_box_zero (a b₁ b₂ c₁ c₂ t : ℂ)
    (k r M N : ℕ) (x y : ℂ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p = 0)
    (hlhs : ∀ m n : ℕ, m ≤ M → n ≤ N → r ≤ m →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n) = 0)
    (hrhs : (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
      (ascPochhammer ℂ (r * k)).eval (-t) = 0) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) =
      fun u ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n) * u ^ m * y ^ n := by
    ext u
    rw [discreteAppellF2₂_eq_sum_of_box a b₁ b₂ c₁ c₂ t k M N u y]
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      simp [discreteAppellF2₂Term_def]
    · intro p hp
      have h0 := hsupp p hp
      have hterm : discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u y p =
          discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p * u ^ p.1 * y ^ p.2 := by
        simp [discreteAppellF2₂Term_def]
      rw [hterm, h0, zero_mul, zero_mul]
  rw [hfun, iteratedDeriv_bivariate_sum_x]
  have hlhs0 : (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      (m.descFactorial r : ℂ) * discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n) *
        x ^ (m - r) * y ^ n) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
    rcases lt_or_ge m r with hmr | hrm
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]; simp
    · rw [hlhs m n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hrm]; simp
  rw [hlhs0]
  have hzero : (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
      (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁ = 0 := by
    rw [show (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
        (ascPochhammer ℂ (r * k)).eval (-t) =
      (-1 : ℂ) ^ (r * k) * ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
        (ascPochhammer ℂ (r * k)).eval (-t)) by ring, hrhs, mul_zero, zero_div]
  rw [hzero, zero_mul]

private lemma discreteAppellF2₂_iteratedDeriv_x_of_box_le (a b₁ b₂ c₁ c₂ t : ℂ)
    (k r M N : ℕ) (x y : ℂ) (hrM : r ≤ M)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M - r < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
        (t - ((r * k : ℕ) : ℂ)) k x y p = 0) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) =
      fun u ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n) * u ^ m * y ^ n := by
    ext u
    rw [discreteAppellF2₂_eq_sum_of_box a b₁ b₂ c₁ c₂ t k M N u y]
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      simp [discreteAppellF2₂Term_def]
    · intro p hp
      have h0 := hsupp_lhs p hp
      have hterm : discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u y p =
          discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p * u ^ p.1 * y ^ p.2 := by
        simp [discreteAppellF2₂Term_def]
      rw [hterm, h0, zero_mul, zero_mul]
  rw [hfun, iteratedDeriv_bivariate_sum_x]
  rw [discreteAppellF2₂_eq_sum_of_box (a + r) (b₁ + r) b₂ (c₁ + r) c₂
    (t - ((r * k : ℕ) : ℂ)) k (M - r) N x y hsupp_rhs, Finset.mul_sum]
  have hsplit : ∀ f : ℕ → ℂ,
      (∑ m ∈ Finset.range (M + 1), f m) =
        (∑ m ∈ Finset.range r, f m) + ∑ m ∈ Finset.range (M - r + 1), f (m + r) := by
    intro f
    rw [show M + 1 = r + (M - r + 1) by omega, Finset.sum_range_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m r])
  rw [hsplit]
  have hhead0 : (∑ m ∈ Finset.range r, ∑ n ∈ Finset.range (N + 1),
      (m.descFactorial r : ℂ) * discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n) *
        x ^ (m - r) * y ^ n) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]; simp
  rw [hhead0, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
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
  have ht : (-1 : ℂ) ^ ((m + r + n) * k) * (ascPochhammer ℂ ((m + r + n) * k)).eval (-t) =
      (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-t) *
        ((-1 : ℂ) ^ ((m + n) * k) *
          (ascPochhammer ℂ ((m + n) * k)).eval (-(t - ((r * k : ℕ) : ℂ)))) := by
    rw [show (m + r + n) * k = (m + n) * k + r * k by ring]
    exact (fallFact_shift_neg (m + n) k (r * k) t).symm
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one]
  rw [hm_sub, ha, hb₁, hc₁, ht]
  set pa := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r)
  set pb₁ := (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)
  set pb₂ := (ascPochhammer ℂ n).eval b₂
  set pt := (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-t) *
    ((-1 : ℂ) ^ ((m + n) * k) *
      (ascPochhammer ℂ ((m + n) * k)).eval (-(t - ((r * k : ℕ) : ℂ))))
  set pc₁ := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r)
  set pc₂ := (ascPochhammer ℂ n).eval c₂
  calc
    _ = ((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ) *
        (pa * pb₁ * pb₂ * pt / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
          dsimp [pa, pb₁, pb₂, pt, pc₁, pc₂]; ring
    _ = (1 / (m.factorial : ℂ)) *
        (pa * pb₁ * pb₂ * pt / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
          rw [desc_div_factorial]
    _ = _ := by dsimp [pa, pb₁, pb₂, pt, pc₁, pc₂]; ring

private lemma discreteAppellF2₂_iteratedDeriv_cpow_sum_of_box (a b₁ b₂ c₁ c₂ t : ℂ)
    (k r M N : ℕ) (z : ℂ) (d : ℕ → ℕ → ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) (g : ℂ → ℂ)
    (hg : ∀ u : ℂ, ∀ m n : ℕ, (g u) ^ n = y ^ n * u ^ (d m n - m))
    (hd : ∀ m n : ℕ, m ≤ d m n)
    (hsupp : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u (g u) p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ z * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u (g u)) x =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 y (m, n) *
          iteratedDeriv r (fun u ↦ u ^ z * u ^ (d m n)) x := by
  have hfun :
      (fun u ↦ u ^ z * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u (g u)) =
        fun u ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 y (m, n) * (u ^ z * u ^ (d m n)) := by
    ext u
    rw [discreteAppellF2₂_eq_sum_of_box a b₁ b₂ c₁ c₂ t k M N u (g u) (hsupp u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteAppellF2₂Term_def, one_pow, mul_one, hg u m n]
    have hpow : u ^ m * u ^ (d m n - m) = u ^ (d m n) := by
      rw [← pow_add, Nat.add_sub_of_le (hd m n)]
    rw [← hpow]
    ring
  rw [hfun, iteratedDeriv_sum_cpow_mul_pow_bi z r M _ d _ hx]

private lemma f2₂_pow_b₁_term_match (a b₁ b₂ c₁ c₂ t : ℂ) (k m n r : ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 y (m, n) *
        iteratedDeriv r (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * u ^ m) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₂Term a (b₁ + r) b₂ c₁ c₂ t k x y (m, n) := by
  rw [iteratedDeriv_cpow_const_mul_pow_add b₁ m r hx]
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one]
  set A := (ascPochhammer ℂ (m + n)).eval a
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T := (-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)
  set D := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = ((A * B₂ * T) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ r).eval (b₁ + (m : ℂ))) := by ring
    _ = ((A * B₂ * T) / D * y ^ n * x ^ (b₁ - 1) * x ^ m) *
          ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + (r : ℂ))) := by
        rw [term_factor_add_b b₁ m r]
    _ = _ := by ring

private lemma f2₂_pow_a_term_match (a b₁ b₂ c₁ c₂ t : ℂ) (k m n r : ℕ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 y (m, n) *
        iteratedDeriv r (fun u ↦ u ^ (a + (r : ℂ) - 1) * u ^ (m + n)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂Term (a + r) b₁ b₂ c₁ c₂ t k x (x * y) (m, n) := by
  rw [iteratedDeriv_cpow_const_mul_pow_add a (m + n) r hx]
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one, mul_pow, pow_add]
  set B₁ := (ascPochhammer ℂ m).eval b₁
  set B₂ := (ascPochhammer ℂ n).eval b₂
  set T := (-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)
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

private lemma f2₂_pow_c₁_term_match (a b₁ b₂ c₁ c₂ t : ℂ) (k m n r : ℕ)
    (hc₁ : ∀ j : ℕ, c₁ - (r : ℂ) + (j : ℂ) ≠ 0) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 y (m, n) *
        iteratedDeriv r (fun u ↦ u ^ (c₁ - 1) * u ^ m) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₂Term a b₁ b₂ (c₁ - r) c₂ t k x y (m, n) := by
  rw [iteratedDeriv_cpow_sub_one_mul_pow c₁ m r hx]
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one]
  set N' := (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
    (ascPochhammer ℂ n).eval b₂ *
    ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))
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

private lemma discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_box (a b₁ b₂ c₁ c₂ t : ℂ)
    (k r M N : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a (b₁ + r) b₂ c₁ c₂ t k x y p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₂ a (b₁ + r) b₂ c₁ c₂ t k x y := by
  have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u y p = 0 := by
    intro u p hp
    have hterm : discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u y p =
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p * u ^ p.1 * y ^ p.2 := by
      simp [discreteAppellF2₂Term_def]
    rw [hterm, hsupp_lhs p hp, zero_mul, zero_mul]
  rw [discreteAppellF2₂_iteratedDeriv_cpow_sum_of_box a b₁ b₂ c₁ c₂ t k r M N
    (b₁ + (r : ℂ) - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hsupp_u]
  rw [discreteAppellF2₂_eq_sum_of_box a (b₁ + r) b₂ c₁ c₂ t k M N x y hsupp_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ f2₂_pow_b₁_term_match a b₁ b₂ c₁ c₂ t k m n r hx y

private lemma discreteAppellF2₂_iteratedDeriv_pow_a_x_of_box (a b₁ b₂ c₁ c₂ t : ℂ)
    (k r M N : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term (a + r) b₁ b₂ c₁ c₂ t k x (x * y) p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ t k x (x * y) := by
  have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u (u * y) p = 0 := by
    intro u p hp
    have hterm : discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u (u * y) p =
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p * u ^ p.1 * (u * y) ^ p.2 := by
      simp [discreteAppellF2₂Term_def]
    rw [hterm, hsupp_lhs p hp, zero_mul, zero_mul]
  rw [discreteAppellF2₂_iteratedDeriv_cpow_sum_of_box a b₁ b₂ c₁ c₂ t k r M N
    (a + (r : ℂ) - 1) (fun m n ↦ m + n) hx y (fun u ↦ u * y)
    (fun u m n ↦ by rw [Nat.add_sub_cancel_left, mul_comm u y, mul_pow])
    (fun m n ↦ Nat.le_add_right m n) hsupp_u]
  rw [discreteAppellF2₂_eq_sum_of_box (a + r) b₁ b₂ c₁ c₂ t k M N x (x * y) hsupp_rhs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ f2₂_pow_a_term_match a b₁ b₂ c₁ c₂ t k m n r hx y

private lemma discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_box (a b₁ b₂ c₁ c₂ t : ℂ)
    (k r M N : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ)
    (hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p = 0)
    (hsupp_rhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ (c₁ - r) c₂ t k x y p = 0) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₂ a b₁ b₂ (c₁ - r) c₂ t k x y := by
  have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u y p = 0 := by
    intro u p hp
    have hterm : discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k u y p =
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 p * u ^ p.1 * y ^ p.2 := by
      simp [discreteAppellF2₂Term_def]
    rw [hterm, hsupp_lhs p hp, zero_mul, zero_mul]
  rw [discreteAppellF2₂_iteratedDeriv_cpow_sum_of_box a b₁ b₂ c₁ c₂ t k r M N
    (c₁ - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hsupp_u]
  rw [discreteAppellF2₂_eq_sum_of_box a b₁ b₂ (c₁ - r) c₂ t k M N x y hsupp_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ f2₂_pow_c₁_term_match a b₁ b₂ c₁ c₂ t k m n r hc₁ hx y

/-! ### Section 2: Unweighted Derivative and Euler-Operator Branches for `discreteAppellF2₂` -/

/-- Repaired all-`r` `x`-derivative formula for `ℱ₂⁽²⁾` on `a = -(L : ℂ)` with arbitrary complex
`b₁, b₂, c₁, c₂, t, x, y` and arbitrary `k : ℕ`. -/
theorem discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (x y : ℂ) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (-(L : ℂ) + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, L < p.1 ∨ L < p.2 →
      discreteAppellF2₂Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t k 1 1 p = 0 := by
    intro p hp
    simp only [discreteAppellF2₂Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
  rcases lt_or_ge L r with hLr | hrL
  · refine discreteAppellF2₂_iteratedDeriv_x_of_box_zero (-(L : ℂ)) b₁ b₂ c₁ c₂ t k r L L x y
      hsupp_lhs (fun m n hm _ hrm ↦ absurd (le_trans hrm hm) (not_le_of_gt hLr)) ?_
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt hLr, zero_mul, zero_mul]
  · refine discreteAppellF2₂_iteratedDeriv_x_of_box_le (-(L : ℂ)) b₁ b₂ c₁ c₂ t k r L L x y
      hrL hsupp_lhs fun p hp ↦ ?_
    simp only [discreteAppellF2₂Term_def]
    have hcast : -(L : ℂ) + (r : ℂ) = -((L - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrL]; ring
    rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - r < p.1 + p.2)]; simp

/-- Repaired all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-t) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (-(L : ℂ) + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_a]; ring

/-- First-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_eulerThetaX_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (x y : ℂ) :
    eulerThetaX (fun u v ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u v) x y =
      ((-1 : ℂ) ^ k * (-(L : ℂ)) * b₁ * (ascPochhammer ℂ k).eval (-t) * x / c₁) *
        discreteAppellF2₂ (-(L : ℂ) + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_neg_nat_a L b₁ b₂ c₁ c₂ t k 1 x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Repaired all-`r` `x`-derivative formula for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`
with arbitrary complex `a, c₁, c₂, t, x, y` and arbitrary `k : ℕ`. -/
theorem discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (x y : ℂ) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (-(M : ℂ) + r) (-(N : ℂ)) (c₁ + r) c₂
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k 1 1 p = 0 := by
    intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn
  rcases lt_or_ge M r with hMr | hrM
  · refine discreteAppellF2₂_iteratedDeriv_x_of_box_zero a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k r
      M N x y hsupp_lhs (fun m n hm _ hrm ↦ absurd (le_trans hrm hm) (not_le_of_gt hMr)) ?_
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt hMr, mul_zero, zero_mul]
  · refine discreteAppellF2₂_iteratedDeriv_x_of_box_le a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k r
      M N x y hrM hsupp_lhs fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn

/-- Repaired all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)`,
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
          (ascPochhammer ℂ (r * k)).eval (-t) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (-(M : ℂ) + r) (-(N : ℂ)) (c₁ + r) c₂
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_b]; ring

/-- First-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)`, `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_eulerThetaX_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (x y : ℂ) :
    eulerThetaX
        (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u v) x y =
      ((-1 : ℂ) ^ k * a * (-(M : ℂ)) * (ascPochhammer ℂ k).eval (-t) * x / c₁) *
        discreteAppellF2₂ (a + 1) (-(M : ℂ) + 1) (-(N : ℂ)) (c₁ + 1) c₂
          (t - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_neg_nat_b a M N c₁ c₂ t k 1 x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Analytic repaired all-`r` `x`-derivative formula for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1` under
`ht : k = 0 ∨ ∃ n : ℕ, t = n`. -/
theorem discreteAppellF2₂_iteratedDeriv_x_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (t - ((r * k : ℕ) : ℂ)) k x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n)
  have hw := discreteAppellF2₂_coeff_hw a b₁ b₂ c₁ c₂ t k ht
  have hfun : (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) =
      fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2 := by
    ext u; exact discreteAppellF2₂_eq_tsum_one a b₁ b₂ c₁ c₂ t k u y
  rw [hfun, iteratedDeriv_bivariate_x w hw r hxy]
  have hfinish : ∀ ht' : k = 0 ∨ ∃ n' : ℕ, t - ((r * k : ℕ) : ℂ) = n',
      (∑' p : ℕ × ℕ, (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) =
        ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
            (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
            (t - ((r * k : ℕ) : ℂ)) k x y := by
    intro ht'
    have hsrhs := summable_discreteAppellF2₂Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
      (t - ((r * k : ℕ) : ℂ)) k ht' hxy
    have h0 : ∀ m n : ℕ, m < r →
        (m.descFactorial r : ℂ) * w m n * x ^ (m - r) * y ^ n = 0 := by
      intro m n hm; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm]; simp
    rw [tsum_prod_shift_fst r h0, discreteAppellF2₂_def, ← hsrhs.tsum_mul_left]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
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
    have ht_shift : (-1 : ℂ) ^ ((m + r + n) * k) *
          (ascPochhammer ℂ ((m + r + n) * k)).eval (-t) =
        (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-t) *
          ((-1 : ℂ) ^ ((m + n) * k) *
            (ascPochhammer ℂ ((m + n) * k)).eval (-(t - ((r * k : ℕ) : ℂ)))) := by
      rw [show (m + r + n) * k = (m + n) * k + r * k by ring]
      exact (fallFact_shift_neg (m + n) k (r * k) t).symm
    dsimp only [w]
    simp only [discreteAppellF2₂Term_def, one_pow, mul_one]
    rw [hm_sub, ha, hb₁, hc₁, ht_shift]
    set pa := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r)
    set pb₁ := (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)
    set pb₂ := (ascPochhammer ℂ n).eval b₂
    set pt := (-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-t) *
      ((-1 : ℂ) ^ ((m + n) * k) *
        (ascPochhammer ℂ ((m + n) * k)).eval (-(t - ((r * k : ℕ) : ℂ))))
    set pc₁ := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r)
    set pc₂ := (ascPochhammer ℂ n).eval c₂
    calc
      _ = ((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ) *
          (pa * pb₁ * pb₂ * pt / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            dsimp [pa, pb₁, pb₂, pt, pc₁, pc₂]; ring
      _ = (1 / (m.factorial : ℂ)) *
          (pa * pb₁ * pb₂ * pt / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            rw [desc_div_factorial]
      _ = _ := by dsimp [pa, pb₁, pb₂, pt, pc₁, pc₂]; ring
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hfinish (Or.inl rfl)
  · rcases ht with rfl | ⟨n, rfl⟩
    · exact absurd rfl hk0
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rcases lt_or_ge n (r * k) with hlt | hle
      · have hlhs0 : (∑' p : ℕ × ℕ,
            (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) = 0 := by
          have hz : (fun p : ℕ × ℕ ↦
              (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) = fun _ ↦ 0 := by
            ext ⟨m, n'⟩
            rcases lt_or_ge m r with hmr | hrm
            · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]; simp
            · have hmn_lt : n < (m + n') * k :=
                lt_of_lt_of_le hlt (Nat.mul_le_mul_right k (le_trans hrm (Nat.le_add_right m n')))
              simp only [w, discreteAppellF2₂Term_def]
              rw [ascPochhammer_neg_natCast_mul_eq_zero hk hmn_lt]; simp
          rw [hz, tsum_zero]
        rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hlt]; simp
      · exact hfinish (Or.inr ⟨n - r * k, by rw [Nat.cast_sub hle]⟩)

/-- Analytic all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k)).eval (-t) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₂ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (t - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_x_of_summable a b₁ b₂ c₁ c₂ t k r ht hxy]; ring

/-- Analytic first-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_eulerThetaX_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerThetaX (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v) x y =
      ((-1 : ℂ) ^ k * a * b₁ * (ascPochhammer ℂ k).eval (-t) * x / c₁) *
        discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_x_of_summable a b₁ b₂ c₁ c₂ t k 1 ht hxy
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Repaired all-`r` `y`-derivative formula for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (x y : ℂ) :
    iteratedDeriv r (fun v ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (-(L : ℂ) + r) b₁ (b₂ + r) c₁ (c₂ + r)
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun v ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) =
      fun v ↦ discreteAppellF2₂ (-(L : ℂ)) b₂ b₁ c₂ c₁ t k v x := by
    ext v; exact discreteAppellF2₂_symm _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t k r y x,
    discreteAppellF2₂_symm]

/-- Repaired all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) (x y : ℂ) :
    y ^ r * iteratedDeriv r (fun v ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval (-(L : ℂ)) * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k)).eval (-t) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (-(L : ℂ) + r) b₁ (b₂ + r) c₁ (c₂ + r)
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_y_of_neg_nat_a]; ring

/-- First-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_eulerPhiY_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (x y : ℂ) :
    eulerPhiY (fun u v ↦ discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u v) x y =
      ((-1 : ℂ) ^ k * (-(L : ℂ)) * b₂ * (ascPochhammer ℂ k).eval (-t) * y / c₂) *
        discreteAppellF2₂ (-(L : ℂ) + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) (t - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_neg_nat_a L b₁ b₂ c₁ c₂ t k 1 x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-- Repaired all-`r` `y`-derivative formula for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (x y : ℂ) :
    iteratedDeriv r (fun v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(N : ℂ)) *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (a + r) (-(M : ℂ)) (-(N : ℂ) + r) c₁ (c₂ + r)
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) =
      fun v ↦ discreteAppellF2₂ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t k v x := by
    ext v; exact discreteAppellF2₂_symm _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₂_iteratedDeriv_x_of_neg_nat_b a N M c₂ c₁ t k r y x,
    discreteAppellF2₂_symm]

/-- Repaired all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)`,
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a *
          (ascPochhammer ℂ r).eval (-(N : ℂ)) *
          (ascPochhammer ℂ (r * k)).eval (-t) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (a + r) (-(M : ℂ)) (-(N : ℂ) + r) c₁ (c₂ + r)
          (t - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_y_of_neg_nat_b]; ring

/-- First-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)`, `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_eulerPhiY_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (x y : ℂ) :
    eulerPhiY
        (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u v) x y =
      ((-1 : ℂ) ^ k * a * (-(N : ℂ)) * (ascPochhammer ℂ k).eval (-t) * y / c₂) *
        discreteAppellF2₂ (a + 1) (-(M : ℂ)) (-(N : ℂ) + 1) c₁ (c₂ + 1)
          (t - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_neg_nat_b a M N c₁ c₂ t k 1 x y
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-- Analytic repaired all-`r` `y`-derivative formula for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_y_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k)).eval (-t) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (a + r) b₁ (b₂ + r) c₁ (c₂ + r) (t - ((r * k : ℕ) : ℂ)) k x y := by
  have hfun : (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) =
      fun v ↦ discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k v x := by
    ext v; exact discreteAppellF2₂_symm _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₂_iteratedDeriv_x_of_summable a b₂ b₁ c₂ c₁ t k r ht (by linarith),
    discreteAppellF2₂_symm]

/-- Analytic all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    y ^ r * iteratedDeriv r (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) y =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k)).eval (-t) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₂ (a + r) b₁ (b₂ + r) c₁ (c₂ + r) (t - ((r * k : ℕ) : ℂ)) k x y := by
  rw [discreteAppellF2₂_iteratedDeriv_y_of_summable a b₁ b₂ c₁ c₂ t k r ht hxy]; ring

/-- Analytic first-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_eulerPhiY_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerPhiY (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u v) x y =
      ((-1 : ℂ) ^ k * a * b₂ * (ascPochhammer ℂ k).eval (-t) * y / c₂) *
        discreteAppellF2₂ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) (t - (k : ℂ)) k x y := by
  have h1 := discreteAppellF2₂_mul_pow_iteratedDeriv_y_of_summable a b₁ b₂ c₁ c₂ t k 1 ht hxy
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-! ### Section 3: Weighted `iteratedDeriv` Branches for `discreteAppellF2₂` -/

/-- Weighted `x`-derivative formula in `b₁` for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₂ (-(L : ℂ)) (b₁ + r) b₂ c₁ c₂ t k x y := by
  refine discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t k r L L hx y
    ?_ ?_
  · intro p hp
    simp only [discreteAppellF2₂Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
  · intro p hp
    simp only [discreteAppellF2₂Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp

/-- Weighted `x`-derivative formula in `b₁` for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (-(M : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u y) x =
      x ^ (-(M : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(M : ℂ)) *
        discreteAppellF2₂ a (-(M : ℂ) + r) (-(N : ℂ)) c₁ c₂ t k x y := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₂Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k 1 1 p = 0 := by
    intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn
  rcases lt_or_ge M r with hMr | hrM
  · have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
        discreteAppellF2₂Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u y p = 0 := by
      intro u p hp
      rcases hp with hm | hn
      · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
      · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn
    rw [discreteAppellF2₂_iteratedDeriv_cpow_sum_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k r M N
      (-(M : ℂ) + (r : ℂ) - 1) (fun m _ ↦ m) hx y (fun _ ↦ y) (fun _ _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) hsupp_u]
    have hlhs0 : (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k 1 y (m, n) *
          iteratedDeriv r (fun u ↦ u ^ (-(M : ℂ) + (r : ℂ) - 1) * u ^ m) x) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [iteratedDeriv_cpow_const_mul_pow_add (-(M : ℂ)) m r hx]
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hcast : -(M : ℂ) + (m : ℂ) = -((M - m : ℕ) : ℂ) := by
        rw [Nat.cast_sub hm_le]; ring
      rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : M - m < r)]; simp
    rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hMr]; simp
  · refine discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k r
      M N hx y hsupp_lhs fun p hp ↦ ?_
    have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    rw [hcast]
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ (by omega : M - r < p.1)
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn

/-- Analytic weighted `x`-derivative formula in `b₁` for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n)
    {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₂ a (b₁ + r) b₂ c₁ c₂ t k x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n)
  have hw := discreteAppellF2₂_coeff_hw a b₁ b₂ c₁ c₂ t k ht
  have hfun : (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) =
      fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2 := by
    ext u; rw [discreteAppellF2₂_eq_tsum_one]
  have hsrhs := summable_discreteAppellF2₂Term a (b₁ + r) b₂ c₁ c₂ t k ht hxy
  rw [hfun, iteratedDeriv_cpow_mul_bivariate_x w hw (b₁ + (r : ℂ) - 1) r hx hxy,
    discreteAppellF2₂_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simpa only [w, discreteAppellF2₂Term_def, one_pow, mul_one] using
    f2₂_pow_b₁_term_match a b₁ b₂ c₁ c₂ t k m n r hx y

/-- Weighted `y`-derivative formula in `b₂` for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₂_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) * discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) y =
      y ^ (b₂ - 1) * (ascPochhammer ℂ r).eval b₂ *
        discreteAppellF2₂ (-(L : ℂ)) b₁ (b₂ + r) c₁ c₂ t k x y := by
  have hfun : (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) =
      fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₂ (-(L : ℂ)) b₂ b₁ c₂ c₁ t k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t k r hy x,
    discreteAppellF2₂_symm]

/-- Weighted `y`-derivative formula in `b₂` for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and
`b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₂_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (-(N : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) y =
      y ^ (-(N : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(N : ℂ)) *
        discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ) + r) c₁ c₂ t k x y := by
  have hfun : (fun v ↦ v ^ (-(N : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) =
      fun v ↦ v ^ (-(N : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₂ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_neg_nat_b a N M c₂ c₁ t k r hy x,
    discreteAppellF2₂_symm]

/-- Analytic weighted `y`-derivative formula in `b₂` for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_b₂_y_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n)
    {x y : ℂ} (hy : y ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) y =
      y ^ (b₂ - 1) * (ascPochhammer ℂ r).eval b₂ *
        discreteAppellF2₂ a b₁ (b₂ + r) c₁ c₂ t k x y := by
  have hfun : (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) =
      fun v ↦ v ^ (b₂ + (r : ℂ) - 1) * discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_b₁_x_of_summable a b₂ b₁ c₂ c₁ t k r ht hy
    (by linarith), discreteAppellF2₂_symm]

/-- Weighted `x`-derivative formula in `a` for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (-(L : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u (u * y)) x =
      x ^ (-(L : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(L : ℂ)) *
        discreteAppellF2₂ (-(L : ℂ) + r) b₁ b₂ c₁ c₂ t k x (x * y) := by
  have hsupp_lhs : ∀ p : ℕ × ℕ, L < p.1 ∨ L < p.2 →
      discreteAppellF2₂Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t k 1 1 p = 0 := by
    intro p hp
    simp only [discreteAppellF2₂Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
  rcases lt_or_ge L r with hLr | hrL
  · have hsupp_u : ∀ u : ℂ, ∀ p : ℕ × ℕ, L < p.1 ∨ L < p.2 →
        discreteAppellF2₂Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u (u * y) p = 0 := by
      intro u p hp
      simp only [discreteAppellF2₂Term_def]
      rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
    rw [discreteAppellF2₂_iteratedDeriv_cpow_sum_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t k r L L
      (-(L : ℂ) + (r : ℂ) - 1) (fun m n ↦ m + n) hx y (fun u ↦ u * y)
      (fun u m n ↦ by rw [Nat.add_sub_cancel_left, mul_comm u y, mul_pow])
      (fun m n ↦ Nat.le_add_right m n) hsupp_u]
    have hlhs0 : (∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
        discreteAppellF2₂Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t k 1 y (m, n) *
          iteratedDeriv r (fun u ↦ u ^ (-(L : ℂ) + (r : ℂ) - 1) * u ^ (m + n)) x) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rcases le_or_gt (m + n) L with hmnL | hLmn
      · rw [iteratedDeriv_cpow_const_mul_pow_add (-(L : ℂ)) (m + n) r hx]
        have hcast : -(L : ℂ) + ((m + n : ℕ) : ℂ) = -((L - (m + n) : ℕ) : ℂ) := by
          rw [Nat.cast_sub hmnL]; ring
        rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - (m + n) < r)]; simp
      · simp only [discreteAppellF2₂Term_def]
        rw [ascPochhammer_neg_natCast_eq_zero_of_lt hLmn]; simp
    rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hLr]; simp
  · refine discreteAppellF2₂_iteratedDeriv_pow_a_x_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t k r L L
      hx y hsupp_lhs fun p hp ↦ ?_
    simp only [discreteAppellF2₂Term_def]
    have hcast : -(L : ℂ) + (r : ℂ) = -((L - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrL]; ring
    rw [hcast, ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L - r < p.1 + p.2)]; simp

/-- Weighted `x`-derivative formula in `a` for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x (x * y) := by
  refine discreteAppellF2₂_iteratedDeriv_pow_a_x_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k r
    M N hx y ?_ ?_
  · intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn
  · intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn

/-- Analytic weighted `x`-derivative formula in `a` for `ℱ₂⁽²⁾` on `‖x‖ + ‖x * y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_x_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n)
    {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖x * y‖ < 1) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ t k x (x * y) := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n)
  have hw := discreteAppellF2₂_coeff_hw a b₁ b₂ c₁ c₂ t k ht
  have hfun : (fun u ↦ u ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u (u * y)) =
      fun u ↦ u ^ (a + (r : ℂ) - 1) * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * (u * y) ^ p.2 := by
    ext u; rw [discreteAppellF2₂_eq_tsum_one]
  have hsrhs := summable_discreteAppellF2₂Term (a + r) b₁ b₂ c₁ c₂ t k ht hxy
  rw [hfun, iteratedDeriv_cpow_mul_bivariate_diag_x w hw (a + (r : ℂ) - 1) r hx hxy,
    discreteAppellF2₂_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simpa only [w, discreteAppellF2₂Term_def, one_pow, mul_one] using
    f2₂_pow_a_term_match a b₁ b₂ c₁ c₂ t k m n r hx y

/-- Weighted `y`-derivative formula in `a` for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (-(L : ℂ) + (r : ℂ) - 1) *
          discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k (x * v) v) y =
      y ^ (-(L : ℂ) - 1) * (ascPochhammer ℂ r).eval (-(L : ℂ)) *
        discreteAppellF2₂ (-(L : ℂ) + r) b₁ b₂ c₁ c₂ t k (x * y) y := by
  have hfun : (fun v ↦ v ^ (-(L : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k (x * v) v) =
      fun v ↦ v ^ (-(L : ℂ) + (r : ℂ) - 1) *
        discreteAppellF2₂ (-(L : ℂ)) b₂ b₁ c₂ c₁ t k v (v * x) := by
    ext v; rw [discreteAppellF2₂_symm, mul_comm x v]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_a_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t k r hy x,
    discreteAppellF2₂_symm, mul_comm y x]

/-- Weighted `y`-derivative formula in `a` for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k (x * y) y := by
  have hfun : (fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k (x * v) v) =
      fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₂ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t k v (v * x) := by
    ext v; rw [discreteAppellF2₂_symm, mul_comm x v]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_a_x_of_neg_nat_b a N M c₂ c₁ t k r hy x,
    discreteAppellF2₂_symm, mul_comm y x]

/-- Analytic weighted `y`-derivative formula in `a` for `ℱ₂⁽²⁾` on `‖x * y‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_a_y_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n)
    {x y : ℂ} (hy : y ∈ Complex.slitPlane) (hxy : ‖x * y‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v ↦ v ^ (a + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ t k (x * y) y := by
  have hfun : (fun v ↦ v ^ (a + (r : ℂ) - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k (x * v) v) =
      fun v ↦ v ^ (a + (r : ℂ) - 1) * discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k v (v * x) := by
    ext v; rw [discreteAppellF2₂_symm, mul_comm x v]
  have hxy' : ‖y‖ + ‖y * x‖ < 1 := by rw [mul_comm y x]; linarith
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_a_x_of_summable a b₂ b₁ c₂ c₁ t k r ht hy hxy',
    discreteAppellF2₂_symm, mul_comm y x]

/-- Weighted `x`-derivative formula in `c₁` for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ (c₁ - r) c₂ t k x y := by
  refine discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t k r L L hc₁
    hx y ?_ ?_
  · intro p hp
    simp only [discreteAppellF2₂Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp
  · intro p hp
    simp only [discreteAppellF2₂Term_def]
    rw [ascPochhammer_neg_natCast_eq_zero_of_lt (by omega : L < p.1 + p.2)]; simp

/-- Weighted `x`-derivative formula in `c₁` for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) *
          discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) (c₁ - r) c₂ t k x y := by
  refine discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k r
    M N hc₁ hx y ?_ ?_
  · intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn
  · intro p hp
    rcases hp with hm | hn
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ hm
    · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ _ _ _ _ _ _ _ _ _ hn

/-- Analytic weighted `x`-derivative formula in `c₁` for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₂ a b₁ b₂ (c₁ - r) c₂ t k x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k 1 1 (m, n)
  have hw := discreteAppellF2₂_coeff_hw a b₁ b₂ c₁ c₂ t k ht
  have hfun : (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k u y) =
      fun u ↦ u ^ (c₁ - 1) * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2 := by
    ext u; rw [discreteAppellF2₂_eq_tsum_one]
  have hsrhs := summable_discreteAppellF2₂Term a b₁ b₂ (c₁ - r) c₂ t k ht hxy
  rw [hfun, iteratedDeriv_cpow_mul_bivariate_x w hw (c₁ - 1) r hx hxy,
    discreteAppellF2₂_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simpa only [w, discreteAppellF2₂Term_def, one_pow, mul_one] using
    f2₂_pow_c₁_term_match a b₁ b₂ c₁ c₂ t k m n r hc₁ hx y

/-- Weighted `y`-derivative formula in `c₂` for `ℱ₂⁽²⁾` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₂_y_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k r : ℕ) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ (c₂ - r) t k x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ (-(L : ℂ)) b₁ b₂ c₁ c₂ t k x v) =
      fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ (-(L : ℂ)) b₂ b₁ c₂ c₁ t k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_neg_nat_a L b₂ b₁ c₂ c₁ t k r hc₂ hy x,
    discreteAppellF2₂_symm]
  ring

/-- Weighted `y`-derivative formula in `c₂` for `ℱ₂⁽²⁾` on `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₂_y_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k r : ℕ) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) *
          discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ (c₂ - r) t k x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x v) =
      fun v ↦ v ^ (c₂ - 1) *
        discreteAppellF2₂ a (-(N : ℂ)) (-(M : ℂ)) c₂ c₁ t k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_neg_nat_b a N M c₂ c₁ t k r hc₂ hy x,
    discreteAppellF2₂_symm]
  ring

/-- Analytic weighted `y`-derivative formula in `c₂` for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₂_iteratedDeriv_pow_c₂_y_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k r : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    {x y : ℂ} (hy : y ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - r) t k x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x v) =
      fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k v x := by
    ext v; rw [discreteAppellF2₂_symm]
  rw [hfun, discreteAppellF2₂_iteratedDeriv_pow_c₁_x_of_summable a b₂ b₁ c₂ c₁ t k r ht hc₂ hy
    (by linarith), discreteAppellF2₂_symm]
  ring

end Papers.arxiv_2401_06501

end
