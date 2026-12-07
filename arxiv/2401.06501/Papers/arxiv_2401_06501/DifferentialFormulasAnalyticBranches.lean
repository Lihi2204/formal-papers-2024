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

import Mathlib.Data.Nat.Factorial.BigOperators
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Analytic Difference-Differential Branches for `ℱ₂⁽¹⁾`

Extension of `DifferentialFormulas.lean` covering the zero-step (`kᵢ = 0`) and convergent
analytic branches on `‖x‖ + ‖y‖ < 1` (and diagonal domains `‖x‖ + ‖x * y‖ < 1`,
`‖x * y‖ + ‖y‖ < 1`) for the forward-difference, repaired all-order derivative, first-order
Euler-operator, and weighted `r`-th derivative formulas for `discreteAppellF2₁` in Section 3
(`main.tex` lines 308–338), proved under standard Lean axioms.

## Main declarations

- **Analytic forward-difference branches**:
  `discreteAppellF2₁_fwdDiff_t₁_iter_of_summable`,
  `discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b₁_summable`,
  `discreteAppellF2₁_fwdDiff_t₂_iter_of_summable`,
  `discreteAppellF2₁_fwdDiff_t₂_iter_of_neg_nat_b₂_summable`.
- **Analytic derivative and Euler-operator branches** (`x^r (∂/∂x)^r` / `y^r (∂/∂y)^r`):
  `discreteAppellF2₁_iteratedDeriv_x_of_summable`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_summable`,
  `discreteAppellF2₁_eulerThetaX_of_summable`,
  `discreteAppellF2₁_iteratedDeriv_y_of_summable`,
  `discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_summable`,
  `discreteAppellF2₁_eulerPhiY_of_summable`.
- **Analytic weighted `iteratedDeriv` branches**:
  `discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_summable`,
  `discreteAppellF2₁_iteratedDeriv_pow_b₂_y_of_summable`,
  `discreteAppellF2₁_iteratedDeriv_pow_a_x_of_summable`,
  `discreteAppellF2₁_iteratedDeriv_pow_a_y_of_summable`,
  `discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_summable`,
  `discreteAppellF2₁_iteratedDeriv_pow_c₂_y_of_summable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators Topology
open Complex Polynomial

/-! ### Section 1: Internal Pochhammer, Power, and Summability Helpers -/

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

private lemma summable_discreteAppellF2₁Term_of_neg_nat_b₁ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) := by
  have h0 := summable_norm_discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ 0 t₂ 0 k₂
    (Or.inl rfl) ht₂ hxy
  let B : ℝ := ∑ m ∈ Finset.range (M + 1), ‖(ascPochhammer ℂ (m * k₁)).eval (-t₁)‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ⟨m, n⟩ ↦ ?_) (h0.mul_left B)).of_norm
  rcases le_or_gt m M with hm | hm
  · have hle : ‖(-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)‖ ≤ B := by
      have hsign : ‖(-1 : ℂ) ^ (m * k₁)‖ = 1 := by simp
      rw [norm_mul, hsign, one_mul]
      exact Finset.single_le_sum (f := fun j : ℕ ↦ ‖(ascPochhammer ℂ (j * k₁)).eval (-t₁)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hfac : discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) =
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
          discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ 0 t₂ 0 k₂ x y (m, n) := by
      simp [discreteAppellF2₁Term_def]; ring
    rw [hfac, norm_mul]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · rw [discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y hm, norm_zero]
    exact mul_nonneg hB (norm_nonneg _)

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

/-! ### Section 2: Analytic Forward-Difference Branches for `discreteAppellF2₁` -/

private lemma discreteAppellF2₁_fwdDiff_t₁_step_of_summable (a b₁ b₂ c₁ c₂ : ℂ) (t₁ : ℕ)
    (t₂ : ℂ) (k₂ : ℕ) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    fwdDiff (1 : ℂ) (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) (t₁ : ℂ) =
      (a * b₁ * x / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ : ℂ) t₂ 1 k₂ x y := by
  have hs0 : Summable (discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) t₂ 1 k₂ x y) :=
    summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) t₂ 1 k₂ (Or.inr ⟨t₁, rfl⟩) ht₂ hxy
  have hs1 : Summable (discreteAppellF2₁Term a b₁ b₂ c₁ c₂ ((t₁ : ℂ) + 1) t₂ 1 k₂ x y) := by
    rw [← Nat.cast_add_one]
    exact summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ ((t₁ + 1 : ℕ) : ℂ) t₂ 1 k₂
      (Or.inr ⟨t₁ + 1, rfl⟩) ht₂ hxy
  have hsrhs : Summable
      (discreteAppellF2₁Term (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ : ℂ) t₂ 1 k₂ x y) :=
    summable_discreteAppellF2₁Term (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ : ℂ) t₂ 1 k₂
      (Or.inr ⟨t₁, rfl⟩) ht₂ hxy
  rw [fwdDiff, discreteAppellF2₁_def, discreteAppellF2₁_def, ← hs1.tsum_sub hs0]
  have h0 : ∀ m n : ℕ, m < 1 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ ((t₁ : ℂ) + 1) t₂ 1 k₂ x y (m, n) -
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) t₂ 1 k₂ x y (m, n) = 0 := by
    intro m n hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [discreteAppellF2₁Term_def]
  rw [tsum_prod_shift_fst 1 h0, discreteAppellF2₁_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  have hf := DiscreteDiff.fwdDiff_neg_one_pow_ascPochhammer m (t₁ : ℂ)
  have hm1n : m + 1 + n = (m + n) + 1 := by omega
  have hdiff : discreteAppellF2₁Term a b₁ b₂ c₁ c₂ ((t₁ : ℂ) + 1) t₂ 1 k₂ x y (m + 1, n) -
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) t₂ 1 k₂ x y (m + 1, n) =
      (((ascPochhammer ℂ (m + n + 1)).eval a * (ascPochhammer ℂ (m + 1)).eval b₁ *
          (ascPochhammer ℂ n).eval b₂ *
          ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ (m + 1)).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          ((m + 1).factorial : ℂ) * (n.factorial : ℂ)) * x ^ (m + 1) * y ^ n) *
        (fwdDiff (1 : ℂ) (fun u₁ ↦ (-1 : ℂ) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (-u₁))
          (t₁ : ℂ)) := by
    simp only [discreteAppellF2₁Term_def, hm1n, mul_one, fwdDiff]; ring
  rw [hdiff, hf]
  simp only [discreteAppellF2₁Term_def, ascPochhammer_eval_succ_left, Nat.factorial_succ,
    pow_succ, mul_one]
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  set R := (ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval (b₁ + 1) *
    (ascPochhammer ℂ n).eval b₂ *
    ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-(t₁ : ℂ))) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))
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

/-- Analytic iterated forward-difference formula in `t₁` for `ℱ₂⁽¹⁾` when `t₁ : ℕ` on
`‖x‖ + ‖y‖ < 1` under `ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`. -/
theorem discreteAppellF2₁_fwdDiff_t₁_iter_of_summable (a b₁ b₂ c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ)
    (k₂ r : ℕ) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) (t₁ : ℂ) =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (t₁ : ℂ) t₂ 1 k₂ x y := by
  induction r generalizing a b₁ c₁ t₁ with
  | zero => simp
  | succ r ih =>
    have hloc (n₀ : ℕ) :
        (fwdDiff (1 : ℂ))^[r]
            (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) (n₀ : ℂ) =
          ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
              (ascPochhammer ℂ r).eval c₁) *
            discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ (n₀ : ℂ) t₂ 1 k₂ x y :=
      ih a b₁ c₁ n₀
    rw [Function.iterate_succ_apply']
    have hfwd :
        fwdDiff (1 : ℂ) ((fwdDiff (1 : ℂ))^[r]
            (fun u₁ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ t₂ 1 k₂ x y)) (t₁ : ℂ) =
          ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ * x ^ r /
              (ascPochhammer ℂ r).eval c₁) *
            fwdDiff (1 : ℂ) (fun u₁ ↦
              discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂ u₁ t₂ 1 k₂ x y) (t₁ : ℂ) := by
      simp only [fwdDiff, hloc t₁]
      rw [← Nat.cast_add_one, hloc (t₁ + 1), mul_sub]
    rw [hfwd, discreteAppellF2₁_fwdDiff_t₁_step_of_summable (a + r) (b₁ + r) b₂ (c₁ + r) c₂
      t₁ t₂ k₂ ht₂ hxy, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, pow_succ,
      show a + ((r + 1 : ℕ) : ℂ) = a + (r : ℂ) + 1 by push_cast; ring,
      show b₁ + ((r + 1 : ℕ) : ℂ) = b₁ + (r : ℂ) + 1 by push_cast; ring,
      show c₁ + ((r + 1 : ℕ) : ℂ) = c₁ + (r : ℂ) + 1 by push_cast; ring]
    set pa := (ascPochhammer ℂ r).eval a
    set pb₁ := (ascPochhammer ℂ r).eval b₁
    set pc₁ := (ascPochhammer ℂ r).eval c₁
    set F := discreteAppellF2₁ (a + (r : ℂ) + 1) (b₁ + (r : ℂ) + 1) b₂ (c₁ + (r : ℂ) + 1) c₂
      (t₁ : ℂ) t₂ 1 k₂ x y
    calc
      _ = (pa * pb₁ * x ^ r / pc₁) *
          (((a + (r : ℂ)) * (b₁ + (r : ℂ)) * x) / (c₁ + (r : ℂ))) * F := by ring
      _ = ((pa * (a + (r : ℂ))) * (pb₁ * (b₁ + (r : ℂ))) * (x ^ r * x) /
          (pc₁ * (c₁ + (r : ℂ)))) * F := by rw [div_mul_div_comm]; ring
      _ = _ := by rfl

/-- Analytic iterated forward-difference formula in `t₁` for `ℱ₂⁽¹⁾` when `b₁ = -(M : ℂ)` on
`‖x‖ + ‖y‖ < 1` under `ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂` (arbitrary complex `t₁`). -/
theorem discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b₁_summable (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ t₂ : ℂ) (k₂ r : ℕ) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₁ ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) t₁ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval (-(M : ℂ)) * x ^ r /
          (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  let coeff : ℕ → ℕ → ℂ := fun m n ↦
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
        (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hfun : (fun u₁ ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ u₁ t₂ 1 k₂ x y) =
      fun u₁ ↦ ∑ m ∈ Finset.range (M + 1),
        ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) * (∑' n : ℕ, coeff m n) := by
    ext u₁
    have hs := summable_discreteAppellF2₁Term_of_neg_nat_b₁ a M b₂ c₁ c₂ u₁ t₂ 1 k₂ ht₂ hxy
    rw [discreteAppellF2₁_def,
      hs.tsum_prod' (fun m ↦ hs.comp_injective fun i j h ↦ by simpa using h)]
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcol : Summable (fun n : ℕ ↦ coeff m n) := by
        have h0 := summable_discreteAppellF2₁Term_of_neg_nat_b₁ a M b₂ c₁ c₂ 0 t₂ 0 k₂
          ht₂ hxy
        have hcol1 := h0.comp_injective (i := fun n ↦ (m, n)) fun i j h ↦ by simpa using h
        refine hcol1.congr fun n ↦ ?_
        simp [coeff, discreteAppellF2₁Term_def]
      rw [← hcol.tsum_mul_left]
      exact tsum_congr fun n ↦ by simp [coeff, discreteAppellF2₁Term_def]; ring
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have hz : (fun n ↦ discreteAppellF2₁Term a (-(M : ℂ)) b₂ c₁ c₂ u₁ t₂ 1 k₂ x y (m, n)) =
          fun _ ↦ 0 :=
        funext fun n ↦ discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M b₂ c₁ c₂ u₁ t₂ 1 k₂ x y hm
      rw [hz, tsum_zero]
  rw [hfun, fwdDiff_iter_sum]
  have hterm : ∀ m : ℕ,
      (fwdDiff (1 : ℂ))^[r]
          (fun u₁ ↦ ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) * (∑' n : ℕ, coeff m n)) t₁ =
        (if r ≤ m then
            (m.descFactorial r : ℂ) * (-1 : ℂ) ^ (m - r) *
              (ascPochhammer ℂ (m - r)).eval (-t₁)
          else 0) * (∑' n : ℕ, coeff m n) := by
    intro m
    have hmul : (fun u₁ ↦ ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) *
          (∑' n : ℕ, coeff m n)) =
        fun u₁ ↦ (∑' n : ℕ, coeff m n) * ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-u₁)) := by
      ext u₁; ring
    rw [hmul, fwdDiff_iter_const_mul, fwdDiff_iter_neg_one_pow_ascPochhammer, mul_comm]
  simp_rw [hterm]
  rcases lt_or_ge M r with hMr | hrM
  · have hlhs0 : (∑ m ∈ Finset.range (M + 1),
        (if r ≤ m then
            (m.descFactorial r : ℂ) * (-1 : ℂ) ^ (m - r) *
              (ascPochhammer ℂ (m - r)).eval (-t₁)
          else 0) * (∑' n : ℕ, coeff m n)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm' : ¬(r ≤ m) := by have := Finset.mem_range.mp hm; omega
      simp [hm']
    rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hMr]; simp
  · have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrM]; ring
    have hsrhs : Summable
        (discreteAppellF2₁Term (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y) := by
      rw [hcast]
      exact summable_discreteAppellF2₁Term_of_neg_nat_b₁ (a + r) (M - r) b₂ (c₁ + r) c₂
        t₁ t₂ 1 k₂ ht₂ hxy
    rw [discreteAppellF2₁_def,
      hsrhs.tsum_prod' (fun m ↦ hsrhs.comp_injective fun i j h ↦ by simpa using h)]
    rw [tsum_eq_sum (s := Finset.range (M - r + 1))]
    · rw [Finset.mul_sum]
      have hsplit_sum : ∀ f : ℕ → ℂ,
          (∑ m ∈ Finset.range (M + 1), f m) =
            (∑ m ∈ Finset.range r, f m) + ∑ m ∈ Finset.range (M - r + 1), f (m + r) := by
        intro f
        rw [show M + 1 = r + (M - r + 1) by omega, Finset.sum_range_add]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m r])
      rw [hsplit_sum]
      have hhead0 : (∑ m ∈ Finset.range r,
          (if r ≤ m then
              (m.descFactorial r : ℂ) * (-1 : ℂ) ^ (m - r) *
                (ascPochhammer ℂ (m - r)).eval (-t₁)
            else 0) * (∑' n : ℕ, coeff m n)) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm' : ¬(r ≤ m) := by have := Finset.mem_range.mp hm; omega
        simp [hm']
      rw [hhead0, zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hrm : r ≤ m + r := Nat.le_add_left r m
      simp only [hrm, ↓reduceIte, Nat.add_sub_cancel]
      have hcol_lhs : Summable (fun n : ℕ ↦ coeff (m + r) n) := by
        have h0 := summable_discreteAppellF2₁Term_of_neg_nat_b₁ a M b₂ c₁ c₂ 0 t₂ 0 k₂
          ht₂ hxy
        have hcol1 := h0.comp_injective (i := fun n ↦ (m + r, n)) fun i j h ↦ by simpa using h
        refine hcol1.congr fun n ↦ ?_
        simp [coeff, discreteAppellF2₁Term_def]
      have hcol_rhs : Summable (fun n : ℕ ↦
          discreteAppellF2₁Term (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂ t₁ t₂ 1 k₂ x y (m, n)) :=
        hsrhs.comp_injective (i := fun n ↦ (m, n)) fun i j h ↦ by simpa using h
      rw [← hcol_lhs.tsum_mul_left, ← hcol_rhs.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have ha : (ascPochhammer ℂ (m + r + n)).eval a =
          (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r) := by
        rw [show m + r + n = r + (m + n) by omega, ascPochhammer_eval_add_nat]
      have hb₁ : (ascPochhammer ℂ (m + r)).eval (-(M : ℂ)) =
          (ascPochhammer ℂ r).eval (-(M : ℂ)) *
            (ascPochhammer ℂ m).eval (-(M : ℂ) + r) := by
        rw [add_comm m r, ascPochhammer_eval_add_nat]
      have hc₁ : (ascPochhammer ℂ (m + r)).eval c₁ =
          (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r) := by
        rw [add_comm m r, ascPochhammer_eval_add_nat]
      dsimp only [coeff]
      simp only [discreteAppellF2₁Term_def, mul_one, pow_add]
      rw [ha, hb₁, hc₁]
      set pa := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r)
      set pb₁ := (ascPochhammer ℂ r).eval (-(M : ℂ)) * (ascPochhammer ℂ m).eval (-(M : ℂ) + r)
      set pb₂ := (ascPochhammer ℂ n).eval b₂
      set pt₁ := (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-t₁)
      set pt₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)
      set pc₁ := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r)
      set pc₂ := (ascPochhammer ℂ n).eval c₂
      calc
        _ = ((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ) *
            (pa * pb₁ * pb₂ * pt₁ * pt₂ / (pc₁ * pc₂ * (n.factorial : ℂ))) *
            (x ^ m * x ^ r) * y ^ n := by dsimp [pa, pb₁, pb₂, pt₁, pt₂, pc₁, pc₂]; ring
        _ = (1 / (m.factorial : ℂ)) *
            (pa * pb₁ * pb₂ * pt₁ * pt₂ / (pc₁ * pc₂ * (n.factorial : ℂ))) *
            (x ^ m * x ^ r) * y ^ n := by rw [desc_div_factorial]
        _ = _ := by dsimp [pa, pb₁, pb₂, pt₁, pt₂, pc₁, pc₂]; ring
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have hz : (fun n ↦ discreteAppellF2₁Term (a + r) (-(M : ℂ) + r) b₂ (c₁ + r) c₂
          t₁ t₂ 1 k₂ x y (m, n)) = fun _ ↦ 0 := funext fun n ↦ by
        rw [hcast]
        exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hm
      rw [hz, tsum_zero]

/-- Analytic iterated forward-difference formula in `t₂` for `ℱ₂⁽¹⁾` when `t₂ : ℕ` on
`‖x‖ + ‖y‖ < 1` under `ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁`. -/
theorem discreteAppellF2₁_fwdDiff_t₂_iter_of_summable (a b₁ b₂ c₁ c₂ t₁ : ℂ) (t₂ k₁ r : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ u₂ k₁ 1 x y) (t₂ : ℂ) =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ * y ^ r /
          (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (b₂ + r) c₁ (c₂ + r) t₁ (t₂ : ℂ) k₁ 1 x y := by
  have hfun : (fun u₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ u₂ k₁ 1 x y) =
      fun u₂ ↦ discreteAppellF2₁ a b₂ b₁ c₂ c₁ u₂ t₁ 1 k₁ y x := by
    ext u₂; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_fwdDiff_t₁_iter_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ k₁ r ht₁
    (by linarith), discreteAppellF2₁_symm]

/-- Analytic iterated forward-difference formula in `t₂` for `ℱ₂⁽¹⁾` when `b₂ = -(N : ℂ)` on
`‖x‖ + ‖y‖ < 1` under `ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁` (arbitrary complex `t₂`). -/
theorem discreteAppellF2₁_fwdDiff_t₂_iter_of_neg_nat_b₂_summable (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (fwdDiff (1 : ℂ))^[r]
        (fun u₂ ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ t₁ u₂ k₁ 1 x y) t₂ =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval (-(N : ℂ)) * y ^ r /
          (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (-(N : ℂ) + r) c₁ (c₂ + r) t₁ t₂ k₁ 1 x y := by
  have hfun : (fun u₂ ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ t₁ u₂ k₁ 1 x y) =
      fun u₂ ↦ discreteAppellF2₁ a (-(N : ℂ)) b₁ c₂ c₁ u₂ t₁ 1 k₁ y x := by
    ext u₂; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_fwdDiff_t₁_iter_of_neg_nat_b₁_summable a N b₁ c₂ c₁ t₂ t₁ k₁ r ht₁
    (by linarith), discreteAppellF2₁_symm]

/-! ### Section 3: Analytic Derivative and Euler-Operator Branches for `discreteAppellF2₁` -/

/-- Analytic repaired all-`r` `x`-derivative formula for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1` under
`ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁` and `ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`. -/
theorem discreteAppellF2₁_iteratedDeriv_x_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)
  have hw := discreteAppellF2₁_coeff_hw a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
  have hfun : (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) =
      fun u ↦ ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2 := by
    ext u; exact discreteAppellF2₁_eq_tsum_one a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y
  rw [hfun, iteratedDeriv_bivariate_x w hw r hxy]
  have hfinish : ∀ ht₁' : k₁ = 0 ∨ ∃ n₁' : ℕ, t₁ - ((r * k₁ : ℕ) : ℂ) = n₁',
      (∑' p : ℕ × ℕ, (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) =
        ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
            (ascPochhammer ℂ (r * k₁)).eval (-t₁) / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
            (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
    intro ht₁'
    have hsrhs := summable_discreteAppellF2₁Term (a + r) (b₁ + r) b₂ (c₁ + r) c₂
      (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ ht₁' ht₂ hxy
    have h0 : ∀ m n : ℕ, m < r →
        (m.descFactorial r : ℂ) * w m n * x ^ (m - r) * y ^ n = 0 := by
      intro m n hm; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm]; simp
    rw [tsum_prod_shift_fst r h0, discreteAppellF2₁_def, ← hsrhs.tsum_mul_left]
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
    have ht : (-1 : ℂ) ^ ((m + r) * k₁) * (ascPochhammer ℂ ((m + r) * k₁)).eval (-t₁) =
        (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-t₁) *
          ((-1 : ℂ) ^ (m * k₁) *
            (ascPochhammer ℂ (m * k₁)).eval (-(t₁ - ((r * k₁ : ℕ) : ℂ)))) := by
      rw [add_mul]
      exact (fallFact_shift_neg m k₁ (r * k₁) t₁).symm
    dsimp only [w]
    simp only [discreteAppellF2₁Term_def, one_pow, mul_one]
    rw [hm_sub, ha, hb₁, hc₁, ht]
    set pa := (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m + n)).eval (a + r)
    set pb₁ := (ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ m).eval (b₁ + r)
    set pb₂ := (ascPochhammer ℂ n).eval b₂
    set pt₁ := (-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-t₁) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ - ((r * k₁ : ℕ) : ℂ))))
    set pt₂ := (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)
    set pc₁ := (ascPochhammer ℂ r).eval c₁ * (ascPochhammer ℂ m).eval (c₁ + r)
    set pc₂ := (ascPochhammer ℂ n).eval c₂
    calc
      _ = ((m + r).descFactorial r : ℂ) / ((m + r).factorial : ℂ) *
          (pa * pb₁ * pb₂ * pt₁ * pt₂ / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            dsimp [pa, pb₁, pb₂, pt₁, pt₂, pc₁, pc₂]; ring
      _ = (1 / (m.factorial : ℂ)) *
          (pa * pb₁ * pb₂ * pt₁ * pt₂ / (pc₁ * pc₂ * (n.factorial : ℂ))) * x ^ m * y ^ n := by
            rw [desc_div_factorial]
      _ = _ := by dsimp [pa, pb₁, pb₂, pt₁, pt₂, pc₁, pc₂]; ring
  rcases eq_or_ne k₁ 0 with rfl | hk₁0
  · exact hfinish (Or.inl rfl)
  · rcases ht₁ with rfl | ⟨n₁, rfl⟩
    · exact absurd rfl hk₁0
    · have hk₁ : 1 ≤ k₁ := Nat.one_le_iff_ne_zero.mpr hk₁0
      rcases lt_or_ge n₁ (r * k₁) with hlt | hle
      · have hlhs0 : (∑' p : ℕ × ℕ,
            (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) = 0 := by
          have hz : (fun p : ℕ × ℕ ↦
              (p.1.descFactorial r : ℂ) * w p.1 p.2 * x ^ (p.1 - r) * y ^ p.2) = fun _ ↦ 0 := by
            ext ⟨m, n⟩
            rcases lt_or_ge m r with hmr | hrm
            · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]; simp
            · have hm_lt : n₁ < m * k₁ := lt_of_lt_of_le hlt (Nat.mul_le_mul_right k₁ hrm)
              simp only [w, discreteAppellF2₁Term_def]
              rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁ hm_lt]; simp
          rw [hz, tsum_zero]
        rw [hlhs0, ascPochhammer_neg_natCast_eq_zero_of_lt hlt]; simp
      · exact hfinish (Or.inr ⟨n₁ - r * k₁, by rw [Nat.cast_sub hle]⟩)

/-- Analytic all-`r` formula in `x` (`x^r (∂/∂x)^r`) for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₁ *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁) * x ^ r / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF2₁ (a + r) (b₁ + r) b₂ (c₁ + r) c₂
          (t₁ - ((r * k₁ : ℕ) : ℂ)) t₂ k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_x_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r ht₁ ht₂ hxy]
  ring

/-- Analytic first-order Euler operator `θ = x ∂/∂x` on `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_eulerThetaX_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerThetaX (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₁ * a * b₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - (k₁ : ℂ)) t₂ k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_x_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1
    ht₁ ht₂ hxy
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerThetaX_def] using h1

/-- Analytic repaired all-`r` `y`-derivative formula for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_y_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r (fun v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (b₂ + r) c₁ (c₂ + r)
          t₁ (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; exact discreteAppellF2₁_symm _ _ _ _ _ _ _ _ _ _ _
  rw [hfun, discreteAppellF2₁_iteratedDeriv_x_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r ht₂ ht₁
    (by linarith), discreteAppellF2₁_symm]

/-- Analytic all-`r` formula in `y` (`y^r (∂/∂y)^r`) for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b₂ *
          (ascPochhammer ℂ (r * k₂)).eval (-t₂) * y ^ r / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF2₁ (a + r) b₁ (b₂ + r) c₁ (c₂ + r)
          t₁ (t₂ - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteAppellF2₁_iteratedDeriv_y_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r ht₁ ht₂ hxy]
  ring

/-- Analytic first-order Euler operator `φ = y ∂/∂y` on `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_eulerPhiY_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerPhiY (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      ((-1 : ℂ) ^ k₂ * a * b₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y / c₂) *
        discreteAppellF2₁ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) t₁ (t₂ - (k₂ : ℂ)) k₁ k₂ x y := by
  have h1 := discreteAppellF2₁_mul_pow_iteratedDeriv_y_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1
    ht₁ ht₂ hxy
  rw [pow_one, iteratedDeriv_one] at h1
  simpa [eulerPhiY_def] using h1

/-! ### Section 4: Analytic Weighted `iteratedDeriv` Branches for `discreteAppellF2₁` -/

/-- Analytic weighted `x`-derivative formula in `b₁` for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      x ^ (b₁ - 1) * (ascPochhammer ℂ r).eval b₁ *
        discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)
  have hw := discreteAppellF2₁_coeff_hw a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
  have hfun : (fun u ↦ u ^ (b₁ + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) =
      fun u ↦ u ^ (b₁ + (r : ℂ) - 1) * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2 := by
    ext u; rw [discreteAppellF2₁_eq_tsum_one]
  have hsrhs := summable_discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [hfun, iteratedDeriv_cpow_mul_bivariate_x w hw (b₁ + (r : ℂ) - 1) r hx hxy,
    discreteAppellF2₁_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [iteratedDeriv_cpow_const_mul_pow_add b₁ m r hx]
  dsimp only [w]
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

/-- Analytic weighted `y`-derivative formula in `b₂` for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_b₂_y_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hy : y ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      y ^ (b₂ - 1) * (ascPochhammer ℂ r).eval b₂ *
        discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_b₁_x_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r
    ht₂ ht₁ hy (by linarith), discreteAppellF2₁_symm]

/-- Analytic weighted `x`-derivative formula in `a` for `ℱ₂⁽¹⁾` on `‖x‖ + ‖x * y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_x_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖x * y‖ < 1) :
    iteratedDeriv r
        (fun u ↦ u ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)
  have hw := discreteAppellF2₁_coeff_hw a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
  have hfun : (fun u ↦ u ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) =
      fun u ↦ u ^ (a + (r : ℂ) - 1) * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * (u * y) ^ p.2 := by
    ext u; rw [discreteAppellF2₁_eq_tsum_one]
  have hsrhs := summable_discreteAppellF2₁Term (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [hfun, iteratedDeriv_cpow_mul_bivariate_diag_x w hw (a + (r : ℂ) - 1) r hx hxy,
    discreteAppellF2₁_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [iteratedDeriv_cpow_const_mul_pow_add a (m + n) r hx]
  dsimp only [w]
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

/-- Analytic weighted `y`-derivative formula in `a` for `ℱ₂⁽¹⁾` on `‖x * y‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_a_y_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hy : y ∈ Complex.slitPlane) (hxy : ‖x * y‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v ↦ v ^ (a + (r : ℂ) - 1) *
          discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x * y) y := by
  have hfun : (fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) =
      fun v ↦ v ^ (a + (r : ℂ) - 1) *
        discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v (v * x) := by
    ext v; rw [discreteAppellF2₁_symm, mul_comm x v]
  have hxy' : ‖y‖ + ‖y * x‖ < 1 := by rw [mul_comm y x]; linarith
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_a_x_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r
    ht₂ ht₁ hy hxy', discreteAppellF2₁_symm, mul_comm y x]

/-- Analytic weighted `x`-derivative formula in `c₁` for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - (r : ℂ) + (m : ℂ) ≠ 0)
    {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - (r : ℂ) - 1) *
        discreteAppellF2₁ a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y := by
  let w : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)
  have hw := discreteAppellF2₁_coeff_hw a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
  have hfun : (fun u ↦ u ^ (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u y) =
      fun u ↦ u ^ (c₁ - 1) * ∑' p : ℕ × ℕ, w p.1 p.2 * u ^ p.1 * y ^ p.2 := by
    ext u; rw [discreteAppellF2₁_eq_tsum_one]
  have hsrhs := summable_discreteAppellF2₁Term a b₁ b₂ (c₁ - r) c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [hfun, iteratedDeriv_cpow_mul_bivariate_x w hw (c₁ - 1) r hx hxy,
    discreteAppellF2₁_def, ← hsrhs.tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [iteratedDeriv_cpow_sub_one_mul_pow c₁ m r hx]
  dsimp only [w]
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

/-- Analytic weighted `y`-derivative formula in `c₂` for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1`. -/
theorem discreteAppellF2₁_iteratedDeriv_pow_c₂_y_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    {x y : ℂ} (hy : y ∈ Complex.slitPlane) (hxy : ‖x‖ + ‖y‖ < 1) :
    iteratedDeriv r
        (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      (-1 : ℂ) ^ r * y ^ (c₂ - (r : ℂ) - 1) * (ascPochhammer ℂ r).eval (1 - c₂) *
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - r) t₁ t₂ k₁ k₂ x y := by
  have hfun : (fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x v) =
      fun v ↦ v ^ (c₂ - 1) * discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ v x := by
    ext v; rw [discreteAppellF2₁_symm]
  rw [hfun, discreteAppellF2₁_iteratedDeriv_pow_c₁_x_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ r
    ht₂ ht₁ hc₂ hy (by linarith), discreteAppellF2₁_symm]
  ring

end Papers.arxiv_2401_06501

end
