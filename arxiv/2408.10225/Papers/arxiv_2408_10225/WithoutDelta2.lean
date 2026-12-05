module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abderrahman Baza, Mohamed Rossafi, "On the stability of radical functional equation in modular
space", arXiv:2408.10225 (v1), https://arxiv.org/abs/2408.10225v1. Original paper copyright (c)
2024 Abderrahman Baza, Mohamed Rossafi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ModularSpace.Basic
public import Papers.arxiv_2408_10225.RadicalEquation

/-!
# Stability of the Radical Functional Equation without $\Delta_2$-Condition

This module proves the generalized Hyers–Ulam stability of the radical functional equation
$$\phi(x) + \phi(y) + \phi(z) = q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)$$
in convex $\rho$-complete modular spaces satisfying the Fatou property without assuming any
$\Delta_2$-growth condition, together with a finite real-valued specialization via
`FunctionModular.ofRealFun` and a sharpness counterexample showing that the oddness hypothesis on
$\phi$ cannot be omitted.

## Main declarations

* `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2`: existence and uniqueness
  of an approximating $(s, q)$-radical mapping in a convex $\rho$-complete modular space with the
  Fatou property (and zero $\Delta_2$ assumption).
* `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2_sub`: simplified form of
  the stability estimate using $\phi(0) = 0$.
* `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2_ofRealFun`: specialization
  to finite nonnegative real-valued convex modulars constructed via `FunctionModular.ofRealFun`.
* `RadicalFunctionalEquation.nonOddCounterexamplePhi`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha`: positive-homogeneous non-odd map
  $x \mapsto \sqrt{x}$ ($x \ge 0$), $-2^{5/6}\sqrt{-x}$ ($x < 0$) and its exact cubic radical
  defect gauge.
* `RadicalFunctionalEquation.nonOddCounterexamplePhi_not_odd`,
  `RadicalFunctionalEquation.nonOddCounterexamplePhi_pos_mul`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha_pos_mul`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha_dyadic`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha_dyadic_contraction`,
  `RadicalFunctionalEquation.nonOddCounterexample_contraction_mem_Ioo`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha_dyadic_eq_zero_of_nonneg`: non-oddness,
  homogeneity of degree $1/2$, dyadic contraction scaling, and vanishing on $(x, x, -2^{1/3} x)$
  for $x \ge 0$.
* `RadicalFunctionalEquation.nonOddCounterexamplePhiSpace`,
  `RadicalFunctionalEquation.nonOddCounterexamplePhi_approx_normModular`,
  `RadicalFunctionalEquation.nonOddCounterexamplePhiSpace_approx_normModular`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha_lim`,
  `RadicalFunctionalEquation.nonOddCounterexampleAlpha_sum`: verification of all hypotheses except
  oddness on $(\mathbb{R}, \mathrm{normModular})$ with $s = 3$ and $q = 1$.
* `RadicalFunctionalEquation.not_exists_radicalMapping_eq_nonOddCounterexamplePhi_nonneg`,
  `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd`,
  `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd_modular`,
  `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd_const_mul`,
  `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd_contraction`: impossibility of
  an approximating $(3, 1)$-radical mapping without the oddness assumption.

## Source correspondence

* Section 3 (, , , , lines 264–398)
  of `arXiv:2408.10225v1` ↔ `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2`,
  `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2_sub`.

## Formalization Notes

* In Section 3 of `arXiv:2408.10225v1`, oddness of $\phi$
  ($\phi(-x) = -\phi(x)$) is omitted from the theorem statement. Without oddness, substituting
  $(x, x, -2^{1/s} x)$ yields $2\phi(x) + \phi(-2^{1/s} x) - q\phi(0)$ rather than
  $2\phi(x) - \phi(2^{1/s} x) - q\phi(0)$, and shifting $\hat{\phi}(x) = \phi(x) - q\phi(0)$
  produces an error in $2q\phi(0)$ (while lines 358, 372, and 380 contain sign errors outside
  $\rho$). Moreover, `nonOddCounterexamplePhi` / `nonOddCounterexampleAlpha` satisfies all
  remaining hypotheses on $(\mathbb{R}, |\cdot|)$ with $s = 3$ and $q = 1$ (including $\Delta_2$),
  yet admits no $(3, 1)$-radical mapping satisfying the stability estimate
  (`not_exists_radicalMapping_without_odd_modular`).
* Under oddness of $\phi$, $\phi(0) = 0$, so $\phi(x) - q\phi(0) - A(x) = \phi(x) - A(x)$.
* In , the target mapping $A$ is misprinted as $\rho$ on line 276, and
  `\eqref{Eq-7}` (line 279) omits $x$ from the second argument and both $-1$ and $x$ from the third
  argument of $\alpha$ (contrast `\eqref{Eq-6}` and lines 298, 307, 319, 394).
* The formalization makes explicit the hypotheses $q \neq 0$, $|q| \leq 1$, $\mathrm{Odd}\ s$,
  $\alpha \geq 0$, convexity, $\rho$-completeness, and the Fatou property of $\rho$.
* In the uniqueness proof (line 395), reindexing $k = n + j$ shows that the error bound is the
  $n$-tail $\frac{1}{2}\sum_{k=n}^{\infty} 2^{-k} \alpha(2^{k/s}x, 2^{k/s}x, -2^{(k+1)/s}x)$,
  which tends to $0$ as $n \to \infty$ by convergence of `\eqref{Eq-6}`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace RadicalFunctionalEquation

section WithoutDelta2Helpers

private lemma sum_inv_two_pow_succ_le_one (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / (2 : ℝ) ^ (j + 1)) ≤ 1 := by
  have h_eq : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / (2 : ℝ) ^ (j + 1)) = 1 - 1 / (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hpos : 0 ≤ 1 / (2 : ℝ) ^ n := by positivity
  linarith [h_eq n]

private lemma norm_one_div_two_pow_le_one (n : ℕ) : ‖(1 / (2 : ℝ) ^ n : ℝ)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)

private lemma two_rpow_step (s j : ℕ) (x : ℝ) :
    (2 : ℝ) ^ ((s : ℝ)⁻¹) * ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) =
      (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x := by
  have hexp : (s : ℝ)⁻¹ + (j : ℝ) / (s : ℝ) = ((j : ℝ) + 1) / (s : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two, hexp]

private lemma two_rpow_add_nat_div (s m k : ℕ) (x : ℝ) :
    (2 : ℝ) ^ ((k : ℝ) / (s : ℝ)) * ((2 : ℝ) ^ ((m : ℝ) / (s : ℝ)) * x) =
      (2 : ℝ) ^ (((m + k : ℕ) : ℝ) / (s : ℝ)) * x := by
  have hexp : (k : ℝ) / (s : ℝ) + (m : ℝ) / (s : ℝ) = ((m + k : ℕ) : ℝ) / (s : ℝ) := by
    push_cast; ring
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two, hexp]

private noncomputable abbrev dyadicTerm (s : ℕ) (α : ℝ → ℝ → ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
    (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j

private lemma dyadicTerm_shift (s m k : ℕ) (α : ℝ → ℝ → ℝ → ℝ) (x : ℝ) :
    dyadicTerm s α ((2 : ℝ) ^ ((m : ℝ) / (s : ℝ)) * x) k =
      (2 : ℝ) ^ m * dyadicTerm s α x (m + k) := by
  dsimp only [dyadicTerm]
  have hk1 := two_rpow_add_nat_div s m k x
  have hk2 : -(2 : ℝ) ^ (((k : ℝ) + 1) / (s : ℝ)) * ((2 : ℝ) ^ ((m : ℝ) / (s : ℝ)) * x) =
      -(2 : ℝ) ^ ((((m + k : ℕ) : ℝ) + 1) / (s : ℝ)) * x := by
    rw [neg_mul, neg_mul]; congr 1
    have hexp : ((k : ℝ) + 1) / (s : ℝ) + (m : ℝ) / (s : ℝ) =
        (((m + k : ℕ) : ℝ) + 1) / (s : ℝ) := by push_cast; ring
    rw [← mul_assoc, ← Real.rpow_add zero_lt_two, hexp]
  rw [hk1, hk2, pow_add]
  have hpow_m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hpow_k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hpow_m, hpow_k]

end WithoutDelta2Helpers

section WithoutDelta2

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

private lemma odd_map_zero_of_map_neg {ϕ : ℝ → Y} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x) :
    ϕ 0 = 0 := by
  have h0 : ϕ 0 = -ϕ 0 := by simpa using hϕ_odd 0
  have h2 : (2 : ℝ) • ϕ 0 = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [h0]
    exact add_neg_cancel (ϕ 0)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private noncomputable def dyadicApprox {ρ : FunctionModular ℝ Y}
    (s : ℕ) (ϕ : ℝ → ρ.space) (n : ℕ) (x : ℝ) : ρ.space :=
  (1 / (2 : ℝ) ^ n) • ϕ ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x)

private lemma dyadic_step_bound (ρ : FunctionModular ℝ Y) {s : ℕ} (hs : Odd s) {q : ℝ}
    (hq0 : q ≠ 0) {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x) {α : ℝ → ℝ → ℝ → ℝ}
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z)) (x : ℝ) :
    ρ (((2 : ℝ) • ϕ x - ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) : ρ.space) : Y) ≤
      ENNReal.ofReal (α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) := by
  have htwo : ((2 : ℝ) ^ ((s : ℝ)⁻¹)) ^ s = 2 := Real.rpow_inv_natCast_pow zero_le_two hs.pos.ne'
  have hdiv : (x ^ s + x ^ s + (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ^ s) / q = 0 := by
    rw [div_eq_iff hq0, neg_mul, hs.neg_pow, mul_pow, htwo]; ring
  have hstep := h_approx x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
  rw [hdiv, Real.oddRoot_zero hs.pos.ne', odd_map_zero_of_map_neg hϕ_odd, smul_zero,
    sub_zero] at hstep
  have heq : (2 : ℝ) • ϕ x - ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) =
      ϕ x + ϕ x + ϕ (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) := by
    rw [neg_mul, hϕ_odd, two_smul, sub_eq_add_neg, add_assoc]
  rwa [heq]

private lemma dyadic_telescope_bound (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ} (hs : Odd s)
    {q : ℝ} (hq0 : q ≠ 0) {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z)) (n : ℕ) (x : ℝ) :
    ρ ((ϕ x - dyadicApprox s ϕ n x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j ∈ Finset.range n, dyadicTerm s α x j) := by
  let term : ℕ → ρ.space := fun j ↦
    (2 : ℝ) • ϕ ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) -
      ϕ ((2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x)
  have h_diff : ∀ j : ℕ,
      dyadicApprox s ϕ j x - dyadicApprox s ϕ (j + 1) x = (1 / (2 : ℝ) ^ (j + 1)) • term j := by
    intro j; dsimp only [dyadicApprox, term]; rw [smul_sub, smul_smul, pow_succ]
    have hpow : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [show 1 / ((2 : ℝ) ^ j * 2) * 2 = 1 / (2 : ℝ) ^ j by field_simp [hpow], Nat.cast_add,
      Nat.cast_one]
  have h_sum_eq : ϕ x - dyadicApprox s ϕ n x =
      ∑ j ∈ Finset.range n, (1 / (2 : ℝ) ^ (j + 1)) • term j := by
    have htele := Finset.sum_range_sub' (fun j ↦ dyadicApprox s ϕ j x) n
    rw [show dyadicApprox s ϕ 0 x = ϕ x by simp [dyadicApprox]] at htele
    rw [← htele]; exact Finset.sum_congr rfl fun j _ ↦ h_diff j
  rw [show ((ϕ x - dyadicApprox s ϕ n x : ρ.space) : Y) =
      ∑ j ∈ Finset.range n, (1 / (2 : ℝ) ^ (j + 1)) • ((term j : ρ.space) : Y) by
    rw [h_sum_eq]; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]]
  refine (ρ.map_sum_real_smul_le (Finset.range n) (fun _ _ ↦ by positivity)
    (sum_inv_two_pow_succ_le_one n) (fun j ↦ ((term j : ρ.space) : Y))).trans ?_
  have hterm_le : ∀ j : ℕ,
      ENNReal.ofReal (1 / (2 : ℝ) ^ (j + 1)) * ρ ((term j : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * dyadicTerm s α x j) := by
    intro j
    let xj : ℝ := (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x
    have hstep := dyadic_step_bound ρ hs hq0 hϕ_odd h_approx xj
    have hxj1 := two_rpow_step s j x
    have hterm_eq : ((term j : ρ.space) : Y) =
        (((2 : ℝ) • ϕ xj - ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * xj) : ρ.space) : Y) := by
      dsimp only [term, xj]; rw [hxj1]
    rw [← hterm_eq, show -(2 : ℝ) ^ ((s : ℝ)⁻¹) * xj =
        -(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x by rw [neg_mul, hxj1, neg_mul]] at hstep
    refine (mul_le_mul_right hstep _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [dyadicTerm]; rw [pow_succ]; ring
  refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    mul_nonneg (by norm_num) (div_nonneg (hα_nonneg _ _ _) (by positivity)), ← Finset.mul_sum]

private lemma dyadic_cauchySeq (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ} (hs : Odd s)
    {q : ℝ} (hq0 : q ≠ 0) {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_sum : ∀ x : ℝ, Summable (dyadicTerm s α x)) (x : ℝ) :
    ρ.IsCauchySeq (fun n ↦ (dyadicApprox s ϕ n x : Y)) := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, dyadicTerm s α x j
  have h_le_of_le : ∀ {m n : ℕ}, m ≤ n →
      ρ ((dyadicApprox s ϕ m x - dyadicApprox s ϕ n x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (S n - S m)) := by
    intro m n hmn
    let xm : ℝ := (2 : ℝ) ^ ((m : ℝ) / (s : ℝ)) * x
    have hsplit : dyadicApprox s ϕ m x - dyadicApprox s ϕ n x =
        (1 / (2 : ℝ) ^ m) • (ϕ xm - dyadicApprox s ϕ (n - m) xm) := by
      dsimp only [dyadicApprox, xm]
      rw [smul_sub, smul_smul, two_rpow_add_nat_div, Nat.add_sub_cancel' hmn,
        one_div_mul_one_div, ← pow_add, Nat.add_sub_cancel' hmn]
    rw [show ((dyadicApprox s ϕ m x - dyadicApprox s ϕ n x : ρ.space) : Y) =
      (1 / (2 : ℝ) ^ m) • ((ϕ xm - dyadicApprox s ϕ (n - m) xm : ρ.space) : Y) by rw [hsplit]; rfl]
    refine (ρ.map_smul_le_of_norm_le_one (norm_one_div_two_pow_le_one m) _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_right (dyadic_telescope_bound ρ hs hq0 hϕ_odd hα_nonneg h_approx
      (n - m) xm) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [(Finset.sum_Ico_eq_sub _ hmn).symm, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
      Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dyadicTerm_shift]; have hpow_m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpow_m]
  have h_bound : ∀ p : ℕ × ℕ,
      ρ ((dyadicApprox s ϕ p.1 x : Y) - (dyadicApprox s ϕ p.2 x : Y)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * dist (S p.1) (S p.2)) := by
    intro ⟨n, m⟩
    rcases le_total m n with hmn | hnm
    · rw [ρ.map_sub_rev]
      refine (h_le_of_le hmn).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      rw [Real.dist_eq]; exact le_abs_self (S n - S m)
    · refine (h_le_of_le hnm).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self (S m - S n)
  have hcauchy_S : Filter.Tendsto (fun p : ℕ × ℕ ↦ dist (S p.1) (S p.2)) Filter.atTop (𝓝 0) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mp (h_sum x).hasSum.tendsto_sum_nat.cauchySeq
  have h_tendsto_bound :
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * dist (S p.1) (S p.2)))
        Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (by simpa only [mul_zero] using hcauchy_S.const_mul (1 / 2 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto_bound
    (fun _ ↦ bot_le) h_bound

private lemma isRadicalMapping_of_dyadic_limit (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ}
    (hs : Odd s) {q : ℝ} (hq1 : |q| ≤ 1) {ϕ A : ℝ → ρ.space} {α : ℝ → ℝ → ℝ → ℝ}
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ,
      Filter.Tendsto (fun n : ℕ ↦
        α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0))
    (hA_lim : ∀ x : ℝ, ρ.Tendsto (fun n ↦ (dyadicApprox s ϕ n x : Y)) Filter.atTop (A x : Y)) :
    IsRadicalMapping s q A := by
  intro x y z
  let w : ℝ := Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)
  let err : ρ.space := A x + A y + A z - q • A w
  let u : ℕ → Fin 5 → Y := fun n i ↦ match i with
    | 0 => (A x : Y) - (dyadicApprox s ϕ n x : Y)
    | 1 => (A y : Y) - (dyadicApprox s ϕ n y : Y)
    | 2 => (A z : Y) - (dyadicApprox s ϕ n z : Y)
    | 3 => q • ((dyadicApprox s ϕ n w : Y) - (A w : Y))
    | 4 => (dyadicApprox s ϕ n x : Y) + (dyadicApprox s ϕ n y : Y) +
        (dyadicApprox s ϕ n z : Y) - q • (dyadicApprox s ϕ n w : Y)
  have hle_sum : ∀ n : ℕ, ρ ((1 / 5 : ℝ) • (err : Y)) ≤
      ∑ i : Fin 5, ENNReal.ofReal (1 / 5 : ℝ) * ρ (u n i) := by
    intro n
    have hsum_u : ∑ i : Fin 5, (1 / 5 : ℝ) • u n i = (1 / 5 : ℝ) • (err : Y) := by
      rw [← Finset.smul_sum, Fin.sum_univ_five]; congr 1
      dsimp only [u, err]
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_sub]; abel
    rw [← hsum_u]
    exact ρ.map_sum_real_smul_le Finset.univ (fun _ _ ↦ by norm_num) (by norm_num) (u n)
  have ht0 : Filter.Tendsto (fun n ↦ ρ (u n 0)) Filter.atTop (𝓝 0) := by
    simpa only [u, ρ.map_sub_rev (A x : Y)] using (ρ.tendsto_iff).mp (hA_lim x)
  have ht1 : Filter.Tendsto (fun n ↦ ρ (u n 1)) Filter.atTop (𝓝 0) := by
    simpa only [u, ρ.map_sub_rev (A y : Y)] using (ρ.tendsto_iff).mp (hA_lim y)
  have ht2 : Filter.Tendsto (fun n ↦ ρ (u n 2)) Filter.atTop (𝓝 0) := by
    simpa only [u, ρ.map_sub_rev (A z : Y)] using (ρ.tendsto_iff).mp (hA_lim z)
  have ht3 : Filter.Tendsto (fun n ↦ ρ (u n 3)) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hA_lim w) (fun _ ↦ bot_le)
      fun n ↦ (ρ.map_smul_le_of_norm_le_one (c := q) (by simpa using hq1) _).trans <| by
        simpa using mul_le_mul_left (ENNReal.ofReal_le_one.mpr (by simpa using hq1))
          (ρ ((dyadicApprox s ϕ n w : Y) - (A w : Y)))
  have ht4 : Filter.Tendsto (fun n ↦ ρ (u n 4)) Filter.atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, ρ (u n 4) ≤ ENNReal.ofReal
        (α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) := by
      intro n
      let c : ℝ := (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))
      have hw_mul := (Real.oddRoot_mul_pow_add_div hs c x y z q).symm
      have hu4 : u n 4 = (1 / (2 : ℝ) ^ n) • ((ϕ (c * x) + ϕ (c * y) + ϕ (c * z) -
          q • ϕ (Real.oddRoot s (((c * x) ^ s + (c * y) ^ s + (c * z) ^ s) / q)) :
            ρ.space) : Y) := by
        dsimp only [u, dyadicApprox]; rw [← hw_mul]
        simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_sub,
          smul_add, smul_comm (1 / (2 : ℝ) ^ n) q]; rfl
      rw [hu4]
      refine (ρ.map_smul_le_of_norm_le_one (norm_one_div_two_pow_le_one n) _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_right (h_approx (c * x) (c * y) (c * z)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
    have hlim_enn : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        (α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (h_lim x y z)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_enn
      (fun _ ↦ bot_le) hbound
  have hsum_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ∑ i : Fin 5, ENNReal.ofReal (1 / 5 : ℝ) * ρ (u n i)) Filter.atTop (𝓝 0) := by
    have hmul : ∀ f : ℕ → ℝ≥0∞, Filter.Tendsto f Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun n ↦ ENNReal.ofReal (1 / 5 : ℝ) * f n) Filter.atTop (𝓝 0) := fun f hf ↦
      by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.ofReal_ne_top)
    simpa only [Fin.sum_univ_five, add_zero] using
      ((((hmul _ ht0).add (hmul _ ht1)).add (hmul _ ht2)).add (hmul _ ht3)).add (hmul _ ht4)
  have hrho_zero : ρ ((1 / 5 : ℝ) • (err : Y)) = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hsum_tendsto hle_sum)
  have herr_zero : (err : Y) = 0 :=
    (smul_eq_zero.mp ((ρ.map_eq_zero_iff _).mp hrho_zero)).resolve_left (by norm_num)
  exact sub_eq_zero.mp (Subtype.coe_injective herr_zero)

private lemma eq_of_radicalMapping_bound (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ}
    (hs : Odd s) {q : ℝ} (hq1 : |q| ≤ 1) {ϕ A A' : ℝ → ρ.space} {α : ℝ → ℝ → ℝ → ℝ}
    (h_sum : ∀ x : ℝ, Summable (dyadicTerm s α x))
    (hA_rad : IsRadicalMapping s q A) (hA'_rad : IsRadicalMapping s q A')
    (hA_bd : ∀ x : ℝ, ρ ((ϕ x - A x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, dyadicTerm s α x j))
    (hA'_bd : ∀ x : ℝ, ρ ((ϕ x - A' x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, dyadicTerm s α x j)) : A = A' := by
  funext x
  let f : ℕ → ℝ := dyadicTerm s α x
  have hle_tail : ∀ n : ℕ, ρ ((1 / 2 : ℝ) • ((A x - A' x : ρ.space) : Y)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, f (j + n)) := by
    intro n
    let xn : ℝ := (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x
    have hsplit : (1 / 2 : ℝ) • ((A x - A' x : ρ.space) : Y) =
        (1 / 2 : ℝ) • (((2 : ℝ) ^ n)⁻¹ • ((A xn - ϕ xn : ρ.space) : Y)) +
          (1 / 2 : ℝ) • (((2 : ℝ) ^ n)⁻¹ • ((ϕ xn - A' xn : ρ.space) : Y)) := by
      rw [← hA_rad.inv_two_pow_smul_map_mul hs hq1 n x,
        ← hA'_rad.inv_two_pow_smul_map_mul hs hq1 n x]
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower]
      rw [← smul_add]; congr 1; rw [← smul_sub, ← smul_add, sub_add_sub_cancel]
    have hnorm : ‖(((2 : ℝ) ^ n)⁻¹ : ℝ)‖ ≤ 1 := by
      simpa only [one_div] using norm_one_div_two_pow_le_one n
    have hsum_tail : ∑' j : ℕ, dyadicTerm s α xn j = (2 : ℝ) ^ n * ∑' j : ℕ, f (j + n) := by
      have hshift : ∀ j : ℕ, dyadicTerm s α xn j = (2 : ℝ) ^ n * f (j + n) := fun j ↦ by
        simpa only [f, add_comm n j] using dyadicTerm_shift s n j α x
      simp_rw [hshift, tsum_mul_left]
    have h_inv_bd : ∀ {u : ρ.space},
        ρ (u : Y) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ((2 : ℝ) ^ n * ∑' j : ℕ, f (j + n))) →
        ρ (((2 : ℝ) ^ n)⁻¹ • (u : Y)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, f (j + n)) := by
      intro u hu
      refine (ρ.map_smul_le_of_norm_le_one hnorm _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_right hu _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hpow_n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hpow_n]
    have h1 : ρ (((2 : ℝ) ^ n)⁻¹ • ((A xn - ϕ xn : ρ.space) : Y)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, f (j + n)) :=
      h_inv_bd <| by
        rw [show ((A xn - ϕ xn : ρ.space) : Y) = -((ϕ xn - A xn : ρ.space) : Y) by simp [neg_sub],
          ρ.map_neg, ← hsum_tail]
        exact hA_bd xn
    have h2 : ρ (((2 : ℝ) ^ n)⁻¹ • ((ϕ xn - A' xn : ρ.space) : Y)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, f (j + n)) :=
      h_inv_bd <| by rw [← hsum_tail]; exact hA'_bd xn
    rw [hsplit]
    refine (ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
    refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans_eq ?_
    rw [← mul_add, ← two_mul, ← mul_assoc,
      show ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num,
      one_mul]
  have htail_lim : Filter.Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) Filter.atTop (𝓝 0) := by
    have htail_eq : ∀ n : ℕ, ∑' j : ℕ, f (j + n) = (∑' j : ℕ, f j) - ∑ j ∈ Finset.range n, f j :=
      fun n ↦ eq_sub_of_add_eq' ((h_sum x).sum_add_tsum_nat_add n)
    simp_rw [htail_eq]
    simpa only [f, sub_self] using
      (tendsto_const_nhds (x := ∑' j : ℕ, f j)).sub (h_sum x).hasSum.tendsto_sum_nat
  have hbound_lim : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, f (j + n))) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (by simpa only [mul_zero] using htail_lim.const_mul (1 / 2))
  have hzero : ρ ((1 / 2 : ℝ) • ((A x - A' x : ρ.space) : Y)) = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hbound_lim hle_tail)
  have hsub : (A x - A' x : ρ.space) = 0 := Subtype.coe_injective
    ((smul_eq_zero.mp ((ρ.map_eq_zero_iff _).mp hzero)).resolve_left (by norm_num))
  exact sub_eq_zero.mp hsub

/-- Stability of the radical functional equation in a convex $\rho$-complete modular space
satisfying the Fatou property, without assuming any $\Delta_2$-condition. Given an odd map
$\phi : \mathbb{R} \to Y_\rho$ satisfying the approximate radical inequality bounded by a
nonnegative gauge $\alpha$ whose scaled sequence tends to $0$ and whose dyadic series converges,
there exists a unique $(s, q)$-radical mapping $A : \mathbb{R} \to Y_\rho$ satisfying the
series estimate against $\phi(x) - q\phi(0)$. -/
theorem existsUnique_radicalMapping_without_delta2
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (h_compl : ρ.IsCompleteSpace)
    (h_fatou : ρ.HasFatouProperty) {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
        ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0))
    (h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦
      α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j)) :
    ∃! A : ℝ → ρ.space, IsRadicalMapping s q A ∧ ∀ x : ℝ,
      ρ ((ϕ x - q • ϕ 0 - A x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ,
          α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
            (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j) := by
  classical
  have h0 : ϕ 0 = 0 := odd_map_zero_of_map_neg hϕ_odd
  have h_exists : ∀ x : ℝ, ∃ a : ρ.space,
      ρ.Tendsto (fun n ↦ (dyadicApprox s ϕ n x : Y)) Filter.atTop (a : Y) := fun x ↦ by
    obtain ⟨a, ha_mem, ha_lim⟩ := h_compl (fun n ↦ (dyadicApprox s ϕ n x : Y))
      (fun n ↦ (dyadicApprox s ϕ n x).2)
      (dyadic_cauchySeq ρ hs hq0 hϕ_odd hα_nonneg h_approx h_sum x)
    exact ⟨⟨a, ha_mem⟩, ha_lim⟩
  let A : ℝ → ρ.space := fun x ↦ Classical.choose (h_exists x)
  have hA_lim : ∀ x : ℝ, ρ.Tendsto (fun n ↦ (dyadicApprox s ϕ n x : Y)) Filter.atTop (A x : Y) :=
    fun x ↦ Classical.choose_spec (h_exists x)
  have hA_rad : IsRadicalMapping s q A :=
    isRadicalMapping_of_dyadic_limit ρ hs hq1 h_approx h_lim hA_lim
  have hA_bd_sub : ∀ x : ℝ, ρ ((ϕ x - A x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, dyadicTerm s α x j) := by
    intro x
    have hu_lim : ρ.Tendsto (fun n ↦ ((ϕ x - dyadicApprox s ϕ n x : ρ.space) : Y))
        Filter.atTop ((ϕ x - A x : ρ.space) : Y) := by
      rw [FunctionModular.tendsto_iff]
      have hdiff : ∀ n : ℕ,
          ((ϕ x - dyadicApprox s ϕ n x : ρ.space) : Y) - ((ϕ x - A x : ρ.space) : Y) =
            -((dyadicApprox s ϕ n x : Y) - (A x : Y)) := fun n ↦ by
        simp only [Submodule.coe_sub]; abel
      simpa only [hdiff, ρ.map_neg] using (ρ.tendsto_iff).mp (hA_lim x)
    have hM : ∀ᶠ n in Filter.atTop, ρ ((ϕ x - dyadicApprox s ϕ n x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, dyadicTerm s α x j) :=
      Filter.Eventually.of_forall fun n ↦
        (dyadic_telescope_bound ρ hs hq0 hϕ_odd hα_nonneg h_approx n x).trans <|
          ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
            ((h_sum x).sum_le_tsum (Finset.range n)
              fun _ _ ↦ div_nonneg (hα_nonneg _ _ _) (by positivity)) (by norm_num)
    exact h_fatou.le_of_eventually_le (fun n ↦ (ϕ x - dyadicApprox s ϕ n x).2)
      (ϕ x - A x).2 hu_lim hM
  refine ⟨A, ⟨hA_rad, fun x ↦ by simpa only [h0, smul_zero, sub_zero] using hA_bd_sub x⟩,
    fun A' ⟨hA'_rad, hA'_bd⟩ ↦ ?_⟩
  exact (eq_of_radicalMapping_bound ρ hs hq1 h_sum hA_rad hA'_rad hA_bd_sub
    fun x ↦ by simpa only [h0, smul_zero, sub_zero] using hA'_bd x).symm

/-- Simplified stability statement without $\Delta_2$-condition in which $\phi(0) = 0$ (forced by
oddness) eliminates the $q\phi(0)$ offset in the error bound. -/
theorem existsUnique_radicalMapping_without_delta2_sub
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (h_compl : ρ.IsCompleteSpace)
    (h_fatou : ρ.HasFatouProperty) {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
        ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0))
    (h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦
      α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j)) :
    ∃! A : ℝ → ρ.space, IsRadicalMapping s q A ∧ ∀ x : ℝ,
      ρ ((ϕ x - A x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ,
          α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
            (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j) := by
  have h0 : ϕ 0 = 0 := odd_map_zero_of_map_neg hϕ_odd
  simpa only [h0, smul_zero, sub_zero] using
    existsUnique_radicalMapping_without_delta2 ρ h_compl h_fatou hs hq0 hq1 hϕ_odd hα_nonneg
      h_approx h_lim h_sum

private lemma hasFatouProperty_ofRealFun (ρ₀ : Y → ℝ) (h_nonneg : ∀ u, 0 ≤ ρ₀ u)
    (h_zero : ∀ u, ρ₀ u = 0 ↔ u = 0) (h_unit : ∀ {c : ℝ}, ‖c‖ = 1 → ∀ u, ρ₀ (c • u) = ρ₀ u)
    (h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v, ρ₀ (a • u + b • v) ≤ ρ₀ u + ρ₀ v)
    (h_fatou : ∀ (u : ℕ → Y) (x : Y),
      Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0) →
      BddAbove (Set.range fun n ↦ ρ₀ (u n)) →
      ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop) :
    (FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add).HasFatouProperty := by
  let ρ := FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
  intro u x _ _ ht
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_pos : 0 < y := bot_le.trans_lt hy1
  have hy_top : y < ⊤ := hy2.trans ENNReal.ofReal_lt_top
  have hy_real_pos : 0 < y.toReal := ENNReal.toReal_pos hy_pos.ne' hy_top.ne
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top.ne
  have hfreq_real : ∃ᶠ n in Filter.atTop, ρ₀ (u n) < y.toReal :=
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hy1).mono fun n hn ↦ by
      rw [← hy_eq, FunctionModular.ofRealFun_apply] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff hy_real_pos).mp hn
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq_real
  have h_tend : Filter.Tendsto (fun n ↦ ρ₀ (u (φ n) - x)) Filter.atTop (𝓝 0) := by
    have ht_real : Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ρ, FunctionModular.ofRealFun_apply,
        ENNReal.toReal_ofReal (h_nonneg _), ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    exact ht_real.comp hφ_mono.tendsto_atTop
  have hle_lim : ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u (φ n))) Filter.atTop :=
    h_fatou (fun n ↦ u (φ n)) x h_tend ⟨y.toReal, by rintro _ ⟨n, rfl⟩; exact (hφ_lt n).le⟩
  have hlim_le : Filter.liminf (fun n ↦ ρ₀ (u (φ n))) Filter.atTop ≤ y.toReal :=
    Filter.liminf_le_of_le ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ ↦
        h_nonneg _)⟩ fun _ hb ↦ let ⟨n, hn⟩ := hb.exists; hn.trans (hφ_lt n).le
  have hx_pos : 0 < ρ₀ x := ENNReal.ofReal_pos.mp (hy_pos.trans hy2)
  rw [← hy_eq] at hy2
  linarith [(ENNReal.ofReal_lt_ofReal_iff hx_pos).mp hy2]

/-- Finite real-valued specialization of `existsUnique_radicalMapping_without_delta2_sub` for a
convex real modular functional `ρ₀ : Y → ℝ` constructed via `FunctionModular.ofRealFun`. -/
theorem existsUnique_radicalMapping_without_delta2_ofRealFun
    (ρ₀ : Y → ℝ) (h_nonneg : ∀ u, 0 ≤ ρ₀ u) (h_zero : ∀ u, ρ₀ u = 0 ↔ u = 0)
    (h_neg : ∀ u, ρ₀ (-u) = ρ₀ u)
    (h_conv : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      ρ₀ (a • u + b • v) ≤ a * ρ₀ u + b * ρ₀ v)
    (h_compl : ∀ u : ℕ → Y,
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0) →
      ∃ x : Y, Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0))
    (h_fatou : ∀ (u : ℕ → Y) (x : Y),
      Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0) →
      BddAbove (Set.range fun n ↦ ρ₀ (u n)) →
      ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop)
    {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → Y} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ₀ (ϕ x + ϕ y + ϕ z - q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))) ≤ α x y z)
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
        ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0))
    (h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦
      α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j)) :
    ∃! A : ℝ → Y, IsRadicalMapping s q A ∧ ∀ x : ℝ,
      ρ₀ (ϕ x - A x) ≤ (1 / 2 : ℝ) * ∑' j : ℕ,
        α ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) * x)
          (-(2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) * x) / (2 : ℝ) ^ j := by
  have h_unit : ∀ {c : ℝ}, ‖c‖ = 1 → ∀ u, ρ₀ (c • u) = ρ₀ u := by
    intro c hc u; rw [Real.norm_eq_abs, abs_eq zero_le_one] at hc
    rcases hc with rfl | rfl <;> simp [h_neg u]
  have h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      ρ₀ (a • u + b • v) ≤ ρ₀ u + ρ₀ v := by
    intro a b ha hb hab u v
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    calc
      ρ₀ (a • u + b • v) ≤ a * ρ₀ u + b * ρ₀ v := h_conv ha hb hab u v
      _ ≤ 1 * ρ₀ u + 1 * ρ₀ v := by
        gcongr
        · exact h_nonneg u
        · exact h_nonneg v
      _ = ρ₀ u + ρ₀ v := by ring
  let ρ := FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
  have h_isConv : ρ.IsConvex := FunctionModular.isConvex_ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
    fun ha hb hab u v ↦ h_conv ha hb hab u v
  have h_compl_mod : ρ.IsCompleteSpace := by
    intro u _ hc
    have hc_real : Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ρ, FunctionModular.ofRealFun_apply,
        ENNReal.toReal_ofReal (h_nonneg _), ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hc
    obtain ⟨x, hx⟩ := h_compl u hc_real
    refine ⟨x, ρ.mem_space_of_ne_top ENNReal.ofReal_ne_top, ?_⟩
    simpa only [FunctionModular.tendsto_iff, Function.comp_def, ρ, FunctionModular.ofRealFun_apply,
      ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hx
  have h_fatou_mod : ρ.HasFatouProperty :=
    hasFatouProperty_ofRealFun ρ₀ h_nonneg h_zero h_unit h_add h_fatou
  let e : ρ.space ≃ₗ[ℝ] Y :=
    LinearEquiv.ofTop ρ.space (ρ.space_eq_top_of_ne_top fun _ ↦ ENNReal.ofReal_ne_top)
  let ϕ' : ℝ → ρ.space := fun x ↦ e.symm (ϕ x)
  have hϕ'_odd : ∀ x : ℝ, ϕ' (-x) = -ϕ' x := fun x ↦ by dsimp only [ϕ']; rw [hϕ_odd x, map_neg]
  have h_approx' : ∀ x y z : ℝ,
      ρ ((ϕ' x + ϕ' y + ϕ' z -
          q • ϕ' (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z) := fun x y z ↦ by
    have hcoe : ((ϕ' x + ϕ' y + ϕ' z -
        q • ϕ' (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) =
        ϕ x + ϕ y + ϕ z - q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) := by
      change e (ϕ' x + ϕ' y + ϕ' z - q • ϕ' (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))) = _
      simp [ϕ']
    rw [hcoe]; exact ENNReal.ofReal_le_ofReal (h_approx x y z)
  obtain ⟨A, ⟨hA_rad, hA_bd⟩, hA_uniq⟩ :=
    existsUnique_radicalMapping_without_delta2_sub ρ h_compl_mod h_fatou_mod hs hq0 hq1 hϕ'_odd
      hα_nonneg h_approx' h_lim h_sum
  have h_bd_iff : ∀ (B : ℝ → Y) (x : ℝ),
      ρ ((ϕ' x - e.symm (B x) : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, dyadicTerm s α x j) ↔
      ρ₀ (ϕ x - B x) ≤ (1 / 2 : ℝ) * ∑' j : ℕ, dyadicTerm s α x j := fun B x ↦ by
    have hcoe : ((ϕ' x - e.symm (B x) : ρ.space) : Y) = ϕ x - B x := by
      change e (ϕ' x - e.symm (B x)) = _; simp [ϕ']
    rw [hcoe]
    exact FunctionModular.ofRealFun_le_ofReal_iff ρ₀ h_nonneg h_zero h_unit h_add
      (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ div_nonneg (hα_nonneg _ _ _) (by positivity)))
  refine ⟨e ∘ A, ⟨(isRadicalMapping_comp_linearEquiv_iff e).mpr hA_rad, fun x ↦ ?_⟩, ?_⟩
  · exact (h_bd_iff (e ∘ A) x).mp (by simpa [Function.comp_apply, dyadicTerm] using hA_bd x)
  · rintro B ⟨hB_rad, hB_bd⟩
    have hB'_eq : e.symm ∘ B = A := hA_uniq (e.symm ∘ B)
      ⟨(isRadicalMapping_comp_linearEquiv_iff e.symm).mpr hB_rad,
        fun x ↦ (h_bd_iff B x).mpr (hB_bd x)⟩
    ext x; simpa [Function.comp_apply] using congrArg e (congr_fun hB'_eq x)

end WithoutDelta2

section NonOddCounterexample

/-- Positive-homogeneous non-odd real map used to witness that oddness of $\phi$ cannot be omitted
in stability theorems for the cubic radical functional equation ($s = 3$, $q = 1$):
$\phi(x) = \sqrt{x}$ for $0 \le x$ and $\phi(x) = -2^{5/6}\sqrt{-x}$ for $x < 0$. -/
noncomputable def nonOddCounterexamplePhi (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sqrt x else -(2 : ℝ) ^ ((5 : ℝ) / 6) * Real.sqrt (-x)

/-- Definitional unfolding of `nonOddCounterexamplePhi`. -/
theorem nonOddCounterexamplePhi_def (x : ℝ) :
    nonOddCounterexamplePhi x =
      if 0 ≤ x then Real.sqrt x else -(2 : ℝ) ^ ((5 : ℝ) / 6) * Real.sqrt (-x) := rfl

/-- On nonnegative reals, `nonOddCounterexamplePhi x = Real.sqrt x`. -/
theorem nonOddCounterexamplePhi_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    nonOddCounterexamplePhi x = Real.sqrt x := by simp [nonOddCounterexamplePhi, hx]

/-- On negative reals, `nonOddCounterexamplePhi x = -(2 : ℝ) ^ ((5 : ℝ) / 6) * Real.sqrt (-x)`. -/
theorem nonOddCounterexamplePhi_of_neg {x : ℝ} (hx : x < 0) :
    nonOddCounterexamplePhi x = -(2 : ℝ) ^ ((5 : ℝ) / 6) * Real.sqrt (-x) := by
  simp [nonOddCounterexamplePhi, not_le.mpr hx]

/-- `nonOddCounterexamplePhi` maps `0` to `0`. -/
@[simp, grind =]
theorem nonOddCounterexamplePhi_zero : nonOddCounterexamplePhi 0 = 0 := by
  simp [nonOddCounterexamplePhi]

/-- `nonOddCounterexamplePhi` maps `1` to `1`. -/
@[simp, grind =]
theorem nonOddCounterexamplePhi_one : nonOddCounterexamplePhi 1 = 1 := by
  simp [nonOddCounterexamplePhi]

/-- `nonOddCounterexamplePhi` is not an odd function on `ℝ`. -/
theorem nonOddCounterexamplePhi_not_odd :
    ¬ ∀ x : ℝ, nonOddCounterexamplePhi (-x) = -nonOddCounterexamplePhi x := by
  intro h
  have h1 := h 1
  rw [nonOddCounterexamplePhi_of_neg (by norm_num : (-1 : ℝ) < 0), nonOddCounterexamplePhi_one,
    neg_neg, Real.sqrt_one, mul_one, neg_inj] at h1
  have hpow : ((2 : ℝ) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  rw [h1] at hpow; norm_num at hpow

/-- Positive homogeneity of degree `1 / 2` for `nonOddCounterexamplePhi`: for `0 < c`,
`nonOddCounterexamplePhi (c * x) = Real.sqrt c * nonOddCounterexamplePhi x`. -/
theorem nonOddCounterexamplePhi_pos_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    nonOddCounterexamplePhi (c * x) = Real.sqrt c * nonOddCounterexamplePhi x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [nonOddCounterexamplePhi_of_nonneg (mul_nonneg hc.le hx),
      nonOddCounterexamplePhi_of_nonneg hx, Real.sqrt_mul hc.le]
  · rw [nonOddCounterexamplePhi_of_neg (mul_neg_of_pos_of_neg hc hx),
      nonOddCounterexamplePhi_of_neg hx, ← mul_neg, Real.sqrt_mul hc.le]; ring

/-- Exact cubic radical defect gauge associated to `nonOddCounterexamplePhi` for `s = 3, q = 1`:
`α(x, y, z) = |ϕ(x) + ϕ(y) + ϕ(z) - ϕ(∛(x^3 + y^3 + z^3))|`. -/
noncomputable def nonOddCounterexampleAlpha (x y z : ℝ) : ℝ :=
  |nonOddCounterexamplePhi x + nonOddCounterexamplePhi y + nonOddCounterexamplePhi z -
    nonOddCounterexamplePhi (Real.oddRoot 3 (x ^ 3 + y ^ 3 + z ^ 3))|

/-- Definitional unfolding of `nonOddCounterexampleAlpha`. -/
theorem nonOddCounterexampleAlpha_def (x y z : ℝ) :
    nonOddCounterexampleAlpha x y z =
      |nonOddCounterexamplePhi x + nonOddCounterexamplePhi y + nonOddCounterexamplePhi z -
        nonOddCounterexamplePhi (Real.oddRoot 3 (x ^ 3 + y ^ 3 + z ^ 3))| := rfl

/-- `nonOddCounterexampleAlpha` takes nonnegative real values everywhere. -/
theorem nonOddCounterexampleAlpha_nonneg (x y z : ℝ) : 0 ≤ nonOddCounterexampleAlpha x y z :=
  abs_nonneg _

/-- Positive homogeneity of degree `1 / 2` for `nonOddCounterexampleAlpha`: for `0 < c`,
`nonOddCounterexampleAlpha (c * x) (c * y) (c * z) = Real.sqrt c * nonOddCounterexampleAlpha x y z`.
-/
theorem nonOddCounterexampleAlpha_pos_mul {c : ℝ} (hc : 0 < c) (x y z : ℝ) :
    nonOddCounterexampleAlpha (c * x) (c * y) (c * z) =
      Real.sqrt c * nonOddCounterexampleAlpha x y z := by
  have hroot : Real.oddRoot 3 ((c * x) ^ 3 + (c * y) ^ 3 + (c * z) ^ 3) =
      c * Real.oddRoot 3 (x ^ 3 + y ^ 3 + z ^ 3) := by
    simpa only [div_one] using Real.oddRoot_mul_pow_add_div (s := 3) ⟨1, rfl⟩ c x y z 1
  simp only [nonOddCounterexampleAlpha_def, hroot, nonOddCounterexamplePhi_pos_mul hc]
  have hfactor :
      Real.sqrt c * nonOddCounterexamplePhi x + Real.sqrt c * nonOddCounterexamplePhi y +
          Real.sqrt c * nonOddCounterexamplePhi z -
          Real.sqrt c * nonOddCounterexamplePhi (Real.oddRoot 3 (x ^ 3 + y ^ 3 + z ^ 3)) =
        Real.sqrt c *
          (nonOddCounterexamplePhi x + nonOddCounterexamplePhi y + nonOddCounterexamplePhi z -
            nonOddCounterexamplePhi (Real.oddRoot 3 (x ^ 3 + y ^ 3 + z ^ 3))) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]

/-- Single-step dyadic scaling of `nonOddCounterexampleAlpha`: scaling arguments by `2 ^ (1 / 3)`
multiplies `nonOddCounterexampleAlpha` by `2 ^ (1 / 6)`. -/
theorem nonOddCounterexampleAlpha_dyadic (x y z : ℝ) :
    nonOddCounterexampleAlpha ((2 : ℝ) ^ ((1 : ℝ) / 3) * x) ((2 : ℝ) ^ ((1 : ℝ) / 3) * y)
        ((2 : ℝ) ^ ((1 : ℝ) / 3) * z) =
      (2 : ℝ) ^ ((1 : ℝ) / 6) * nonOddCounterexampleAlpha x y z := by
  rw [nonOddCounterexampleAlpha_pos_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul zero_le_two]
  norm_num

/-- Contraction-form dyadic scaling of `nonOddCounterexampleAlpha` with factor
`2 * L` for `L = 2 ^ (-5 / 6) ∈ (0, 1)`. -/
theorem nonOddCounterexampleAlpha_dyadic_contraction (x y z : ℝ) :
    nonOddCounterexampleAlpha ((2 : ℝ) ^ ((1 : ℝ) / 3) * x) ((2 : ℝ) ^ ((1 : ℝ) / 3) * y)
        ((2 : ℝ) ^ ((1 : ℝ) / 3) * z) =
      2 * (2 : ℝ) ^ (-(5 : ℝ) / 6) * nonOddCounterexampleAlpha x y z := by
  rw [nonOddCounterexampleAlpha_dyadic]; congr 1
  rw [show (2 : ℝ) * (2 : ℝ) ^ (-(5 : ℝ) / 6) =
    (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(5 : ℝ) / 6) by simp, ← Real.rpow_add zero_lt_two]
  norm_num

private lemma two_rpow_neg_five_div_six_lt_one : (2 : ℝ) ^ (-(5 : ℝ) / 6) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- The dyadic contraction constant `L = 2 ^ (-5 / 6)` of `nonOddCounterexampleAlpha` lies strictly
between `0` and `1`. -/
theorem nonOddCounterexample_contraction_mem_Ioo :
    (2 : ℝ) ^ (-(5 : ℝ) / 6) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by positivity, two_rpow_neg_five_div_six_lt_one⟩

/-- `nonOddCounterexampleAlpha` vanishes identically on the dyadic test ray `(x, x, -2^(1/3) x)`
for all `x ≥ 0`. -/
theorem nonOddCounterexampleAlpha_dyadic_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    nonOddCounterexampleAlpha x x (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) = 0 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [nonOddCounterexampleAlpha, Real.oddRoot_zero (by decide : 3 ≠ 0)]
  · have hroot : Real.oddRoot 3 (x ^ 3 + x ^ 3 + (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) ^ 3) = 0 := by
      simpa only [div_one, ← one_div, Nat.cast_ofNat] using
        Real.oddRoot_two_rpow_inv_cancel (s := 3) ⟨1, rfl⟩ x 1
    have hneg_arg : -(2 : ℝ) ^ ((1 : ℝ) / 3) * x < 0 := by
      rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos (by positivity) hx_pos)
    have hsqrt_two : Real.sqrt ((2 : ℝ) ^ ((1 : ℝ) / 3)) = (2 : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; norm_num
    have hprod_two : (2 : ℝ) ^ ((5 : ℝ) / 6) * (2 : ℝ) ^ ((1 : ℝ) / 6) = 2 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    rw [nonOddCounterexampleAlpha_def, hroot, nonOddCounterexamplePhi_zero, sub_zero,
      nonOddCounterexamplePhi_of_nonneg hx_pos.le, nonOddCounterexamplePhi_of_neg hneg_arg,
      show -(-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) = (2 : ℝ) ^ ((1 : ℝ) / 3) * x by ring,
      Real.sqrt_mul (by positivity), hsqrt_two]
    have hcancel : Real.sqrt x + Real.sqrt x +
        -(2 : ℝ) ^ ((5 : ℝ) / 6) * ((2 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt x) =
        (2 - (2 : ℝ) ^ ((5 : ℝ) / 6) * (2 : ℝ) ^ ((1 : ℝ) / 6)) * Real.sqrt x := by ring
    rw [hcancel, hprod_two, sub_self, zero_mul, abs_zero]

/-- Lift of `nonOddCounterexamplePhi` into `(FunctionModular.normModular ℝ ℝ).space`. -/
noncomputable def nonOddCounterexamplePhiSpace (x : ℝ) :
    (FunctionModular.normModular ℝ ℝ).space :=
  ⟨nonOddCounterexamplePhi x,
    (FunctionModular.normModular ℝ ℝ).mem_space_of_ne_top ENNReal.ofReal_ne_top⟩

/-- Definitional unfolding of `nonOddCounterexamplePhiSpace`. -/
theorem nonOddCounterexamplePhiSpace_def (x : ℝ) :
    nonOddCounterexamplePhiSpace x =
      ⟨nonOddCounterexamplePhi x,
        (FunctionModular.normModular ℝ ℝ).mem_space_of_ne_top ENNReal.ofReal_ne_top⟩ := rfl

@[simp, grind =]
theorem coe_nonOddCounterexamplePhiSpace (x : ℝ) :
    (nonOddCounterexamplePhiSpace x : ℝ) = nonOddCounterexamplePhi x := rfl

/-- `nonOddCounterexamplePhi` satisfies the approximate cubic radical inequality on
`(ℝ, normModular ℝ ℝ)` with `s = 3`, `q = 1`, and gauge `nonOddCounterexampleAlpha`. -/
theorem nonOddCounterexamplePhi_approx_normModular (x y z : ℝ) :
    FunctionModular.normModular ℝ ℝ
      (nonOddCounterexamplePhi x + nonOddCounterexamplePhi y + nonOddCounterexamplePhi z -
        (1 : ℝ) • nonOddCounterexamplePhi (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1))) ≤
      ENNReal.ofReal (nonOddCounterexampleAlpha x y z) := by
  simp [FunctionModular.normModular_apply, Real.norm_eq_abs, nonOddCounterexampleAlpha_def]

/-- Modular-subspace form of `nonOddCounterexamplePhi_approx_normModular`, matching the exact
approximate-equation hypothesis of `existsUnique_radicalMapping_without_delta2`. -/
theorem nonOddCounterexamplePhiSpace_approx_normModular (x y z : ℝ) :
    FunctionModular.normModular ℝ ℝ
      ((nonOddCounterexamplePhiSpace x + nonOddCounterexamplePhiSpace y +
          nonOddCounterexamplePhiSpace z -
          (1 : ℝ) • nonOddCounterexamplePhiSpace (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1)) :
            (FunctionModular.normModular ℝ ℝ).space) : ℝ) ≤
      ENNReal.ofReal (nonOddCounterexampleAlpha x y z) := by
  simpa using nonOddCounterexamplePhi_approx_normModular x y z

private lemma two_rpow_div_three_sqrt_div_pow (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ))) / (2 : ℝ) ^ n =
      ((2 : ℝ) ^ (-(5 : ℝ) / 6)) ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 n,
    ← Real.rpow_sub zero_lt_two]
  have hexp : (n : ℝ) / 3 * (1 / 2) - (n : ℝ) = -(5 : ℝ) / 6 * (n : ℝ) := by ring
  rw [hexp, Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- `nonOddCounterexampleAlpha` satisfies the dyadic limit condition `α(2^(n/3) x, ...) / 2^n → 0`
as `n → ∞` for all `x, y, z : ℝ`. -/
theorem nonOddCounterexampleAlpha_lim (x y z : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        nonOddCounterexampleAlpha ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * x)
          ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * z) / (2 : ℝ) ^ n)
      Filter.atTop (𝓝 0) := by
  have hterm : ∀ n : ℕ,
      nonOddCounterexampleAlpha ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * y)
        ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * z) / (2 : ℝ) ^ n =
      ((2 : ℝ) ^ (-(5 : ℝ) / 6)) ^ n * nonOddCounterexampleAlpha x y z := fun n ↦ by
    rw [nonOddCounterexampleAlpha_pos_mul (by positivity), mul_div_right_comm,
      two_rpow_div_three_sqrt_div_pow]
  simp_rw [hterm]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      two_rpow_neg_five_div_six_lt_one).mul_const (nonOddCounterexampleAlpha x y z)

/-- `nonOddCounterexampleAlpha` satisfies the dyadic series convergence hypothesis for all `x : ℝ`.
-/
theorem nonOddCounterexampleAlpha_sum (x : ℝ) :
    Summable
      (fun j : ℕ ↦
        nonOddCounterexampleAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
          ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
          (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j) := by
  have hterm : ∀ j : ℕ,
      nonOddCounterexampleAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j =
      ((2 : ℝ) ^ (-(5 : ℝ) / 6)) ^ j *
        nonOddCounterexampleAlpha x x (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) := fun j ↦ by
    have hz : -(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x =
        (2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) := by
      rw [show ((j : ℝ) + 1) / (3 : ℝ) = (j : ℝ) / (3 : ℝ) + (1 : ℝ) / 3 by ring,
        Real.rpow_add zero_lt_two]; ring
    rw [hz, nonOddCounterexampleAlpha_pos_mul (by positivity), mul_div_right_comm,
      two_rpow_div_three_sqrt_div_pow]
  simp_rw [hterm]
  exact (summable_geometric_of_lt_one (by positivity) two_rpow_neg_five_div_six_lt_one).mul_right _

/-- No `(3, 1)`-radical mapping `A : ℝ → ℝ` can agree with `nonOddCounterexamplePhi` on `[0, ∞)`. -/
theorem not_exists_radicalMapping_eq_nonOddCounterexamplePhi_nonneg :
    ¬ ∃ A : ℝ → ℝ,
      IsRadicalMapping 3 1 A ∧ ∀ x : ℝ, 0 ≤ x → |nonOddCounterexamplePhi x - A x| = 0 := by
  rintro ⟨A, hA_rad, hA_eq⟩
  have hA1 : A 1 = 1 := by
    simpa using (sub_eq_zero.mp (abs_eq_zero.mp (hA_eq 1 zero_le_one))).symm
  let c : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
  have hc_nonneg : 0 ≤ c := by positivity
  have hAc_phi : A c = Real.sqrt c := by
    have h := sub_eq_zero.mp (abs_eq_zero.mp (hA_eq c hc_nonneg))
    rw [nonOddCounterexamplePhi_of_nonneg hc_nonneg] at h; exact h.symm
  have hAc_rad : A c = 2 := by
    simpa [c, hA1] using hA_rad.map_two_rpow_inv_mul ⟨1, rfl⟩ (by norm_num) 1
  have hpow6 : (Real.sqrt c) ^ (6 : ℕ) = 2 := by
    dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]; norm_num
  rw [hAc_phi.symm.trans hAc_rad] at hpow6
  norm_num at hpow6

/-- No `(3, 1)`-radical mapping `A : ℝ → ℝ` satisfies the series stability bound for
`nonOddCounterexamplePhi`, demonstrating that oddness of `ϕ` is indispensable. -/
theorem not_exists_radicalMapping_without_odd :
    ¬ ∃ A : ℝ → ℝ,
      IsRadicalMapping 3 1 A ∧
        ∀ x : ℝ,
          |nonOddCounterexamplePhi x - (1 : ℝ) • nonOddCounterexamplePhi 0 - A x| ≤
            (1 / 2 : ℝ) * ∑' j : ℕ,
              nonOddCounterexampleAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
                ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
                (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j := by
  rintro ⟨A, hA_rad, hA_bd⟩
  refine not_exists_radicalMapping_eq_nonOddCounterexamplePhi_nonneg ⟨A, hA_rad, fun x hx ↦ ?_⟩
  have hterm_zero : ∀ j : ℕ,
      nonOddCounterexampleAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j = 0 := fun j ↦ by
    let xj : ℝ := (2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x
    have hz : -(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x = -(2 : ℝ) ^ ((1 : ℝ) / 3) * xj := by
      dsimp only [xj]
      rw [show ((j : ℝ) + 1) / (3 : ℝ) = (1 : ℝ) / 3 + (j : ℝ) / (3 : ℝ) by ring,
        Real.rpow_add zero_lt_two]; ring
    rw [show (2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x = xj from rfl, hz,
      nonOddCounterexampleAlpha_dyadic_eq_zero_of_nonneg (mul_nonneg (by positivity) hx), zero_div]
  have hbd := hA_bd x
  simp only [nonOddCounterexamplePhi_zero, smul_zero, sub_zero, hterm_zero, tsum_zero,
    mul_zero] at hbd
  exact le_antisymm hbd (abs_nonneg _)

/-- Modular-space formulation of `not_exists_radicalMapping_without_odd` on
`FunctionModular.normModular ℝ ℝ`: all hypotheses of
`existsUnique_radicalMapping_without_delta2` except oddness of `ϕ` hold for
`nonOddCounterexamplePhiSpace` with `s = 3, q = 1`, yet no approximating `(3, 1)`-radical mapping
exists. -/
theorem not_exists_radicalMapping_without_odd_modular :
    ¬ ∃ A : ℝ → (FunctionModular.normModular ℝ ℝ).space,
      IsRadicalMapping 3 1 A ∧
        ∀ x : ℝ,
          FunctionModular.normModular ℝ ℝ
            ((nonOddCounterexamplePhiSpace x -
                (1 : ℝ) • nonOddCounterexamplePhiSpace 0 - A x :
                  (FunctionModular.normModular ℝ ℝ).space) : ℝ) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ,
              nonOddCounterexampleAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
                ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
                (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j) := by
  rintro ⟨A, hA_rad, hA_bd⟩
  let e : (FunctionModular.normModular ℝ ℝ).space ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofTop _ (FunctionModular.space_normModular ℝ ℝ)
  refine not_exists_radicalMapping_without_odd
    ⟨e ∘ A, (isRadicalMapping_comp_linearEquiv_iff e).mpr hA_rad, fun x ↦ ?_⟩
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑' j : ℕ,
      nonOddCounterexampleAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦
      div_nonneg (nonOddCounterexampleAlpha_nonneg _ _ _) (by positivity))
  have h := hA_bd x
  rw [FunctionModular.normModular_apply, ENNReal.ofReal_le_ofReal_iff hnonneg] at h
  simpa [e, Real.norm_eq_abs] using h

/-- No `(3, 1)`-radical mapping `A : ℝ → ℝ` satisfies a pointwise error bound
`|ϕ(x) - A(x)| ≤ C * α(x, x, -2^(1/3) x)` for any real constant `C`. -/
theorem not_exists_radicalMapping_without_odd_const_mul (C : ℝ) :
    ¬ ∃ A : ℝ → ℝ,
      IsRadicalMapping 3 1 A ∧
        ∀ x : ℝ,
          |nonOddCounterexamplePhi x - A x| ≤
            C * nonOddCounterexampleAlpha x x (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) := by
  rintro ⟨A, hA_rad, hA_bd⟩
  refine not_exists_radicalMapping_eq_nonOddCounterexamplePhi_nonneg ⟨A, hA_rad, fun x hx ↦ ?_⟩
  have hbd := hA_bd x
  rw [nonOddCounterexampleAlpha_dyadic_eq_zero_of_nonneg hx, mul_zero] at hbd
  exact le_antisymm hbd (abs_nonneg _)

/-- No `(3, 1)`-radical mapping `A : ℝ → ℝ` satisfies the fixed-point contraction error bound
`|ϕ(x) - A(x)| ≤ (1 / (2 * (1 - L))) * α(x, x, -2^(1/3) x)` at the contraction constant
`L = 2 ^ (-5 / 6) ∈ (0, 1)`, showing that oddness of `ϕ` is likewise indispensable in the
contraction stability regime. -/
theorem not_exists_radicalMapping_without_odd_contraction :
    ¬ ∃ A : ℝ → ℝ,
      IsRadicalMapping 3 1 A ∧
        ∀ x : ℝ,
          |nonOddCounterexamplePhi x - A x| ≤
            (1 / (2 * (1 - (2 : ℝ) ^ (-(5 : ℝ) / 6)))) *
              nonOddCounterexampleAlpha x x (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) :=
  not_exists_radicalMapping_without_odd_const_mul _

end NonOddCounterexample

end RadicalFunctionalEquation
