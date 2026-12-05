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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_10225.RadicalEquation

/-!
# Direct-Method Stability in Convex Modular Spaces with the $\Delta_2$-Condition

This module establishes the direct-method Hyers--Ulam stability theory for the radical functional
equation
$$\phi(x) + \phi(y) + \phi(z) = q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)$$
in $\rho$-complete convex modular spaces $Y_\rho$ satisfying the $\Delta_2$-condition, together
with the real-power corollary and concrete counterexamples illustrating an omitted factor $\theta$
in the source corollary.

## Main declarations

* `RadicalFunctionalEquation.existsUnique_radicalMapping_of_hasDelta2`: existence and uniqueness
  of a radical mapping $A : \mathbb{R} \to Y_\rho$ approximating an odd mapping $\phi$ under the
  $\Delta_2$-condition and the series/limit control hypotheses.
* `RadicalFunctionalEquation.existsUnique_radicalMapping_of_hasDelta2_int`: simultaneous variant
  when the modular inequality holds for every nonzero integer $q$ with $|q| \le 1$.
* `RadicalFunctionalEquation.existsUnique_radicalMapping_ofRealFun_of_hasDelta2`: specialization
  to finite real-valued convex modulars constructed via `FunctionModular.ofRealFun`.
* `RadicalFunctionalEquation.existsUnique_radicalMapping_rpow_of_hasDelta2`: real-power stability
  corollary for control $\theta(|x|^p + |y|^p + |z|^p)$ with $p > s \log_2(\tau^2 / 2)$.
* `RadicalFunctionalEquation.not_exists_radicalMapping_corollary22_without_theta_real`,
  `RadicalFunctionalEquation.not_exists_radicalMapping_corollary22_without_theta`: concrete
  counterexample on $\mathbb{R}$ and on `FunctionModular.normModular ℝ ℝ` showing that the factor
  $\theta$ cannot be omitted from the conclusion of the real-power stability bound.

## Source correspondence

* Section 2, Theorem 2.1 (, lines 156--251) of `arXiv:2408.10225v1`
  $\leftrightarrow$ `RadicalFunctionalEquation.existsUnique_radicalMapping_of_hasDelta2`,
  `RadicalFunctionalEquation.existsUnique_radicalMapping_of_hasDelta2_int`, and
  `RadicalFunctionalEquation.existsUnique_radicalMapping_ofRealFun_of_hasDelta2`.
* Section 2, Corollary 2.2 (lines 253--263) of `arXiv:2408.10225v1`
  $\leftrightarrow$ `RadicalFunctionalEquation.existsUnique_radicalMapping_rpow_of_hasDelta2`,
  `RadicalFunctionalEquation.not_exists_radicalMapping_corollary22_without_theta_real`, and
  `RadicalFunctionalEquation.not_exists_radicalMapping_corollary22_without_theta`.

## Formalization Notes

* Statement and proof notes on Section 2 of `arXiv:2408.10225v1`:
  1. In Theorem 2.1, "an old mapping" is a typographical error for "an odd mapping"; the
     formalization assumes `Odd s` (generalizing `Odd s ∧ 3 ≤ s`), explicit `q ≠ 0`, and handles
     both `Subsingleton ρ.space` and `Nontrivial ρ.space` (where `2 ≤ τ` is derived from
     convexity and `HasDelta2` without an extra finiteness assumption on `ρ`).
  2. In Corollary 2.2, the printed hypothesis has $\theta(|z|^p + |y|^p + |z|^p)$ instead of
     $\theta(|x|^p + |y|^p + |z|^p)$, omits the oddness hypothesis on $\phi$, and omits the factor
     $\theta$ in the final bound; `existsUnique_radicalMapping_rpow_of_hasDelta2` includes the
     missing $\theta$, while `not_exists_radicalMapping_corollary22_without_theta_real` and
     `not_exists_radicalMapping_corollary22_without_theta` refute the $\theta$-omitted bound.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace RadicalFunctionalEquation

section Helpers

private lemma two_rpow_nat_div_add (s m n : ℕ) :
    (2 : ℝ) ^ (((m + n : ℕ) : ℝ) / (s : ℝ)) =
      (2 : ℝ) ^ ((m : ℝ) / (s : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) := by
  have hexp : ((m + n : ℕ) : ℝ) / (s : ℝ) = (m : ℝ) / (s : ℝ) + (n : ℝ) / (s : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_add zero_lt_two]

private lemma div_two_rpow_div (s m n : ℕ) (x : ℝ) :
    (x / (2 : ℝ) ^ ((m : ℝ) / (s : ℝ))) / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) =
      x / (2 : ℝ) ^ (((m + n : ℕ) : ℝ) / (s : ℝ)) := by
  rw [div_div, ← two_rpow_nat_div_add]

private lemma div_two_rpow_div_inv (s j : ℕ) (x : ℝ) :
    (x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) / (2 : ℝ) ^ ((s : ℝ)⁻¹) =
      x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) := by
  have hexp : ((j : ℝ) + 1) / (s : ℝ) = (j : ℝ) / (s : ℝ) + (s : ℝ)⁻¹ := by ring
  rw [div_div, hexp, Real.rpow_add zero_lt_two]

section ModularHelpers

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

private lemma map_zero_of_odd {ϕ : ℝ → Y} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x) : ϕ 0 = 0 := by
  have h2 : (2 : ℝ) • ϕ 0 = 0 := by
    rw [two_smul]; nth_rw 2 [← neg_zero]; rw [hϕ_odd 0, add_neg_cancel]
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

private lemma two_le_of_nontrivial_hasDelta2 (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ2 : ρ.HasDelta2 τ) (hnt : Nontrivial ρ.space) : 2 ≤ τ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : ρ.space)
  exact ρ.hasDelta2_two_le hΔ2 ⟨u.1, u.2, Submodule.coe_eq_zero.not.2 hu⟩

private lemma one_step_dyadic_le (ρ : FunctionModular ℝ Y) {s : ℕ} (hs : Odd s) {q : ℝ}
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x) {α : ℝ → ℝ → ℝ → ℝ}
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
        q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (x : ℝ) :
    ρ ((ϕ x - (2 : ℝ) • ϕ (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) : ρ.space) : Y) ≤
      ENNReal.ofReal (α (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (-x)) := by
  have h0 : ϕ 0 = 0 := map_zero_of_odd hϕ_odd
  let y : ℝ := x / (2 : ℝ) ^ ((s : ℝ)⁻¹)
  have hmul : (2 : ℝ) ^ ((s : ℝ)⁻¹) * y = x := mul_div_cancel₀ x (by positivity)
  have hstep := h_approx y y (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * y)
  rw [Real.oddRoot_two_rpow_inv_cancel hs y q, h0, smul_zero, sub_zero, neg_mul, hmul,
    hϕ_odd x, ← two_smul ℝ (ϕ y), ← sub_eq_add_neg] at hstep
  have hneg : -((ϕ x - (2 : ℝ) • ϕ y : ρ.space) : Y) =
      (((2 : ℝ) • ϕ y - ϕ x : ρ.space) : Y) := by push_cast; abel
  rw [← ρ.map_neg, hneg]
  exact hstep

private noncomputable abbrev seriesTerm (τ : ℝ) (s : ℕ) (α : ℝ → ℝ → ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  (τ ^ 2 / 2) ^ (j + 1) *
    α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
      (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
      (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))

private lemma telescoping_dyadic_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} {ϕ : ℝ → ρ.space} {α : ℝ → ℝ → ℝ → ℝ}
    (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_step : ∀ x : ℝ,
      ρ ((ϕ x - (2 : ℝ) • ϕ (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (-x)))
    (n : ℕ) (x : ℝ) :
    ρ ((ϕ x - (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) : ρ.space) : Y) ≤
      ENNReal.ofReal (τ⁻¹ * ∑ j ∈ Finset.range n, seriesTerm τ s α x j) := by
  let g : ℕ → ρ.space := fun j ↦ (2 : ℝ) ^ j • ϕ (x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))
  let u : ℕ → ρ.space := fun j ↦ (2 : ℝ) ^ (2 * j + 1) •
    (ϕ (x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) -
      (2 : ℝ) • ϕ (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ))))
  let w : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hterm : ∀ j : ℕ, w j • u j = g j - g (j + 1) := fun j ↦ by
    dsimp only [w, u, g]
    rw [smul_smul, smul_sub, smul_smul]
    have hexp1 : (1 / 2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ j := by
      rw [show 2 * j + 1 = j + (j + 1) by omega, pow_add (2 : ℝ) j (j + 1), one_div, inv_pow,
        mul_comm, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [hexp1, ← pow_succ, show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring]
  have hsum_eq :
      ((ϕ x - (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) : ρ.space) : Y) =
        ∑ j ∈ Finset.range n, w j • (u j : Y) := by
    have htel : (ϕ x - (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) : ρ.space) =
        ∑ j ∈ Finset.range n, w j • u j := by
      have hg0 : g 0 = ϕ x := by simp [g]
      rw [← hg0, show (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) = g n from rfl]
      simp_rw [hterm]
      exact (Finset.sum_range_sub' g n).symm
    rw [htel, Submodule.coe_sum]; rfl
  have hw_sum : ∑ j ∈ Finset.range n, w j ≤ 1 := by
    have hsub : ∀ j : ℕ, w j = (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
      dsimp only [w]; rw [pow_succ]; ring
    simp_rw [hsub]
    rw [Finset.sum_range_sub' (fun j ↦ (1 / 2 : ℝ) ^ j) n, pow_zero]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  rw [hsum_eq]
  refine (ρ.map_sum_real_smul_le (Finset.range n) (fun _ _ ↦ by positivity) hw_sum
    (fun j ↦ (u j : Y))).trans ?_
  have hle_term : ∀ j ∈ Finset.range n,
      ENNReal.ofReal (w j) * ρ ((u j : ρ.space) : Y) ≤
        ENNReal.ofReal (τ⁻¹ * ((τ ^ 2 / 2) ^ (j + 1) *
          α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))))) := fun j _ ↦ by
    let d : ρ.space := ϕ (x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) -
      (2 : ℝ) • ϕ (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
    have hu_le : ρ ((u j : ρ.space) : Y) ≤ (ENNReal.ofReal τ) ^ (2 * j + 1) * ρ (d : Y) := by
      simpa only [u, d, Submodule.coe_smul] using
        ρ.hasDelta2_pow_two_real_smul_le hΔ2 (2 * j + 1) d.2
    have hd_le : ρ (d : Y) ≤ ENNReal.ofReal (α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ))) (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))) := by
      simpa only [d, div_two_rpow_div_inv, neg_div] using
        h_step (x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))
    refine (mul_le_mul_right (hu_le.trans (mul_le_mul_right hd_le _)) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow hΔ2.pos.le, ← ENNReal.ofReal_mul (pow_nonneg hΔ2.pos.le (2 * j + 1)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    let A : ℝ := α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
      (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ))) (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))
    change w j * (τ ^ (2 * j + 1) * A) = τ⁻¹ * ((τ ^ 2 / 2) ^ (j + 1) * A)
    dsimp only [w]
    have hτ_pow : (τ ^ 2) ^ (j + 1) = τ ^ (2 * j + 1) * τ := by
      rw [← pow_mul, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]
    rw [div_pow, one_pow, div_pow, hτ_pow]
    field_simp [hΔ2.pos.ne']
  refine (Finset.sum_le_sum hle_term).trans_eq ?_
  have hnonneg : ∀ j ∈ Finset.range n,
      0 ≤ τ⁻¹ * ((τ ^ 2 / 2) ^ (j + 1) *
        α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
          (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
          (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))) := fun j _ ↦
    mul_nonneg (inv_nonneg.2 hΔ2.pos.le) (mul_nonneg (by positivity) (hα_nonneg _ _ _))
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.mul_sum]

private lemma cauchy_dyadic_seq (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ2 : ρ.HasDelta2 τ) (hnt : Nontrivial ρ.space) {s : ℕ} {ϕ : ℝ → ρ.space}
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_step : ∀ x : ℝ,
      ρ ((ϕ x - (2 : ℝ) • ϕ (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (-x)))
    (h_sum : ∀ x : ℝ, Summable (seriesTerm τ s α x)) (x : ℝ) :
    ρ.restrictSpace.IsCauchySeq
      (fun n : ℕ ↦ (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) := by
  have h2τ : 2 ≤ τ := two_le_of_nontrivial_hasDelta2 ρ hΔ2 hnt
  have hτpos : 0 < τ := hΔ2.pos
  have htwo_div_le : 2 / τ ≤ 1 := (div_le_one hτpos).2 h2τ
  let f : ℕ → ℝ := seriesTerm τ s α x
  have hbound : ∀ m n : ℕ, m ≤ n →
      ρ.restrictSpace ((2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) -
        (2 : ℝ) ^ m • ϕ (x / (2 : ℝ) ^ ((m : ℝ) / (s : ℝ)))) ≤
        ENNReal.ofReal (τ⁻¹ * ∑ i ∈ Finset.Ico m n, f i) := fun m n hmn ↦ by
    let y : ℝ := x / (2 : ℝ) ^ ((m : ℝ) / (s : ℝ))
    let k : ℕ := n - m
    let d : ρ.space := ϕ y - (2 : ℝ) ^ k • ϕ (y / (2 : ℝ) ^ ((k : ℝ) / (s : ℝ)))
    have hdiff : ((2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) -
        (2 : ℝ) ^ m • ϕ (x / (2 : ℝ) ^ ((m : ℝ) / (s : ℝ))) : ρ.space) = (2 : ℝ) ^ m • (-d) := by
      dsimp only [d, y, k]
      rw [div_two_rpow_div, Nat.add_sub_of_le hmn, smul_neg, smul_sub, smul_smul, ← pow_add,
        Nat.add_sub_of_le hmn, neg_sub]
    rw [hdiff, ρ.restrictSpace_apply, Submodule.coe_smul]
    refine (ρ.hasDelta2_pow_two_real_smul_le hΔ2 m (-d).2).trans ?_
    rw [Submodule.coe_neg, ρ.map_neg]
    refine (mul_le_mul_right (telescoping_dyadic_le ρ hΔ2 hα_nonneg h_step k y) _).trans ?_
    rw [← ENNReal.ofReal_pow hτpos.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hscale : τ ^ m * (τ⁻¹ * ∑ j ∈ Finset.range k, (τ ^ 2 / 2) ^ (j + 1) *
          α (y / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (y / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ))) (-y / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))) =
        τ⁻¹ * (2 / τ) ^ m * ∑ j ∈ Finset.range k, f (m + j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiv1 : y / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) =
          x / (2 : ℝ) ^ ((((m + j : ℕ) : ℝ) + 1) / (s : ℝ)) := by
        dsimp only [y]
        rw [div_div, show (((m + j : ℕ) : ℝ) + 1) / (s : ℝ) =
          (m : ℝ) / (s : ℝ) + ((j : ℝ) + 1) / (s : ℝ) by push_cast; ring, Real.rpow_add zero_lt_two]
      have hdiv2 : -y / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) =
          -x / (2 : ℝ) ^ (((m + j : ℕ) : ℝ) / (s : ℝ)) := by
        dsimp only [y]; rw [neg_div, neg_div, div_two_rpow_div]
      rw [hdiv1, hdiv2]
      let A : ℝ := α (x / (2 : ℝ) ^ ((((m + j : ℕ) : ℝ) + 1) / (s : ℝ)))
        (x / (2 : ℝ) ^ ((((m + j : ℕ) : ℝ) + 1) / (s : ℝ)))
        (-x / (2 : ℝ) ^ (((m + j : ℕ) : ℝ) / (s : ℝ)))
      change τ ^ m * (τ⁻¹ * ((τ ^ 2 / 2) ^ (j + 1) * A)) =
        τ⁻¹ * (2 / τ) ^ m * ((τ ^ 2 / 2) ^ (m + j + 1) * A)
      have hpow : (τ ^ 2 / 2) ^ (m + j + 1) = (τ ^ 2 / 2) ^ m * (τ ^ 2 / 2) ^ (j + 1) := by
        rw [← pow_add, Nat.add_assoc]
      have hτ2m : (τ ^ 2) ^ m = τ ^ m * τ ^ m := by rw [← pow_mul, two_mul, pow_add]
      rw [hpow, div_pow (2 : ℝ) τ m, div_pow (τ ^ 2) 2 m, hτ2m]
      field_simp [hτpos.ne']
    rw [hscale, ← Finset.sum_Ico_eq_sum_range (f := f) m n, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hα_nonneg _ _ _))
        (pow_le_one₀ (by positivity) htwo_div_le))
      (inv_nonneg.2 hτpos.le)
  rw [ρ.restrictSpace.isCauchySeq_iff_gt]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact ⟨0, fun m _ n hn ↦ (hbound m n hn.le).trans_lt ENNReal.ofReal_lt_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h_sum x).hasSum.tendsto_sum_nat.cauchySeq
      (τ * ε.toReal) (mul_pos hτpos hε_pos)
    refine ⟨N, fun m hm n hmn ↦ (hbound m n hmn.le).trans_lt ?_⟩
    have hlt : ∑ i ∈ Finset.Ico m n, f i < τ * ε.toReal := by
      rw [Finset.sum_Ico_eq_sub f hmn.le]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n (hm.trans hmn.le) m hm)
    have hlt' : τ⁻¹ * ∑ i ∈ Finset.Ico m n, f i < ε.toReal := by
      simpa [inv_mul_cancel_left₀ hτpos.ne'] using mul_lt_mul_of_pos_left hlt (inv_pos.2 hτpos)
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos |>.2 hlt').trans_eq (ENNReal.ofReal_toReal htop)

private lemma dyadic_limit_bound (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} {ϕ A : ℝ → ρ.space} {α : ℝ → ℝ → ℝ → ℝ}
    (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_step : ∀ x : ℝ,
      ρ ((ϕ x - (2 : ℝ) • ϕ (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (x / (2 : ℝ) ^ ((s : ℝ)⁻¹)) (-x)))
    (h_sum : ∀ x : ℝ, Summable (seriesTerm τ s α x))
    (h_tend : ∀ x : ℝ, ρ.restrictSpace.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (A x))
    (x : ℝ) :
    ρ ((ϕ x - A x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, seriesTerm τ s α x j) := by
  let f : ℕ → ℝ := seriesTerm τ s α x
  let u : ℕ → ρ.space := fun n : ℕ ↦ (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
  have hle_n : ∀ n : ℕ,
      ρ ((ϕ x - A x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j ∈ Finset.range n, f j) +
          ENNReal.ofReal (τ / 2) * ρ ((u n - A x : ρ.space) : Y) := fun n ↦ by
    have hsplit : ((ϕ x - A x : ρ.space) : Y) =
        (1 / 2 : ℝ) • ((2 : ℝ) • ((ϕ x - u n : ρ.space) : Y)) +
          (1 / 2 : ℝ) • ((2 : ℝ) • ((u n - A x : ρ.space) : Y)) := by
      rw [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul]
      push_cast; abel
    rw [hsplit]
    refine (ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
    let S : ℝ := ∑ j ∈ Finset.range n, f j
    have htel : ρ ((ϕ x - u n : ρ.space) : Y) ≤ ENNReal.ofReal (τ⁻¹ * S) :=
      telescoping_dyadic_le ρ hΔ2 hα_nonneg h_step n x
    refine (add_le_add (mul_le_mul_right (hΔ2.two_real_smul_le (ϕ x - u n).2) _)
      (mul_le_mul_right (hΔ2.two_real_smul_le (u n - A x).2) _)).trans ?_
    have hleft : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal τ * ρ ((ϕ x - u n : ρ.space) : Y)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * S) := by
      refine (mul_le_mul_right (mul_le_mul_right htel _) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hΔ2.pos.le, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; rw [mul_inv_cancel_left₀ hΔ2.pos.ne']
    have hright : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal τ * ρ ((u n - A x : ρ.space) : Y)) =
        ENNReal.ofReal (τ / 2) * ρ ((u n - A x : ρ.space) : Y) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * τ = τ / 2 by ring]
    exact add_le_add hleft hright.le
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j ∈ Finset.range n, f j))
      Filter.atTop (𝓝 (ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j, f j))) := by
    simpa only [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h_sum x).hasSum.tendsto_sum_nat)
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (τ / 2) * ρ ((u n - A x : ρ.space) : Y))
      Filter.atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (τ / 2))
      (ρ.restrictSpace.tendsto_iff.1 (h_tend x)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at hmul
  have ht := ht1.add ht2
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall hle_n)

private lemma isRadicalMapping_of_dyadic_limit (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ A : ℝ → ρ.space} {α : ℝ → ℝ → ℝ → ℝ}
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
        q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      τ ^ n * α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (𝓝 0))
    (h_tend : ∀ x : ℝ, ρ.restrictSpace.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (A x)) :
    IsRadicalMapping s q A := by
  rw [isRadicalMapping_iff]
  intro x y z
  let r : ℝ := Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)
  let u : ℕ → ℝ → ρ.space := fun (n : ℕ) (t : ℝ) ↦
    (2 : ℝ) ^ n • ϕ (t / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
  let D : ρ.space := A x + A y + A z - q • A r
  have hle_n : ∀ n : ℕ,
      ρ (((1 / 5 : ℝ) • D : ρ.space) : Y) ≤
        ENNReal.ofReal (1 / 5) * ρ ((u n x - A x : ρ.space) : Y) +
        ENNReal.ofReal (1 / 5) * ρ ((u n y - A y : ρ.space) : Y) +
        ENNReal.ofReal (1 / 5) * ρ ((u n z - A z : ρ.space) : Y) +
        ENNReal.ofReal (1 / 5) * ρ ((u n r - A r : ρ.space) : Y) +
        ENNReal.ofReal (1 / 5) * ENNReal.ofReal (τ ^ n *
          α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
            (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
            (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) := fun n ↦ by
    let v : Fin 5 → ρ.space := ![A x - u n x, A y - u n y, A z - u n z,
      q • (u n r - A r), u n x + u n y + u n z - q • u n r]
    have hv_sum : (((1 / 5 : ℝ) • D : ρ.space) : Y) =
        ∑ i : Fin 5, (1 / 5 : ℝ) • (v i : Y) := by
      rw [← Finset.smul_sum, Submodule.coe_smul]; congr 1
      rw [Fin.sum_univ_five]; dsimp only [v, D]; push_cast; rw [smul_sub]; abel
    rw [hv_sum]
    refine (ρ.map_sum_real_smul_le Finset.univ (fun _ _ ↦ by norm_num)
      (by norm_num) (fun i ↦ (v i : Y))).trans ?_
    rw [Fin.sum_univ_five]
    have h3 : ρ ((v 3 : ρ.space) : Y) ≤ ρ ((u n r - A r : ρ.space) : Y) := by
      simpa [v] using ρ.mono_smul_of_norm_le (c₁ := q) (c₂ := (1 : ℝ))
        (by simpa using hq1) ((u n r - A r : ρ.space) : Y)
    have h4 : ρ ((v 4 : ρ.space) : Y) ≤ ENNReal.ofReal (τ ^ n *
        α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
          (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) := by
      let c : ℝ := (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))
      let w : ρ.space := ϕ (x / c) + ϕ (y / c) + ϕ (z / c) - q • ϕ (r / c)
      have hv4 : ((v 4 : ρ.space) : Y) = ((2 : ℝ) ^ n : ℝ) • (w : Y) := by
        dsimp only [v, u, w, c]; push_cast
        rw [smul_sub, smul_add, smul_add, smul_comm ((2 : ℝ) ^ n) q]
      have hrad : Real.oddRoot s (((x / c) ^ s + (y / c) ^ s + (z / c) ^ s) / q) = r / c := by
        have hc0 : c ^ s ≠ 0 := by positivity
        have hpow : (r / c) ^ s = ((x / c) ^ s + (y / c) ^ s + (z / c) ^ s) / q := by
          rw [div_pow, Real.pow_oddRoot hs, eq_div_iff hq0]
          simp only [div_pow]
          field_simp [hq0, hc0]
        rw [← hpow, Real.oddRoot_pow hs]
      have hw_le : ρ (w : Y) ≤ ENNReal.ofReal (α (x / c) (y / c) (z / c)) := by
        have hstep := h_approx (x / c) (y / c) (z / c)
        rwa [hrad] at hstep
      rw [hv4]
      exact (ρ.hasDelta2_pow_two_real_smul_le hΔ2 n w.2).trans
        ((mul_le_mul_right hw_le _).trans_eq
          (by rw [← ENNReal.ofReal_pow hΔ2.pos.le, ← ENNReal.ofReal_mul (pow_nonneg hΔ2.pos.le n)]))
    rw [show ρ ((v 0 : ρ.space) : Y) = ρ ((u n x - A x : ρ.space) : Y) by
          simpa [v] using ρ.map_sub_rev (A x : Y) (u n x : Y),
        show ρ ((v 1 : ρ.space) : Y) = ρ ((u n y - A y : ρ.space) : Y) by
          simpa [v] using ρ.map_sub_rev (A y : Y) (u n y : Y),
        show ρ ((v 2 : ρ.space) : Y) = ρ ((u n z - A z : ρ.space) : Y) by
          simpa [v] using ρ.map_sub_rev (A z : Y) (u n z : Y)]
    gcongr
  have ht_u : ∀ t : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / 5) * ρ ((u n t - A t : ρ.space) : Y))
        Filter.atTop (𝓝 0) := fun t ↦ by
    have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 5))
      (ρ.restrictSpace.tendsto_iff.1 (h_tend t)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at hmul
  have ht_α : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / 5) * ENNReal.ofReal (τ ^ n *
      α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))))) Filter.atTop (𝓝 0) := by
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (τ ^ n *
        α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
          (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))))) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (h_lim x y z)
    have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 5)) hlim0
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at hmul
  have ht_rhs := ((((ht_u x).add (ht_u y)).add (ht_u z)).add (ht_u r)).add ht_α
  simp only [add_zero] at ht_rhs
  have hzero_ρ : ρ (((1 / 5 : ℝ) • D : ρ.space) : Y) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto ht_rhs (Eventually.of_forall hle_n))
  have hzero_D : (D : Y) = 0 :=
    (smul_eq_zero.1 ((ρ.map_eq_zero_iff _).1 hzero_ρ)).resolve_left (by norm_num)
  exact sub_eq_zero.1 (Subtype.coe_injective hzero_D)

private lemma eq_of_dyadic_bound (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ2 : ρ.HasDelta2 τ) (hnt : Nontrivial ρ.space) {s : ℕ} {ϕ A A' : ℝ → ρ.space}
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_sum : ∀ x : ℝ, Summable (seriesTerm τ s α x))
    (hA_scale : ∀ n : ℕ, ∀ x : ℝ,
      ((2 : ℝ) ^ n) • A (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) = A x)
    (hA'_scale : ∀ n : ℕ, ∀ x : ℝ,
      ((2 : ℝ) ^ n) • A' (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) = A' x)
    (hA_bd : ∀ x : ℝ, ρ ((ϕ x - A x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, seriesTerm τ s α x j))
    (hA'_bd : ∀ x : ℝ, ρ ((ϕ x - A' x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, seriesTerm τ s α x j)) :
    A = A' := by
  have h2τ : 2 ≤ τ := two_le_of_nontrivial_hasDelta2 ρ hΔ2 hnt
  have hτpos : 0 < τ := hΔ2.pos
  have htwo_div_le : 2 / τ ≤ 1 := (div_le_one hτpos).2 h2τ
  funext x
  let f : ℕ → ℝ := seriesTerm τ s α x
  have hle_n : ∀ n : ℕ,
      ρ ((A x - A' x : ρ.space) : Y) ≤ ENNReal.ofReal ((τ / 2) * ∑' j : ℕ, f (j + n)) := fun n ↦ by
    let y : ℝ := x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))
    have hsplit : ((A x - A' x : ρ.space) : Y) =
        (1 / 2 : ℝ) • ((2 : ℝ) ^ (n + 1) • ((A y - ϕ y : ρ.space) : Y)) +
          (1 / 2 : ℝ) • ((2 : ℝ) ^ (n + 1) • ((ϕ y - A' y : ρ.space) : Y)) := by
      rw [smul_smul, smul_smul, pow_succ',
        show (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ n) = (2 : ℝ) ^ n by ring, ← smul_add]
      have hsub_eq : ((A y - ϕ y : ρ.space) : Y) + ((ϕ y - A' y : ρ.space) : Y) =
          ((A y - A' y : ρ.space) : Y) := by push_cast; abel
      rw [hsub_eq, ← Submodule.coe_smul, smul_sub, hA_scale n x, hA'_scale n x]
    rw [hsplit]
    refine (ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
    have h1 : ρ ((2 : ℝ) ^ (n + 1) • ((A y - ϕ y : ρ.space) : Y)) ≤
        (ENNReal.ofReal τ) ^ (n + 1) * ρ ((ϕ y - A y : ρ.space) : Y) := by
      rw [← ρ.map_neg ((ϕ y - A y : ρ.space) : Y),
        show -((ϕ y - A y : ρ.space) : Y) = ((A y - ϕ y : ρ.space) : Y) by push_cast; abel]
      exact ρ.hasDelta2_pow_two_real_smul_le hΔ2 (n + 1) (A y - ϕ y).2
    have h2 : ρ ((2 : ℝ) ^ (n + 1) • ((ϕ y - A' y : ρ.space) : Y)) ≤
        (ENNReal.ofReal τ) ^ (n + 1) * ρ ((ϕ y - A' y : ρ.space) : Y) :=
      ρ.hasDelta2_pow_two_real_smul_le hΔ2 (n + 1) (ϕ y - A' y).2
    let Sy : ℝ := ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
      α (y / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (y / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ))) (-y / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))
    have hSy_nonneg : 0 ≤ Sy :=
      tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hα_nonneg _ _ _)
    have hquarter : ENNReal.ofReal (1 / 2) *
          ((ENNReal.ofReal τ) ^ (n + 1) * ENNReal.ofReal ((1 / 2 : ℝ) * Sy)) =
        ENNReal.ofReal ((1 / 4 : ℝ) * τ ^ (n + 1) * Sy) := by
      rw [← ENNReal.ofReal_pow hτpos.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    refine (add_le_add (mul_le_mul_right (h1.trans (mul_le_mul_right (hA_bd y) _)) _)
      (mul_le_mul_right (h2.trans (mul_le_mul_right (hA'_bd y) _)) _)).trans ?_
    rw [hquarter, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (1 / 4 : ℝ) * τ ^ (n + 1) * Sy + (1 / 4 : ℝ) * τ ^ (n + 1) * Sy =
        (1 / 2 : ℝ) * τ ^ (n + 1) * Sy by ring]
    apply ENNReal.ofReal_le_ofReal
    have hterm_eq : (1 / 2 : ℝ) * τ ^ (n + 1) * Sy =
        (2 / τ) ^ n * ((τ / 2) * ∑' j : ℕ, f (j + n)) := by
      dsimp only [Sy]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hdiv1 : y / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)) =
          x / (2 : ℝ) ^ ((((j + n : ℕ) : ℝ) + 1) / (s : ℝ)) := by
        dsimp only [y]
        rw [div_div, show (((j + n : ℕ) : ℝ) + 1) / (s : ℝ) =
          (n : ℝ) / (s : ℝ) + ((j : ℝ) + 1) / (s : ℝ) by push_cast; ring, Real.rpow_add zero_lt_two]
      have hdiv2 : -y / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)) =
          -x / (2 : ℝ) ^ (((j + n : ℕ) : ℝ) / (s : ℝ)) := by
        dsimp only [y]; rw [neg_div, neg_div, div_two_rpow_div, Nat.add_comm n j]
      rw [hdiv1, hdiv2]
      let A_jn : ℝ := α (x / (2 : ℝ) ^ ((((j + n : ℕ) : ℝ) + 1) / (s : ℝ)))
        (x / (2 : ℝ) ^ ((((j + n : ℕ) : ℝ) + 1) / (s : ℝ)))
        (-x / (2 : ℝ) ^ (((j + n : ℕ) : ℝ) / (s : ℝ)))
      change (1 / 2 : ℝ) * τ ^ (n + 1) * ((τ ^ 2 / 2) ^ (j + 1) * A_jn) =
        (2 / τ) ^ n * ((τ / 2) * ((τ ^ 2 / 2) ^ (j + n + 1) * A_jn))
      have hpow : (τ ^ 2 / 2) ^ (j + n + 1) = (τ ^ 2 / 2) ^ n * (τ ^ 2 / 2) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      have hτ2n : (τ ^ 2) ^ n = τ ^ n * τ ^ n := by rw [← pow_mul, two_mul, pow_add]
      rw [hpow, div_pow (2 : ℝ) τ n, div_pow (τ ^ 2) 2 n, hτ2n, pow_succ' τ n]
      field_simp [hτpos.ne']
    rw [hterm_eq]
    exact mul_le_of_le_one_left
      (mul_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (hα_nonneg _ _ _)))
      (pow_le_one₀ (by positivity) htwo_div_le)
  have ht_tail : Filter.Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) Filter.atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) =
        fun n : ℕ ↦ (∑' i : ℕ, f i) - ∑ i ∈ Finset.range n, f i :=
      funext fun n ↦ eq_sub_of_add_eq' ((h_sum x).sum_add_tsum_nat_add n)
    rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' i : ℕ, f i)).sub (h_sum x).hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have ht_rhs : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((τ / 2) * ∑' j : ℕ, f (j + n)))
      Filter.atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := τ / 2)).mul ht_tail
    rw [mul_zero] at hm
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hm
  have hzero : ρ ((A x - A' x : ρ.space) : Y) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto ht_rhs (Eventually.of_forall hle_n))
  exact sub_eq_zero.1 (Subtype.coe_injective ((ρ.map_eq_zero_iff _).1 hzero))

end ModularHelpers

private lemma counterexample_defect_le (x y z : ℝ) :
    |(20 * x * |x| ^ 3) + (20 * y * |y| ^ 3) + (20 * z * |z| ^ 3) -
      (1 : ℝ) • (20 * Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1) *
        |Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1)| ^ 3)| ≤
      120 * (|x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) + |z| ^ (4 : ℝ)) := by
  rw [one_smul, div_one]
  let w : ℝ := Real.oddRoot 3 (x ^ 3 + y ^ 3 + z ^ 3)
  have hw3 : w ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := Real.pow_oddRoot ⟨1, rfl⟩ _
  let M : ℝ := max |x| (max |y| |z|)
  have hxM : |x| ≤ M := le_max_left _ _
  have hyM : |y| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hzM : |z| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hw_pow3 : |w| ^ 3 ≤ 3 * M ^ 3 := by
    rw [← abs_pow, hw3]
    calc
      |x ^ 3 + y ^ 3 + z ^ 3| ≤ |x ^ 3 + y ^ 3| + |z ^ 3| := abs_add_le _ _
      _ ≤ (|x ^ 3| + |y ^ 3|) + |z ^ 3| := by gcongr; exact abs_add_le _ _
      _ = |x| ^ 3 + |y| ^ 3 + |z| ^ 3 := by simp only [abs_pow]
      _ ≤ M ^ 3 + M ^ 3 + M ^ 3 := by gcongr
      _ = 3 * M ^ 3 := by ring
  have hw_pow4 : |w| ^ 4 ≤ 5 * M ^ 4 := by
    have hM0 : 0 ≤ M := (abs_nonneg x).trans hxM
    have hpow12 : (|w| ^ 4) ^ 3 ≤ (5 * M ^ 4) ^ 3 := by
      calc
        (|w| ^ 4) ^ 3 = (|w| ^ 3) ^ 4 := by ring
        _ ≤ (3 * M ^ 3) ^ 4 := by gcongr
        _ = 81 * M ^ 12 := by ring
        _ ≤ 125 * M ^ 12 := by nlinarith [pow_nonneg hM0 12]
        _ = (5 * M ^ 4) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 hpow12
  have hM4 : M ^ 4 ≤ |x| ^ 4 + |y| ^ 4 + |z| ^ 4 := by
    dsimp only [M]
    rcases max_choice |x| (max |y| |z|) with h | h
    · rw [h]; linarith [pow_nonneg (abs_nonneg y) 4, pow_nonneg (abs_nonneg z) 4]
    · rw [h]
      rcases max_choice |y| |z| with h' | h'
      · rw [h']; linarith [pow_nonneg (abs_nonneg x) 4, pow_nonneg (abs_nonneg z) 4]
      · rw [h']; linarith [pow_nonneg (abs_nonneg x) 4, pow_nonneg (abs_nonneg y) 4]
  have hphi_abs : ∀ t : ℝ, |20 * t * |t| ^ 3| = 20 * |t| ^ 4 := fun t ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_pow, abs_abs]; ring
  have hrpow4 : ∀ t : ℝ, |t| ^ (4 : ℝ) = |t| ^ 4 := fun t ↦ by norm_cast
  rw [hrpow4 x, hrpow4 y, hrpow4 z]
  calc
    |(20 * x * |x| ^ 3) + (20 * y * |y| ^ 3) + (20 * z * |z| ^ 3) - (20 * w * |w| ^ 3)| ≤
        |20 * x * |x| ^ 3| + |20 * y * |y| ^ 3| + |20 * z * |z| ^ 3| + |20 * w * |w| ^ 3| := by
      have h1 := abs_sub ((20 * x * |x| ^ 3) + (20 * y * |y| ^ 3) + (20 * z * |z| ^ 3))
        (20 * w * |w| ^ 3)
      have h2 := abs_add_le ((20 * x * |x| ^ 3) + (20 * y * |y| ^ 3)) (20 * z * |z| ^ 3)
      have h3 := abs_add_le (20 * x * |x| ^ 3) (20 * y * |y| ^ 3)
      linarith
    _ = 20 * (|x| ^ 4 + |y| ^ 4 + |z| ^ 4) + 20 * |w| ^ 4 := by
      rw [hphi_abs x, hphi_abs y, hphi_abs z, hphi_abs w]; ring
    _ ≤ 20 * (|x| ^ 4 + |y| ^ 4 + |z| ^ 4) + 20 * (5 * M ^ 4) := by gcongr
    _ ≤ 120 * (|x| ^ 4 + |y| ^ 4 + |z| ^ 4) := by nlinarith

end Helpers

section MainTheorems

/-- Existence and uniqueness of an approximating radical mapping $A : \mathbb{R} \to Y_\rho$
in a $\rho$-complete convex modular space satisfying the $\Delta_2$-condition with constant $\tau$,
for an odd mapping $\phi : \mathbb{R} \to Y_\rho$ satisfying the approximate radical functional
inequality controlled by $\alpha : \mathbb{R}^3 \to [0, \infty)$. -/
theorem existsUnique_radicalMapping_of_hasDelta2 {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (h_compl : ρ.IsCompleteSpace)
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s)
    {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
        q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      τ ^ n * α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (𝓝 0))
    (h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ (τ ^ 2 / 2) ^ (j + 1) *
      α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))))) :
    ∃! A : ℝ → ρ.space, IsRadicalMapping s q A ∧
      ∀ x : ℝ, ρ ((ϕ x - A x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
          α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))) := by
  by_cases hsub : Subsingleton ρ.space
  · refine ⟨0, ⟨isRadicalMapping_zero s q, fun x ↦ ?_⟩, fun A' _ ↦ ?_⟩
    · rw [Subsingleton.elim (ϕ x - (0 : ℝ → ρ.space) x) 0, Submodule.coe_zero, ρ.map_zero]
      exact zero_le
    · funext x; exact Subsingleton.elim _ _
  · have hnt : Nontrivial ρ.space := not_subsingleton_iff_nontrivial.1 hsub
    have h_step := one_step_dyadic_le ρ hs hϕ_odd h_approx
    have h_exists : ∀ x : ℝ, ∃ v : ρ.space, ρ.restrictSpace.Tendsto
        (fun n : ℕ ↦ (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop v :=
      fun x ↦ (ρ.isCompleteSpace_iff_subtype.1 h_compl) _
        (cauchy_dyadic_seq ρ hΔ2 hnt hα_nonneg h_step h_sum x)
    let A : ℝ → ρ.space := fun x ↦ Classical.choose (h_exists x)
    have h_tend : ∀ x : ℝ, ρ.restrictSpace.Tendsto
        (fun n : ℕ ↦ (2 : ℝ) ^ n • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (A x) :=
      fun x ↦ Classical.choose_spec (h_exists x)
    have hA_rad : IsRadicalMapping s q A :=
      isRadicalMapping_of_dyadic_limit ρ hΔ2 hs hq0 hq1 h_approx h_lim h_tend
    have hA_bd := dyadic_limit_bound ρ hΔ2 hα_nonneg h_step h_sum h_tend
    refine ⟨A, ⟨hA_rad, hA_bd⟩, fun A' ⟨hA'_rad, hA'_bd⟩ ↦ ?_⟩
    exact (eq_of_dyadic_bound ρ hΔ2 hnt hα_nonneg h_sum
      (fun n x ↦ hA_rad.two_pow_smul_map_div hs hq1 n x)
      (fun n x ↦ hA'_rad.two_pow_smul_map_div hs hq1 n x) hA_bd hA'_bd).symm

/-- Simultaneous integer-$q$ version of the direct-method stability theorem: if the modular
inequality holds for every nonzero integer $q$ with $|q| \le 1$, then there exists a unique mapping
$A : \mathbb{R} \to Y_\rho$ satisfying both the $(s, q)$-radical equation simultaneously for all
such integers $q$ and the modular approximation bound. -/
theorem existsUnique_radicalMapping_of_hasDelta2_int {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (h_compl : ρ.IsCompleteSpace)
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ q : ℤ, q ≠ 0 → |q| ≤ 1 → ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
        (q : ℝ) • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / (q : ℝ))) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      τ ^ n * α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (𝓝 0))
    (h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ (τ ^ 2 / 2) ^ (j + 1) *
      α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))))) :
    ∃! A : ℝ → ρ.space,
      (∀ q : ℤ, q ≠ 0 → |q| ≤ 1 → IsRadicalMapping s (q : ℝ) A) ∧
      ∀ x : ℝ, ρ ((ϕ x - A x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
          α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))) := by
  obtain ⟨A, ⟨hA1_rad, hA_bd⟩, hA1_uniq⟩ :=
    existsUnique_radicalMapping_of_hasDelta2 ρ h_compl hΔ2 hs one_ne_zero (by norm_num)
      hϕ_odd hα_nonneg (by simpa using h_approx 1 one_ne_zero (by norm_num)) h_lim h_sum
  refine ⟨A, ⟨fun q hq0 hq1 ↦ ?_, hA_bd⟩, fun A' ⟨hA'_rad, hA'_bd⟩ ↦
    hA1_uniq A' ⟨by simpa using hA'_rad 1 one_ne_zero (by norm_num), hA'_bd⟩⟩
  have hq1' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq1
  obtain ⟨Aq, ⟨hAq_rad, hAq_bd⟩, -⟩ :=
    existsUnique_radicalMapping_of_hasDelta2 ρ h_compl hΔ2 hs (Int.cast_ne_zero.2 hq0) hq1'
      hϕ_odd hα_nonneg (h_approx q hq0 hq1) h_lim h_sum
  by_cases hsub : Subsingleton ρ.space
  · exact Subsingleton.elim A Aq ▸ hAq_rad
  · exact eq_of_dyadic_bound ρ hΔ2 (not_subsingleton_iff_nontrivial.1 hsub) hα_nonneg h_sum
      (fun n x ↦ hA1_rad.two_pow_smul_map_div hs (by norm_num) n x)
      (fun n x ↦ hAq_rad.two_pow_smul_map_div hs hq1' n x) hA_bd hAq_bd ▸ hAq_rad

/-- Specialization of the direct-method stability theorem to a finite real-valued convex
functional `ρ₀ : Y → ℝ` satisfying `ρ₀ (-u) = ρ₀ u`, `ρ₀`-completeness, and the
$\Delta_2$-inequality `ρ₀ (2 • u) ≤ τ * ρ₀ u`, with all modular bounds expressed directly in `ℝ`. -/
theorem existsUnique_radicalMapping_ofRealFun_of_hasDelta2 {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ρ₀ : Y → ℝ) (h_nonneg : ∀ u : Y, 0 ≤ ρ₀ u) (h_zero : ∀ u : Y, ρ₀ u = 0 ↔ u = 0)
    (h_neg : ∀ u : Y, ρ₀ (-u) = ρ₀ u)
    (h_conv : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
      ρ₀ (a • u + b • v) ≤ a * ρ₀ u + b * ρ₀ v)
    (h_compl : ∀ u : ℕ → Y,
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0) →
      ∃ x : Y, Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0))
    {τ : ℝ} (hτ_pos : 0 < τ) (hΔ2 : ∀ u : Y, ρ₀ ((2 : ℝ) • u) ≤ τ * ρ₀ u)
    {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → Y} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    (h_approx : ∀ x y z : ℝ,
      ρ₀ (ϕ x + ϕ y + ϕ z - q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))) ≤ α x y z)
    (h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
      τ ^ n * α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
        (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (𝓝 0))
    (h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ (τ ^ 2 / 2) ^ (j + 1) *
      α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
        (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))))) :
    ∃! A : ℝ → Y, IsRadicalMapping s q A ∧
      ∀ x : ℝ, ρ₀ (ϕ x - A x) ≤
        (1 / 2 : ℝ) * ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
          α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) := by
  have h_unit : ∀ {c : ℝ}, ‖c‖ = 1 → ∀ u : Y, ρ₀ (c • u) = ρ₀ u := fun {c} hc u ↦ by
    rcases abs_eq zero_le_one |>.1 (by simpa [Real.norm_eq_abs] using hc) with rfl | rfl
    · simp
    · simp [h_neg u]
  have h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
      ρ₀ ((RCLike.ofReal a : ℝ) • u + (RCLike.ofReal b : ℝ) • v) ≤ ρ₀ u + ρ₀ v := by
    intro a b ha hb hab u v
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    exact (h_conv ha hb hab u v).trans (by
      calc a * ρ₀ u + b * ρ₀ v ≤ 1 * ρ₀ u + 1 * ρ₀ v := by gcongr <;> exact h_nonneg _
        _ = ρ₀ u + ρ₀ v := by ring)
  let ρ : FunctionModular ℝ Y := FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
  have hρ_conv : ρ.IsConvex := FunctionModular.isConvex_ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
    (fun {a b} ha hb hab u v ↦ h_conv ha hb hab u v)
  have hspace : ρ.space = ⊤ :=
    ρ.space_eq_top_of_ne_top
      (fun u ↦ FunctionModular.ofRealFun_ne_top ρ₀ h_nonneg h_zero h_unit h_add u)
  let e : ρ.space ≃ₗ[ℝ] Y :=
    { toFun := fun u ↦ u.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun u ↦ ⟨u, hspace ▸ Submodule.mem_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hρ_compl : ρ.IsCompleteSpace := by
    rw [ρ.isCompleteSpace_def, ρ.isComplete_iff]
    intro u _ hc
    have hc' : Filter.Tendsto (fun p : ℕ × ℕ ↦ ENNReal.ofReal (ρ₀ (u p.1 - u p.2)))
        Filter.atTop (𝓝 0) := by
      simpa [ρ.isCauchySeq_def, ρ, FunctionModular.ofRealFun_apply] using hc
    obtain ⟨x, hx⟩ := h_compl u (by
      simpa [Function.comp_def, ENNReal.toReal_ofReal (h_nonneg _)] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hc')
    refine ⟨x, hspace ▸ Submodule.mem_top, ρ.tendsto_iff.2 ?_⟩
    simpa [Function.comp_def, ρ, FunctionModular.ofRealFun_apply] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hx
  have hρ_Δ2 : ρ.HasDelta2 τ := ρ.hasDelta2_iff.2 ⟨hτ_pos, fun u _ ↦ by
    simp only [ρ, FunctionModular.ofRealFun_apply]
    refine (ENNReal.ofReal_le_ofReal (hΔ2 u)).trans_eq ?_
    rw [ENNReal.ofReal_mul hτ_pos.le]⟩
  let ϕ_sub : ℝ → ρ.space := fun x ↦ e.symm (ϕ x)
  have hϕ_sub_odd : ∀ x : ℝ, ϕ_sub (-x) = -ϕ_sub x := fun x ↦
    e.injective (by simp [ϕ_sub, e, hϕ_odd x])
  have h_sub_approx : ∀ x y z : ℝ,
      ρ ((ϕ_sub x + ϕ_sub y + ϕ_sub z -
        q • ϕ_sub (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z) := fun x y z ↦ by
    simp only [ρ, FunctionModular.ofRealFun_apply, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, ϕ_sub, e]
    exact ENNReal.ofReal_le_ofReal (h_approx x y z)
  obtain ⟨A_sub, ⟨hA_sub_rad, hA_sub_bd⟩, hA_sub_uniq⟩ :=
    existsUnique_radicalMapping_of_hasDelta2 ρ hρ_compl hρ_Δ2 hs hq0 hq1 hϕ_sub_odd hα_nonneg
      h_sub_approx h_lim h_sum
  refine ⟨e ∘ A_sub, ⟨(isRadicalMapping_comp_linearEquiv_iff e).2 hA_sub_rad, fun x ↦ ?_⟩,
    fun A ⟨hA_rad, hA_bd⟩ ↦ ?_⟩
  · have hbound := hA_sub_bd x
    have hrhs_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
        α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
          (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
          (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (hα_nonneg _ _ _))
    simp only [ρ, FunctionModular.ofRealFun_apply, Submodule.coe_sub, ϕ_sub, e,
      Function.comp_apply] at hbound ⊢
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).1 hbound
  · have heq := hA_sub_uniq (e.symm ∘ A) ⟨(isRadicalMapping_comp_linearEquiv_iff e.symm).2 hA_rad,
      fun x ↦ by
        simp only [ρ, FunctionModular.ofRealFun_apply, Submodule.coe_sub, ϕ_sub, e,
          Function.comp_apply]
        exact ENNReal.ofReal_le_ofReal (hA_bd x)⟩
    funext x
    exact congrArg e (congr_fun heq x)

/-- Real-power stability corollary under the $\Delta_2$-condition: for $\theta > 0$ and
$p > s \log_2(\tau^2 / 2)$, any odd mapping $\phi : \mathbb{R} \to Y_\rho$ whose radical
equation defect is bounded by $\theta(|x|^p + |y|^p + |z|^p)$ is uniquely approximated by a
radical mapping $A : \mathbb{R} \to Y_\rho$ with modular error bounded by
$$\frac{\theta(2 + 2^{p/s})\tau^2}{2(2^{p/s + 1} - \tau^2)} |x|^p.$$ -/
theorem existsUnique_radicalMapping_rpow_of_hasDelta2 {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (h_compl : ρ.IsCompleteSpace)
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s)
    {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {θ p : ℝ} (hθ : 0 < θ) (hp : (s : ℝ) * Real.logb 2 (τ ^ 2 / 2) < p)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
        q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (θ * (|x| ^ p + |y| ^ p + |z| ^ p))) :
    ∃! A : ℝ → ρ.space, IsRadicalMapping s q A ∧
      ∀ x : ℝ, ρ ((ϕ x - A x : ρ.space) : Y) ≤
        ENNReal.ofReal (θ * (2 + (2 : ℝ) ^ (p / (s : ℝ))) * τ ^ 2 /
          (2 * ((2 : ℝ) ^ (p / (s : ℝ) + 1) - τ ^ 2)) * |x| ^ p) := by
  by_cases hsub : Subsingleton ρ.space
  · refine ⟨0, ⟨isRadicalMapping_zero s q, fun x ↦ ?_⟩, fun A' _ ↦ ?_⟩
    · rw [Subsingleton.elim (ϕ x - (0 : ℝ → ρ.space) x) 0, Submodule.coe_zero, ρ.map_zero]
      exact zero_le
    · funext x; exact Subsingleton.elim _ _
  · have hnt : Nontrivial ρ.space := not_subsingleton_iff_nontrivial.1 hsub
    have h2τ : 2 ≤ τ := two_le_of_nontrivial_hasDelta2 ρ hΔ2 hnt
    have hτpos : 0 < τ := hΔ2.pos
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs.pos
    have hlog_lt : Real.logb 2 (τ ^ 2 / 2) < p / (s : ℝ) := (lt_div_iff₀' hs_pos).2 hp
    let r : ℝ := (2 : ℝ) ^ (p / (s : ℝ))
    have hr_pos : 0 < r := by positivity
    have hτ2_lt_r : τ ^ 2 / 2 < r := by
      have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog_lt
      rwa [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)] at this
    have hτ_lt_r : τ < r := (by nlinarith : τ ≤ τ ^ 2 / 2).trans_lt hτ2_lt_r
    let α : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ θ * (|x| ^ p + |y| ^ p + |z| ^ p)
    have hdiv_rpow : ∀ (x : ℝ) (a : ℝ),
        |x / (2 : ℝ) ^ (a / (s : ℝ))| ^ p = |x| ^ p / r ^ a := fun x a ↦ by
      have hc : 0 < (2 : ℝ) ^ (a / (s : ℝ)) := by positivity
      rw [abs_div, abs_of_pos hc, Real.div_rpow (abs_nonneg x) hc.le,
        ← Real.rpow_mul zero_le_two, show a / (s : ℝ) * p = p / (s : ℝ) * a by ring,
        Real.rpow_mul zero_le_two]
    have hdiv_nat : ∀ (x : ℝ) (n : ℕ),
        |x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))| ^ p = |x| ^ p / r ^ n := fun x n ↦ by
      simpa [Real.rpow_natCast] using hdiv_rpow x n
    have h_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦
        τ ^ n * α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
          (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
          (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) Filter.atTop (𝓝 0) := fun x y z ↦ by
      have heq : (fun n : ℕ ↦ τ ^ n * α (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
          (y / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) (z / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))) =
          fun n : ℕ ↦ (θ * (|x| ^ p + |y| ^ p + |z| ^ p)) * (τ / r) ^ n := funext fun n ↦ by
        dsimp only [α]; rw [hdiv_nat x n, hdiv_nat y n, hdiv_nat z n, div_pow]; ring
      rw [heq]
      have hm := (tendsto_const_nhds (x := θ * (|x| ^ p + |y| ^ p + |z| ^ p))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr_pos).2 hτ_lt_r))
      rwa [mul_zero] at hm
    let k : ℝ := (τ ^ 2 / 2) / r
    have hk_nonneg : 0 ≤ k := by positivity
    have hk_lt_one : k < 1 := (div_lt_one hr_pos).2 hτ2_lt_r
    have hterm_eq : ∀ x : ℝ, ∀ j : ℕ,
        (τ ^ 2 / 2) ^ (j + 1) *
          α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) =
          (θ * (2 + r) * |x| ^ p) * k ^ (j + 1) := fun x j ↦ by
      dsimp only [α, k]
      have hj1 : |x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ))| ^ p = |x| ^ p / r ^ (j + 1) := by
        have h := hdiv_rpow x ((j + 1 : ℕ) : ℝ)
        rw [Real.rpow_natCast] at h; simpa [Nat.cast_add, Nat.cast_one] using h
      have hj0 : |-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))| ^ p = |x| ^ p / r ^ j := by
        rw [neg_div, abs_neg]; exact hdiv_nat x j
      let c : ℝ := (τ ^ 2 / 2) ^ (j + 1)
      have hkc : ((τ ^ 2 / 2) / r) ^ (j + 1) = c / (r ^ j * r) := by rw [div_pow, pow_succ r j]
      rw [hj1, hj0, hkc]
      change c * (θ * (|x| ^ p / r ^ (j + 1) + |x| ^ p / r ^ (j + 1) + |x| ^ p / r ^ j)) =
        θ * (2 + r) * |x| ^ p * (c / (r ^ j * r))
      rw [pow_succ r j]
      have hrj_ne : r ^ j ≠ 0 := pow_ne_zero j hr_pos.ne'
      field_simp [hr_pos.ne', hrj_ne]; ring
    have h_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ (τ ^ 2 / 2) ^ (j + 1) *
        α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
          (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
          (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ)))) := fun x ↦ by
      simp_rw [hterm_eq x]
      exact ((summable_geometric_of_lt_one hk_nonneg hk_lt_one).comp_injective
        (fun _ _ h ↦ by omega)).mul_left _
    have hconst_eq : ∀ x : ℝ,
        (1 / 2 : ℝ) * ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
          α (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (x / (2 : ℝ) ^ (((j : ℝ) + 1) / (s : ℝ)))
            (-x / (2 : ℝ) ^ ((j : ℝ) / (s : ℝ))) =
          θ * (2 + (2 : ℝ) ^ (p / (s : ℝ))) * τ ^ 2 /
            (2 * ((2 : ℝ) ^ (p / (s : ℝ) + 1) - τ ^ 2)) * |x| ^ p := fun x ↦ by
      simp_rw [hterm_eq x, tsum_mul_left, pow_succ' k, tsum_mul_left,
        tsum_geometric_of_lt_one hk_nonneg hk_lt_one]
      have h2r : (2 : ℝ) ^ (p / (s : ℝ) + 1) = 2 * r := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      have hden1 : 1 - k ≠ 0 := sub_ne_zero.2 hk_lt_one.ne'
      have hden2 : 2 * r - τ ^ 2 ≠ 0 := by linarith
      rw [h2r]
      change (1 / 2 : ℝ) * (θ * (2 + r) * |x| ^ p * (k * (1 - k)⁻¹)) =
        θ * (2 + r) * τ ^ 2 / (2 * (2 * r - τ ^ 2)) * |x| ^ p
      dsimp only [k] at hden1 ⊢
      field_simp [hr_pos.ne', hden1, hden2]
    dsimp only [α] at hconst_eq
    simpa only [hconst_eq] using existsUnique_radicalMapping_of_hasDelta2 ρ h_compl hΔ2 hs hq0 hq1
      hϕ_odd (fun _ _ _ ↦ mul_nonneg hθ.le (by positivity)) h_approx h_lim h_sum

/-- Real-norm counterexample showing that the factor $\theta$ cannot be omitted from the conclusion
of the real-power $\Delta_2$-stability bound: for $\tau = 2$, $s = 3$, $q = 1$, $\theta = 120$,
$p = 4$, and the odd function $\phi(x) = 20 x |x|^3$ on $\mathbb{R}$, all hypotheses hold, yet no
radical mapping $A : \mathbb{R} \to \mathbb{R}$ satisfies the $\theta$-omitted inequality. -/
theorem not_exists_radicalMapping_corollary22_without_theta_real :
    Odd 3 ∧ (3 ≤ 3) ∧ (1 : ℝ) ≠ 0 ∧ |(1 : ℝ)| ≤ 1 ∧
      (0 : ℝ) < 120 ∧ (3 : ℝ) * Real.logb 2 (2 ^ 2 / 2) < 4 ∧
      (∀ x : ℝ, 20 * (-x) * |-x| ^ 3 = -(20 * x * |x| ^ 3)) ∧
      (∀ x y z : ℝ,
        |(20 * x * |x| ^ 3) + (20 * y * |y| ^ 3) + (20 * z * |z| ^ 3) -
          (1 : ℝ) • (20 * Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1) *
            |Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1)| ^ 3)| ≤
          120 * (|x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) + |z| ^ (4 : ℝ))) ∧
      ¬ ∃ A : ℝ → ℝ, IsRadicalMapping 3 1 A ∧
        ∀ x : ℝ, |20 * x * |x| ^ 3 - A x| ≤
          (2 + (2 : ℝ) ^ ((4 : ℝ) / 3)) * 2 ^ 2 /
            (2 * ((2 : ℝ) ^ ((4 : ℝ) / 3 + 1) - 2 ^ 2)) * |x| ^ (4 : ℝ) := by
  refine ⟨⟨1, rfl⟩, le_rfl, one_ne_zero, by norm_num, by norm_num, ?_, ?_,
    counterexample_defect_le, ?_⟩
  · rw [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]; norm_num
  · intro x; rw [abs_neg]; ring
  · rintro ⟨A, hA_rad, hA_bd⟩
    let C : ℝ := (2 + (2 : ℝ) ^ ((4 : ℝ) / 3)) * 2 ^ 2 /
      (2 * ((2 : ℝ) ^ ((4 : ℝ) / 3 + 1) - 2 ^ 2))
    let r : ℝ := (2 : ℝ) ^ ((4 : ℝ) / 3)
    have hr3 : r ^ 3 = 16 := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hr_gt : 5 / 2 < r := (pow_lt_pow_iff_left₀ (by norm_num) (by positivity)
      (by norm_num : 3 ≠ 0)).1 (by rw [hr3]; norm_num)
    have hr_lt : r < 3 := (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
      (by norm_num : 3 ≠ 0)).1 (by rw [hr3]; norm_num)
    have h2r : (2 : ℝ) ^ ((4 : ℝ) / 3 + 1) = 2 * r := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
    have hC_lt : C < 10 := by
      have hC_eq : C = (2 + r) / (r - 2) := by
        dsimp only [C]; rw [h2r]
        have hne : r - 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hC_eq, div_lt_iff₀ (by linarith)]; linarith
    have hA1 : A 1 = 0 := by
      have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ (C + 20) * (2 / r) ^ n) Filter.atTop (𝓝 0) := by
        have hr_pos : 0 < r := by positivity
        have hm := (tendsto_const_nhds (x := C + 20)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg zero_le_two hr_pos.le)
            ((div_lt_one hr_pos).2 (by linarith)))
        rwa [mul_zero] at hm
      have hle_n : ∀ n : ℕ, |A 1| ≤ (C + 20) * (2 / r) ^ n := fun n ↦ by
        let xₙ : ℝ := 1 / (2 : ℝ) ^ ((n : ℝ) / (3 : ℝ))
        have hxₙ_pos : 0 < xₙ := by positivity
        have hscale : A 1 = (2 : ℝ) ^ n * A xₙ := by
          simpa [xₙ] using (hA_rad.two_pow_smul_map_div ⟨1, rfl⟩ (by norm_num) n 1).symm
        have hrpow_x4 : |xₙ| ^ (4 : ℝ) = (r ^ n)⁻¹ := by
          rw [abs_of_pos hxₙ_pos]; dsimp only [xₙ, r]
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            show (n : ℝ) / 3 * 4 = 4 / 3 * (n : ℝ) by ring]
        have hphi_x : |20 * xₙ * |xₙ| ^ 3| = 20 * (r ^ n)⁻¹ := by
          have hx4_pow : |xₙ| * |xₙ| ^ 3 = |xₙ| ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_pow, abs_abs,
            mul_assoc, hx4_pow, hrpow_x4]
        calc
          |A 1| = (2 : ℝ) ^ n * |A xₙ| := by rw [hscale, abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (2 : ℝ) ^ n * (|20 * xₙ * |xₙ| ^ 3 - A xₙ| + |20 * xₙ * |xₙ| ^ 3|) := by
            gcongr
            calc |A xₙ| = |(20 * xₙ * |xₙ| ^ 3) - (20 * xₙ * |xₙ| ^ 3 - A xₙ)| := by ring_nf
              _ ≤ |20 * xₙ * |xₙ| ^ 3| + |20 * xₙ * |xₙ| ^ 3 - A xₙ| := abs_sub _ _
              _ = |20 * xₙ * |xₙ| ^ 3 - A xₙ| + |20 * xₙ * |xₙ| ^ 3| := add_comm _ _
          _ ≤ (2 : ℝ) ^ n * (C * (r ^ n)⁻¹ + 20 * (r ^ n)⁻¹) := by
            gcongr
            · simpa only [C, hrpow_x4] using hA_bd xₙ
            · exact hphi_x.le
          _ = (C + 20) * (2 / r) ^ n := by rw [div_pow, div_eq_mul_inv]; ring
      exact abs_eq_zero.1
        (le_antisymm (ge_of_tendsto hlim_zero (Eventually.of_forall hle_n)) (abs_nonneg _))
    have hbd1 := hA_bd 1
    rw [hA1, sub_zero, abs_one, Real.one_rpow, mul_one] at hbd1
    have h20 : (20 : ℝ) ≤ C := by simpa [C] using hbd1
    linarith

/-- Modular-space counterexample on `FunctionModular.normModular ℝ ℝ` ($\tau = 2$, $s = 3$,
$q = 1$, $\theta = 120$, $p = 4$, $\phi(x) = 20 x |x|^3$) showing that every hypothesis of
`existsUnique_radicalMapping_rpow_of_hasDelta2` holds while the $\theta$-omitted modular bound has
no radical-mapping solution. -/
theorem not_exists_radicalMapping_corollary22_without_theta :
    ∃ ϕ : ℝ → (FunctionModular.normModular ℝ ℝ).space,
      (∀ x : ℝ, (ϕ x : ℝ) = 20 * x * |x| ^ 3) ∧
      (FunctionModular.normModular ℝ ℝ).IsConvex ∧
      (FunctionModular.normModular ℝ ℝ).IsCompleteSpace ∧
      (FunctionModular.normModular ℝ ℝ).HasDelta2 2 ∧
      Odd 3 ∧ (3 ≤ 3) ∧ (1 : ℝ) ≠ 0 ∧ |(1 : ℝ)| ≤ 1 ∧
      (0 : ℝ) < 120 ∧ (3 : ℝ) * Real.logb 2 (2 ^ 2 / 2) < 4 ∧
      (∀ x : ℝ, ϕ (-x) = -ϕ x) ∧
      (∀ x y z : ℝ,
        FunctionModular.normModular ℝ ℝ
          ((ϕ x + ϕ y + ϕ z -
            (1 : ℝ) • ϕ (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1)) :
            (FunctionModular.normModular ℝ ℝ).space) : ℝ) ≤
          ENNReal.ofReal (120 * (|x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) + |z| ^ (4 : ℝ)))) ∧
      ¬ ∃ A : ℝ → (FunctionModular.normModular ℝ ℝ).space, IsRadicalMapping 3 1 A ∧
        ∀ x : ℝ, FunctionModular.normModular ℝ ℝ
          ((ϕ x - A x : (FunctionModular.normModular ℝ ℝ).space) : ℝ) ≤
          ENNReal.ofReal ((2 + (2 : ℝ) ^ ((4 : ℝ) / 3)) * 2 ^ 2 /
            (2 * ((2 : ℝ) ^ ((4 : ℝ) / 3 + 1) - 2 ^ 2)) * |x| ^ (4 : ℝ)) := by
  rcases not_exists_radicalMapping_corollary22_without_theta_real with
    ⟨hodd3, hle3, h1ne, h1abs, h120, hlog, hodd_real, hdef_real, hno_real⟩
  let ϕ : ℝ → (FunctionModular.normModular ℝ ℝ).space :=
    fun x ↦ ⟨20 * x * |x| ^ 3, FunctionModular.space_normModular ℝ ℝ ▸ Submodule.mem_top⟩
  refine ⟨ϕ, fun _ ↦ rfl, inferInstance, FunctionModular.isCompleteSpace_normModular ℝ ℝ,
    FunctionModular.hasDelta2_normModular ℝ ℝ, hodd3, hle3, h1ne, h1abs, h120, hlog, ?_, ?_, ?_⟩
  · intro x; ext; exact hodd_real x
  · intro x y z
    simp only [FunctionModular.normModular_apply, Real.norm_eq_abs, Submodule.coe_sub,
      Submodule.coe_add, Submodule.coe_smul]
    exact ENNReal.ofReal_le_ofReal (hdef_real x y z)
  · rintro ⟨A, hA_rad, hA_bd⟩
    apply hno_real
    refine ⟨(FunctionModular.normModular ℝ ℝ).space.subtype ∘ A,
      hA_rad.comp_linearMap _, fun x ↦ ?_⟩
    have hr_gt : (2 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 : ℝ) < 4 / 3)
    have hden : 0 < 2 * ((2 : ℝ) ^ ((4 : ℝ) / 3 + 1) - 2 ^ 2) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]; linarith
    have hrhs_nonneg : 0 ≤ (2 + (2 : ℝ) ^ ((4 : ℝ) / 3)) * 2 ^ 2 /
        (2 * ((2 : ℝ) ^ ((4 : ℝ) / 3 + 1) - 2 ^ 2)) * |x| ^ (4 : ℝ) := by positivity
    have hbx := hA_bd x
    simp only [FunctionModular.normModular_apply, Real.norm_eq_abs, Submodule.coe_sub] at hbx
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).1 hbx

end MainTheorems

end RadicalFunctionalEquation
