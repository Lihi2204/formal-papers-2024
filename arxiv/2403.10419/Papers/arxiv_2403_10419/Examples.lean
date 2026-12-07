module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J.M. Aldaz, H. Render, "Fischer
   decompositions for entire functions of sufficiently low order", arXiv:2403.10419v3,
   https://arxiv.org/abs/2403.10419, DOI: https://doi.org/10.1016/j.jmaa.2024.129201. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Analysis.SeveralComplexVariables.EntireOrder.BargmannDiffOp
public import Papers.arxiv_2403_10419.Uniqueness

import PaperLib.Analysis.MvPolynomial.FischerInner.Bombieri
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Erratum Counterexample and Intended-Domain Non-Vacuity Witnesses

This module provides:
1. A formal counterexample (`prop_cond2_literal_counterexample`) to the literal all-`m ≥ 1`
   universal-constant statement of `Proposition` `\label{cond2}` in Section 4 of J. M. Aldaz and
   H. Render, *"Fischer decompositions for entire functions of sufficiently low order"*
   (`arXiv:2403.10419v3`, `AlRe6UniquenessJMAA.tex`, lines 558--564),
   complementing `Complex.fischerNorm_homogTaylorMvPoly_eventually_le_stirling`
   and `Complex.exists_pos_fischerNorm_homogTaylorMvPoly_le_stirling`.
2. Concrete two-variable (`d = 2`) intended-domain witnesses establishing joint satisfiability and
   non-vacuity of `fischer_uniqueness_main` in both order regimes (`β₂ - τ < 0` and `β₂ - τ ≥ 0`)
   as well as `fischer_uniqueness_special`, via an explicit Khavinson--Shapiro bound (`τ = 1`,
   `C = 1`) for the quadratic principal part `P₂(z₁, z₂) = z₁ z₂`.

## Main declarations

* `Papers.arxiv_2403_10419.prop_cond2_literal_counterexample`: disproof of the literal
  all-`m ≥ 1` universal-constant inequality of `Proposition` `\label{cond2}` for every `d ≥ 1`,
  every constant `C_d`, every `ρ ≥ 0`, and every `m ≥ 1` (simultaneously for all `ε > 0`).
* `Papers.arxiv_2403_10419.khavinsonShapiro_X0_mul_X1`: explicit Khavinson--Shapiro bound
  `‖(z₁ z₂) g_m‖_F ≥ (m + 1)^{1/2} ‖g_m‖_F` for all homogeneous `g_m ∈ ℂ[z₁, z₂]` of degree `m`.
* `Papers.arxiv_2403_10419.main_regime_neg_injective`,
  `Papers.arxiv_2403_10419.main_regime_neg_nonvacuous`: intended-domain instantiation of
  `fischer_uniqueness_main` in the `β₂ - τ < 0` regime (`P = 1 + z₁ z₂`, `τ = 1`, threshold `4`).
* `Papers.arxiv_2403_10419.main_regime_nonneg_injective`,
  `Papers.arxiv_2403_10419.main_regime_nonneg_nonvacuous`: intended-domain instantiation of
  `fischer_uniqueness_main` in the `β₂ - τ ≥ 0` regime (`P = z₁ + z₁ z₂`, `τ = 1`, threshold `2`).
* `Papers.arxiv_2403_10419.mainSp_nonvacuous`: intended-domain instantiation of
  `fischer_uniqueness_special` (`P = z₁ + z₁ z₂`, threshold `1`).

## Source correspondence

In `AlRe6UniquenessJMAA.tex` (`arXiv:2403.10419v3`):

* `Proposition` `\label{cond2}` (lines 558--564): `prop_cond2_literal_counterexample`.
* `Theorem` `\label{main}` (lines 432--450) and `Theorem` `\label{mainSp}` (lines 144--150):
  `khavinsonShapiro_X0_mul_X1`, `main_regime_neg_injective`, `main_regime_neg_nonvacuous`,
  `main_regime_nonneg_injective`, `main_regime_nonneg_nonvacuous`, `mainSp_nonvacuous`.
-/

public section

namespace Papers.arxiv_2403_10419

/-! ### 1. Counterexample to the Literal All-`m ≥ 1` Statement of Proposition `\label{cond2}` -/

/-- **Counterexample to the literal statement of `Proposition` `\label{cond2}`** (lines 558--564):
for every dimension `d ≥ 1`, every putative dimensional constant `C_d : ℝ`, every order bound
`ρ ≥ 0`, and every degree `m ≥ 1`, there exists an entire function `f : (Fin d → ℂ) → ℂ` of
growth order `0 ≤ ρ` (namely a scalar multiple of the monomial `z₀^m`) whose `m`-th homogeneous
Taylor polynomial strictly violates the all-`m ≥ 1` bound with constant `2 √π C_d` for every
`ε > 0`. -/
theorem prop_cond2_literal_counterexample {d : ℕ} (hd : 1 ≤ d) (C_d : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : (Fin d → ℂ) → ℂ,
      Differentiable ℂ f ∧ Complex.mvEntireOrder f ≤ (ρ : EReal) ∧
      ∀ ε : ℝ, 0 < ε →
        2 * Real.sqrt Real.pi * C_d * Real.exp (-(m : ℝ) / 2) *
          ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) <
            MvPolynomial.fischerNorm (Complex.homogTaylorMvPoly f m) := by
  let coeffBound : ℝ := max 0 (2 * Real.sqrt Real.pi * C_d * Real.exp (-(m : ℝ) / 2) *
    ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2)) * (m : ℝ) ^ ((m : ℝ) / 2)
  let M : ℝ := max 1 (coeffBound + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_lt_M : coeffBound < M := by
    have h1 : coeffBound + 1 ≤ M := le_max_right _ _
    linarith
  let j₀ : Fin d := ⟨0, hd⟩
  let P : MvPolynomial (Fin d) ℂ := MvPolynomial.monomial (Finsupp.single j₀ m) (M : ℂ)
  let f : (Fin d → ℂ) → ℂ := fun z ↦ MvPolynomial.eval z P
  have hf_eq : f = fun z : Fin d → ℂ ↦ (M : ℂ) * z j₀ ^ m := by
    ext z
    simp [f, P, MvPolynomial.eval_monomial]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact ((differentiable_apply j₀).pow m).const_mul (M : ℂ)
  have hf_ord : Complex.mvEntireOrder f ≤ (ρ : EReal) := by
    rw [Complex.mvEntireOrder_eval_mvPolynomial P]
    exact_mod_cast hρ
  have hP_hom : P.IsHomogeneous m := by
    intro α hα
    rw [MvPolynomial.coeff_monomial] at hα
    split_ifs at hα with h
    · subst h
      simp [Finsupp.weight_apply]
    · exact False.elim (hα rfl)
  have hhom_eq : Complex.homogTaylorMvPoly f m = P := by
    rw [Complex.homogTaylorMvPoly_eval_mvPolynomial P m,
      MvPolynomial.homogeneousComponent_eq_self hP_hom]
  have hnorm_P : MvPolynomial.fischerNorm P = M * Real.sqrt (m.factorial : ℝ) := by
    rw [MvPolynomial.fischerNorm_monomial, MvPolynomial.multiFactorial_single,
      Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (m.factorial : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.factorial_pos m
  refine ⟨f, hf_diff, hf_ord, fun ε hε ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hρε_pos : 0 < ρ + ε := by linarith
  have hexp_le : (m : ℝ) * (1 / 2 - 1 / (ρ + ε)) ≤ (m : ℝ) / 2 := by
    have hinv_pos : 0 < 1 / (ρ + ε) := one_div_pos.mpr hρε_pos
    nlinarith
  have hrpow_le : (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) ≤ (m : ℝ) ^ ((m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_le
  have hrhs_le_bound :
      2 * Real.sqrt Real.pi * C_d * Real.exp (-(m : ℝ) / 2) *
        ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) ≤ coeffBound := by
    have hfac_le :
        2 * Real.sqrt Real.pi * C_d * Real.exp (-(m : ℝ) / 2) *
          ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) ≤
        max 0 (2 * Real.sqrt Real.pi * C_d * Real.exp (-(m : ℝ) / 2) *
          ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2)) := le_max_right _ _
    exact mul_le_mul hfac_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg m) _) (le_max_left 0 _)
  rw [hhom_eq, hnorm_P]
  have hM_le_norm : M ≤ M * Real.sqrt (m.factorial : ℝ) :=
    le_mul_of_one_le_right hM_pos.le hsqrt_ge1
  linarith

/-! ### 2. Explicit Khavinson--Shapiro Bound for `P₂(z₁, z₂) = z₁ z₂` -/

private lemma coeff_monomial_one_mul_add {σ : Type*} (e : σ →₀ ℕ) (g : MvPolynomial σ ℂ)
    (α : σ →₀ ℕ) :
    (MvPolynomial.monomial e (1 : ℂ) * g).coeff (α + e) = g.coeff α := by
  classical
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (e, α)]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul]
  · intro x hx hne
    rw [MvPolynomial.coeff_monomial]
    split_ifs with he
    · exfalso
      have hadd : x.1 + x.2 = α + e := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 = α := by
        rw [← he, add_comm α e] at hadd
        exact add_left_cancel hadd
      exact hne (Prod.ext he.symm hx2)
    · rw [zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_comm e α)))

private lemma coeff_monomial_one_mul_eq_zero {σ : Type*} (e : σ →₀ ℕ) (g : MvPolynomial σ ℂ)
    {β : σ →₀ ℕ} (hβ : ¬ e ≤ β) :
    (MvPolynomial.monomial e (1 : ℂ) * g).coeff β = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with he
  · exfalso
    have hadd : x.1 + x.2 = β := Finset.mem_antidiagonal.mp hx
    exact hβ (he ▸ hadd ▸ le_self_add)
  · rw [zero_mul]

/-- **Explicit Khavinson--Shapiro bound with `τ = 1`, `C = 1` in `ℂ²`**:
for every `m : ℕ` and every homogeneous polynomial `g ∈ ℂ[z₁, z₂]` of degree `m`,
`‖(z₁ z₂) · g‖_F ≥ (m + 1)^{1/2} ‖g‖_F`. -/
theorem khavinsonShapiro_X0_mul_X1 (m : ℕ) (g : MvPolynomial (Fin 2) ℂ)
    (hg : g.IsHomogeneous m) :
    1 * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * MvPolynomial.fischerNorm g ≤
      MvPolynomial.fischerNorm ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) * g) := by
  classical
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hX01 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℂ) = MvPolynomial.monomial e (1 : ℂ) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hX01]
  have hsupp : (MvPolynomial.monomial e (1 : ℂ) * g).support = g.support.image (· + e) := by
    ext β
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      have heβ : e ≤ β := by
        by_contra hnot
        exact hne (coeff_monomial_one_mul_eq_zero e g hnot)
      refine ⟨β - e, ?_, tsub_add_cancel_of_le heβ⟩
      rw [← coeff_monomial_one_mul_add e g (β - e), tsub_add_cancel_of_le heβ]
      exact hne
    · rintro ⟨α, hα, rfl⟩
      rwa [coeff_monomial_one_mul_add]
  have hsq : (1 * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * MvPolynomial.fischerNorm g) ^ 2 ≤
      MvPolynomial.fischerNorm (MvPolynomial.monomial e (1 : ℂ) * g) ^ 2 := by
    have hlhs : (1 * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * MvPolynomial.fischerNorm g) ^ 2 =
        ((m : ℝ) + 1) * MvPolynomial.fischerNorm g ^ 2 := by
      rw [one_mul, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hrhs_sq : MvPolynomial.fischerNorm (MvPolynomial.monomial e (1 : ℂ) * g) ^ 2 =
        ∑ β ∈ (MvPolynomial.monomial e (1 : ℂ) * g).support,
          (MvPolynomial.multiFactorial β : ℝ) *
            ‖(MvPolynomial.monomial e (1 : ℂ) * g).coeff β‖ ^ 2 := by
      rw [MvPolynomial.fischerNorm_def, Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hg_sq : MvPolynomial.fischerNorm g ^ 2 =
        ∑ α ∈ g.support, (MvPolynomial.multiFactorial α : ℝ) * ‖g.coeff α‖ ^ 2 := by
      rw [MvPolynomial.fischerNorm_def, Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [hlhs, hrhs_sq, hg_sq, hsupp, Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    rw [coeff_monomial_one_mul_add]
    have hdeg_α : α 0 + α 1 = m := by
      have h1 : α.degree = m := by
        rw [Finsupp.degree_eq_weight_one]
        exact hg (MvPolynomial.mem_support_iff.mp hα)
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using h1
    have hfac : MvPolynomial.multiFactorial (α + e) =
        (α 1 + 1) * ((α 0 + 1) * MvPolynomial.multiFactorial α) := by
      dsimp only [e]
      rw [← add_assoc, MvPolynomial.multiFactorial_add_single,
        MvPolynomial.multiFactorial_add_single]
      have h01 : (α + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = α 1 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), add_zero]
      rw [h01]
    have hprod_ge : m + 1 ≤ (α 1 + 1) * (α 0 + 1) := by nlinarith
    have hprod_ge_r : ((m : ℝ) + 1) ≤ ((α 1 + 1 : ℕ) : ℝ) * ((α 0 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hprod_ge
    rw [hfac]
    push_cast
    have hfac_nn : 0 ≤ (MvPolynomial.multiFactorial α : ℝ) * ‖g.coeff α‖ ^ 2 := by positivity
    calc ((m : ℝ) + 1) * ((MvPolynomial.multiFactorial α : ℝ) * ‖g.coeff α‖ ^ 2)
        ≤ (((α 1 : ℝ) + 1) * ((α 0 : ℝ) + 1)) *
            ((MvPolynomial.multiFactorial α : ℝ) * ‖g.coeff α‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hprod_ge_r) hfac_nn
      _ = ((α 1 : ℝ) + 1) * (((α 0 : ℝ) + 1) * (MvPolynomial.multiFactorial α : ℝ)) *
            ‖g.coeff α‖ ^ 2 := by ring
  exact le_of_sq_le_sq hsq (MvPolynomial.fischerNorm_nonneg _)

/-! ### 3. Intended-Domain Non-Vacuity Witnesses for `Theorem \label{main}` and `\label{mainSp}` -/

private lemma mvEntireOrder_exp_coord0_le_one :
    Complex.mvEntireOrder (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) ≤ ((1 : ℝ) : EReal) := by
  rw [Complex.mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp _ zero_le_one]
  intro ε hε
  refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
  refine Complex.sphereSupMod_le (Real.exp_pos _).le fun z hz ↦ ?_
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (z 0).re ≤ ‖z 0‖ := Complex.re_le_norm (z 0)
  have h2 : ‖z 0‖ ≤ r :=
    (Complex.norm_apply_le_euclideanNorm z 0).trans_eq (Complex.mem_euclideanSphere_iff.mp hz)
  have h3 : r ≤ r ^ ((1 : ℝ) + ε) := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ ((1 : ℝ) + ε) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  exact (h1.trans h2).trans h3

private lemma homogeneousComponent_X0_mul_X1 (n : ℕ) :
    MvPolynomial.homogeneousComponent n
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) =
      if n = 2 then MvPolynomial.X 0 * MvPolynomial.X 1 else 0 :=
  MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)))

private lemma homogeneousComponent_one_fin2 (n : ℕ) :
    MvPolynomial.homogeneousComponent n (1 : MvPolynomial (Fin 2) ℂ) =
      if n = 0 then 1 else 0 :=
  MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ _)

private lemma homogeneousComponent_X0_fin2 (n : ℕ) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) =
      if n = 1 then MvPolynomial.X 0 else 0 :=
  MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X _ _)

private lemma X0_mul_X1_ne_zero :
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℂ))) h
  simp at this

private lemma map_star_X0_mul_X1 :
    MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp

/-- **Intended-domain instantiation of `fischer_uniqueness_main` in the `β₂ - τ < 0` regime**:
for `P(z₁, z₂) = 1 + z₁ z₂` (`k = 2`, `β₁ = β₂ = 0`, `τ = 1`), the order threshold is `4`, so
every entire `φ : ℂ² → ℂ` of growth order `< 4` satisfying `∂₁ ∂₂ ((1 + z₁ z₂) φ) = 0` vanishes. -/
theorem main_regime_neg_injective {φ : (Fin 2 → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hord : Complex.mvEntireOrder φ < ((4 : ℝ) : EReal))
    (hker : fischerOp (MvPolynomial.X 0 * MvPolynomial.X 1)
      (1 + MvPolynomial.X 0 * MvPolynomial.X 1) φ = 0) :
    φ = 0 := by
  let P : MvPolynomial (Fin 2) ℂ := 1 + MvPolynomial.X 0 * MvPolynomial.X 1
  have hP0 : MvPolynomial.homogeneousComponent 0 P = 1 := by
    rw [show P = 1 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_one_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  have hP2 : MvPolynomial.homogeneousComponent 2 P = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [show P = 1 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_one_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  have hP_exp : P = (∑ n ∈ Finset.Icc 0 0, MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent 2 P := by
    rw [Finset.Icc_self, Finset.sum_singleton, hP0, hP2]
  have hP0_ne : MvPolynomial.homogeneousComponent 0 P ≠ 0 := by rw [hP0]; exact one_ne_zero
  have hKS : ∀ (m : ℕ) (g : MvPolynomial (Fin 2) ℂ), g.IsHomogeneous m →
      (1 : ℝ) * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * MvPolynomial.fischerNorm g ≤
        MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent 2 P * g) := by
    intro m g hg; rw [hP2]; exact khavinsonShapiro_X0_mul_X1 m g hg
  have hord' : Complex.mvEntireOrder φ <
      ((if 0 ≤ ((0 : ℕ) : ℝ) - (1 : ℝ) then
          2 * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - (1 : ℝ))
        else
          2 * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) /
            (((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - (1 : ℝ)) : ℝ) : EReal) := by
    have hval : (if 0 ≤ ((0 : ℕ) : ℝ) - (1 : ℝ) then
          2 * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - (1 : ℝ))
        else
          2 * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) /
            (((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - (1 : ℝ))) = 4 := by
      norm_num
    rwa [hval]
  have hker' : fischerOp (MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.homogeneousComponent 2 P))
      P φ = 0 := by
    rwa [hP2, map_star_X0_mul_X1]
  exact fischer_uniqueness_main (le_refl 0) (by omega) hP_exp hP0_ne hP0_ne
    (by norm_num) one_pos hKS hφ hord' hker'

/-- Non-vacuity witness for `fischer_uniqueness_main` in the `β₂ - τ < 0` regime: for
`P(z₁, z₂) = 1 + z₁ z₂` and the entire function `φ(z₁, z₂) = exp(z₁)` of order `≤ 1 < 4`, the
Fischer operator image `∂₁ ∂₂ ((1 + z₁ z₂) exp(z₁))` is nonzero. -/
theorem main_regime_neg_nonvacuous :
    fischerOp (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
      (1 + MvPolynomial.X 0 * MvPolynomial.X 1) (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) ≠ 0 := by
  intro hker
  have hdiff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) :=
    Complex.differentiable_exp.comp (differentiable_apply 0)
  have hord : Complex.mvEntireOrder (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) < ((4 : ℝ) : EReal) :=
    mvEntireOrder_exp_coord0_le_one.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hzero := main_regime_neg_injective hdiff hord hker
  have h0 := congrFun hzero 0
  simp at h0

/-- **Intended-domain instantiation of `fischer_uniqueness_main` in the `β₂ - τ ≥ 0` regime**:
for `P(z₁, z₂) = z₁ + z₁ z₂` (`k = 2`, `β₁ = β₂ = 1`, `τ = 1`), the order threshold is `2`, so
every entire `φ : ℂ² → ℂ` of growth order `< 2` satisfying `∂₁ ∂₂ ((z₁ + z₁ z₂) φ) = 0` vanishes. -/
theorem main_regime_nonneg_injective {φ : (Fin 2 → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hord : Complex.mvEntireOrder φ < ((2 : ℝ) : EReal))
    (hker : fischerOp (MvPolynomial.X 0 * MvPolynomial.X 1)
      (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1) φ = 0) :
    φ = 0 := by
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1
  have hP1 : MvPolynomial.homogeneousComponent 1 P = MvPolynomial.X 0 := by
    rw [show P = MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_X0_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  have hP2 : MvPolynomial.homogeneousComponent 2 P = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [show P = MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_X0_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  have hP_exp : P = (∑ n ∈ Finset.Icc 1 1, MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent 2 P := by
    rw [Finset.Icc_self, Finset.sum_singleton, hP1, hP2]
  have hP1_ne : MvPolynomial.homogeneousComponent 1 P ≠ 0 := by
    rw [hP1]; exact MvPolynomial.X_ne_zero 0
  have hKS : ∀ (m : ℕ) (g : MvPolynomial (Fin 2) ℂ), g.IsHomogeneous m →
      (1 : ℝ) * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * MvPolynomial.fischerNorm g ≤
        MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent 2 P * g) := by
    intro m g hg; rw [hP2]; exact khavinsonShapiro_X0_mul_X1 m g hg
  have hord' : Complex.mvEntireOrder φ <
      ((if 0 ≤ ((1 : ℕ) : ℝ) - (1 : ℝ) then
          2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - (1 : ℝ))
        else
          2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) /
            (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - (1 : ℝ)) : ℝ) : EReal) := by
    have hval : (if 0 ≤ ((1 : ℕ) : ℝ) - (1 : ℝ) then
          2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - (1 : ℝ))
        else
          2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) /
            (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - (1 : ℝ))) = 2 := by
      norm_num
    rwa [hval]
  have hker' : fischerOp (MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.homogeneousComponent 2 P))
      P φ = 0 := by
    rwa [hP2, map_star_X0_mul_X1]
  exact fischer_uniqueness_main (le_refl 1) (by omega) hP_exp hP1_ne hP1_ne
    (by norm_num) one_pos hKS hφ hord' hker'

/-- Non-vacuity witness for `fischer_uniqueness_main` in the `β₂ - τ ≥ 0` regime: for
`P(z₁, z₂) = z₁ + z₁ z₂` and `φ(z₁, z₂) = exp(z₁)` of order `≤ 1 < 2`, the Fischer operator image
`∂₁ ∂₂ ((z₁ + z₁ z₂) exp(z₁))` is nonzero. -/
theorem main_regime_nonneg_nonvacuous :
    fischerOp (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
      (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1)
      (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) ≠ 0 := by
  intro hker
  have hdiff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) :=
    Complex.differentiable_exp.comp (differentiable_apply 0)
  have hord : Complex.mvEntireOrder (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0)) < ((2 : ℝ) : EReal) :=
    mvEntireOrder_exp_coord0_le_one.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hzero := main_regime_nonneg_injective hdiff hord hker
  have h0 := congrFun hzero 0
  simp at h0

/-- Non-vacuity witness for `fischer_uniqueness_special` (`Theorem` `\label{mainSp}`): for
`P(z₁, z₂) = z₁ + z₁ z₂` (`k = 2`, `β = 1`, threshold `1`) and the order-`0` entire function
`φ(z₁, z₂) = z₁`, the Fischer operator image `∂₁ ∂₂ ((z₁ + z₁ z₂) z₁)` is nonzero. -/
theorem mainSp_nonvacuous :
    fischerOp (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
      (MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1)
      (fun z : Fin 2 → ℂ ↦ z 0) ≠ 0 := by
  intro hker
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1
  have hP0 : MvPolynomial.homogeneousComponent 0 P = 0 := by
    rw [show P = MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_X0_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have hP1 : MvPolynomial.homogeneousComponent 1 P = MvPolynomial.X 0 := by
    rw [show P = MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_X0_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  have hP2 : MvPolynomial.homogeneousComponent 2 P = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [show P = MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 from rfl, map_add,
      homogeneousComponent_X0_fin2, homogeneousComponent_X0_mul_X1,
      ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  have hP_exp : P = (∑ n ∈ Finset.range 2, MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent 2 P := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hP0, hP1, hP2, zero_add]
  have hP2_ne : MvPolynomial.homogeneousComponent 2 P ≠ 0 := by
    rw [hP2]; exact X0_mul_X1_ne_zero
  have hφ_eq : (fun z : Fin 2 → ℂ ↦ z 0) = fun z ↦ MvPolynomial.eval z (MvPolynomial.X 0) := by
    ext z; simp
  have hord : Complex.mvEntireOrder (fun z : Fin 2 → ℂ ↦ z 0) <
      ((2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) : ℝ) : EReal) := by
    rw [hφ_eq, Complex.mvEntireOrder_eval_mvPolynomial, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  have hker' : fischerOp (MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.homogeneousComponent 2 P))
      P (fun z : Fin 2 → ℂ ↦ z 0) = 0 := by
    rwa [hP2, map_star_X0_mul_X1]
  have hzero := fischer_uniqueness_special (by omega : 1 < 2) hP_exp hP2_ne
    (differentiable_apply (0 : Fin 2)) hord hker'
  have h1 := congrFun hzero (fun _ ↦ 1)
  simp at h1

end Papers.arxiv_2403_10419
