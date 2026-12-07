module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.QuasiModular
public import Papers.arxiv_2406_14659.EisensteinImagAxis
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import Mathlib.Analysis.Complex.TaylorSeries
import Papers.arxiv_2406_14659.DiskPowerSeries
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# `q`-Expansions and Positivity Cones of Quasimodular Forms (`\QM_w^{s, +}`, `\QM_w^{s, ++}`)

This module connects canonical quasimodular subspaces `ModularForm.quasiModularSubmodule Γ w s`
to `UpperHalfPlane.qExpansion`, defines the cones `\QM_w^{s, +}` (`IsPosQuasiModular`) and
`\QM_w^{s, ++}` (`IsCompletelyPosQuasiModular`) of Section 3 of `arXiv:2406.14659`, proves their
convex-cone properties and strictness witness `Δ ∈ \QM_{12}^{0, +} \setminus \QM_{12}^{0, ++}`, and
establishes the Fourier-coefficient formulas for `D` and `∂_k` together with Proposition 3.1
and Proposition 3.8.

## Main declarations

- `mdifferentiable_of_mem_quasiModularSubmodule`, `periodic_one_of_mem_quasiModularSubmodule`,
  `isBoundedAtImInfty_of_mem_quasiModularSubmodule`,
  `analyticAt_cuspFunction_of_mem_quasiModularSubmodule`,
  `hasSum_qExpansion_of_mem_quasiModularSubmodule`,
  `qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule`: analytic `q`-expansion API on
  `ModularForm.quasiModularSubmodule Γ w s`.
- `HasNonnegFourierCoeffs`, `IsPosQuasiModular`, `IsNonnegQuasiModular`,
  `IsCompletelyPosQuasiModular`, `IsCompletelyPosQuasiModular.isNonnegQuasiModular`,
  `IsCompletelyPosQuasiModular.isPosQuasiModular_of_ne_zero`,
  `discriminant_posQuasiModular_not_completelyPos`: positivity cones and strictness witness `Δ`.
- `qExpansion_one_normalizedDerivOfComplex_coeff`, `qExpansion_one_E2_coeff`,
  `qExpansion_one_serreDerivative_coeff`: Fourier-coefficient formulas for `D F`, `E₂`, and `∂_k F`.
- `prop_dercompletepos`, `prop_serredercompos_coeff_nonneg`, `prop_serredercompos`: Proposition 3.1
  and Proposition 3.8.

## Source correspondence

- Corresponds to Section 3 intro (`\QM_w^{s, +}`, `\QM_w^{s, ++}`), Section 3.1 Proposition 3.1,
  and Section 3.2 Proposition 3.8 (Eq. (30)) of `main.tex` (`arXiv:2406.14659v4`).
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 1. Analytic `q`-Expansions of Quasimodular Forms -/

/-- Every quasimodular form `F ∈ \QM_w^s(Γ)` is holomorphic on `ℍ`. -/
theorem mdifferentiable_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    {F : ℍ → ℂ} (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) : MDiff F := by
  obtain ⟨W, hW⟩ := ModularForm.mem_quasiModularSubmodule_iff.mp hF
  rw [← hW.apply_zero]
  exact (ModularForm.isQuasiModularWitness_iff.mp hW).1 0

private lemma denom_T_eq_one (τ : ℍ) :
    denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
  simp [UpperHalfPlane.denom]

/-- If `T ∈ Γ`, every `F ∈ \QM_w^s(Γ)` is `1`-periodic along `ℍ`. -/
theorem periodic_one_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) :
    Function.Periodic (F ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  obtain ⟨W, hW⟩ := ModularForm.mem_quasiModularSubmodule_iff.mp hF
  have hslash := (ModularForm.isQuasiModularWitness_iff.mp hW).2.2 ModularGroup.T hT τ
  rw [ModularForm.SL_slash_apply, modular_T_smul, denom_T_eq_one, one_zpow, mul_one,
    Fin.sum_univ_succ] at hslash
  have hT10 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
  have hdef : ModularForm.slAutomorphicDefect ModularGroup.T τ = 0 := by
    simp [ModularForm.slAutomorphicDefect_apply, hT10]
  have htail : (∑ i : Fin s, W i.succ τ *
      ModularForm.slAutomorphicDefect ModularGroup.T τ ^ (i.succ : ℕ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdef]; simp
  rw [htail, add_zero, congrFun hW.apply_zero τ] at hslash
  simpa using hslash

/-- When `T ∈ Γ`, `1` is a strict period of `Γ.map (mapGL ℝ)`. -/
theorem one_mem_strictPeriods_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) :
    (1 : ℝ) ∈ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples 1

/-- When `T ∈ Γ`, every `F ∈ \QM_w^s(Γ)` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) : IsBoundedAtImInfty F := by
  obtain ⟨W, hW⟩ := ModularForm.mem_quasiModularSubmodule_iff.mp hF
  have hc : IsCusp OnePoint.infty (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) :=
    (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos
      (one_mem_strictPeriods_of_T_mem hT)
  have hb0 := (ModularForm.isQuasiModularWitness_iff.mp hW).2.1 0 hc (1 : GL (Fin 2) ℝ) (by simp)
  rwa [SlashAction.slash_one, hW.apply_zero] at hb0

/-- When `T ∈ Γ`, `cuspFunction 1 F` is analytic at `0` for every `F ∈ \QM_w^s(Γ)`. -/
theorem analyticAt_cuspFunction_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) :
    AnalyticAt ℂ (cuspFunction 1 F) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (periodic_one_of_mem_quasiModularSubmodule hT hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule hT hF)

/-- Convergent `q`-expansion `F(z) = ∑_{m ≥ 0} coeff_m(F) q^m` for `F ∈ \QM_w^s(Γ)` (`T ∈ Γ`). -/
theorem hasSum_qExpansion_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 F).coeff m • Function.Periodic.qParam 1 τ ^ m) (F τ) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (periodic_one_of_mem_quasiModularSubmodule hT hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule hT hF) τ

/-- `q`-expansion faithfulness on `\QM_w^s(Γ)` when `T ∈ Γ`: `qExpansion 1 F = 0 ↔ F = 0`. -/
theorem qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) :
    qExpansion 1 F = 0 ↔ F = 0 :=
  UpperHalfPlane.qExpansion_eq_zero_iff one_pos
    (periodic_one_of_mem_quasiModularSubmodule hT hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule hT hF)

/-- Vanishing at `i∞` for `F ∈ \QM_w^s(Γ)` (`T ∈ Γ`) is equivalent to
`(qExpansion 1 F).coeff 0 = 0`. -/
theorem isZeroAtImInfty_iff_qExpansion_coeff_zero {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) :
    IsZeroAtImInfty F ↔ (qExpansion 1 F).coeff 0 = 0 := by
  have htend : Tendsto F atImInfty (𝓝 ((qExpansion 1 F).coeff 0)) :=
    UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos
      (hasSum_qExpansion_of_mem_quasiModularSubmodule hT hF)
  refine ⟨fun h0 ↦ tendsto_nhds_unique htend h0, fun hc ↦ ?_⟩
  rw [IsZeroAtImInfty, ZeroAtFilter]
  rwa [hc] at htend

/-! ### 2. Derivative and Serre-Derivative `q`-Expansion Coefficients -/

/-- If `F` is `1`-periodic and holomorphic on `ℍ`, then `D F` is holomorphic and `1`-periodic. -/
theorem mdifferentiable_and_periodic_normalizedDerivOfComplex {F : ℍ → ℂ}
    (hfper : Function.Periodic (F ∘ ofComplex) 1) (hfhol : MDiff F) :
    MDiff (D F) ∧ Function.Periodic (D F ∘ ofComplex) 1 := by
  have hmd : MDiff (D F) := by
    rw [UpperHalfPlane.mdifferentiable_iff] at hfhol ⊢
    have han : AnalyticOnNhd ℂ (F ∘ ofComplex) upperHalfPlaneSet :=
      hfhol.analyticOnNhd isOpen_upperHalfPlaneSet
    have heq : Set.EqOn (D F ∘ ofComplex)
        (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * deriv (F ∘ ofComplex) z) upperHalfPlaneSet :=
      fun z hz ↦ by
        simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, normalizedDerivOfComplex]
    exact ((han.deriv.differentiableOn.const_smul (2 * Real.pi * Complex.I)⁻¹).congr heq)
  have hslashT : (F ∣[(0 : ℤ)] ModularGroup.T) = F := by
    ext τ
    rw [ModularForm.SL_slash_apply, modular_T_smul, denom_T_eq_one, one_zpow, mul_one]
    have hp := hfper (τ : ℂ)
    have hv : ofComplex ((τ : ℂ) + 1) = ((1 : ℝ) +ᵥ τ : ℍ) := by
      rw [← UpperHalfPlane.ofComplex_apply ((1 : ℝ) +ᵥ τ), UpperHalfPlane.coe_vadd,
        Complex.ofReal_one, add_comm]
    simpa [Function.comp_apply, hv, ofComplex_apply] using hp
  have hperD : Function.Periodic (D F ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have hD := congrFun (normalizedDerivOfComplex_SL_slash (k := 0) hfhol (γ := ModularGroup.T)) τ
    rw [hslashT, Pi.sub_apply] at hD
    simp only [Int.cast_zero, zero_mul, sub_zero] at hD
    rw [ModularForm.SL_slash_apply, modular_T_smul, denom_T_eq_one, one_zpow,
      mul_one] at hD
    exact hD.symm
  exact ⟨hmd, hperD⟩

/-- Chain rule `D F τ = q · (cuspFunction 1 F)'(q)` (`q = exp(2πiτ)`) for `1`-periodic bounded
holomorphic `F : ℍ → ℂ`. -/
theorem normalizedDerivOfComplex_eq_qParam_mul_deriv_cuspFunction {F : ℍ → ℂ}
    (hfper : Function.Periodic (F ∘ ofComplex) 1) (hfhol : MDiff F) (hfbdd : IsBoundedAtImInfty F)
    (τ : ℍ) :
    D F τ = Function.Periodic.qParam 1 τ *
      deriv (cuspFunction 1 F) (Function.Periodic.qParam 1 τ) := by
  set g := cuspFunction 1 F
  have hdiff_ball : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hq_lt : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hg_at : DifferentiableAt ℂ g (Function.Periodic.qParam 1 (τ : ℂ)) :=
    hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hq_lt))
  have hq_deriv : HasDerivAt (Function.Periodic.qParam 1)
      (Function.Periodic.qParam 1 (τ : ℂ) * (2 * Real.pi * Complex.I)) (τ : ℂ) := by
    have h1 : Function.Periodic.qParam 1 =
        fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * z) := by
      ext z; simp [Function.Periodic.qParam]
    rw [h1]
    exact (((hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi * Complex.I)).cexp).congr_deriv
      (by simp)
  have hcomp : HasDerivAt (g ∘ Function.Periodic.qParam 1)
      (deriv g (Function.Periodic.qParam 1 (τ : ℂ)) *
        (Function.Periodic.qParam 1 (τ : ℂ) * (2 * Real.pi * Complex.I))) (τ : ℂ) :=
    hg_at.hasDerivAt.comp (τ : ℂ) hq_deriv
  have heq : (F ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (g ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
    let w : ℍ := ⟨z, hz⟩
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos hz] using
      (eq_cuspFunction w one_ne_zero hfper).symm
  have hd := (hcomp.congr_of_eventuallyEq heq).deriv
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [normalizedDerivOfComplex, hd]
  field_simp

/-- Fourier-coefficient rule `(qExpansion 1 (D F)).coeff n = n * (qExpansion 1 F).coeff n`. -/
theorem qExpansion_one_normalizedDerivOfComplex_coeff {F : ℍ → ℂ}
    (hfper : Function.Periodic (F ∘ ofComplex) 1) (hfhol : MDiff F) (hfbdd : IsBoundedAtImInfty F)
    (n : ℕ) :
    (qExpansion 1 (D F)).coeff n = (n : ℂ) * (qExpansion 1 F).coeff n := by
  obtain ⟨hDhol, hDper⟩ := mdifferentiable_and_periodic_normalizedDerivOfComplex hfper hfhol
  have hDbdd : IsBoundedAtImInfty (D F) := isBoundedAtImInfty_normalizedDerivOfComplex hfhol hfbdd
  have hDan : AnalyticAt ℂ (cuspFunction 1 (D F)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hDper hDhol hDbdd
  set g := cuspFunction 1 F
  have hdiff_ball : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have han_ball : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    hdiff_ball.analyticOnNhd Metric.isOpen_ball
  have hdiff_dg : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) :=
    han_ball.deriv.differentiableOn
  have hsumD : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ ((m : ℂ) * (qExpansion 1 F).coeff m) • Function.Periodic.qParam 1 τ ^ m)
        (D F τ) := by
    intro τ
    set q := Function.Periodic.qParam 1 (τ : ℂ)
    have hq : q ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero]
      exact Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have htaylor := hasSum_taylorSeries_on_ball hdiff_dg hq
    simp only [sub_zero] at htaylor
    have hterm : ∀ m : ℕ,
        ((m + 1 : ℂ) * (qExpansion 1 F).coeff (m + 1)) * q ^ m =
          (m.factorial : ℂ)⁻¹ • q ^ m • iteratedDeriv m (deriv g) 0 := by
      intro m
      rw [smul_eq_mul, smul_eq_mul, ← iteratedDeriv_succ', qExpansion_coeff]
      have hfac : ((m + 1).factorial : ℂ) = (m + 1 : ℂ) * (m.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hmf0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm10 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      dsimp only [g]
      rw [hfac]
      field_simp
    have htaylor' : HasSum (fun m : ℕ ↦ ((m + 1 : ℂ) * (qExpansion 1 F).coeff (m + 1)) * q ^ m)
        (deriv g q) := htaylor.congr_fun hterm
    have hmul : HasSum (fun m : ℕ ↦ ((m + 1 : ℂ) * (qExpansion 1 F).coeff (m + 1)) * q ^ (m + 1))
        (q * deriv g q) := by
      refine (htaylor'.mul_left q).congr_fun fun m ↦ ?_
      rw [pow_succ]; ring
    rw [normalizedDerivOfComplex_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd τ]
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, smul_eq_mul]
    dsimp only [q, g] at hmul
    exact hmul.congr_fun fun m ↦ by push_cast; ring
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hDan hsumD n).symm

/-- `q`-expansion coefficients of `E₂`: constant term `1`, and `-24 σ₁(n)` for `n ≥ 1`. -/
theorem qExpansion_one_E2_coeff (n : ℕ) :
    (qExpansion 1 EisensteinSeries.E2).coeff n =
      if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  have hE2mem : EisensteinSeries.E2 ∈ ModularForm.quasiModularSubmodule ⊤ 2 1 :=
    ModularForm.E2_mem_quasiModularSubmodule ⊤
  have han : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
    analyticAt_cuspFunction_of_mem_quasiModularSubmodule (by trivial) hE2mem
  let c : ℕ → ℂ := fun m ↦ if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ)
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ c m • Function.Periodic.qParam 1 τ ^ m)
      (EisensteinSeries.E2 τ) := by
    intro τ
    have hq : Function.Periodic.qParam 1 (τ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * τ) := by
      simp [Function.Periodic.qParam]
    have hs1 : Summable fun m : ℕ+ ↦
        (ArithmeticFunction.sigma 1 m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ (m : ℕ) :=
      summable_sigma_mul_cexp_pnat (le_refl 1) τ
    let g : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ) * Function.Periodic.qParam 1 τ ^ m
    have hg_sum : Summable g := by
      have hs1' : Summable fun m : ℕ ↦ g (m + 1) := by
        have hcomp : Summable fun m : ℕ ↦
            -24 * ((ArithmeticFunction.sigma 1 (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * τ) ^ (m + 1)) :=
          (hs1.comp_injective fun _ _ h ↦ Nat.succ.inj (Subtype.mk.inj h)).mul_left (-24 : ℂ)
        refine hcomp.congr fun m ↦ ?_
        simp only [g, Nat.succ_ne_zero, ↓reduceIte, hq]; ring
      exact (summable_nat_add_iff 1).mp hs1'
    rw [E2_eq_tsum τ]
    have htsum : 1 - 24 * (∑' m : ℕ+, (ArithmeticFunction.sigma 1 m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * τ) ^ (m : ℕ)) =
        1 + ∑' m : ℕ, g m := by
      have hpnat : (∑' m : ℕ+, g m) = ∑' m : ℕ, g m :=
        tsum_pnat_eq_tsum_of_zero (by simp [g]) hg_sum
      rw [← hpnat, sub_eq_add_neg, ← neg_mul, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m ↦ ?_
      simp only [g, m.ne_zero, ↓reduceIte, hq]; ring
    rw [htsum]
    have hc_eq : (fun m : ℕ ↦ c m • Function.Periodic.qParam 1 τ ^ m) =
        fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) + g m := by
      ext m; by_cases hm : m = 0 <;> simp [c, g, hm, smul_eq_mul, mul_assoc]
    rw [hc_eq]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add hg_sum.hasSum
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos han hsum n).symm

/-- Fourier-coefficient formula for the weight-`k` Serre derivative `∂_k F`. -/
theorem qExpansion_one_serreDerivative_coeff {F : ℍ → ℂ}
    (hfper : Function.Periodic (F ∘ ofComplex) 1) (hfhol : MDiff F) (hfbdd : IsBoundedAtImInfty F)
    (k : ℂ) (n : ℕ) :
    (qExpansion 1 (serreDerivative k F)).coeff n =
      ((n : ℂ) - k / 12) * (qExpansion 1 F).coeff n +
        2 * k * ∑ m ∈ Finset.Icc 1 n,
          (ArithmeticFunction.sigma 1 m : ℂ) * (qExpansion 1 F).coeff (n - m) := by
  obtain ⟨hDhol, hDper⟩ := mdifferentiable_and_periodic_normalizedDerivOfComplex hfper hfhol
  have hDbdd : IsBoundedAtImInfty (D F) := isBoundedAtImInfty_normalizedDerivOfComplex hfhol hfbdd
  have hanF : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hanD : AnalyticAt ℂ (cuspFunction 1 (D F)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hDper hDhol hDbdd
  have hE2mem : EisensteinSeries.E2 ∈ ModularForm.quasiModularSubmodule ⊤ 2 1 :=
    ModularForm.E2_mem_quasiModularSubmodule ⊤
  have hanE2 : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
    analyticAt_cuspFunction_of_mem_quasiModularSubmodule (by trivial) hE2mem
  have hanE2F : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * F)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hanE2.continuousAt hanF.continuousAt]
    exact hanE2.mul hanF
  have hanSmul : AnalyticAt ℂ (cuspFunction 1 ((k * 12⁻¹ : ℂ) • (EisensteinSeries.E2 * F))) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hanE2F.continuousAt]
    exact hanE2F.const_smul
  have hserre_eq : serreDerivative k F = D F - (k * 12⁻¹ : ℂ) • (EisensteinSeries.E2 * F) := by
    ext τ; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]
  rw [hserre_eq, UpperHalfPlane.qExpansion_sub hanD hanSmul,
    UpperHalfPlane.qExpansion_smul hanE2F,
    UpperHalfPlane.qExpansion_mul hanE2 hanF,
    map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_one_normalizedDerivOfComplex_coeff hfper hfhol hfbdd n,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases n with _ | n'
  · have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    simp only [Finset.sum_range_one, tsub_zero, qExpansion_one_E2_coeff 0, ↓reduceIte, one_mul,
      hIcc0, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero]
    ring
  · rw [Finset.sum_range_succ', qExpansion_one_E2_coeff 0]
    simp only [↓reduceIte, one_mul, tsub_zero]
    have hsum_eq : (∑ i ∈ Finset.range (n' + 1),
        (qExpansion 1 EisensteinSeries.E2).coeff (i + 1) *
          (qExpansion 1 F).coeff (n' + 1 - (i + 1))) =
        -24 * ∑ m ∈ Finset.Icc 1 (n' + 1),
          (ArithmeticFunction.sigma 1 m : ℂ) * (qExpansion 1 F).coeff (n' + 1 - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, ?_, ?_⟩) fun i _ ↦ ?_
      · rw [Finset.mem_range] at hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.mem_Icc] at hm
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_Icc] at hm; omega
      · rw [qExpansion_one_E2_coeff (i + 1)]
        simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
    rw [hsum_eq]; ring

/-! ### 3. Positivity Cones `\QM_w^{s, +}` and `\QM_w^{s, ++}`, Prop 3.1, and Prop 3.7 -/

/-- A `1`-periodic function `F : ℍ → ℂ` has nonnegative real Fourier coefficients if every
coefficient of `qExpansion 1 F` is real and nonnegative. -/
@[nolint defsWithUnderscore]
def HasNonnegFourierCoeffs (F : ℍ → ℂ) : Prop :=
  ∀ n : ℕ, ((qExpansion 1 F).coeff n).im = 0 ∧ 0 ≤ ((qExpansion 1 F).coeff n).re

theorem hasNonnegFourierCoeffs_def (F : ℍ → ℂ) :
    HasNonnegFourierCoeffs F =
      ∀ n : ℕ, ((qExpansion 1 F).coeff n).im = 0 ∧ 0 ≤ ((qExpansion 1 F).coeff n).re := by rfl

@[simp, grind =]
theorem hasNonnegFourierCoeffs_iff (F : ℍ → ℂ) :
    HasNonnegFourierCoeffs F ↔
      ∀ n : ℕ, ((qExpansion 1 F).coeff n).im = 0 ∧ 0 ≤ ((qExpansion 1 F).coeff n).re := by rfl

/-- Positive quasimodular forms `F ∈ \QM_w^{s, +}(Γ)` (`F ∈ \QM_w^s(Γ)` and `F(it) > 0`
for all `t > 0`). -/
@[nolint defsWithUnderscore]
def IsPosQuasiModular (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : Prop :=
  F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ IsImagAxisPos F

theorem isPosQuasiModular_def (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) (F : ℍ → ℂ) :
    IsPosQuasiModular Γ w s F =
      (F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ IsImagAxisPos F) := by rfl

@[simp, grind =]
theorem isPosQuasiModular_iff {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F : ℍ → ℂ} :
    IsPosQuasiModular Γ w s F ↔
      F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ IsImagAxisPos F := by rfl

/-- Nonnegative quasimodular forms (`F ∈ \QM_w^s(Γ)` and `F(it) ≥ 0` for all `t > 0`). -/
@[nolint defsWithUnderscore]
def IsNonnegQuasiModular (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : Prop :=
  F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ IsImagAxisNonneg F

theorem isNonnegQuasiModular_def (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) (F : ℍ → ℂ) :
    IsNonnegQuasiModular Γ w s F =
      (F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ IsImagAxisNonneg F) := by rfl

@[simp, grind =]
theorem isNonnegQuasiModular_iff {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F : ℍ → ℂ} :
    IsNonnegQuasiModular Γ w s F ↔
      F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ IsImagAxisNonneg F := by rfl

/-- Every strictly positive quasimodular form is nonnegative on the imaginary axis. -/
theorem IsPosQuasiModular.isNonnegQuasiModular {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    {F : ℍ → ℂ} (hF : IsPosQuasiModular Γ w s F) : IsNonnegQuasiModular Γ w s F :=
  ⟨hF.1, hF.2.nonneg⟩

/-- Completely positive quasimodular forms `F ∈ \QM_w^{s, ++}(Γ)` (`F ∈ \QM_w^s(Γ)` with
nonnegative real `q`-expansion coefficients at `i∞`). -/
@[nolint defsWithUnderscore]
def IsCompletelyPosQuasiModular (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) (F : ℍ → ℂ) : Prop :=
  F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ HasNonnegFourierCoeffs F

theorem isCompletelyPosQuasiModular_def (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) (F : ℍ → ℂ) :
    IsCompletelyPosQuasiModular Γ w s F =
      (F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ HasNonnegFourierCoeffs F) := by rfl

@[simp, grind =]
theorem isCompletelyPosQuasiModular_iff {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F : ℍ → ℂ} :
    IsCompletelyPosQuasiModular Γ w s F ↔
      F ∈ ModularForm.quasiModularSubmodule Γ w s ∧ HasNonnegFourierCoeffs F := by rfl

/-- Convex-cone closure of `IsPosQuasiModular` under addition. -/
theorem IsPosQuasiModular.add {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F G : ℍ → ℂ}
    (hF : IsPosQuasiModular Γ w s F) (hG : IsPosQuasiModular Γ w s G) :
    IsPosQuasiModular Γ w s (F + G) :=
  ⟨Submodule.add_mem _ hF.1 hG.1, hF.2.add hG.2⟩

/-- Convex-cone closure of `IsPosQuasiModular` under positive real scaling. -/
theorem IsPosQuasiModular.const_smul {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {c : ℝ}
    (hc : 0 < c) {F : ℍ → ℂ} (hF : IsPosQuasiModular Γ w s F) :
    IsPosQuasiModular Γ w s ((c : ℂ) • F) :=
  ⟨Submodule.smul_mem _ (c : ℂ) hF.1, hF.2.const_smul hc⟩

/-- Zero belongs to `IsNonnegQuasiModular`. -/
theorem isNonnegQuasiModular_zero (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (s : ℕ) :
    IsNonnegQuasiModular Γ w s 0 :=
  ⟨Submodule.zero_mem _, isImagAxisNonneg_zero⟩

/-- Convex-cone closure of `IsNonnegQuasiModular` under addition. -/
theorem IsNonnegQuasiModular.add {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F G : ℍ → ℂ}
    (hF : IsNonnegQuasiModular Γ w s F) (hG : IsNonnegQuasiModular Γ w s G) :
    IsNonnegQuasiModular Γ w s (F + G) :=
  ⟨Submodule.add_mem _ hF.1 hG.1, hF.2.add hG.2⟩

/-- Convex-cone closure of `IsNonnegQuasiModular` under nonnegative real scaling. -/
theorem IsNonnegQuasiModular.const_smul {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {c : ℝ}
    (hc : 0 ≤ c) {F : ℍ → ℂ} (hF : IsNonnegQuasiModular Γ w s F) :
    IsNonnegQuasiModular Γ w s ((c : ℂ) • F) :=
  ⟨Submodule.smul_mem _ (c : ℂ) hF.1, hF.2.const_smul hc⟩

/-- Convex-cone closure of `IsCompletelyPosQuasiModular` under addition (`T ∈ Γ`). -/
theorem IsCompletelyPosQuasiModular.add {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F G : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular Γ w s F) (hG : IsCompletelyPosQuasiModular Γ w s G) :
    IsCompletelyPosQuasiModular Γ w s (F + G) := by
  refine ⟨Submodule.add_mem _ hF.1 hG.1, fun n ↦ ?_⟩
  rw [UpperHalfPlane.qExpansion_add (analyticAt_cuspFunction_of_mem_quasiModularSubmodule hT hF.1)
    (analyticAt_cuspFunction_of_mem_quasiModularSubmodule hT hG.1), map_add]
  exact ⟨by simp [(hF.2 n).1, (hG.2 n).1], add_nonneg (hF.2 n).2 (hG.2 n).2⟩

/-- Convex-cone closure of `IsCompletelyPosQuasiModular` under nonnegative real scaling
(`T ∈ Γ`). -/
theorem IsCompletelyPosQuasiModular.const_smul {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {c : ℝ} (hc : 0 ≤ c) {F : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular Γ w s F) :
    IsCompletelyPosQuasiModular Γ w s ((c : ℂ) • F) := by
  refine ⟨Submodule.smul_mem _ (c : ℂ) hF.1, fun n ↦ ?_⟩
  have han := analyticAt_cuspFunction_of_mem_quasiModularSubmodule hT hF.1
  rw [UpperHalfPlane.qExpansion_smul han, PowerSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · simp [(hF.2 n).1]
  · simp [(hF.2 n).1, mul_nonneg hc (hF.2 n).2]

/-- Multiplicative closure of `IsCompletelyPosQuasiModular` (`T ∈ Γ`). -/
theorem IsCompletelyPosQuasiModular.mul {Γ : Subgroup SL(2, ℤ)} {w₁ w₂ : ℤ} {s₁ s₂ : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F G : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular Γ w₁ s₁ F) (hG : IsCompletelyPosQuasiModular Γ w₂ s₂ G) :
    IsCompletelyPosQuasiModular Γ (w₁ + w₂) (s₁ + s₂) (F * G) := by
  refine ⟨ModularForm.mul_mem_quasiModularSubmodule hF.1 hG.1, fun n ↦ ?_⟩
  have hm := UpperHalfPlane.qExpansion_mul
    (analyticAt_cuspFunction_of_mem_quasiModularSubmodule hT hF.1)
    (analyticAt_cuspFunction_of_mem_quasiModularSubmodule hT hG.1)
  rw [hm, PowerSeries.coeff_mul]
  have hterm : ∀ p : ℕ × ℕ, ((qExpansion 1 F).coeff p.1 * (qExpansion 1 G).coeff p.2).im = 0 ∧
      0 ≤ ((qExpansion 1 F).coeff p.1 * (qExpansion 1 G).coeff p.2).re := fun p ↦ by
    have h1 : (qExpansion 1 F).coeff p.1 = (((qExpansion 1 F).coeff p.1).re : ℂ) := by
      apply Complex.ext <;> simp [(hF.2 p.1).1]
    have h2 : (qExpansion 1 G).coeff p.2 = (((qExpansion 1 G).coeff p.2).re : ℂ) := by
      apply Complex.ext <;> simp [(hG.2 p.2).1]
    rw [h1, h2, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by simpa using mul_nonneg (hF.2 p.1).2 (hG.2 p.2).2⟩
  refine ⟨?_, ?_⟩
  · rw [Complex.im_sum]; exact Finset.sum_eq_zero fun p _ ↦ (hterm p).1
  · rw [Complex.re_sum]; exact Finset.sum_nonneg fun p _ ↦ (hterm p).2

/-- Every completely positive quasimodular form (`T ∈ Γ`) is strictly positive on the imaginary
axis whenever `F ≠ 0` (`\QM_w^{s, ++} \setminus \{0\} \subset \QM_w^{s, +}`). -/
theorem IsCompletelyPosQuasiModular.isPosQuasiModular_of_ne_zero {Γ : Subgroup SL(2, ℤ)}
    {w : ℤ} {s : ℕ} (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular Γ w s F) (hF0 : F ≠ 0) :
    IsPosQuasiModular Γ w s F := by
  refine ⟨hF.1, fun t ht ↦ ?_⟩
  have hq0 : qExpansion 1 F ≠ 0 :=
    mt (qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule hT hF.1).mp hF0
  have hex : ∃ m : ℕ, 0 < ((qExpansion 1 F).coeff m).re := by
    by_contra! hall
    apply hq0
    ext m
    apply Complex.ext
    · simp [le_antisymm (hall m) (hF.2 m).2]
    · simp [(hF.2 m).1]
  obtain ⟨m₀, hm₀⟩ := hex
  have hsum_c := hasSum_qExpansion_of_mem_quasiModularSubmodule hT hF.1 (imagAxis t ht)
  have hterm : ∀ m : ℕ, (qExpansion 1 F).coeff m • Function.Periodic.qParam 1 (imagAxis t ht) ^ m =
      ((((qExpansion 1 F).coeff m).re * Real.exp (-2 * Real.pi * t) ^ m : ℝ) : ℂ) := by
    intro m
    have hc : (qExpansion 1 F).coeff m = (((qExpansion 1 F).coeff m).re : ℂ) := by
      apply Complex.ext <;> simp [(hF.2 m).1]
    have hq : Function.Periodic.qParam 1 (imagAxis t ht : ℂ) =
        (Real.exp (-2 * Real.pi * t) : ℂ) := by
      simpa [Function.Periodic.qParam] using cexp_two_pi_I_imagAxis t ht
    rw [smul_eq_mul, hc, hq]; push_cast; rfl
  have hsum_r : Summable fun m : ℕ ↦
      ((qExpansion 1 F).coeff m).re * Real.exp (-2 * Real.pi * t) ^ m := by
    have hc : Summable fun m : ℕ ↦
        ((qExpansion 1 F).coeff m • Function.Periodic.qParam 1 (imagAxis t ht) ^ m).re :=
      Complex.reCLM.summable hsum_c.summable
    refine hc.congr fun m ↦ ?_
    rw [hterm m, Complex.ofReal_re]
  refine ⟨∑' m : ℕ, ((qExpansion 1 F).coeff m).re * Real.exp (-2 * Real.pi * t) ^ m, ?_, ?_⟩
  · have hpos0 : 0 < ((qExpansion 1 F).coeff m₀).re * Real.exp (-2 * Real.pi * t) ^ m₀ :=
      mul_pos hm₀ (pow_pos (Real.exp_pos _) m₀)
    have hle := hsum_r.le_tsum m₀ fun m _ ↦
      mul_nonneg (hF.2 m).2 (pow_nonneg (Real.exp_pos _).le m)
    linarith
  · exact hsum_c.tsum_eq.symm.trans ((tsum_congr hterm).trans (Complex.ofReal_tsum _).symm)

/-- Every completely positive quasimodular form (`T ∈ Γ`) is nonnegative on the imaginary axis. -/
theorem IsCompletelyPosQuasiModular.isNonnegQuasiModular {Γ : Subgroup SL(2, ℤ)}
    {w : ℤ} {s : ℕ} (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular Γ w s F) :
    IsNonnegQuasiModular Γ w s F := by
  by_cases hF0 : F = 0
  · subst hF0; exact isNonnegQuasiModular_zero Γ w s
  · exact IsPosQuasiModular.isNonnegQuasiModular
      (IsCompletelyPosQuasiModular.isPosQuasiModular_of_ne_zero hT hF hF0)

/-- Strictness of `\QM_{12}^{0, ++} \subset \QM_{12}^{0, +}`: `Δ` is positive on the imaginary axis
but not completely positive since `(qExpansion 1 Δ).coeff 2 = -24 < 0`. -/
theorem discriminant_posQuasiModular_not_completelyPos :
    IsPosQuasiModular ⊤ 12 0 ModularForm.discriminant ∧
      ¬ IsCompletelyPosQuasiModular ⊤ 12 0 ModularForm.discriminant := by
  have hmem : (ModularForm.discriminant : ℍ → ℂ) ∈ ModularForm.quasiModularSubmodule ⊤ 12 0 := by
    rw [ModularForm.mem_quasiModularSubmodule_zero_iff]
    exact ⟨(ModularFormClass.modularForm CuspForm.discriminant).mcast rfl
      (MonoidHom.range_eq_map _).symm, rfl⟩
  refine ⟨⟨hmem, isImagAxisPos_discriminant⟩, fun hcp ↦ ?_⟩
  have h2 := (hcp.2 2).2
  rw [TauCeti.ModularForm.discriminant_qExpansion_coeff_two] at h2
  norm_num at h2

/-- For a level-one quasimodular cusp form `F ∈ \QM_w^s` (`IsZeroAtImInfty F`), `F ∈ \QM_w^{s, ++}`
if and only if `D F ∈ \QM_{w+2}^{s+1, ++}`. -/
theorem prop_dercompletepos {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s) (hcusp : IsZeroAtImInfty F) :
    IsCompletelyPosQuasiModular ⊤ w s F ↔
      IsCompletelyPosQuasiModular ⊤ (w + 2) (s + 1) (D F) := by
  have hDF : D F ∈ ModularForm.quasiModularSubmodule ⊤ (w + 2) (s + 1) :=
    ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hF
  have hc0 : (qExpansion 1 F).coeff 0 = 0 :=
    (isZeroAtImInfty_iff_qExpansion_coeff_zero (by trivial) hF).mp hcusp
  have hcoeff : ∀ n : ℕ, (qExpansion 1 (D F)).coeff n = (n : ℂ) * (qExpansion 1 F).coeff n :=
    qExpansion_one_normalizedDerivOfComplex_coeff
      (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF)
      (mdifferentiable_of_mem_quasiModularSubmodule hF)
      (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF)
  constructor
  · intro ⟨_, hnn⟩
    refine ⟨hDF, fun n ↦ ?_⟩
    rw [hcoeff n]
    exact ⟨by simp [(hnn n).1], by simp [(hnn n).1, mul_nonneg (Nat.cast_nonneg n) (hnn n).2]⟩
  · intro ⟨_, hnn⟩
    refine ⟨hF, fun n ↦ ?_⟩
    rcases n with _ | m
    · simp [hc0]
    · have hm1 := hnn (m + 1)
      rw [hcoeff (m + 1)] at hm1
      simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_im, Complex.natCast_re,
        zero_mul, add_zero, sub_zero] at hm1
      have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      exact ⟨(mul_eq_zero.mp hm1.1).resolve_left hpos.ne',
        nonneg_of_mul_nonneg_right hm1.2 hpos⟩

/-- If `F ∈ \QM_w^{s, ++}`, then for every `k ≥ 0` and `n ≥ k / 12`, the `n`-th Fourier coefficient
of `∂_k F` is real and nonnegative. -/
theorem prop_serredercompos_coeff_nonneg {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular ⊤ w s F) {k : ℝ} (hk : 0 ≤ k) {n : ℕ}
    (hn : k / 12 ≤ n) :
    ((qExpansion 1 (serreDerivative (k : ℂ) F)).coeff n).im = 0 ∧
      0 ≤ ((qExpansion 1 (serreDerivative (k : ℂ) F)).coeff n).re := by
  rw [qExpansion_one_serreDerivative_coeff
    (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF.1)
    (mdifferentiable_of_mem_quasiModularSubmodule hF.1)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF.1)]
  have hc_real : ∀ m : ℕ, (qExpansion 1 F).coeff m = (((qExpansion 1 F).coeff m).re : ℂ) :=
    fun m ↦ by apply Complex.ext <;> simp [(hF.2 m).1]
  have hrhs : (((n : ℂ) - (k : ℂ) / 12) * (qExpansion 1 F).coeff n +
      2 * (k : ℂ) * ∑ m ∈ Finset.Icc 1 n,
        (ArithmeticFunction.sigma 1 m : ℂ) * (qExpansion 1 F).coeff (n - m)) =
      ((((n : ℝ) - k / 12) * ((qExpansion 1 F).coeff n).re +
        2 * k * ∑ m ∈ Finset.Icc 1 n,
          (ArithmeticFunction.sigma 1 m : ℝ) * ((qExpansion 1 F).coeff (n - m)).re : ℝ) : ℂ) := by
    rw [hc_real n]
    have hsum : (∑ m ∈ Finset.Icc 1 n,
        (ArithmeticFunction.sigma 1 m : ℂ) * (qExpansion 1 F).coeff (n - m)) =
        ((∑ m ∈ Finset.Icc 1 n,
          (ArithmeticFunction.sigma 1 m : ℝ) * ((qExpansion 1 F).coeff (n - m)).re : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hc_real (n - m)]; norm_cast
    rw [hsum]; push_cast; rfl
  rw [hrhs]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr hn) (hF.2 n).2)
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hF.2 (n - m)).2))

/-- If `F ∈ \QM_w^{s, ++}` has Fourier coefficients vanishing for `m < n₀` where `n₀ ≥ k / 12 ≥ 0`,
then `∂_k F ∈ \QM_{w+2}^{s+1, ++}`. -/
theorem prop_serredercompos {w : ℤ} {s n₀ : ℕ} {F : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular ⊤ w s F)
    (hvan : ∀ m < n₀, (qExpansion 1 F).coeff m = 0)
    {k : ℝ} (hk : 0 ≤ k) (hn₀ : k / 12 ≤ n₀) :
    IsCompletelyPosQuasiModular ⊤ (w + 2) (s + 1) (serreDerivative (k : ℂ) F) := by
  have hmem : serreDerivative (k : ℂ) F ∈ ModularForm.quasiModularSubmodule ⊤ (w + 2) (s + 1) := by
    have hD : D F ∈ ModularForm.quasiModularSubmodule ⊤ (w + 2) (s + 1) :=
      ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hF.1
    have hE2F : EisensteinSeries.E2 * F ∈ ModularForm.quasiModularSubmodule ⊤ (w + 2) (s + 1) := by
      have hm := ModularForm.mul_mem_quasiModularSubmodule
        (ModularForm.E2_mem_quasiModularSubmodule ⊤) hF.1
      rwa [add_comm (2 : ℤ) w, add_comm 1 s] at hm
    have heq : serreDerivative (k : ℂ) F = D F - ((k : ℂ) * 12⁻¹) • (EisensteinSeries.E2 * F) := by
      ext τ; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Submodule.sub_mem _ hD (Submodule.smul_mem _ _ hE2F)
  refine ⟨hmem, fun n ↦ ?_⟩
  by_cases hnn₀ : n₀ ≤ n
  · exact prop_serredercompos_coeff_nonneg hF hk (hn₀.trans (Nat.cast_le.mpr hnn₀))
  · push Not at hnn₀
    rw [qExpansion_one_serreDerivative_coeff
      (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF.1)
      (mdifferentiable_of_mem_quasiModularSubmodule hF.1)
      (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF.1),
      hvan n hnn₀, mul_zero, zero_add]
    have hsum0 : (∑ m ∈ Finset.Icc 1 n,
        (ArithmeticFunction.sigma 1 m : ℂ) * (qExpansion 1 F).coeff (n - m)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [hvan (n - m) (by omega), mul_zero]
    simp [hsum0]

end Papers.arxiv_2406_14659
