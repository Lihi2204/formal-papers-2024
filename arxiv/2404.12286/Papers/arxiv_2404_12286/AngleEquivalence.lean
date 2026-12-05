module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.AngleOperators

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Momentum, Cayley Relations, and Formal Power Series Bridge for Angle Operators

Formalization of the operators `q⁻¹ p`, `p q⁻¹`, their actions on the Gaussian-polynomial basis
`x^m e^{-α x² / 2}`, the Cayley relations for the bounded shifts `shiftB0CLM` and `shiftB1CLM` on
`U (x^m e^{-α x² / 2})`, and the unified formal-power-series Cayley–logarithm bridge
`opArctan_eq_neg_I_div_two_opLog_of_cayley` underpinning **Lemma 4.5 (`\label{uag}`)** and
**Theorem 4.9 (`\label{ang}`)** in Sections 4.1–4.2 of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`).

## Main declarations

- `opQInvP`, `opPQInv`: the operators `q⁻¹ p` and `p q⁻¹` on `L²(ℝ)`.
- `momOp_gaussPolyLp`, `opQInvP_gaussPolyLp_even`, `opPQInv_gaussPolyLp_odd`: exact actions of
  `p = -i d/dx`, `q⁻¹ p`, and `p q⁻¹` on `gaussPolyLp m hα`.
- `shiftB0CLM_cayley_gaussPolyLp`, `shiftB1CLM_cayley_gaussPolyLp`: Cayley relations linking
  `shiftB0CLM` / `shiftB1CLM` to the nilpotent shift action on `U (x^m e^{-α x² / 2})`.
- `opArctan_eq_neg_I_div_two_opLog_of_cayley`: unified theorem proving
  `opArctan A (e n) = -(i / 2) • opLog B (e n)`, `(1 - B)^K (e n) → 0`, and span invariance
  for every Cayley-related pair `(A, B)`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 4.1 (lines 737–863) and Section 4.2 (lines 966–1011).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Momentum, `q⁻¹ p`, and `p q⁻¹` on Gaussian-Polynomial Vectors -/

section MomAndQInvP

/-- `q⁻¹ p` on `L²(ℝ)`. -/
@[expose]
def opQInvP : L2R →ₗ.[ℂ] L2R :=
  opComp posInvOp momOp

/-- `p q⁻¹` on `L²(ℝ)`. -/
@[expose]
def opPQInv : L2R →ₗ.[ℂ] L2R :=
  opComp momOp posInvOp

private lemma bochnerFourier_deriv_gaussPolyFun (m : ℕ) {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    (ξ : ℂ) * MeasureTheory.bochnerFourier (gaussPolyFun m α) ξ =
      MeasureTheory.bochnerFourier (fun x : ℝ ↦
        (-Complex.I * (m : ℂ)) * gaussPolyFun (m - 1) α x +
          (Complex.I * (α : ℂ)) * gaussPolyFun (m + 1) α x) ξ := by
  rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, Nat.cast_one]
  set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  simp only [Complex.real_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-(ξ * x : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun x ↦ (-(ξ : ℂ) * Complex.I) * Complex.exp (-(ξ * x : ℂ) * Complex.I)
  let v : ℝ → ℂ := gaussPolyFun m α
  let v' : ℝ → ℂ := fun x ↦
    ((m : ℂ) * gaussPolyFun (m - 1) α x - (α : ℂ) * gaussPolyFun (m + 1) α x)
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-(ξ * t : ℂ) * Complex.I)) (-(ξ : ℂ) * Complex.I) x := by
      have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      convert ((hid.const_mul (ξ : ℂ)).neg).mul_const Complex.I using 1
      ring
    simpa [u, u', mul_comm] using h1.cexp
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have hreal : HasDerivAt (fun t : ℝ ↦ t ^ m * Real.exp (-(α * t ^ 2 / 2)))
        ((m : ℝ) * x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)) -
          α * x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2))) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(α * t ^ 2 / 2)))
          (-α * x * Real.exp (-(α * x ^ 2 / 2))) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(α * t ^ 2 / 2)) (-α * x) x := by
          have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          convert ((hsq.const_mul α).div_const 2).neg using 1; ring
        simpa [mul_comm] using h1.exp
      convert hpow.mul hexp using 1
      rw [pow_succ' x m]; ring
    have hc : HasDerivAt v (Complex.ofRealCLM
        ((m : ℝ) * x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)) -
          α * x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal
    convert hc using 1
    simp only [v', gaussPolyFun_def, Complex.ofRealCLM_apply]
    push_cast; ring
  have hnorm_u : ∀ x : ℝ, ‖u x‖ = 1 := fun x ↦ by
    dsimp only [u]
    rw [Complex.norm_exp]
    have hre : (-(ξ * x : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hint_u_mul : ∀ k : ℕ, Integrable (fun x : ℝ ↦ u x * gaussPolyFun k α x) volume := fun k ↦ by
    refine (integrable_gaussPolyFun k hα).norm.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).neg).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp ((continuous_pow k).mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_pow 2)).div_const 2).neg)))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, hnorm_u x, one_mul]
  have huv : Integrable (u * v) volume := hint_u_mul m
  have huv' : Integrable (u * v') volume := by
    refine (((hint_u_mul (m - 1)).const_mul (m : ℂ)).sub
      ((hint_u_mul (m + 1)).const_mul (α : ℂ))).congr ?_
    filter_upwards with x; simp only [v', Pi.mul_apply, Pi.sub_apply]; ring
  have hu'v : Integrable (u' * v) volume := by
    refine ((hint_u_mul m).const_mul (-(ξ : ℂ) * Complex.I)).congr ?_
    filter_upwards with x; simp only [u', u, v, Pi.mul_apply]; ring
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
  have hmulI := congrArg ((-Complex.I) * ·) hibp
  rw [← integral_const_mul, mul_neg, ← integral_const_mul, ← integral_neg] at hmulI
  have hlhs : (fun x : ℝ ↦ (-Complex.I) * (u x * v' x)) =
      fun x : ℝ ↦ Complex.exp (-(ξ * x : ℂ) * Complex.I) *
        ((-Complex.I * (m : ℂ)) * gaussPolyFun (m - 1) α x +
          (Complex.I * (α : ℂ)) * gaussPolyFun (m + 1) α x) := by
    funext x; dsimp only [u, v']; ring
  have hrhs : (fun x : ℝ ↦ -((-Complex.I) * (u' x * v x))) =
      fun x : ℝ ↦ (ξ : ℂ) * (Complex.exp (-(ξ * x : ℂ) * Complex.I) * gaussPolyFun m α x) := by
    funext x; dsimp only [u', v]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(ξ : ℂ) * Complex.exp (-(ξ * x : ℂ) * Complex.I) * gaussPolyFun m α x * hI2
  rw [hlhs, hrhs] at hmulI
  exact hmulI.symm

/-- Action of the momentum operator `p = -i d/dx` on `x^m e^{-α x² / 2}`:
`p (x^m e^{-α x² / 2}) = -i m x^{m-1} e^{-α x² / 2} + i α x^{m+1} e^{-α x² / 2}`. -/
theorem gaussPolyLp_mem_momOp_domain (m : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp m hα ∈ momOp.domain := by
  let gFun : ℝ → ℂ := fun x ↦
    (-Complex.I * (m : ℂ)) * gaussPolyFun (m - 1) α x +
      (Complex.I * (α : ℂ)) * gaussPolyFun (m + 1) α x
  have hgInt : Integrable gFun volume :=
    ((integrable_gaussPolyFun (m - 1) hα).const_mul _).add
      ((integrable_gaussPolyFun (m + 1) hα).const_mul _)
  have hgLp : MemLp gFun 2 volume :=
    ((memLp_gaussPolyFun (m - 1) hα).const_mul _).add
      ((memLp_gaussPolyFun (m + 1) hα).const_mul _)
  rw [momOp_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm]
  rw [MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  refine (Lp.memLp (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (hgLp.toLp gFun))).ae_eq ?_
  have h1 := (integrable_gaussPolyFun m hα).coeFn_bochnerPlancherelEquiv_toLp
    (memLp_gaussPolyFun m hα)
  have h2 := hgInt.coeFn_bochnerPlancherelEquiv_toLp hgLp
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  change (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (hgLp.toLp gFun) : ℝ → ℂ) ξ =
    (ξ : ℂ) * (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (gaussPolyLp m hα) : ℝ → ℂ) ξ
  rw [MeasureTheory.Lp.bochnerPlancherelEquivReal_def, gaussPolyLp_def, hξ2, hξ1,
    bochnerFourier_deriv_gaussPolyFun m hα ξ]

theorem momOp_gaussPolyLp (m : ℕ) {α : ℝ} (hα : 0 < α) :
    momOp ⟨gaussPolyLp m hα, gaussPolyLp_mem_momOp_domain m hα⟩ =
      (-Complex.I * (m : ℂ)) • gaussPolyLp (m - 1) hα +
        (Complex.I * (α : ℂ)) • gaussPolyLp (m + 1) hα := by
  let gFun : ℝ → ℂ := fun x ↦
    (-Complex.I * (m : ℂ)) * gaussPolyFun (m - 1) α x +
      (Complex.I * (α : ℂ)) * gaussPolyFun (m + 1) α x
  have hgInt : Integrable gFun volume :=
    ((integrable_gaussPolyFun (m - 1) hα).const_mul _).add
      ((integrable_gaussPolyFun (m + 1) hα).const_mul _)
  have hgLp : MemLp gFun 2 volume :=
    ((memLp_gaussPolyFun (m - 1) hα).const_mul _).add
      ((memLp_gaussPolyFun (m + 1) hα).const_mul _)
  have hgEq : hgLp.toLp gFun =
      (-Complex.I * (m : ℂ)) • gaussPolyLp (m - 1) hα +
        (Complex.I * (α : ℂ)) • gaussPolyLp (m + 1) hα := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hgLp,
      Lp.coeFn_add ((-Complex.I * (m : ℂ)) • gaussPolyLp (m - 1) hα)
        ((Complex.I * (α : ℂ)) • gaussPolyLp (m + 1) hα),
      Lp.coeFn_smul (-Complex.I * (m : ℂ)) (gaussPolyLp (m - 1) hα),
      Lp.coeFn_smul (Complex.I * (α : ℂ)) (gaussPolyLp (m + 1) hα),
      coeFn_gaussPolyLp_ae (m - 1) hα, coeFn_gaussPolyLp_ae (m + 1) hα] with
        x h0 hadd hs1 hs2 hm1 hm2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
    rw [h0, hadd, hs1, hs2, hm1, hm2]
  rw [← hgEq]
  apply (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).injective
  let fHat : (MeasureTheory.l2MultOp volume (fun ξ : ℝ ↦ (ξ : ℂ))).domain :=
    ⟨MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (gaussPolyLp m hα), by
      have h := gaussPolyLp_mem_momOp_domain m hα
      rw [momOp_def, LinearPMap.mem_unitaryConj_domain_iff] at h
      simpa only [LinearIsometryEquiv.symm_symm] using h⟩
  have hmom_apply :
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        (momOp ⟨gaussPolyLp m hα, gaussPolyLp_mem_momOp_domain m hα⟩) =
      MeasureTheory.l2MultOp volume (fun ξ : ℝ ↦ (ξ : ℂ)) fHat := by
    change MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
      (LinearPMap.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
        (MeasureTheory.l2MultOp volume (fun ξ : ℝ ↦ (ξ : ℂ)))
        ⟨gaussPolyLp m hα, gaussPolyLp_mem_momOp_domain m hα⟩) = _
    rw [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hmom_apply]
  apply Lp.ext
  have h1 := (integrable_gaussPolyFun m hα).coeFn_bochnerPlancherelEquiv_toLp
    (memLp_gaussPolyFun m hα)
  have h2 := hgInt.coeFn_bochnerPlancherelEquiv_toLp hgLp
  filter_upwards [MeasureTheory.l2MultOp_apply_ae volume (fun ξ : ℝ ↦ (ξ : ℂ)) fHat, h1, h2]
    with ξ hM hξ1 hξ2
  have hM' : (MeasureTheory.l2MultOp volume (fun ξ : ℝ ↦ (ξ : ℂ)) fHat : L2R) ξ =
      (ξ : ℂ) * (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (gaussPolyLp m hα) : ℝ → ℂ) ξ := hM
  rw [hM', MeasureTheory.Lp.bochnerPlancherelEquivReal_def, gaussPolyLp_def, hξ1, hξ2,
    bochnerFourier_deriv_gaussPolyFun m hα ξ]

/-- Action of `q⁻¹ p` on `x^{2n} e^{-α x² / 2}`:
`(q⁻¹ p) g_{2n, α} = (i α) g_{2n, α} - 2 i n g_{2(n-1), α}`. -/
theorem gaussPolyLp_even_mem_opQInvP_domain (n : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp (2 * n) hα ∈ opQInvP.domain := by
  rw [opQInvP, opComp_domain, mem_opCompDomain_iff]
  refine ⟨gaussPolyLp_mem_momOp_domain (2 * n) hα, ?_⟩
  rw [momOp_gaussPolyLp (2 * n) hα]
  cases n with
  | zero =>
    simp only [mul_zero, Nat.cast_zero, mul_zero, zero_smul, zero_add]
    exact posInvOp.domain.smul_mem _ (gaussPolyLp_succ_mem_posInvOp_domain 0 hα)
  | succ k =>
    have hprev : 2 * (k + 1) - 1 = (2 * k) + 1 := by omega
    rw [hprev]
    exact posInvOp.domain.add_mem
      (posInvOp.domain.smul_mem _ (gaussPolyLp_succ_mem_posInvOp_domain (2 * k) hα))
      (posInvOp.domain.smul_mem _ (gaussPolyLp_succ_mem_posInvOp_domain (2 * (k + 1)) hα))

theorem opQInvP_gaussPolyLp_even (n : ℕ) {α : ℝ} (hα : 0 < α) :
    opQInvP ⟨gaussPolyLp (2 * n) hα, gaussPolyLp_even_mem_opQInvP_domain n hα⟩ =
      (Complex.I * (α : ℂ)) • gaussPolyLp (2 * n) hα +
        (-2 * Complex.I * (n : ℂ)) • gaussPolyLp (2 * (n - 1)) hα := by
  change posInvOp ⟨momOp ⟨gaussPolyLp (2 * n) hα, gaussPolyLp_mem_momOp_domain (2 * n) hα⟩, _⟩ = _
  cases n with
  | zero =>
    have hmom : momOp ⟨gaussPolyLp 0 hα, gaussPolyLp_mem_momOp_domain 0 hα⟩ =
        (Complex.I * (α : ℂ)) • gaussPolyLp 1 hα := by
      rw [momOp_gaussPolyLp 0 hα]; simp
    have hsub : (⟨momOp ⟨gaussPolyLp 0 hα, gaussPolyLp_mem_momOp_domain 0 hα⟩,
        (mem_opCompDomain_iff.mp (gaussPolyLp_even_mem_opQInvP_domain 0 hα)).2⟩ :
        posInvOp.domain) = (Complex.I * (α : ℂ)) •
          ⟨gaussPolyLp 1 hα, gaussPolyLp_succ_mem_posInvOp_domain 0 hα⟩ := Subtype.ext hmom
    rw [hsub, posInvOp.map_smul, posInvOp_gaussPolyLp_succ 0 hα]
    simp
  | succ k =>
    have hmom : momOp ⟨gaussPolyLp (2 * (k + 1)) hα, gaussPolyLp_mem_momOp_domain _ hα⟩ =
        (-Complex.I * ((2 * (k + 1) : ℕ) : ℂ)) • gaussPolyLp (2 * k + 1) hα +
          (Complex.I * (α : ℂ)) • gaussPolyLp (2 * (k + 1) + 1) hα := by
      rw [momOp_gaussPolyLp (2 * (k + 1)) hα, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hsub : (⟨momOp ⟨gaussPolyLp (2 * (k + 1)) hα, gaussPolyLp_mem_momOp_domain _ hα⟩,
        (mem_opCompDomain_iff.mp (gaussPolyLp_even_mem_opQInvP_domain (k + 1) hα)).2⟩ :
        posInvOp.domain) =
        (-Complex.I * ((2 * (k + 1) : ℕ) : ℂ)) •
            ⟨gaussPolyLp (2 * k + 1) hα, gaussPolyLp_succ_mem_posInvOp_domain (2 * k) hα⟩ +
          (Complex.I * (α : ℂ)) •
            ⟨gaussPolyLp (2 * (k + 1) + 1) hα,
              gaussPolyLp_succ_mem_posInvOp_domain (2 * (k + 1)) hα⟩ := Subtype.ext hmom
    rw [hsub, posInvOp.map_add, posInvOp.map_smul, posInvOp.map_smul,
      posInvOp_gaussPolyLp_succ (2 * k) hα, posInvOp_gaussPolyLp_succ (2 * (k + 1)) hα,
      Nat.add_sub_cancel, add_comm]
    congr 2; push_cast; ring

/-- Action of `p q⁻¹` on `x^{2n+1} e^{-α x² / 2}`:
`(p q⁻¹) g_{2n+1, α} = (i α) g_{2n+1, α} - 2 i n g_{2(n-1)+1, α}`. -/
theorem gaussPolyLp_odd_mem_opPQInv_domain (n : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp (2 * n + 1) hα ∈ opPQInv.domain := by
  rw [opPQInv, opComp_domain, mem_opCompDomain_iff]
  refine ⟨gaussPolyLp_succ_mem_posInvOp_domain (2 * n) hα, ?_⟩
  rw [posInvOp_gaussPolyLp_succ (2 * n) hα]
  exact gaussPolyLp_mem_momOp_domain (2 * n) hα

theorem opPQInv_gaussPolyLp_odd (n : ℕ) {α : ℝ} (hα : 0 < α) :
    opPQInv ⟨gaussPolyLp (2 * n + 1) hα, gaussPolyLp_odd_mem_opPQInv_domain n hα⟩ =
      (Complex.I * (α : ℂ)) • gaussPolyLp (2 * n + 1) hα +
        (-2 * Complex.I * (n : ℂ)) • gaussPolyLp (2 * (n - 1) + 1) hα := by
  change momOp ⟨posInvOp ⟨gaussPolyLp (2 * n + 1) hα,
    gaussPolyLp_succ_mem_posInvOp_domain (2 * n) hα⟩, _⟩ = _
  have hsub : (⟨posInvOp ⟨gaussPolyLp (2 * n + 1) hα,
      gaussPolyLp_succ_mem_posInvOp_domain (2 * n) hα⟩,
      (mem_opCompDomain_iff.mp (gaussPolyLp_odd_mem_opPQInv_domain n hα)).2⟩ : momOp.domain) =
      ⟨gaussPolyLp (2 * n) hα, gaussPolyLp_mem_momOp_domain (2 * n) hα⟩ :=
    Subtype.ext (posInvOp_gaussPolyLp_succ (2 * n) hα)
  rw [hsub, momOp_gaussPolyLp (2 * n) hα, add_comm]
  cases n with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]
    congr 2; push_cast; ring

end MomAndQInvP

/-! ### 2. Cayley Relations for `shiftB0CLM` and `shiftB1CLM` on `U g_{m, α}` -/

section CayleyIdentities

private lemma creatInvOp_creatOp {φ : ell2} (hφ : φ ∈ creatOp.domain) :
    creatOp ⟨φ, hφ⟩ ∈ creatInvOp.domain ∧
      creatInvOp ⟨creatOp ⟨φ, hφ⟩, creatOp_apply_zero ⟨φ, hφ⟩⟩ = φ := by
  refine ⟨creatOp_apply_zero ⟨φ, hφ⟩, ?_⟩
  ext n
  rw [creatInvOp_apply, creatOp_apply_succ, ← mul_assoc]
  have hs : ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) * Real.sqrt ((n : ℝ) + 1) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs' : (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = 1 := by
    exact_mod_cast hs
  rw [hs', one_mul]

/-- Cayley relation for `shiftB0CLM` on `e_n = U g_{2n, α}`:
`(1 + α) B_0 e_n - 2 n B_0 e_{n-1} = (1 - α) e_n + 2 n e_{n-1}`. -/
theorem shiftB0CLM_cayley_gaussPolyLp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ((1 + α : ℝ) : ℂ) • shiftB0CLM (wienerItoU (gaussPolyLp (2 * n) hα)) -
        (2 * (n : ℂ)) • shiftB0CLM (wienerItoU (gaussPolyLp (2 * (n - 1)) hα)) =
      ((1 - α : ℝ) : ℂ) • wienerItoU (gaussPolyLp (2 * n) hα) +
        (2 * (n : ℂ)) • wienerItoU (gaussPolyLp (2 * (n - 1)) hα) := by
  have hmem : ∀ j : ℕ, wienerItoU (gaussPolyLp (2 * j) hα) ∈ opB0.domain := fun j ↦ by
    rw [mem_opB0_domain_iff]
    exact ⟨wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * j) hα,
      ((mem_l2Even_iff_wienerItoU _).mp (gaussPolyLp_even_mem_l2Even j hα)) 0⟩
  have hB0eq : ∀ j : ℕ, shiftB0CLM (wienerItoU (gaussPolyLp (2 * j) hα)) =
      opB0 ⟨wienerItoU (gaussPolyLp (2 * j) hα), hmem j⟩ := fun j ↦ by
    ext k; exact (opB0_apply (hmem j) k).symm
  rw [hB0eq n, hB0eq (n - 1)]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, add_zero]
    have ha := annihOp_wienerItoU_gaussPolyLp 0 hα
    have hc := creatOp_wienerItoU_gaussPolyLp 0 hα
    simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_smul, add_zero, sub_zero] at ha hc
    have hrel : ((1 + α : ℝ) : ℂ) • annihOp ⟨wienerItoU (gaussPolyLp 0 hα),
        wienerItoU_gaussPolyLp_mem_annihOp_domain 0 hα⟩ =
        ((1 - α : ℝ) : ℂ) • creatOp ⟨wienerItoU (gaussPolyLp 0 hα),
          wienerItoU_gaussPolyLp_mem_creatOp_domain 0 hα⟩ := by
      rw [ha, hc, smul_smul, smul_smul]; congr 1; push_cast; ring
    have hdomL : ((1 + α : ℝ) : ℂ) • annihOp ⟨wienerItoU (gaussPolyLp 0 hα),
        wienerItoU_gaussPolyLp_mem_annihOp_domain 0 hα⟩ ∈ creatInvOp.domain :=
      creatInvOp.domain.smul_mem _ (mem_opCompDomain_iff.mp (hmem 0)).2
    have hdomR : ((1 - α : ℝ) : ℂ) • creatOp ⟨wienerItoU (gaussPolyLp 0 hα),
        wienerItoU_gaussPolyLp_mem_creatOp_domain 0 hα⟩ ∈ creatInvOp.domain :=
      creatInvOp.domain.smul_mem _ (creatOp_apply_zero _)
    have happ := congrArg (fun x : creatInvOp.domain ↦ creatInvOp x)
      (Subtype.ext hrel : (⟨_, hdomL⟩ : creatInvOp.domain) = ⟨_, hdomR⟩)
    have hL : creatInvOp ⟨_, hdomL⟩ = ((1 + α : ℝ) : ℂ) • opB0 ⟨wienerItoU (gaussPolyLp 0 hα),
        hmem 0⟩ := creatInvOp.map_smul _ ⟨_, (mem_opCompDomain_iff.mp (hmem 0)).2⟩
    have hR : creatInvOp ⟨_, hdomR⟩ = ((1 - α : ℝ) : ℂ) • wienerItoU (gaussPolyLp 0 hα) := by
      rw [show (⟨_, hdomR⟩ : creatInvOp.domain) = ((1 - α : ℝ) : ℂ) •
          ⟨creatOp ⟨wienerItoU (gaussPolyLp 0 hα), wienerItoU_gaussPolyLp_mem_creatOp_domain 0 hα⟩,
            creatOp_apply_zero _⟩ from rfl,
        creatInvOp.map_smul, (creatInvOp_creatOp _).2]
    rw [← hL, ← hR]; exact happ
  | succ k =>
    rw [Nat.add_sub_cancel]
    have ha := annihOp_wienerItoU_gaussPolyLp (2 * (k + 1)) hα
    have hc := creatOp_wienerItoU_gaussPolyLp (2 * (k + 1)) hα
    have ha_prev := annihOp_wienerItoU_gaussPolyLp (2 * k) hα
    have hc_prev := creatOp_wienerItoU_gaussPolyLp (2 * k) hα
    -- Notice: `(a* + a) (U g_{2j}) = √2 U g_{2j+1}` and
    -- `(a* - a) (U g_{2(k+1)}) = √2 (α U g_{2(k+1)+1} - 2(k+1) U g_{2k+1})`
    -- Hence `(1 + α) a (U g_{2(k+1)}) - 2(k+1) a (U g_{2k}) =
    --        (1 - α) a* (U g_{2(k+1)}) + 2(k+1) a* (U g_{2k})`!
    have hrel :
        ((1 + α : ℝ) : ℂ) • annihOp ⟨wienerItoU (gaussPolyLp (2 * (k + 1)) hα),
            wienerItoU_gaussPolyLp_mem_annihOp_domain _ hα⟩ -
          (2 * ((k + 1 : ℕ) : ℂ)) • annihOp ⟨wienerItoU (gaussPolyLp (2 * k) hα),
            wienerItoU_gaussPolyLp_mem_annihOp_domain _ hα⟩ =
        ((1 - α : ℝ) : ℂ) • creatOp ⟨wienerItoU (gaussPolyLp (2 * (k + 1)) hα),
            wienerItoU_gaussPolyLp_mem_creatOp_domain _ hα⟩ +
          (2 * ((k + 1 : ℕ) : ℂ)) • creatOp ⟨wienerItoU (gaussPolyLp (2 * k) hα),
            wienerItoU_gaussPolyLp_mem_creatOp_domain _ hα⟩ := by
      rw [ha, hc, ha_prev, hc_prev, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      -- The `(2 * k - 1)` terms cancel between `-2(k+1) a(U g_{2k})` and `+2(k+1) a*(U g_{2k})`.
      ext j
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hdomL : ((1 + α : ℝ) : ℂ) • annihOp ⟨wienerItoU (gaussPolyLp (2 * (k + 1)) hα),
          wienerItoU_gaussPolyLp_mem_annihOp_domain _ hα⟩ -
        (2 * ((k + 1 : ℕ) : ℂ)) • annihOp ⟨wienerItoU (gaussPolyLp (2 * k) hα),
          wienerItoU_gaussPolyLp_mem_annihOp_domain _ hα⟩ ∈ creatInvOp.domain :=
      creatInvOp.domain.sub_mem
        (creatInvOp.domain.smul_mem _ (mem_opCompDomain_iff.mp (hmem (k + 1))).2)
        (creatInvOp.domain.smul_mem _ (mem_opCompDomain_iff.mp (hmem k)).2)
    have hdomR : ((1 - α : ℝ) : ℂ) • creatOp ⟨wienerItoU (gaussPolyLp (2 * (k + 1)) hα),
          wienerItoU_gaussPolyLp_mem_creatOp_domain _ hα⟩ +
        (2 * ((k + 1 : ℕ) : ℂ)) • creatOp ⟨wienerItoU (gaussPolyLp (2 * k) hα),
          wienerItoU_gaussPolyLp_mem_creatOp_domain _ hα⟩ ∈ creatInvOp.domain :=
      creatInvOp.domain.add_mem
        (creatInvOp.domain.smul_mem _ (creatOp_apply_zero _))
        (creatInvOp.domain.smul_mem _ (creatOp_apply_zero _))
    have happ := congrArg (fun x : creatInvOp.domain ↦ creatInvOp x)
      (Subtype.ext hrel : (⟨_, hdomL⟩ : creatInvOp.domain) = ⟨_, hdomR⟩)
    have hL : creatInvOp ⟨_, hdomL⟩ =
        ((1 + α : ℝ) : ℂ) • opB0 ⟨wienerItoU (gaussPolyLp (2 * (k + 1)) hα), hmem (k + 1)⟩ -
          (2 * ((k + 1 : ℕ) : ℂ)) • opB0 ⟨wienerItoU (gaussPolyLp (2 * k) hα), hmem k⟩ := by
      have hsub : (⟨_, hdomL⟩ : creatInvOp.domain) =
          ((1 + α : ℝ) : ℂ) • ⟨_, (mem_opCompDomain_iff.mp (hmem (k + 1))).2⟩ -
            (2 * ((k + 1 : ℕ) : ℂ)) • ⟨_, (mem_opCompDomain_iff.mp (hmem k)).2⟩ := rfl
      rw [hsub, creatInvOp.map_sub, creatInvOp.map_smul, creatInvOp.map_smul]; rfl
    have hR : creatInvOp ⟨_, hdomR⟩ =
        ((1 - α : ℝ) : ℂ) • wienerItoU (gaussPolyLp (2 * (k + 1)) hα) +
          (2 * ((k + 1 : ℕ) : ℂ)) • wienerItoU (gaussPolyLp (2 * k) hα) := by
      have hsub : (⟨_, hdomR⟩ : creatInvOp.domain) =
          ((1 - α : ℝ) : ℂ) • ⟨_, creatOp_apply_zero _⟩ +
            (2 * ((k + 1 : ℕ) : ℂ)) • ⟨_, creatOp_apply_zero _⟩ := rfl
      rw [hsub, creatInvOp.map_add, creatInvOp.map_smul, creatInvOp.map_smul,
        (creatInvOp_creatOp _).2, (creatInvOp_creatOp _).2]
    rw [← hL, ← hR]; exact happ

/-- Cayley relation for `shiftB1CLM` on `e_n = U g_{2n+1, α}`:
`(1 + α) B_1 e_n - 2 n B_1 e_{n-1} = (1 - α) e_n + 2 n e_{n-1}`. -/
theorem shiftB1CLM_cayley_gaussPolyLp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ((1 + α : ℝ) : ℂ) • shiftB1CLM (wienerItoU (gaussPolyLp (2 * n + 1) hα)) -
        (2 * (n : ℂ)) • shiftB1CLM (wienerItoU (gaussPolyLp (2 * (n - 1) + 1) hα)) =
      ((1 - α : ℝ) : ℂ) • wienerItoU (gaussPolyLp (2 * n + 1) hα) +
        (2 * (n : ℂ)) • wienerItoU (gaussPolyLp (2 * (n - 1) + 1) hα) := by
  have hB1_creat : shiftB1CLM (creatOp ⟨wienerItoU (gaussPolyLp (2 * n) hα),
      wienerItoU_gaussPolyLp_mem_creatOp_domain (2 * n) hα⟩) =
      annihOp ⟨wienerItoU (gaussPolyLp (2 * n) hα),
        wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n) hα⟩ := by
    have hdom : creatOp ⟨wienerItoU (gaussPolyLp (2 * n) hα),
        wienerItoU_gaussPolyLp_mem_creatOp_domain (2 * n) hα⟩ ∈ opB1.domain :=
      mem_opB1_domain_iff.mpr (creatOp_apply_zero _)
    ext k
    rw [← opB1_apply hdom k]
    change annihOp ⟨creatInvOp ⟨creatOp ⟨wienerItoU (gaussPolyLp (2 * n) hα),
      wienerItoU_gaussPolyLp_mem_creatOp_domain (2 * n) hα⟩, _⟩, _⟩ k = _
    have hsub : (⟨creatInvOp ⟨creatOp ⟨wienerItoU (gaussPolyLp (2 * n) hα),
        wienerItoU_gaussPolyLp_mem_creatOp_domain (2 * n) hα⟩, _⟩,
        (mem_opCompDomain_iff.mp hdom).2⟩ : annihOp.domain) =
        ⟨wienerItoU (gaussPolyLp (2 * n) hα),
          wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n) hα⟩ :=
      Subtype.ext (creatInvOp_creatOp (wienerItoU_gaussPolyLp_mem_creatOp_domain (2 * n) hα)).2
    rw [hsub]
  rw [creatOp_wienerItoU_gaussPolyLp (2 * n) hα, annihOp_wienerItoU_gaussPolyLp (2 * n) hα,
    map_sub, map_smul, map_smul] at hB1_creat
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hmul := congrArg (((Real.sqrt 2 : ℝ) : ℂ) • ·) hB1_creat
  simp only [smul_sub, smul_add, smul_smul] at hmul
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) * (((1 + α) / Real.sqrt 2 : ℝ) : ℂ) = ((1 + α : ℝ) : ℂ) := by
    push_cast; field_simp [hs2]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * (((1 - α) / Real.sqrt 2 : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) := by
    push_cast; field_simp [hs2]
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) * ((((2 * n : ℕ) : ℝ) / Real.sqrt 2 : ℝ) : ℂ) =
      2 * (n : ℂ) := by push_cast; field_simp [hs2]
  rw [h1, h2, h3] at hmul
  cases n with
  | zero => simpa using hmul
  | succ k =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hmul
    simpa [Nat.add_sub_cancel] using hmul

end CayleyIdentities

/-! ### 3. Formal Power Series Cayley Logarithm & Unified Nilpotent Evaluation -/

section FormalCayleyLog

private lemma tendsto_sum_range {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (m : ℕ) {f : ℕ → ℕ → E} {L : ℕ → E}
    (hf : ∀ i ∈ Finset.range m, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range m, f i K) atTop (𝓝 (∑ i ∈ Finset.range m, L i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).add
      (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private lemma hasSum_choose_mul_pow {c : ℝ} (hc : |c| < 1) (s : ℕ) :
    HasSum (fun m : ℕ ↦ (Nat.choose (m + s) s : ℝ) * c ^ m) ((1 - c)⁻¹ ^ (s + 1)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((s + 1 : ℕ) : ℝ)
  have hball : c ∈ Metric.eball (0 : ℝ) 1 := by
    simp only [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hc
  have hsum := hps.hasSum hball
  rw [zero_add, Real.rpow_natCast, one_div, ← inv_pow] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have heq : ((s + 1 : ℕ) : ℝ) + (m : ℝ) - 1 = ((m + s : ℕ) : ℝ) := by push_cast; ring
  rw [heq, Ring.choose_natCast, Nat.choose_symm_add]

/-- Formal logarithm `log(1 - F)` for `F : PowerSeries ℂ` with real constant term `c < 1`:
`psLogOneSub F c = C (log (1 - c)) + logOf ((1 - c)⁻¹ • (1 - F))`. -/
private def psLogOneSub (F : PowerSeries ℂ) (c : ℝ) : PowerSeries ℂ :=
  PowerSeries.C (Real.log (1 - c) : ℂ) +
    PowerSeries.logOf (((1 - (c : ℂ))⁻¹ : ℂ) • (1 - F))

private lemma derivative_logOf {f : PowerSeries ℂ} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (PowerSeries.logOf f) * f = PowerSeries.derivative f := by
  have hsub0 : PowerSeries.constantCoeff (f - 1) = 0 := by simp [hf]
  have hhas : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hsub0
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hhas]
  have hmul := congrArg (PowerSeries.subst (f - 1))
    (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
  have h1sub : PowerSeries.subst (f - 1) (1 : PowerSeries ℂ) = 1 := by
    simp
  rw [PowerSeries.subst_mul hhas, PowerSeries.subst_add hhas, PowerSeries.subst_X hhas, h1sub]
    at hmul
  have h1 : (1 : PowerSeries ℂ) + (f - 1) = f := by ring
  rw [h1] at hmul
  have hd : PowerSeries.derivative (f - 1) = PowerSeries.derivative f := by simp
  rw [hd, mul_right_comm, hmul, one_mul]

private lemma logOf_mul {f g : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [hf, hg]
  have huf : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  have hug : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg]; exact isUnit_one)
  have hufg : IsUnit (f * g) := huf.mul hug
  refine PowerSeries.derivative.ext ?_ ?_
  · apply hufg.mul_right_cancel
    rw [derivative_logOf hfg, map_add, add_mul, Derivation.leibniz]
    have h1 := derivative_logOf hf
    have h2 := derivative_logOf hg
    symm
    calc PowerSeries.derivative (PowerSeries.logOf f) * (f * g) +
            PowerSeries.derivative (PowerSeries.logOf g) * (f * g)
        = (PowerSeries.derivative (PowerSeries.logOf f) * f) * g +
            f * (PowerSeries.derivative (PowerSeries.logOf g) * g) := by ring
      _ = PowerSeries.derivative f * g + f * PowerSeries.derivative g := by rw [h1, h2]
      _ = f • PowerSeries.derivative g + g • PowerSeries.derivative f := by
            simp only [smul_eq_mul]; ring
  · rw [map_add, PowerSeries.constantCoeff_logOf hfg, PowerSeries.constantCoeff_logOf hf,
      PowerSeries.constantCoeff_logOf hg, add_zero]

private lemma coeff_pow_eq_zero_of_lt {Y : PowerSeries ℂ} (hY : PowerSeries.constantCoeff Y = 0)
    {s r : ℕ} (hsr : r < s) : PowerSeries.coeff r (Y ^ s) = 0 := by
  induction s generalizing r with
  | zero => omega
  | succ s ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_ne p.2 0 with h2 | h2
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hY, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Coefficientwise convergence of `-∑_{k=1}^K k⁻¹ F^k` to `psLogOneSub F c` when `|c| < 1`. -/
private lemma tendsto_coeff_neg_log_series {F : PowerSeries ℂ} {c : ℝ}
    (hc : |c| < 1) (hF0 : PowerSeries.constantCoeff F = (c : ℂ)) (r : ℕ) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) * PowerSeries.coeff r (F ^ (k + 1)))
      atTop (𝓝 (PowerSeries.coeff r (psLogOneSub F c))) := by
  let Y : PowerSeries ℂ := F - PowerSeries.C (c : ℂ)
  have hY0 : PowerSeries.constantCoeff Y = 0 := by simp [Y, hF0]
  have hF_eq : F = Y + PowerSeries.C (c : ℂ) := by simp [Y]
  have h1c_ne : (1 : ℝ) - c ≠ 0 := by linarith [(abs_lt.mp hc).2]
  have h1c_neC : (1 : ℂ) - (c : ℂ) ≠ 0 := by exact_mod_cast h1c_ne
  -- Binomial expansion of `coeff r (F ^ (k + 1))` truncated at `s ≤ r`
  have hbinom : ∀ k : ℕ, PowerSeries.coeff r (F ^ (k + 1)) =
      ∑ s ∈ Finset.range (r + 1),
        ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s)) * PowerSeries.coeff r (Y ^ s) := by
    intro k
    rw [hF_eq, add_pow, map_sum]
    have hcoeff_term : ∀ s : ℕ, PowerSeries.coeff r (Y ^ s * PowerSeries.C (c : ℂ) ^ (k + 1 - s) *
        (Nat.choose (k + 1) s : PowerSeries ℂ)) =
        ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s)) * PowerSeries.coeff r (Y ^ s) := by
      intro s
      rw [← map_pow PowerSeries.C, ← map_natCast PowerSeries.C, mul_comm (Y ^ s), mul_assoc,
        mul_comm (Y ^ s), ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul]
      ring
    simp_rw [hcoeff_term]
    -- Reconcile sum over `range (k + 2)` vs `range (r + 1)` since terms with
    -- `s > r` or `s > k + 1` vanish
    have hleft : ∑ s ∈ Finset.range (k + 2),
        ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s)) * PowerSeries.coeff r (Y ^ s) =
        ∑ s ∈ Finset.range (min (k + 2) (r + 1)),
          ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s)) * PowerSeries.coeff r (Y ^ s) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun s hs hnot ↦ ?_
      rw [Finset.mem_range] at hs hnot
      have hsr : r < s := by omega
      rw [coeff_pow_eq_zero_of_lt hY0 hsr, mul_zero]
    have hright : ∑ s ∈ Finset.range (r + 1),
        ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s)) * PowerSeries.coeff r (Y ^ s) =
        ∑ s ∈ Finset.range (min (k + 2) (r + 1)),
          ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s)) * PowerSeries.coeff r (Y ^ s) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun s hs hnot ↦ ?_
      rw [Finset.mem_range] at hs hnot
      have hsk : k + 1 < s := by omega
      rw [Nat.choose_eq_zero_of_lt hsk, Nat.cast_zero, zero_mul, zero_mul]
    rw [hleft, hright]
  -- Evaluate `PowerSeries.coeff r (psLogOneSub F c)` explicitly as the same finite sum over `s ≤ r`
  have htarget : PowerSeries.coeff r (psLogOneSub F c) =
      ∑ s ∈ Finset.range (r + 1),
        (if s = 0 then (Real.log (1 - c) : ℂ) else -(((s : ℂ)⁻¹) * ((1 - (c : ℂ))⁻¹ ^ s))) *
          PowerSeries.coeff r (Y ^ s) := by
    unfold psLogOneSub
    rw [map_add, PowerSeries.logOf_eq]
    have hsub_eq : ((1 - (c : ℂ))⁻¹ : ℂ) • (1 - F) - 1 = (-((1 - (c : ℂ))⁻¹ : ℂ)) • Y := by
      rw [hF_eq]; ext m; simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_C,
        PowerSeries.coeff_one, smul_eq_mul]
      cases m with
      | zero =>
        simp only [↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff, hY0]
        field_simp [h1c_neC]; ring
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
    rw [hsub_eq]
    have hg0 : PowerSeries.constantCoeff ((-((1 - (c : ℂ))⁻¹ : ℂ)) • Y) = 0 := by
      simp [hY0]
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.log ℂ) hg0 r]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [PowerSeries.coeff_log, ↓reduceIte, zero_smul, add_zero, pow_zero,
      PowerSeries.coeff_one, PowerSeries.coeff_C]
    have h0term : (if r = 0 then (Real.log (1 - c) : ℂ) else 0) =
        (Real.log (1 - c) : ℂ) * (if r = 0 then 1 else 0) := by split_ifs <;> simp
    rw [h0term, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_eq_mul,
      smul_pow, PowerSeries.coeff_smul, map_div₀, map_pow, map_neg, map_one, map_natCast]
    have hsign : (-1 : ℂ) ^ (t + 1 + 1) * (-((1 - (c : ℂ))⁻¹)) ^ (t + 1) =
        -((1 - (c : ℂ))⁻¹ ^ (t + 1)) := by
      rw [neg_eq_neg_one_mul ((1 - (c : ℂ))⁻¹), mul_pow, ← mul_assoc, ← pow_add]
      have heven : (-1 : ℂ) ^ (t + 1 + 1 + (t + 1)) = -1 := by
        rw [show t + 1 + 1 + (t + 1) = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [heven]; ring
    calc ((-1 : ℂ) ^ (t + 1 + 1) / ((t + 1 : ℕ) : ℂ)) *
            ((-((1 - (c : ℂ))⁻¹)) ^ (t + 1) * PowerSeries.coeff r (Y ^ (t + 1)))
        = (((-1 : ℂ) ^ (t + 1 + 1) * (-((1 - (c : ℂ))⁻¹)) ^ (t + 1)) / ((t + 1 : ℕ) : ℂ)) *
            PowerSeries.coeff r (Y ^ (t + 1)) := by ring
      _ = -((((t + 1 : ℕ) : ℂ))⁻¹ * (1 - (c : ℂ))⁻¹ ^ (t + 1)) *
            PowerSeries.coeff r (Y ^ (t + 1)) := by
            rw [hsign]; push_cast; ring
  -- Swap finite sum over `s ∈ range (r + 1)` outside the `k`-sum and pass to limit termwise
  have hswap : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) * PowerSeries.coeff r (F ^ (k + 1)) =
      ∑ s ∈ Finset.range (r + 1),
        (∑ k ∈ Finset.range K,
          (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((Nat.choose (k + 1) s : ℂ) * (c : ℂ) ^ (k + 1 - s))) *
          PowerSeries.coeff r (Y ^ s) := by
    intro K
    simp_rw [hbinom, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hswap]
  rw [htarget]
  refine tendsto_sum_range (r + 1) fun s _ ↦ Tendsto.mul_const _ ?_
  cases s with
  | zero =>
    simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hc).neg
    rw [neg_neg] at hlog
    have hreal : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        -(((k + 1 : ℕ) : ℝ)⁻¹) * c ^ (k + 1)) atTop (𝓝 (Real.log (1 - c))) := by
      refine hlog.tendsto_sum_nat.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    have hC := (Complex.continuous_ofReal.tendsto (Real.log (1 - c))).comp hreal
    refine hC.congr fun K ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hgeom := hasSum_choose_mul_pow hc t
    have hreal : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        (-(((k + 1 : ℕ) : ℝ)⁻¹)) * ((Nat.choose (k + 1) (t + 1) : ℝ) * c ^ (k + 1 - (t + 1))))
        atTop (𝓝 (-(((t + 1 : ℕ) : ℝ)⁻¹ * (1 - c)⁻¹ ^ (t + 1)))) := by
      have hscale := (hgeom.tendsto_sum_nat.const_mul (-(((t + 1 : ℕ) : ℝ)⁻¹)))
      have hshift : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + t),
          (-(((k + 1 : ℕ) : ℝ)⁻¹)) * ((Nat.choose (k + 1) (t + 1) : ℝ) * c ^ (k + 1 - (t + 1))))
          atTop (𝓝 (-(((t + 1 : ℕ) : ℝ)⁻¹ * (1 - c)⁻¹ ^ (t + 1)))) := by
        have hscale' : Tendsto
            (fun K : ℕ ↦ -(((t + 1 : ℕ) : ℝ)⁻¹) *
              ∑ m ∈ Finset.range K, (Nat.choose (m + t) t : ℝ) * c ^ m)
            atTop (𝓝 (-(((t + 1 : ℕ) : ℝ)⁻¹ * (1 - c)⁻¹ ^ (t + 1)))) := by
          simpa only [neg_mul] using hscale
        refine hscale'.congr fun K ↦ ?_
        rw [Finset.mul_sum, add_comm K t, Finset.sum_range_add]
        have hzero : ∑ k ∈ Finset.range t,
            (-(((k + 1 : ℕ) : ℝ)⁻¹)) * ((Nat.choose (k + 1) (t + 1) : ℝ) *
              c ^ (k + 1 - (t + 1))) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hch : (t + 1) * Nat.choose (t + m + 1) (t + 1) =
            (t + m + 1) * Nat.choose (t + m) t := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show t + 1 ≤ t + m + 1 by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show t ≤ t + m by omega)
          rw [show t + m + 1 - (t + 1) = m by omega, Nat.factorial_succ t,
            Nat.factorial_succ (t + m)] at hf1
          rw [show t + m - t = m by omega] at hf2
          have hpos : 0 < t.factorial * m.factorial :=
            Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos m)
          apply Nat.mul_right_cancel hpos
          calc ((t + 1) * Nat.choose (t + m + 1) (t + 1)) * (t.factorial * m.factorial)
              = Nat.choose (t + m + 1) (t + 1) * ((t + 1) * t.factorial) * m.factorial := by ring
            _ = (t + m + 1) * (t + m).factorial := hf1
            _ = (t + m + 1) * (Nat.choose (t + m) t * t.factorial * m.factorial) := by rw [hf2]
            _ = ((t + m + 1) * Nat.choose (t + m) t) * (t.factorial * m.factorial) := by ring
        have hchR : ((t + 1 : ℕ) : ℝ) * (Nat.choose (t + m + 1) (t + 1) : ℝ) =
            ((t + m + 1 : ℕ) : ℝ) * (Nat.choose (t + m) t : ℝ) := by exact_mod_cast hch
        have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have htm1 : ((t + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hratio : (((t + m + 1 : ℕ) : ℝ)⁻¹) * (Nat.choose (t + m + 1) (t + 1) : ℝ) =
            (((t + 1 : ℕ) : ℝ)⁻¹) * (Nat.choose (m + t) t : ℝ) := by
          rw [add_comm m t]
          field_simp [ht1, htm1]
          linarith
        have hsub : t + m + 1 - (t + 1) = m := by omega
        rw [hsub]
        calc -(((t + 1 : ℕ) : ℝ)⁻¹) * ((Nat.choose (m + t) t : ℝ) * c ^ m)
            = -((((t + 1 : ℕ) : ℝ)⁻¹) * (Nat.choose (m + t) t : ℝ)) * c ^ m := by ring
          _ = -((((t + m + 1 : ℕ) : ℝ)⁻¹) * (Nat.choose (t + m + 1) (t + 1) : ℝ)) * c ^ m := by
                rw [hratio]
          _ = -(((t + m + 1 : ℕ) : ℝ)⁻¹) * ((Nat.choose (t + m + 1) (t + 1) : ℝ) * c ^ m) := by
                ring
      exact (tendsto_add_atTop_iff_nat t).mp hshift
    have hC := (Complex.continuous_ofReal.tendsto _).comp hreal
    convert hC using 1
    · funext K
      simp only [Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
    · push_cast; rfl

/-- Coefficientwise convergence `coeff r (F ^ K) → 0` as `K → ∞` when `F` has real constant term
`c` with `|c| < 1`. -/
private lemma tendsto_coeff_pow_zero {F : PowerSeries ℂ} {c : ℝ}
    (hc : |c| < 1) (hF0 : PowerSeries.constantCoeff F = (c : ℂ)) (r : ℕ) :
    Tendsto (fun K : ℕ ↦ PowerSeries.coeff r (F ^ K)) atTop (𝓝 0) := by
  let Y : PowerSeries ℂ := F - PowerSeries.C (c : ℂ)
  have hY0 : PowerSeries.constantCoeff Y = 0 := by simp [Y, hF0]
  have hF_eq : F = Y + PowerSeries.C (c : ℂ) := by simp [Y]
  have hbinom : ∀ K : ℕ, PowerSeries.coeff r (F ^ K) =
      ∑ s ∈ Finset.range (r + 1),
        ((Nat.choose K s : ℂ) * (c : ℂ) ^ (K - s)) * PowerSeries.coeff r (Y ^ s) := by
    intro K
    rw [hF_eq, add_pow, map_sum]
    have hcoeff_term : ∀ s : ℕ, PowerSeries.coeff r (Y ^ s * PowerSeries.C (c : ℂ) ^ (K - s) *
        (Nat.choose K s : PowerSeries ℂ)) =
        ((Nat.choose K s : ℂ) * (c : ℂ) ^ (K - s)) * PowerSeries.coeff r (Y ^ s) := by
      intro s
      rw [← map_pow PowerSeries.C, ← map_natCast PowerSeries.C, mul_comm (Y ^ s), mul_assoc,
        mul_comm (Y ^ s), ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul]
      ring
    simp_rw [hcoeff_term]
    have hleft : ∑ s ∈ Finset.range (K + 1),
        ((Nat.choose K s : ℂ) * (c : ℂ) ^ (K - s)) * PowerSeries.coeff r (Y ^ s) =
        ∑ s ∈ Finset.range (min (K + 1) (r + 1)),
          ((Nat.choose K s : ℂ) * (c : ℂ) ^ (K - s)) * PowerSeries.coeff r (Y ^ s) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun s hs hnot ↦ ?_
      rw [Finset.mem_range] at hs hnot
      rw [coeff_pow_eq_zero_of_lt hY0 (by omega), mul_zero]
    have hright : ∑ s ∈ Finset.range (r + 1),
        ((Nat.choose K s : ℂ) * (c : ℂ) ^ (K - s)) * PowerSeries.coeff r (Y ^ s) =
        ∑ s ∈ Finset.range (min (K + 1) (r + 1)),
          ((Nat.choose K s : ℂ) * (c : ℂ) ^ (K - s)) * PowerSeries.coeff r (Y ^ s) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun s hs hnot ↦ ?_
      rw [Finset.mem_range] at hs hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    rw [hleft, hright]
  simp_rw [hbinom]
  rw [show (0 : ℂ) = ∑ _s ∈ Finset.range (r + 1), (0 : ℂ) * PowerSeries.coeff r (Y ^ _s) by simp]
  refine tendsto_sum_range (r + 1) fun s _ ↦ Tendsto.mul_const _ ?_
  have hreal0 : Tendsto (fun m : ℕ ↦ (Nat.choose (m + s) s : ℝ) * c ^ m) atTop (𝓝 0) :=
    (hasSum_choose_mul_pow hc s).summable.tendsto_atTop_zero
  have hreal : Tendsto (fun K : ℕ ↦ (Nat.choose K s : ℝ) * c ^ (K - s)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat s).mp ?_
    simpa only [Nat.add_sub_cancel] using hreal0
  have hC := (Complex.continuous_ofReal.tendsto 0).comp hreal
  rw [Complex.ofReal_zero] at hC
  exact hC.congr fun K ↦ by simp

/-- Exact formal power series Cayley logarithm identity for `0 < α < 1`:
with `x = α + X` and `b * (1 + x) = 1 - x`,
`psLogOneSub (1 - b) (2α/(1+α)) = psLogOneSub x α - psLogOneSub (-x) (-α)`. -/
private lemma psLogOneSub_cayley {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {b : PowerSeries ℂ}
    (hbmul_eq : b * (1 + (PowerSeries.C (α : ℂ) + PowerSeries.X)) =
      1 - (PowerSeries.C (α : ℂ) + PowerSeries.X)) :
    psLogOneSub (1 - b) (2 * α / (1 + α)) =
      psLogOneSub (PowerSeries.C (α : ℂ) + PowerSeries.X) α -
        psLogOneSub (-(PowerSeries.C (α : ℂ) + PowerSeries.X)) (-α) := by
  let xps : PowerSeries ℂ := PowerSeries.C (α : ℂ) + PowerSeries.X
  have h1pa : (1 : ℝ) + α ≠ 0 := by linarith
  have h1ma : (1 : ℝ) - α ≠ 0 := by linarith
  have h1paC : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast h1pa
  have h1maC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1ma
  have h1sub_c : 1 - 2 * α / (1 + α) = (1 - α) / (1 + α) := by field_simp [h1pa]; ring
  have hconst_b : PowerSeries.constantCoeff b = (((1 - α) / (1 + α) : ℝ) : ℂ) := by
    have hmul := congrArg (PowerSeries.constantCoeff (R := ℂ)) hbmul_eq
    rw [map_mul] at hmul
    have hc1 : PowerSeries.constantCoeff (1 + xps) = (1 : ℂ) + (α : ℂ) := by simp [xps]
    have hc2 : PowerSeries.constantCoeff (1 - xps) = (1 : ℂ) - (α : ℂ) := by simp [xps]
    rw [hc1, hc2] at hmul
    push_cast
    rw [eq_div_iff h1paC]
    exact hmul
  have hb_mul : (((1 - ((2 * α / (1 + α) : ℝ) : ℂ))⁻¹ : ℂ) • b) *
      (((1 + (α : ℂ))⁻¹ : ℂ) • (1 + xps)) = (((1 - (α : ℂ))⁻¹ : ℂ) • (1 - xps)) := by
    have hinv_c : (1 - ((2 * α / (1 + α) : ℝ) : ℂ))⁻¹ = (1 + (α : ℂ)) / (1 - (α : ℂ)) := by
      have hreal : (1 - 2 * α / (1 + α))⁻¹ = (1 + α) / (1 - α) := by rw [h1sub_c, inv_div]
      exact_mod_cast hreal
    rw [hinv_c, smul_mul_smul_comm, hbmul_eq]
    congr 1; field_simp [h1paC, h1maC]
  have hf1 : PowerSeries.constantCoeff (((1 - ((2 * α / (1 + α) : ℝ) : ℂ))⁻¹ : ℂ) • b) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, hconst_b, smul_eq_mul]
    have hreal : (1 - 2 * α / (1 + α))⁻¹ * ((1 - α) / (1 + α)) = 1 := by
      rw [h1sub_c]; exact inv_mul_cancel₀ (div_ne_zero h1ma h1pa)
    exact_mod_cast hreal
  have hg1 : PowerSeries.constantCoeff (((1 + (α : ℂ))⁻¹ : ℂ) • (1 + xps)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.constantCoeff (1 + xps) = (1 : ℂ) + (α : ℂ) by simp [xps],
      smul_eq_mul, inv_mul_cancel₀ h1paC]
  have hlog_add := logOf_mul hf1 hg1
  rw [hb_mul] at hlog_add
  unfold psLogOneSub
  have h1mb : (1 : PowerSeries ℂ) - (1 - b) = b := by ring
  have h1mx : (1 : PowerSeries ℂ) - (-xps) = 1 + xps := by ring
  have h1ma_sub : (1 : ℂ) - ((-α : ℝ) : ℂ) = 1 + (α : ℂ) := by push_cast; ring
  have hlog_real : Real.log (1 - 2 * α / (1 + α)) = Real.log (1 - α) - Real.log (1 - (-α)) := by
    rw [h1sub_c, sub_neg_eq_add, Real.log_div h1ma h1pa]
  rw [h1mb, h1mx, h1ma_sub, hlog_real, Complex.ofReal_sub, map_sub]
  linear_combination -hlog_add

private lemma powerSeries_C_mul_eq_smul (c : ℂ) (F : PowerSeries ℂ) :
    PowerSeries.C c * F = c • F := by
  ext k; simp [PowerSeries.coeff_C_mul]

/-- Nilpotent evaluation map
`Φ_n(F) = ∑_{r=0}^n F.coeff r • ((-2)^r n.descFactorial r) • e (n - r)`. -/
private def nilpEval (e : ℕ → ell2) (n : ℕ) (F : PowerSeries ℂ) : ell2 :=
  ∑ r ∈ Finset.range (n + 1),
    (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r)

private lemma nilpEval_add (e : ℕ → ell2) (n : ℕ) (F G : PowerSeries ℂ) :
    nilpEval e n (F + G) = nilpEval e n F + nilpEval e n G := by
  unfold nilpEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_add, add_mul, add_smul]

private lemma nilpEval_sub (e : ℕ → ell2) (n : ℕ) (F G : PowerSeries ℂ) :
    nilpEval e n (F - G) = nilpEval e n F - nilpEval e n G := by
  unfold nilpEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_sub, sub_mul, sub_smul]

private lemma nilpEval_smul (e : ℕ → ell2) (n : ℕ) (c : ℂ) (F : PowerSeries ℂ) :
    nilpEval e n (c • F) = c • nilpEval e n F := by
  unfold nilpEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, smul_smul, mul_assoc]

private lemma nilpEval_one (e : ℕ → ell2) (n : ℕ) : nilpEval e n 1 = e n := by
  unfold nilpEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr; simp [PowerSeries.coeff_one, hr]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

private lemma nilpEval_X_mul (e : ℕ → ell2) (n : ℕ) (F : PowerSeries ℂ) :
    nilpEval e n (PowerSeries.X * F) =
      ∑ r ∈ Finset.range (n + 1),
        (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          ((-2 * ((n - r : ℕ) : ℂ)) • e (n - r - 1)) := by
  unfold nilpEval
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ]
  simp only [PowerSeries.coeff_zero_X_mul, zero_mul, zero_smul, smul_zero, add_zero, Nat.sub_self,
    Nat.cast_zero, mul_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [PowerSeries.coeff_succ_X_mul, smul_smul]
  have hsub : n - (r + 1) = n - r - 1 := by omega
  rw [hsub]
  congr 1
  have hdf : n.descFactorial (r + 1) = (n - r) * n.descFactorial r := Nat.descFactorial_succ n r
  rw [hdf, pow_succ]
  push_cast; ring

private lemma nilpEval_mem_span (e : ℕ → ell2) (n : ℕ) (F : PowerSeries ℂ) :
    nilpEval e n F ∈ Submodule.span ℂ {v : ell2 | ∃ j ≤ n, v = e j} := by
  unfold nilpEval
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨n - r, Nat.sub_le n r, rfl⟩

private lemma arctan_ps_coeff_eq (xps : PowerSeries ℂ) (r K : ℕ) :
    ∑ k ∈ Finset.range K,
      (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ))) *
        PowerSeries.coeff r ((Complex.I • xps) ^ (2 * k + 1)) =
    (-(Complex.I / 2)) *
      ((∑ m ∈ Finset.range (2 * K),
          (-(((m + 1 : ℕ) : ℂ)⁻¹)) * PowerSeries.coeff r (xps ^ (m + 1))) -
        (∑ m ∈ Finset.range (2 * K),
          (-(((m + 1 : ℕ) : ℂ)⁻¹)) * PowerSeries.coeff r ((-xps) ^ (m + 1)))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-xps) ^ (2 * K + 1 + 1) = xps ^ (2 * K + 1 + 1) := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by omega, neg_pow, pow_mul]
      norm_num
    have hodd : (-xps) ^ (2 * K + 1) = -(xps ^ (2 * K + 1)) := by
      rw [neg_pow, pow_succ, pow_mul]
      norm_num
    have hIpow : (Complex.I • xps) ^ (2 * K + 1) =
        ((-1 : ℂ) ^ K * Complex.I) • xps ^ (2 * K + 1) := by
      rw [smul_pow, pow_succ, pow_mul, Complex.I_sq]
    rw [heven, hodd, map_neg, hIpow, PowerSeries.coeff_smul, smul_eq_mul]
    have hm1 : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h2K : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ((-1 : ℂ) ^ K / ((2 * K + 1 : ℕ) : ℂ)) *
        (((-1 : ℂ) ^ K * Complex.I) * PowerSeries.coeff r (xps ^ (2 * K + 1))) =
        (Complex.I / ((2 * K + 1 : ℕ) : ℂ)) * PowerSeries.coeff r (xps ^ (2 * K + 1)) := by
      calc ((-1 : ℂ) ^ K / ((2 * K + 1 : ℕ) : ℂ)) *
            (((-1 : ℂ) ^ K * Complex.I) * PowerSeries.coeff r (xps ^ (2 * K + 1)))
          = ((((-1 : ℂ) ^ K * (-1 : ℂ) ^ K) * Complex.I) / ((2 * K + 1 : ℕ) : ℂ)) *
              PowerSeries.coeff r (xps ^ (2 * K + 1)) := by ring
        _ = (Complex.I / ((2 * K + 1 : ℕ) : ℂ)) * PowerSeries.coeff r (xps ^ (2 * K + 1)) := by
              rw [hm1, one_mul]
    rw [hterm]
    field_simp [h2K]
    ring

private lemma nilpEval_A_apply {e : ℕ → ell2} {A : ell2 →ₗ.[ℂ] ell2} {α : ℝ}
    (hA : ∀ j : ℕ, ∃ hj : e j ∈ A.domain,
      A ⟨e j, hj⟩ = (Complex.I * (α : ℂ)) • e j + (-2 * Complex.I * (j : ℂ)) • e (j - 1))
    (n : ℕ) (F : PowerSeries ℂ) :
    ∃ hF : nilpEval e n F ∈ A.domain,
      A ⟨nilpEval e n F, hF⟩ =
        nilpEval e n ((Complex.I • (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F) := by
  have hdom : nilpEval e n F ∈ A.domain :=
    A.domain.sum_mem fun r _ ↦ A.domain.smul_mem _ (hA (n - r)).1
  refine ⟨hdom, ?_⟩
  have hsum_eq : (⟨nilpEval e n F, hdom⟩ : A.domain) =
      ∑ r ∈ Finset.range (n + 1),
        (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          ⟨e (n - r), (hA (n - r)).1⟩ := by
    apply Subtype.ext; simp [nilpEval]
  rw [hsum_eq, show A (∑ r ∈ Finset.range (n + 1),
        (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          ⟨e (n - r), (hA (n - r)).1⟩) =
      ∑ r ∈ Finset.range (n + 1),
        A ((PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          ⟨e (n - r), (hA (n - r)).1⟩) from map_sum A.toFun _ _]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      A ((PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
        ⟨e (n - r), (hA (n - r)).1⟩) =
      (Complex.I * (α : ℂ)) •
          ((PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r)) +
        Complex.I • ((PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          ((-2 * ((n - r : ℕ) : ℂ)) • e (n - r - 1))) := by
    intro r _
    rw [A.map_smul, (hA (n - r)).2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have h1eq : (Complex.I • (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F =
      (Complex.I * (α : ℂ)) • F + Complex.I • (PowerSeries.X * F) := by
    rw [smul_mul_assoc, add_mul, powerSeries_C_mul_eq_smul, smul_add, smul_smul]
  rw [h1eq, nilpEval_add, nilpEval_smul, nilpEval_smul, nilpEval_X_mul]
  rfl

private lemma nilpEval_B_one_add {e : ℕ → ell2} {B : ell2 →L[ℂ] ell2} {α : ℝ}
    (hB : ∀ j : ℕ,
      ((1 + α : ℝ) : ℂ) • B (e j) - (2 * (j : ℂ)) • B (e (j - 1)) =
        ((1 - α : ℝ) : ℂ) • e j + (2 * (j : ℂ)) • e (j - 1))
    (n : ℕ) (F : PowerSeries ℂ) :
    B (nilpEval e n ((1 + (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F)) =
      nilpEval e n ((1 - (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F) := by
  have hL : (1 + (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F =
      ((1 + α : ℝ) : ℂ) • F + PowerSeries.X * F := by
    rw [show (1 : PowerSeries ℂ) + (PowerSeries.C (α : ℂ) + PowerSeries.X) =
      PowerSeries.C ((1 + α : ℝ) : ℂ) + PowerSeries.X by push_cast; rw [map_add, map_one]; ring,
      add_mul, powerSeries_C_mul_eq_smul]
  have hR : (1 - (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F =
      ((1 - α : ℝ) : ℂ) • F - PowerSeries.X * F := by
    rw [show (1 : PowerSeries ℂ) - (PowerSeries.C (α : ℂ) + PowerSeries.X) =
      PowerSeries.C ((1 - α : ℝ) : ℂ) - PowerSeries.X by push_cast; rw [map_sub, map_one]; ring,
      sub_mul, powerSeries_C_mul_eq_smul]
  rw [hL, hR, nilpEval_add, nilpEval_sub, nilpEval_smul, nilpEval_smul, map_add, map_smul,
    nilpEval_X_mul, map_sum]
  unfold nilpEval
  rw [map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, map_smul, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have hBj := hB (n - r)
  have hstep : ((1 + α : ℝ) : ℂ) • B (e (n - r)) + (-2 * ((n - r : ℕ) : ℂ)) • B (e (n - r - 1)) =
      ((1 - α : ℝ) : ℂ) • e (n - r) - (-2 * ((n - r : ℕ) : ℂ)) • e (n - r - 1) := by
    have h1' : (-2 * ((n - r : ℕ) : ℂ)) • B (e (n - r - 1)) =
        -((2 * ((n - r : ℕ) : ℂ)) • B (e (n - r - 1))) := by
      rw [← neg_smul]; congr 1; ring
    have h2' : (-2 * ((n - r : ℕ) : ℂ)) • e (n - r - 1) =
        -((2 * ((n - r : ℕ) : ℂ)) • e (n - r - 1)) := by
      rw [← neg_smul]; congr 1; ring
    rw [h1', h2', ← sub_eq_add_neg, sub_neg_eq_add]
    exact hBj
  calc (((1 + α : ℝ) : ℂ) * (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ)))) •
          B (e (n - r)) +
        ((PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) *
          (-2 * ((n - r : ℕ) : ℂ))) • B (e (n - r - 1))
      = (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          (((1 + α : ℝ) : ℂ) • B (e (n - r)) +
            (-2 * ((n - r : ℕ) : ℂ)) • B (e (n - r - 1))) := by
          rw [smul_add, smul_smul, smul_smul]; congr 2; ring
    _ = (PowerSeries.coeff r F * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) •
          (((1 - α : ℝ) : ℂ) • e (n - r) - (-2 * ((n - r : ℕ) : ℂ)) • e (n - r - 1)) := by
          rw [hstep]
    _ = _ := by rw [smul_sub, smul_smul, smul_smul]; congr 2; ring

private lemma nilpEval_Apow_apply {e : ℕ → ell2} {A : ell2 →ₗ.[ℂ] ell2} {α : ℝ}
    (hA : ∀ j : ℕ, ∃ hj : e j ∈ A.domain,
      A ⟨e j, hj⟩ = (Complex.I * (α : ℂ)) • e j + (-2 * Complex.I * (j : ℂ)) • e (j - 1))
    (n : ℕ) (k : ℕ) (F : PowerSeries ℂ) :
    ∃ hk : nilpEval e n F ∈ (A.pow k).domain,
      A.pow k ⟨nilpEval e n F, hk⟩ =
        nilpEval e n ((Complex.I • (PowerSeries.C (α : ℂ) + PowerSeries.X)) ^ k * F) := by
  induction k generalizing F with
  | zero =>
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
    rw [pow_zero, one_mul]; rfl
  | succ k ih =>
    obtain ⟨hF, hAF⟩ := nilpEval_A_apply hA n F
    obtain ⟨hk, hkeq⟩ := ih ((Complex.I • (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F)
    have hdom : nilpEval e n F ∈ (A.pow (k + 1)).domain := by
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      refine ⟨hF, ?_⟩
      rw [hAF]; exact hk
    refine ⟨hdom, ?_⟩
    rw [LinearPMap.pow_succ_apply]
    have hsub : (⟨A ⟨nilpEval e n F, hF⟩, LinearPMap.apply_mem_domainPow hdom⟩ :
        (A.pow k).domain) =
        ⟨nilpEval e n ((Complex.I • (PowerSeries.C (α : ℂ) + PowerSeries.X)) * F), hk⟩ :=
      Subtype.ext hAF
    rw [hsub, hkeq, pow_succ, mul_assoc]

private lemma oneSubOp_clm_pow_dom (B : ell2 →L[ℂ] ell2) (k : ℕ) (v : ell2) :
    v ∈ ((oneSubOp (B.toLinearMap.toPMap ⊤)).pow k).domain := by
  induction k generalizing v with
  | zero =>
    rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ k ih =>
    rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
    exact ⟨by simp, ih _⟩

private lemma oneSubOp_clm_pow_apply (B : ell2 →L[ℂ] ell2) (k : ℕ) (v : ell2) :
    (oneSubOp (B.toLinearMap.toPMap ⊤)).pow k ⟨v, oneSubOp_clm_pow_dom B k v⟩ =
      ((ContinuousLinearMap.id ℂ ell2 - B) ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [LinearPMap.pow_succ_apply, ih]
    change ((ContinuousLinearMap.id ℂ ell2 - B) ^ k)
      ((ContinuousLinearMap.id ℂ ell2 - B) v) =
      ((ContinuousLinearMap.id ℂ ell2 - B) ^ (k + 1)) v
    rw [pow_succ, mul_apply_eq_comp]

private lemma nilpEval_opLog_apply {e : ℕ → ell2} {B : ell2 →L[ℂ] ell2}
    {b : PowerSeries ℂ} {c : ℝ} (hc_abs : |c| < 1)
    (h1mb_const : PowerSeries.constantCoeff (1 - b) = (c : ℂ)) (n : ℕ)
    (hB_nilp : ∀ F : PowerSeries ℂ, B (nilpEval e n F) = nilpEval e n (b * F)) :
    ∃ hLog : e n ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain,
      opLog (B.toLinearMap.toPMap ⊤) ⟨e n, hLog⟩ =
        nilpEval e n (psLogOneSub (1 - b) c) ∧
      Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - B) ^ K) (e n)) atTop (𝓝 0) := by
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  let Cclm : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - B
  have hCpow_nilp : ∀ (k : ℕ) (F : PowerSeries ℂ),
      (Cclm ^ k) (nilpEval e n F) = nilpEval e n ((1 - b) ^ k * F) := by
    intro k
    induction k with
    | zero => intro F; simp
    | succ k ih =>
      intro F
      rw [pow_succ, mul_apply_eq_comp]
      change (Cclm ^ k) (Cclm (nilpEval e n F)) = _
      have h1step : Cclm (nilpEval e n F) = nilpEval e n ((1 - b) * F) := by
        change nilpEval e n F - B (nilpEval e n F) = _
        rw [hB_nilp, sub_mul, one_mul, nilpEval_sub]
      rw [h1step, ih, pow_succ, mul_assoc]
  have hC_zero : Tendsto (fun K : ℕ ↦ (Cclm ^ K) (e n)) atTop (𝓝 0) := by
    have hrew : ∀ K : ℕ, (Cclm ^ K) (e n) = nilpEval e n ((1 - b) ^ K) := fun K ↦ by
      rw [← nilpEval_one e n, hCpow_nilp, mul_one]
    simp_rw [hrew]
    unfold nilpEval
    rw [show (0 : ell2) = ∑ r ∈ Finset.range (n + 1),
        (((0 : ℂ) * ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r)) by simp]
    refine tendsto_sum_range (n + 1) fun r _ ↦ ?_
    exact ((tendsto_coeff_pow_zero hc_abs h1mb_const r).mul_const _).smul_const _
  have hLog_tendsto : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
        ⟨e n, oneSubOp_clm_pow_dom B (k + 1) (e n)⟩)
      atTop (𝓝 (nilpEval e n (psLogOneSub (1 - b) c))) := by
    have hsum : ∀ K : ℕ,
        (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
            ⟨e n, oneSubOp_clm_pow_dom B (k + 1) (e n)⟩) =
        ∑ r ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.range K,
              (-(((k + 1 : ℕ) : ℂ)⁻¹)) * PowerSeries.coeff r ((1 - b) ^ (k + 1))) *
            ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r) := by
      intro K
      have hterm : ∀ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
            ⟨e n, oneSubOp_clm_pow_dom B (k + 1) (e n)⟩ =
          ∑ r ∈ Finset.range (n + 1),
            ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * PowerSeries.coeff r ((1 - b) ^ (k + 1)) *
              ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r) := by
        intro k _
        change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)
            ⟨e n, oneSubOp_clm_pow_dom B (k + 1) (e n)⟩ = _
        rw [oneSubOp_clm_pow_apply, ← nilpEval_one e n, hCpow_nilp, mul_one]
        unfold nilpEval
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_smul, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_smul]
    simp_rw [hsum]
    unfold nilpEval
    refine tendsto_sum_range (n + 1) fun r _ ↦ ?_
    exact ((tendsto_coeff_neg_log_series hc_abs h1mb_const r).mul_const _).smul_const _
  have hLog_dom : e n ∈ (opLog Bpmap).domain :=
    ⟨fun k ↦ oneSubOp_clm_pow_dom B (k + 1) (e n),
      nilpEval e n (psLogOneSub (1 - b) c), hLog_tendsto⟩
  have hLog_val : opLog Bpmap ⟨e n, hLog_dom⟩ = nilpEval e n (psLogOneSub (1 - b) c) :=
    opSeries_apply_eq
      (T := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
      (fun k ↦ oneSubOp_clm_pow_dom B (k + 1) (e n)) hLog_tendsto
  exact ⟨hLog_dom, hLog_val, hC_zero⟩

private lemma nilpEval_opArctan_apply {e : ℕ → ell2} {A : ell2 →ₗ.[ℂ] ell2}
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hA : ∀ j : ℕ, ∃ hj : e j ∈ A.domain,
      A ⟨e j, hj⟩ = (Complex.I * (α : ℂ)) • e j + (-2 * Complex.I * (j : ℂ)) • e (j - 1))
    (n : ℕ) :
    ∃ hArc : e n ∈ (opArctan A).domain,
      opArctan A ⟨e n, hArc⟩ =
        (-(Complex.I / 2)) •
          nilpEval e n (psLogOneSub (PowerSeries.C (α : ℂ) + PowerSeries.X) α -
            psLogOneSub (-(PowerSeries.C (α : ℂ) + PowerSeries.X)) (-α)) := by
  let xps : PowerSeries ℂ := PowerSeries.C (α : ℂ) + PowerSeries.X
  have hApow : ∀ k : ℕ, ∃ hk : e n ∈ (A.pow k).domain,
      A.pow k ⟨e n, hk⟩ = nilpEval e n ((Complex.I • xps) ^ k) := by
    intro k
    obtain ⟨hk, hkeq⟩ := nilpEval_Apow_apply hA n k 1
    have hdom : e n ∈ (A.pow k).domain := by simpa only [nilpEval_one] using hk
    refine ⟨hdom, ?_⟩
    have hsub : (⟨e n, hdom⟩ : (A.pow k).domain) = ⟨nilpEval e n 1, hk⟩ :=
      Subtype.ext (nilpEval_one e n).symm
    rw [hsub, hkeq, mul_one]
  have hα_abs : |α| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  have hnα_abs : |-α| < 1 := by simpa only [abs_neg] using hα_abs
  have hx0 : PowerSeries.constantCoeff xps = (α : ℂ) := by simp [xps]
  have hnx0 : PowerSeries.constantCoeff (-xps) = ((-α : ℝ) : ℂ) := by simp [xps]
  have h2K_top : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hArc_tendsto : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) • A.pow (2 * k + 1))
        ⟨e n, (hApow (2 * k + 1)).1⟩)
      atTop (𝓝 ((-(Complex.I / 2)) •
        nilpEval e n (psLogOneSub xps α - psLogOneSub (-xps) (-α)))) := by
    have hsum : ∀ K : ℕ,
        (∑ k ∈ Finset.range K,
          (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) • A.pow (2 * k + 1))
            ⟨e n, (hApow (2 * k + 1)).1⟩) =
        ∑ r ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.range K,
              ((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) *
                PowerSeries.coeff r ((Complex.I • xps) ^ (2 * k + 1))) *
            ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r) := by
      intro K
      have hterm : ∀ k ∈ Finset.range K,
          (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) • A.pow (2 * k + 1))
            ⟨e n, (hApow (2 * k + 1)).1⟩ =
          ∑ r ∈ Finset.range (n + 1),
            (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) *
              PowerSeries.coeff r ((Complex.I • xps) ^ (2 * k + 1)) *
              ((-2 : ℂ) ^ r * (n.descFactorial r : ℂ))) • e (n - r) := by
        intro k _
        change ((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) •
            A.pow (2 * k + 1) ⟨e n, (hApow (2 * k + 1)).1⟩ = _
        rw [(hApow (2 * k + 1)).2]
        unfold nilpEval
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_smul, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_smul]
    simp_rw [hsum, arctan_ps_coeff_eq xps]
    rw [← nilpEval_smul]
    unfold nilpEval
    refine tendsto_sum_range (n + 1) fun r _ ↦ ?_
    have ht1 := (tendsto_coeff_neg_log_series hα_abs hx0 r).comp h2K_top
    have ht2 := (tendsto_coeff_neg_log_series hnα_abs hnx0 r).comp h2K_top
    have ht := (ht1.sub ht2).const_mul (-(Complex.I / 2))
    have hcoeff_eq : PowerSeries.coeff r ((-(Complex.I / 2)) •
        (psLogOneSub xps α - psLogOneSub (-xps) (-α))) =
        (-(Complex.I / 2)) *
          (PowerSeries.coeff r (psLogOneSub xps α) -
            PowerSeries.coeff r (psLogOneSub (-xps) (-α))) := by
      rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub]
    rw [hcoeff_eq]
    exact (ht.mul_const _).smul_const _
  have hArc_dom : e n ∈ (opArctan A).domain :=
    ⟨fun k ↦ (hApow (2 * k + 1)).1,
      (-(Complex.I / 2)) • nilpEval e n (psLogOneSub xps α - psLogOneSub (-xps) (-α)),
      hArc_tendsto⟩
  have hArc_val : opArctan A ⟨e n, hArc_dom⟩ =
      (-(Complex.I / 2)) • nilpEval e n (psLogOneSub xps α - psLogOneSub (-xps) (-α)) :=
    opSeries_apply_eq
      (T := fun k ↦ (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ))) • A.pow (2 * k + 1))
      (fun k ↦ (hApow (2 * k + 1)).1) hArc_tendsto
  exact ⟨hArc_dom, hArc_val⟩

/-- Unified Cayley–nilpotent theorem: if `e : ℕ → ell2`, `A : ell2 →ₗ.[ℂ] ell2`,
`B : ell2 →L[ℂ] ell2`, and `α ∈ (0, 1)` satisfy
- `A e_j = (i α) e_j + (-2 i j) e_{j-1}` for all `j`,
- `(1 + α) B e_j - 2 j B e_{j-1} = (1 - α) e_j + 2 j e_{j-1}` for all `j`,
then for every `n : ℕ`:
1. `e n ∈ D(opArctan A)` and `e n ∈ D(opLog B)`,
2. `opArctan A (e n) = -(i / 2) • opLog B (e n)`,
3. `(1 - B)^K (e n) → 0` as `K → ∞`,
4. `B` maps `span {e j | j ≤ n}` into itself. -/
theorem opArctan_eq_neg_I_div_two_opLog_of_cayley
    {e : ℕ → ell2} {A : ell2 →ₗ.[ℂ] ell2} {B : ell2 →L[ℂ] ell2}
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hA : ∀ j : ℕ, ∃ hj : e j ∈ A.domain,
      A ⟨e j, hj⟩ = (Complex.I * (α : ℂ)) • e j + (-2 * Complex.I * (j : ℂ)) • e (j - 1))
    (hB : ∀ j : ℕ,
      ((1 + α : ℝ) : ℂ) • B (e j) - (2 * (j : ℂ)) • B (e (j - 1)) =
        ((1 - α : ℝ) : ℂ) • e j + (2 * (j : ℂ)) • e (j - 1)) (n : ℕ) :
    ∃ (hArc : e n ∈ (opArctan A).domain)
      (hLog : e n ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain),
      opArctan A ⟨e n, hArc⟩ =
        (-(Complex.I / 2)) • opLog (B.toLinearMap.toPMap ⊤) ⟨e n, hLog⟩ ∧
      Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - B) ^ K) (e n)) atTop (𝓝 0) ∧
      B (e n) ∈ Submodule.span ℂ {v : ell2 | ∃ j ≤ n, v = e j} := by
  let xps : PowerSeries ℂ := PowerSeries.C (α : ℂ) + PowerSeries.X
  have hu : IsUnit (1 + xps) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    have hne : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + α ≠ 0 by linarith)
    simpa [xps] using isUnit_iff_ne_zero.mpr hne)
  let b : PowerSeries ℂ := (1 - xps) * ((hu.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
  have hB_nilp : ∀ F : PowerSeries ℂ, B (nilpEval e n F) = nilpEval e n (b * F) := by
    intro F
    set u := hu.unit
    have hspec : (u : PowerSeries ℂ) = 1 + xps := hu.unit_spec
    have h1 := nilpEval_B_one_add hB n (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * F)
    have hL : (1 + xps) * (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * F) = F := by
      rw [← mul_assoc, ← hspec, Units.mul_inv, one_mul]
    have hR : (1 - xps) * (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * F) = b * F := by
      simp only [b, u, mul_assoc]
    change B (nilpEval e n ((1 + xps) * (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * F))) =
      nilpEval e n ((1 - xps) * (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * F)) at h1
    rwa [hL, hR] at h1
  let c : ℝ := 2 * α / (1 + α)
  have hc_abs : |c| < 1 := by
    rw [abs_lt]
    have h1pa : (0 : ℝ) < 1 + α := by linarith
    constructor
    · have : 0 < c := div_pos (by linarith) h1pa
      linarith
    · rw [div_lt_one h1pa]; linarith
  have hbmul_eq : b * (1 + xps) = 1 - xps := by
    set u := hu.unit
    have hspec : (u : PowerSeries ℂ) = 1 + xps := hu.unit_spec
    change (1 - xps) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * (1 + xps) = 1 - xps
    rw [mul_assoc, ← hspec, Units.inv_mul, mul_one]
  have h1mb_const : PowerSeries.constantCoeff (1 - b) = (c : ℂ) := by
    have h1pa : (1 : ℝ) + α ≠ 0 := by linarith
    have h1paC : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast h1pa
    have hmul := congrArg (PowerSeries.constantCoeff (R := ℂ)) hbmul_eq
    rw [map_mul] at hmul
    have hc1 : PowerSeries.constantCoeff (1 + xps) = (1 : ℂ) + (α : ℂ) := by simp [xps]
    have hc2 : PowerSeries.constantCoeff (1 - xps) = (1 : ℂ) - (α : ℂ) := by simp [xps]
    rw [hc1, hc2] at hmul
    have hcb : PowerSeries.constantCoeff b = (1 - (α : ℂ)) / (1 + (α : ℂ)) :=
      (eq_div_iff h1paC).mpr hmul
    rw [map_sub, map_one, hcb]
    change 1 - (1 - (α : ℂ)) / (1 + (α : ℂ)) = ((2 * α / (1 + α) : ℝ) : ℂ)
    push_cast; field_simp [h1paC]; ring
  obtain ⟨hLog_dom, hLog_val, hC_zero⟩ := nilpEval_opLog_apply hc_abs h1mb_const n hB_nilp
  obtain ⟨hArc_dom, hArc_val⟩ := nilpEval_opArctan_apply h0 h1 hA n
  have hcayley := psLogOneSub_cayley h0 h1 hbmul_eq
  refine ⟨hArc_dom, hLog_dom, ?_, hC_zero, ?_⟩
  · rw [hArc_val, hLog_val, hcayley]
  · rw [← nilpEval_one e n, hB_nilp]
    exact nilpEval_mem_span e n (b * 1)

end FormalCayleyLog

end Papers.arxiv_2404_12286

end

