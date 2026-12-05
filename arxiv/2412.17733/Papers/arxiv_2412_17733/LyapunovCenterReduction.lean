module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.FunctionSpaces
public import Papers.arxiv_2412_17733.EllipticBootstrap
public import Papers.arxiv_2412_17733.FactoredBootstrap
public import Papers.arxiv_2412_17733.LinearAnalysisProofs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Center Reduction and Augmented Bifurcation Branches

This module formalizes under standard Lean axioms the dissipation-cancellation lemma, direct
Fourier orthogonality (`⟨L_c'[ω_c] ν₁^c, ν₂^c⟩ = 0`), and the augmented Lyapunov–Schmidt
reduction (`arXiv:2412.17733v1`, Section 4 and Appendix B.5.2), constructing the smooth
frequency and dissipation branches `Ω_cLC` and `Γ_c` with `Γ_c = 0`.

## Main declarations

* `Papers.arxiv_2412_17733.gamma_eq_zero_of_dissipative_eq`,
  `deriv_firstIntegralJ_of_dissipative`, `gamma_eq_zero_of_dissipative_via_firstIntegral`:
  dissipation cancellation (`γ = 0`) for nonconstant solutions of `Phib V₁ V₂ m c φ ω + γ φ' = 0`.
* `Papers.arxiv_2412_17733.inner_linLPrime_nub1_nub2_eq_zero_direct`: direct Fourier
  verification of `⟨L_c'[ω_c] ν₁^c, ν₂^c⟩ = 0` from `muVec`.
* `Papers.arxiv_2412_17733.FcInftyLC`, `PsibLC`, `Fc0LC`, `HcLC`, `branchLC`, `Ω_cLC`, `Γ_c`:
  augmented dissipative Lyapunov–Schmidt reduction and smooth zero-dissipation branches.

## Source correspondence

* `arXiv:2412.17733v1`, Section 4 (`sec: LC`, `eqn: LC`, `eqn: why LC works`, `lem: deriv ortho`,
  `eqn: LC ID`, `eqn: LC FD`, `lem: other transverse`) and Appendix B.5.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace Matrix NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Dissipation cancellation (`γ = 0`) -/

section DissipationCancellation

/-- Any nonconstant `H²` solution to the augmented problem
`Phib V₁ V₂ m c φ ω + γ • φ' = 0` has zero dissipation (`γ = 0`), proved via
`inner_Phib_pairDeriv_eq_zero`. -/
theorem gamma_eq_zero_of_dissipative_eq {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 3 V₁)
    (hV₂ : ContDiff ℝ 3 V₂) {m c ω γ : ℝ} {φ : SobolevPair 2}
    (hφ : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ ≠ 0)
    (heq : Phib V₁ V₂ m c φ ω +
      γ • pairInclusion (by norm_num : (0 : ℝ) ≤ 0)
        (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ) = 0) :
    γ = 0 := by
  let φ' : SobolevPair 0 := pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ
  have h1 : inner ℝ (Phib V₁ V₂ m c φ ω + γ • φ') φ' = 0 := by
    rw [pairInclusion_refl] at heq
    rw [show Phib V₁ V₂ m c φ ω + γ • φ' = 0 from heq, inner_zero_left]
  rw [inner_add_left, inner_smul_left, conj_trivial,
    inner_Phib_pairDeriv_eq_zero hV₁ hV₂ m c φ ω, zero_add, real_inner_self_eq_norm_sq] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hφ))

/-- Pointwise spatial derivative of the first integral `firstIntegralJ` along any `H³` solution
to the augmented problem `Phib V₁ V₂ m c φ₂ ω + γ • φ₂' = 0`. -/
theorem deriv_firstIntegralJ_of_dissipative {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 3 V₁)
    (hV₂ : ContDiff ℝ 3 V₂) {m c ω γ : ℝ} (φ : SobolevPair 3)
    (heq : Phib V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ω +
      γ • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)
        (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) = 0) (x : ℝ) :
    deriv (firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ω) x =
      -γ * ((evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) x).1 ^ 2 +
        (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) x).2 ^ 2) := by
  let φ₂ : SobolevPair 2 := pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  have hs3 : (1 / 2 : ℝ) < 3 := by norm_num
  have hdV₁ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₁) := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using
      (hV₁ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₁).deriv'
  have hdV₂ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₂) := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using
      (hV₂ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₂).deriv'
  let w₁ : SobolevPair 1 :=
    (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ) +
      pairInclusion (by norm_num : (1 : ℝ) ≤ 2) (WithLp.toLp 2
        (CircleRealSobolev.nemytskii hs2 (deriv V₂)
            (φ₂.fst - CircleRealSobolev.shift (-ω) φ₂.snd) -
          CircleRealSobolev.nemytskii hs2 (deriv V₁) (CircleRealSobolev.shift ω φ₂.snd - φ₂.fst),
         CircleRealSobolev.nemytskii hs2 (deriv V₁)
            (φ₂.snd - CircleRealSobolev.shift (-ω) φ₂.fst) -
          CircleRealSobolev.nemytskii hs2 (deriv V₂) (CircleRealSobolev.shift ω φ₂.fst - φ₂.snd)))
  let d₁ : SobolevPair 1 := pairInclusion (by norm_num : (1 : ℝ) ≤ 2)
    (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ)
  have hw₁_inc : pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₁ = Phib V₁ V₂ m c φ₂ ω := by
    change pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₁ =
      PhibAt (r := 0) (s := 2) le_rfl (by norm_num) V₁ V₂ m c φ₂ ω
    rw [PhibAt_apply]; dsimp only [w₁]
    rw [map_add, map_smul, pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2)]
    congr 1; congr 1; exact ext_coeffPair fun n ↦ by simp [φ₂]
  have hd₁_inc : pairInclusion (by norm_num : (0 : ℝ) ≤ 1) d₁ =
      pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ₂ := by
    dsimp only [d₁]
    rw [pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
    exact ext_coeffPair fun n ↦ by simp [φ₂]
  have hsum_zero : w₁ + γ • d₁ = 0 := by
    refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 1) ?_
    rw [map_add, map_smul, hw₁_inc, hd₁_inc, map_zero]; exact heq
  have hev_fst : CircleRealSobolev.toRealContinuousMap hs1 (w₁ + γ • d₁).fst
      (x : AddCircle (2 * π)) = 0 := by rw [hsum_zero]; simp
  have hev_snd : CircleRealSobolev.toRealContinuousMap hs1 (w₁ + γ • d₁).snd
      (x : AddCircle (2 * π)) = 0 := by rw [hsum_zero]; simp
  have hinc1 (y : ℝ) : CircleRealSobolev.toRealContinuousMap hs2 φ₂.fst (y : AddCircle (2 * π)) =
      CircleRealSobolev.toRealContinuousMap hs3 φ.fst (y : AddCircle (2 * π)) := by
    simp [φ₂, pairInclusion_apply]
  have hinc2 (y : ℝ) : CircleRealSobolev.toRealContinuousMap hs2 φ₂.snd (y : AddCircle (2 * π)) =
      CircleRealSobolev.toRealContinuousMap hs3 φ.snd (y : AddCircle (2 * π)) := by
    simp [φ₂, pairInclusion_apply]
  have haddx : ((x : ℝ) : AddCircle (2 * π)) + (ω : AddCircle (2 * π)) =
      ((x + ω : ℝ) : AddCircle (2 * π)) := (AddCircle.coe_add _ _ _).symm
  have hsubx : ((x : ℝ) : AddCircle (2 * π)) + ((-ω : ℝ) : AddCircle (2 * π)) =
      ((x - ω : ℝ) : AddCircle (2 * π)) := by rw [← AddCircle.coe_add, sub_eq_add_neg]
  simp only [w₁, d₁, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
    mulMassMatrix_fst, mulMassMatrix_snd, pairInclusion_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul,
    CircleRealSobolev.toRealContinuousMap_inclusion hs1 (by norm_num : (1 : ℝ) ≤ 2),
    CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₁,
    CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₂,
    CircleRealSobolev.toRealContinuousMap_shift, haddx, hsubx, hinc1, hinc2] at hev_fst hev_snd
  rw [(hasDerivAt_firstIntegralJ (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num))
    m c φ ω x).deriv]
  simp only [evalSobolevPair_apply, pairDeriv_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    at hev_fst hev_snd ⊢
  linear_combination (CircleRealSobolev.toRealContinuousMap hs2
      (CircleRealSobolev.derivative (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.fst)
      (x : AddCircle (2 * π))) * hev_fst +
    (CircleRealSobolev.toRealContinuousMap hs2
      (CircleRealSobolev.derivative (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.snd)
      (x : AddCircle (2 * π))) * hev_snd

/-- Gradient-free proof of dissipation cancellation (`γ = 0`) on `SobolevPair 3` directly via
`firstIntegralJ` and `2π`-periodicity (`inner_Phib_pairDeriv_eq_integral_deriv_firstIntegralJ`). -/
theorem gamma_eq_zero_of_dissipative_via_firstIntegral {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 3 V₁)
    (hV₂ : ContDiff ℝ 3 V₂) {m c ω γ : ℝ} (φ : SobolevPair 3)
    (hφ : pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ ≠ 0)
    (heq : Phib V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ω +
      γ • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)
        (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) = 0) :
    γ = 0 := by
  let φ₂ : SobolevPair 2 := pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ
  let φ' : SobolevPair 0 := pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ₂
  have hφ'_ne : φ' ≠ 0 := by
    intro h0; apply hφ
    refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
    rwa [map_zero, pairInclusion_pairDeriv, ← pairDeriv_pairInclusion]
  have h1 : inner ℝ (Phib V₁ V₂ m c φ₂ ω + γ • φ') φ' = 0 := by
    rw [show Phib V₁ V₂ m c φ₂ ω + γ • φ' = 0 from heq, inner_zero_left]
  have hd (x : ℝ) := hasDerivAt_firstIntegralJ (hV₁.of_le (by norm_num))
    (hV₂.of_le (by norm_num)) m c φ ω x
  have hcont : Continuous (deriv (firstIntegralJ V₁ V₂ m c φ₂ ω)) := by
    rw [show deriv (firstIntegralJ V₁ V₂ m c φ₂ ω) = _ from funext fun x ↦ (hd x).deriv]
    have hc0 := (contDiff_evalSobolevPair 0 (by norm_num) φ).continuous
    have hc1 := (contDiff_evalSobolevPair 0 (by norm_num)
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ)).continuous
    have hc2 := (contDiff_evalSobolevPair 0 (by norm_num)
      (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ)).continuous
    have hdv1 := hV₁.continuous_deriv (by norm_num)
    have hdv2 := hV₂.continuous_deriv (by norm_num)
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hd x).congr_deriv (hd x).deriv.symm) (hcont.intervalIntegrable (-π) π)
  have hper : firstIntegralJ V₁ V₂ m c φ₂ ω π = firstIntegralJ V₁ V₂ m c φ₂ ω (-π) := by
    conv_lhs => rw [show (π : ℝ) = (-π) + 2 * π by ring, firstIntegralJ_periodic]
  have hzero : inner ℝ (Phib V₁ V₂ m c φ₂ ω) φ' = 0 := by
    rw [inner_Phib_pairDeriv_eq_integral_deriv_firstIntegralJ hV₁ hV₂ m c φ ω,
      hint, hper, sub_self, mul_zero]
  rw [inner_add_left, inner_smul_left, conj_trivial, hzero, zero_add,
    real_inner_self_eq_norm_sq] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hφ'_ne))

end DissipationCancellation

/-! ### Direct Fourier proof of `⟨L_c'[ω_c] ν₁^c, ν₂^c⟩ = 0` (Appendix B.5.2) -/

section DirectOrthogonality

/-- Direct Fourier calculation (Appendix B.5.2) of `⟨L_c'[ω] ν₁^c, ν₂^c⟩ = 0` using `muVec`,
`coeffPair (nub2) 1 = -I • coeffPair (nub1) 1`, and hermiticity of `symbolLPrime`. -/
theorem inner_linLPrime_nub1_nub2_eq_zero_direct (κ m c ω : ℝ) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c)) (nub2 κ m c) = 0 := by
  set ω_c := criticalFreq κ m c
  set N := Nu_c κ c ω_c
  set μ := muVec κ c ω_c
  set A := symbolLPrime κ m c (ω * 1)
  have hc1 : coeffPair (nub1 (s := 2) κ m c) 1 = (((N⁻¹ : ℝ) : ℂ)) • μ := by
    ext i; rw [nub1_def, coeffPair_pairRealMode_self one_ne_zero]
    fin_cases i <;> simp [ω_c, N, μ, div_eq_mul_inv, mul_comm]
  have hc2_0 : -I * μ 0 / (N : ℂ) = (-I) * coeffPair (nub1 (s := 2) κ m c) 1 0 := by
    rw [hc1]; simp [div_eq_mul_inv]; ring
  have hc2_1 : -I * μ 1 / (N : ℂ) = (-I) * coeffPair (nub1 (s := 2) κ m c) 1 1 := by
    rw [hc1]; simp [div_eq_mul_inv]; ring
  rw [nub2_def, inner_pairRealMode_right _ one_ne_zero]
  simp only [coeffPair_linLPrime, Int.cast_one, one_smul]
  change 2 * (A.toEuclideanLin (coeffPair (nub1 (s := 2) κ m c) 1) 0 *
      star (-I * μ 0 / (N : ℂ)) +
    A.toEuclideanLin (coeffPair (nub1 (s := 2) κ m c) 1) 1 *
      star (-I * μ 1 / (N : ℂ))).re = 0
  rw [hc2_0, hc2_1, star_mul, star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  set v := coeffPair (nub1 (s := 2) κ m c) 1
  have hfactor :
      A.toEuclideanLin v 0 * ((starRingEnd ℂ) (v 0) * I) +
        A.toEuclideanLin v 1 * ((starRingEnd ℂ) (v 1) * I) =
      I * inner ℂ v (A.toEuclideanLin v) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply]; ring
  have hreal : (starRingEnd ℂ) (inner ℂ v (A.toEuclideanLin v)) =
      inner ℂ v (A.toEuclideanLin v) := by
    have hA : Aᴴ = A := symbolLPrime_conjTranspose κ m c (ω * 1)
    have h00 : star (A 0 0) = A 0 0 := congrFun (congrFun hA 0) 0
    have h01 : star (A 1 0) = A 0 1 := congrFun (congrFun hA 0) 1
    have h10 : star (A 0 1) = A 1 0 := congrFun (congrFun hA 1) 0
    have h11 : star (A 1 1) = A 1 1 := congrFun (congrFun hA 1) 1
    rw [inner_conj_symm, PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      RCLike.inner_apply, map_add, map_mul]
    simp only [← star_def, h00, h01, h10, h11]; ring
  have him : (inner ℂ v (A.toEuclideanLin v)).im = 0 := Complex.conj_eq_iff_im.1 hreal
  rw [hfactor, Complex.I_mul_re, him, neg_zero, mul_zero]

end DirectOrthogonality

/-! ### Augmented Lyapunov–Schmidt reduction and solution branches -/

section LyapunovCenterReduction

theorem projYcComplLC_mem {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (η : SobolevPair 0) :
    (ContinuousLinearMap.id ℝ (SobolevPair 0) -
      (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) - projPi κ m c) η ∈
      YcInfty κ m c := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  rw [mem_YcInfty_iff]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, projPi_apply, inner_sub_left, inner_add_left, inner_smul_left,
    conj_trivial, real_inner_comm (nub0 (s := 0)) η]
  have h10 : inner ℝ (nub1 (s := 0) κ m c) nub0 = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ (nub2 (s := 0) κ m c) nub0 = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by
    rw [real_inner_comm]; exact h12
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [h00, h01, h02, h10, h20, h11, h12, h21, h22, mul_one, mul_zero,
      add_zero, zero_add, sub_zero, sub_self]

/-- Orthogonal projection `SobolevPair 0 →L[ℝ] YcInfty κ m c` onto the complement of
`{ν₀, ν₁^c, ν₂^c}`. -/
def projYcComplLC {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) : SobolevPair 0 →L[ℝ] YcInfty κ m c :=
  (ContinuousLinearMap.id ℝ (SobolevPair 0) -
      (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) -
      projPi κ m c).codRestrict (YcInfty κ m c) (projYcComplLC_mem hκ hm hhet hc)

theorem projYcComplLC_def {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    projYcComplLC hκ hm hhet hc =
      (ContinuousLinearMap.id ℝ (SobolevPair 0) -
          (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) -
          projPi κ m c).codRestrict (YcInfty κ m c) (projYcComplLC_mem hκ hm hhet hc) := by
  rfl

@[simp]
theorem coe_projYcComplLC_apply {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (η : SobolevPair 0) :
    (projYcComplLC hκ hm hhet hc η : SobolevPair 0) =
      η - inner ℝ η nub0 • nub0 - projPi κ m c η := by
  simp [projYcComplLC_def, innerSL_apply_apply, real_inner_comm]

theorem coe_projYcComplLC_of_inner_nub0 {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) {η : SobolevPair 0}
    (h0 : inner ℝ η nub0 = 0) :
    (projYcComplLC hκ hm hhet hc η : SobolevPair 0) = η - projPi κ m c η := by
  simp [h0]

@[simp]
theorem projYcComplLC_coe_ycInfty {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (η : YcInfty κ m c) :
    projYcComplLC hκ hm hhet hc η.1 = η := by
  ext1; obtain ⟨h0, h1, h2⟩ := (mem_YcInfty_iff κ m c η.1).1 η.2; simp [h0, h1, h2]

theorem projPi_mem_ZcSpace (κ m c : ℝ) (φ : SobolevPair 0) :
    projPi κ m c φ ∈ ZcSpace (s := 0) κ m c := by
  rw [projPi_def]; exact projPiCLM_mem_ZcSpace le_rfl κ m c φ

/-- Orthogonal projection `SobolevPair 0 →L[ℝ] ZcSpace (s := 0) κ m c` onto `span {ν₁^c, ν₂^c}`.
-/
def projZcLC (κ m c : ℝ) : SobolevPair 0 →L[ℝ] ZcSpace (s := 0) κ m c :=
  (projPi κ m c).codRestrict (ZcSpace (s := 0) κ m c) (projPi_mem_ZcSpace κ m c)

theorem projZcLC_def (κ m c : ℝ) :
    projZcLC κ m c =
      (projPi κ m c).codRestrict (ZcSpace (s := 0) κ m c) (projPi_mem_ZcSpace κ m c) := by
  rfl

@[simp]
theorem coe_projZcLC_apply (κ m c : ℝ) (η : SobolevPair 0) :
    (projZcLC κ m c η : SobolevPair 0) = projPi κ m c η := by rfl

/-- Infinite-dimensional Lyapunov–Schmidt map
`F_c^∞(((ν, ω), γ), ψ) = (I - Π_c) Φ_c(ν + ψ, ω) + γ ψ'` into `YcInfty κ m c`. -/
def FcInftyLC (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c → YcInfty κ m c :=
  fun p ↦ projYcComplLC hκ hm hhet hc
    (Phib V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2 +
      p.1.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.2.1)

theorem FcInftyLC_def (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    FcInftyLC V₁ V₂ κ m c hκ hm hhet hc = fun p ↦ projYcComplLC hκ hm hhet hc
      (Phib V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2 +
        p.1.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.2.1) := by rfl

theorem FcInftyLC_apply (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c) :
    FcInftyLC V₁ V₂ κ m c hκ hm hhet hc p = projYcComplLC hκ hm hhet hc
      (Phib V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2 +
        p.1.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.2.1) := by rfl

theorem coe_FcInftyLC_apply (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c) :
    (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc p : SobolevPair 0) =
      (Phib V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2 -
          projPi κ m c (Phib V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2)) +
        p.1.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.2.1 := by
  rw [FcInftyLC_apply, map_add, map_smul, Submodule.coe_add, SetLike.val_smul,
    coe_projYcComplLC_of_inner_nub0 _ _ _ _ (inner_Phib_nub0_eq_zero V₁ V₂ m c _ _)]
  congr 1
  exact congrArg (p.1.2 • ·) (congrArg Subtype.val
    (projYcComplLC_coe_ycInfty hκ hm hhet hc ⟨pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.2.1,
      pairDeriv_mem_YcInfty κ m c p.2.2⟩))

theorem contDiff_FcInftyLC {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiff ℝ 1 (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc) := by
  rw [FcInftyLC_def]
  have harg : ContDiff ℝ 1 (fun p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c ↦
      (p.1.1.1.1 + p.2.1, p.1.1.2)) :=
    (((ZcSpace (s := 2) κ m c).subtypeL.contDiff.comp
        (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).add
      ((XcInfty κ m c).subtypeL.contDiff.comp contDiff_snd)).prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  have hdiss : ContDiff ℝ 1 (fun p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c ↦
      p.1.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.2.1) :=
    (contDiff_snd.comp contDiff_fst).smul
      (((pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)).comp (XcInfty κ m c).subtypeL).contDiff.comp
        contDiff_snd)
  exact (projYcComplLC hκ hm hhet hc).contDiff.comp
    (((contDiff_Phib_of_contDiff_top hV₁ hV₂ m c).comp harg).add hdiss)

theorem FcInftyLC_zero {V₁ V₂ : ℝ → ℝ} (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (ω γ : ℝ) :
    FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (((0, ω), γ), 0) = 0 := by
  rw [FcInftyLC_apply]; simp [Phib_zero hV₁' hV₂' m c ω]

private theorem PhibFDerivFst_zero_eq_linL {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (m c ω : ℝ) :
    PhibFDerivFst V₁ V₂ m c 0 ω = linL 0 2 (by norm_num) κ m c ω :=
  (hasFDerivAt_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c 0 ω).unique
    (hasFDerivAt_Phib_zero (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) hV₁'' hV₂'' m c ω)

private def DpsiFcInftyLC (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c) :
    XcInfty κ m c →L[ℝ] YcInfty κ m c :=
  (projYcComplLC hκ hm hhet hc).comp
    ((PhibFDerivFst V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2 +
      p.1.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)).comp (XcInfty κ m c).subtypeL)

private def DnuFcInftyLC (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c) :
    ZcSpace (s := 2) κ m c →L[ℝ] YcInfty κ m c :=
  (projYcComplLC hκ hm hhet hc).comp
    ((PhibFDerivFst V₁ V₂ m c (p.1.1.1.1 + p.2.1) p.1.1.2).comp (ZcSpace (s := 2) κ m c).subtypeL)

private theorem hasFDerivAt_FcInftyLC_snd {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (q : (ZcSpace (s := 2) κ m c × ℝ) × ℝ) (ψ : XcInfty κ m c) :
    HasFDerivAt (fun ψ' ↦ FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (q, ψ'))
      (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, ψ)) ψ := by
  have h1 : HasFDerivAt (fun ψ' : XcInfty κ m c ↦ Phib V₁ V₂ m c (q.1.1.1 + ψ'.1) q.1.2)
      ((PhibFDerivFst V₁ V₂ m c (q.1.1.1 + ψ.1) q.1.2).comp (XcInfty κ m c).subtypeL) ψ := by
    change HasFDerivAt ((fun φ ↦ Phib V₁ V₂ m c φ q.1.2) ∘
        fun ψ' : XcInfty κ m c ↦ q.1.1.1 + (XcInfty κ m c).subtypeL ψ')
      ((PhibFDerivFst V₁ V₂ m c (q.1.1.1 + ψ.1) q.1.2).comp (XcInfty κ m c).subtypeL) ψ
    exact (hasFDerivAt_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c
      (q.1.1.1 + ψ.1) q.1.2).comp ψ ((XcInfty κ m c).subtypeL.hasFDerivAt.const_add q.1.1.1)
  have h2 : HasFDerivAt
      (fun ψ' : XcInfty κ m c ↦ q.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ'.1)
      ((q.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)).comp (XcInfty κ m c).subtypeL) ψ :=
    ((q.2 • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)).comp (XcInfty κ m c).subtypeL).hasFDerivAt
  refine ((projYcComplLC hκ hm hhet hc).hasFDerivAt.comp ψ (h1.add h2)).congr_fderiv ?_
  ext η; rfl

private theorem hasFDerivAt_FcInftyLC_fst_nu {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (ν : ZcSpace (s := 2) κ m c) (ω γ : ℝ) (ψ : XcInfty κ m c) :
    HasFDerivAt (fun ν' ↦ FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (((ν', ω), γ), ψ))
      (DnuFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), ψ)) ν := by
  have h1 : HasFDerivAt (fun ν' : ZcSpace (s := 2) κ m c ↦ Phib V₁ V₂ m c (ν'.1 + ψ.1) ω)
      ((PhibFDerivFst V₁ V₂ m c (ν.1 + ψ.1) ω).comp (ZcSpace (s := 2) κ m c).subtypeL) ν := by
    change HasFDerivAt ((fun φ ↦ Phib V₁ V₂ m c φ ω) ∘
        fun ν' : ZcSpace (s := 2) κ m c ↦ (ZcSpace (s := 2) κ m c).subtypeL ν' + ψ.1)
      ((PhibFDerivFst V₁ V₂ m c (ν.1 + ψ.1) ω).comp (ZcSpace (s := 2) κ m c).subtypeL) ν
    exact (hasFDerivAt_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c
      (ν.1 + ψ.1) ω).comp ν ((ZcSpace (s := 2) κ m c).subtypeL.hasFDerivAt.add_const ψ.1)
  have h2 : HasFDerivAt (fun _ : ZcSpace (s := 2) κ m c ↦
      γ • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ.1)
      (0 : ZcSpace (s := 2) κ m c →L[ℝ] SobolevPair 0) ν := hasFDerivAt_const _ _
  exact ((projYcComplLC hκ hm hhet hc).hasFDerivAt.comp ν (h1.add h2)).congr_fderiv
    (by ext ζ; simp [DnuFcInftyLC])

private theorem DpsiFcInftyLC_crit_eq_linLEquiv {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((0, criticalFreq κ m c), 0), 0) =
      (linLEquiv hκ hm hhet hc).toContinuousLinearMap := by
  ext η : 1; apply Subtype.ext
  rw [ContinuousLinearEquiv.coe_coe, linLEquiv_apply, coe_linLRestr_apply]
  simp only [DpsiFcInftyLC, Submodule.coe_zero, add_zero, zero_smul,
    PhibFDerivFst_zero_eq_linL hV₁ hV₂ hV₁'' hV₂'', ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype]
  exact congrArg Subtype.val (projYcComplLC_coe_ycInfty hκ hm hhet hc
    ⟨linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) η.1, linL_mem_YcInfty κ m c η.1⟩)

theorem fderiv_FcInftyLC_inr_at_crit {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    fderiv ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc) (((0, criticalFreq κ m c), 0), 0) ∘L
        ContinuousLinearMap.inr ℝ ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) (XcInfty κ m c) =
      (linLEquiv hκ hm hhet hc).toContinuousLinearMap := by
  have hdiff : DifferentiableAt ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc)
      (((0, criticalFreq κ m c), 0), 0) :=
    (contDiff_FcInftyLC hV₁ hV₂ hκ hm hhet hc).differentiable one_ne_zero _
  have h_inr : HasFDerivAt (fun ψ' ↦ FcInftyLC V₁ V₂ κ m c hκ hm hhet hc
      (((0, criticalFreq κ m c), 0), ψ'))
      (fderiv ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc) (((0, criticalFreq κ m c), 0), 0) ∘L
        ContinuousLinearMap.inr ℝ ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) (XcInfty κ m c)) 0 :=
    hdiff.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right ((0, criticalFreq κ m c), (0 : ℝ)) (0 : XcInfty κ m c))
  rw [h_inr.unique (hasFDerivAt_FcInftyLC_snd hV₁ hV₂ hκ hm hhet hc
    ((0, criticalFreq κ m c), 0) 0)]
  exact DpsiFcInftyLC_crit_eq_linLEquiv hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc

theorem isInvertible_fderiv_FcInftyLC_inr {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    (fderiv ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc) (((0, criticalFreq κ m c), 0), 0) ∘L
      ContinuousLinearMap.inr ℝ ((ZcSpace (s := 2) κ m c × ℝ) × ℝ)
        (XcInfty κ m c)).IsInvertible := by
  rw [fderiv_FcInftyLC_inr_at_crit hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc]
  exact ⟨linLEquiv hκ hm hhet hc, rfl⟩

/-- Implicit-function solution `Ψ_c((ν, ω), γ) ∈ XcInfty κ m c` of the augmented
infinite-dimensional Lyapunov–Schmidt equation `FcInftyLC (((ν, ω), γ), ψ) = 0`. -/
def PsibLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    (ZcSpace (s := 2) κ m c × ℝ) × ℝ → XcInfty κ m c :=
  ContDiffAt.implicitFunction
    ((contDiff_FcInftyLC hV₁ hV₂ hκ hm hhet hc).contDiffAt (x := (((0, criticalFreq κ m c), 0), 0)))
    one_ne_zero (isInvertible_fderiv_FcInftyLC_inr hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)

theorem PsibLC_def (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc =
      ContDiffAt.implicitFunction
        ((contDiff_FcInftyLC hV₁ hV₂ hκ hm hhet hc).contDiffAt
          (x := (((0, criticalFreq κ m c), 0), 0)))
        one_ne_zero (isInvertible_fderiv_FcInftyLC_inr hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) := by rfl

theorem PsibLC_crit (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, criticalFreq κ m c), 0) = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

theorem contDiffAt_PsibLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiffAt ℝ 1 (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)
      ((0, criticalFreq κ m c), 0) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

private def DnuPsibLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (q : (ZcSpace (s := 2) κ m c × ℝ) × ℝ) :
    ZcSpace (s := 2) κ m c →L[ℝ] XcInfty κ m c :=
  -(DpsiFcInftyLC V₁ V₂ hκ hm hhet hc
      (q, PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q)).inverse.comp
    (DnuFcInftyLC V₁ V₂ hκ hm hhet hc
      (q, PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q))

private theorem exists_open_nhd_PsibLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ∃ U : Set ((ZcSpace (s := 2) κ m c × ℝ) × ℝ),
      IsOpen U ∧ ((0, criticalFreq κ m c), 0) ∈ U ∧
      ContDiffOn ℝ (1 : ℕ∞) (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) U ∧
      ContDiffOn ℝ (1 : ℕ∞) (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) U ∧
      (∀ q ∈ U, FcInftyLC V₁ V₂ κ m c hκ hm hhet hc
        (q, PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q) = 0) ∧
      (∀ q ∈ U, q.1.1 = 0 → PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q = 0) ∧
      (∀ q ∈ U, fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
        ((ν', q.1.2), q.2)) q.1.1 =
          DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q) := by
  let cdf := (contDiff_FcInftyLC hV₁ hV₂ hκ hm hhet hc).contDiffAt
    (x := (((0, criticalFreq κ m c), 0), 0))
  let hinv := isInvertible_fderiv_FcInftyLC_inr hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  let Ψ := PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hΨ_eq : Ψ = cdf.implicitFunction one_ne_zero hinv := rfl
  have hΨ_cd : ContDiffAt ℝ 1 Ψ ((0, criticalFreq κ m c), 0) :=
    contDiffAt_PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hΨ_cd.contDiffOn le_rfl (by simp)
  have hFc_ev : ∀ᶠ q in 𝓝 ((0, criticalFreq κ m c), 0),
      FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (q, Ψ q) = 0 := by
    simpa [hΨ_eq, FcInftyLC_zero hV₁' hV₂' hκ hm hhet hc] using
      cdf.eventually_apply_implicitFunction one_ne_zero hinv
  have hzero_ev : ∀ᶠ q : (ZcSpace (s := 2) κ m c × ℝ) × ℝ in 𝓝 ((0, criticalFreq κ m c), 0),
      q.1.1 = 0 → Ψ q = 0 := by
    have hcont : ContinuousAt (fun q : (ZcSpace (s := 2) κ m c × ℝ) × ℝ ↦ (q, (0 : XcInfty κ m c)))
        ((0, criticalFreq κ m c), 0) := (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hcont.preimage_mem_nhds
      (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv)] with q hq hq0
    have hq_fc : FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (q, 0) =
        FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (((0, criticalFreq κ m c), 0), 0) := by
      rw [FcInftyLC_zero hV₁' hV₂' hκ hm hhet hc,
        show q = ((0, q.1.2), q.2) from Prod.ext (Prod.ext hq0 rfl) rfl]
      exact FcInftyLC_zero hV₁' hV₂' hκ hm hhet hc q.1.2 q.2
    rw [hΨ_eq]; simpa using hq.1 hq_fc
  have hA_inv_crit :
      (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((0, criticalFreq κ m c), 0), 0)).IsInvertible := by
    rw [DpsiFcInftyLC_crit_eq_linLEquiv hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc]
    exact ⟨linLEquiv hκ hm hhet hc, rfl⟩
  have hDpsi_cont : Continuous (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc) := by
    have hPhibF := (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).continuous
    have harg : Continuous (fun p : ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) × XcInfty κ m c ↦
        (p.1.1.1.1 + p.2.1, p.1.1.2)) :=
      (((ZcSpace (s := 2) κ m c).subtypeL.continuous.comp
          (continuous_fst.comp (continuous_fst.comp continuous_fst))).add
        ((XcInfty κ m c).subtypeL.continuous.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))
    let compProj := ContinuousLinearMap.compL ℝ (XcInfty κ m c) (SobolevPair 0) (YcInfty κ m c)
      (projYcComplLC hκ hm hhet hc)
    let compSub :=
      (ContinuousLinearMap.compL ℝ (XcInfty κ m c) (SobolevPair 2) (SobolevPair 0)).flip
        (XcInfty κ m c).subtypeL
    exact compProj.continuous.comp (compSub.continuous.comp ((hPhibF.comp harg).add
      ((continuous_snd.comp continuous_fst).smul continuous_const)))
  have hA_inv_ev : ∀ᶠ q in 𝓝 ((0, criticalFreq κ m c), 0),
      (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q)).IsInvertible := by
    have hA_contAt : ContinuousAt (fun q ↦ DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q))
        ((0, criticalFreq κ m c), 0) :=
      hDpsi_cont.continuousAt.comp (continuousAt_id.prodMk hΨ_cd.continuousAt)
    have hcrit : DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((0, criticalFreq κ m c), 0),
        Ψ ((0, criticalFreq κ m c), 0)) =
        DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((0, criticalFreq κ m c), 0), 0) := by
      dsimp only [Ψ]; rw [PsibLC_crit]
    exact hA_contAt.eventually (by dsimp only; rw [hcrit]; exact hA_inv_crit.eventually_nhds)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU₁_nhds hFc_ev) hzero_ev) hA_inv_ev)
  have hU_cdΨ : ContDiffOn ℝ (1 : ℕ∞) Ψ U := hU₁_cd.mono (fun q hq ↦ (hU_sub hq).1.1.1)
  have hFc_on : ∀ q ∈ U, FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (q, Ψ q) = 0 :=
    fun q hq ↦ (hU_sub hq).1.1.2
  have hZero_on : ∀ q ∈ U, q.1.1 = 0 → Ψ q = 0 := fun q hq ↦ (hU_sub hq).1.2
  have hInv_on : ∀ q ∈ U, (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q)).IsInvertible :=
    fun q hq ↦ (hU_sub hq).2
  have hPhibF_cd : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ZcSpace (s := 2) κ m c × ℝ) × ℝ ↦
      PhibFDerivFst V₁ V₂ m c (q.1.1.1 + (Ψ q).1) q.1.2) U := by
    have hqarg : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ZcSpace (s := 2) κ m c × ℝ) × ℝ ↦
        (q.1.1.1 + (Ψ q).1, q.1.2)) U :=
      ((((ZcSpace (s := 2) κ m c).subtypeL.contDiff.comp (contDiff_fst.comp contDiff_fst)
          ).contDiffOn.add
        ((XcInfty κ m c).subtypeL.contDiff.contDiffOn.comp hU_cdΨ (Set.mapsTo_univ _ _))).prodMk
        (contDiff_snd.comp contDiff_fst).contDiffOn)
    exact (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).contDiffOn.comp hqarg
      (Set.mapsTo_univ _ _)
  have hA_cd : ContDiffOn ℝ (1 : ℕ∞) (fun q ↦ DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q)) U :=
    contDiffOn_const.clm_comp
      ((hPhibF_cd.add (contDiffOn_snd.smul contDiffOn_const)).clm_comp contDiffOn_const)
  have hB_cd : ContDiffOn ℝ (1 : ℕ∞) (fun q ↦ DnuFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q)) U :=
    contDiffOn_const.clm_comp (hPhibF_cd.clm_comp contDiffOn_const)
  have hInv_cd : ContDiffOn ℝ (1 : ℕ∞)
      (fun q ↦ (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q)).inverse) U := by
    rw [hU_open.contDiffOn_iff]
    intro q hq
    have hg : ContDiffAt ℝ 1 ContinuousLinearMap.inverse
        (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (q, Ψ q)) :=
      (hInv_on q hq).contDiffAt_map_inverse
    exact hg.comp q ((hA_cd q hq).contDiffAt (hU_open.mem_nhds hq))
  refine ⟨U, hU_open, hU_mem, hU_cdΨ, (hInv_cd.neg).clm_comp hB_cd, hFc_on, hZero_on,
    fun q hq ↦ ?_⟩
  rcases q with ⟨⟨ν, ω⟩, γ⟩
  have hdiffΨ : DifferentiableAt ℝ (fun ν' ↦ Ψ ((ν', ω), γ)) ν := by
    have hq_cd : ContDiffAt ℝ 1 Ψ ((ν, ω), γ) := (hU_cdΨ _ hq).contDiffAt (hU_open.mem_nhds hq)
    exact (hq_cd.comp ν ((contDiff_id.prodMk contDiff_const).prodMk
      contDiff_const).contDiffAt).differentiableAt one_ne_zero
  let T := fderiv ℝ (fun ν' ↦ Ψ ((ν', ω), γ)) ν
  let L₀ : ZcSpace (s := 2) κ m c →L[ℝ] (ZcSpace (s := 2) κ m c × ℝ) × ℝ :=
    ((ContinuousLinearMap.id ℝ (ZcSpace (s := 2) κ m c)).prod 0).prod 0
  have hL₀ : HasFDerivAt (fun ν' : ZcSpace (s := 2) κ m c ↦ ((ν', ω), γ)) L₀ ν :=
    ((hasFDerivAt_id ν).prodMk (hasFDerivAt_const ω ν)).prodMk (hasFDerivAt_const γ ν)
  have hFc_diff : DifferentiableAt ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc)
      (((ν, ω), γ), Ψ ((ν, ω), γ)) :=
    (contDiff_FcInftyLC hV₁ hV₂ hκ hm hhet hc).differentiable one_ne_zero _
  have hcomp_deriv := hFc_diff.hasFDerivAt.comp ν (hL₀.prodMk hdiffΨ.hasFDerivAt)
  have h_id_eq :
      fderiv ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc) (((ν, ω), γ), Ψ ((ν, ω), γ)) ∘L
          (L₀.prod T) =
        DnuFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), Ψ ((ν, ω), γ)) +
          (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), Ψ ((ν, ω), γ))).comp T := by
    have harg_nu : HasFDerivAt
        (fun ν' : ZcSpace (s := 2) κ m c ↦ (((ν', ω), γ), Ψ ((ν, ω), γ)))
        (L₀.prod (0 : ZcSpace (s := 2) κ m c →L[ℝ] XcInfty κ m c)) ν :=
      hL₀.prodMk (hasFDerivAt_const (Ψ ((ν, ω), γ)) ν)
    have hcomp_nu := hFc_diff.hasFDerivAt.comp ν harg_nu
    have hcomp_nu' : HasFDerivAt
        (fun ν' ↦ FcInftyLC V₁ V₂ κ m c hκ hm hhet hc (((ν', ω), γ), Ψ ((ν, ω), γ)))
        (fderiv ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc) (((ν, ω), γ), Ψ ((ν, ω), γ)) ∘L
          (L₀.prod (0 : ZcSpace (s := 2) κ m c →L[ℝ] XcInfty κ m c))) ν := hcomp_nu
    have hnu_eq := hcomp_nu'.unique
      (hasFDerivAt_FcInftyLC_fst_nu hV₁ hV₂ hκ hm hhet hc ν ω γ (Ψ ((ν, ω), γ)))
    have hpsi_eq : fderiv ℝ (FcInftyLC V₁ V₂ κ m c hκ hm hhet hc)
          (((ν, ω), γ), Ψ ((ν, ω), γ)) ∘L
          ContinuousLinearMap.inr ℝ ((ZcSpace (s := 2) κ m c × ℝ) × ℝ) (XcInfty κ m c) =
        DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), Ψ ((ν, ω), γ)) :=
      (hFc_diff.hasFDerivAt.comp (Ψ ((ν, ω), γ))
        (hasFDerivAt_prodMk_right ((ν, ω), γ) (Ψ ((ν, ω), γ)))).unique
        (hasFDerivAt_FcInftyLC_snd hV₁ hV₂ hκ hm hhet hc ((ν, ω), γ) (Ψ ((ν, ω), γ)))
    ext ζ : 1
    have hsplit : (L₀ ζ, T ζ) = (L₀ ζ, (0 : XcInfty κ m c)) + ((0 : _), T ζ) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply]
    rw [hsplit, map_add]
    exact congrArg₂ (· + ·)
      (congrArg (fun f : ZcSpace (s := 2) κ m c →L[ℝ] YcInfty κ m c ↦ f ζ) hnu_eq)
      (congrArg (fun f : XcInfty κ m c →L[ℝ] YcInfty κ m c ↦ f (T ζ)) hpsi_eq)
  have hzero_loc : (fun ν' ↦ FcInftyLC V₁ V₂ κ m c hκ hm hhet hc
      (((ν', ω), γ), Ψ ((ν', ω), γ))) =ᶠ[𝓝 ν] fun _ ↦ 0 := by
    have hcont_ν : ContinuousAt (fun ν' : ZcSpace (s := 2) κ m c ↦ ((ν', ω), γ)) ν :=
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
    filter_upwards [hcont_ν.preimage_mem_nhds (hU_open.mem_nhds hq)] with ν' hν'
    exact hFc_on _ hν'
  have hder_zero : DnuFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), Ψ ((ν, ω), γ)) +
      (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), Ψ ((ν, ω), γ))).comp T = 0 := by
    rw [← h_id_eq]
    exact ((hasFDerivAt_const (0 : YcInfty κ m c) ν).congr_of_eventuallyEq hzero_loc).unique
      hcomp_deriv |>.symm
  have hcomp_inv := congrArg
    (fun S : ZcSpace (s := 2) κ m c →L[ℝ] YcInfty κ m c ↦
      (DpsiFcInftyLC V₁ V₂ hκ hm hhet hc (((ν, ω), γ), Ψ ((ν, ω), γ))).inverse.comp S)
    (eq_neg_of_add_eq_zero_right hder_zero)
  rwa [← ContinuousLinearMap.comp_assoc, (hInv_on ((ν, ω), γ) hq).inverse_comp_self,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_neg] at hcomp_inv

theorem fderiv_PsibLC_fst_at_crit (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
      ((ν', criticalFreq κ m c), 0)) 0 = 0 := by
  obtain ⟨U, _, hU_mem, _, _, _, _, hfd⟩ :=
    exists_open_nhd_PsibLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  rw [hfd _ hU_mem]
  have hB0 : DnuFcInftyLC V₁ V₂ hκ hm hhet hc
      (((0, criticalFreq κ m c), 0),
        PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, criticalFreq κ m c), 0)) = 0 := by
    ext ζ : 1
    simp only [DnuFcInftyLC, PsibLC_crit, Submodule.coe_zero, add_zero,
      PhibFDerivFst_zero_eq_linL hV₁ hV₂ hV₁'' hV₂'', ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply]
    obtain ⟨a₁, a₂, hζ⟩ := Submodule.mem_span_pair.1 (by simpa [ZcSpace_def] using ζ.2)
    have hLζ : linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ζ.1 = 0 := by
      rw [← hζ, map_add, map_smul, map_smul, linL_nub1, linL_nub2, smul_zero, smul_zero, add_zero]
    rw [hLζ, map_zero]
  simp [DnuPsibLC, hB0]

/-- Finite-dimensional bifurcation equation
`F_c^0(a, (ω, γ)) = Π_c Φ_c(a ν₁^c + Ψ_c(a ν₁^c, ω, γ), ω) - γ a ν₂^c` in `ZcSpace (s := 0) κ m c`.
-/
def Fc0LC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ℝ × (ℝ × ℝ) → ZcSpace (s := 0) κ m c :=
  fun q ↦
    projZcLC κ m c (Phib V₁ V₂ m c
      (q.1 • nub1 κ m c +
        (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
          ((q.1 • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, q.2.1), q.2.2)).1)
      q.2.1) - (q.2.2 * q.1) • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩

theorem Fc0LC_def (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc = fun q ↦
      projZcLC κ m c (Phib V₁ V₂ m c
        (q.1 • nub1 κ m c +
          (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            ((q.1 • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, q.2.1), q.2.2)).1)
        q.2.1) - (q.2.2 * q.1) • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ := by rfl

theorem Fc0LC_apply (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (a ω γ : ℝ) :
    Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, (ω, γ)) =
      projZcLC κ m c (Phib V₁ V₂ m c
        (a • nub1 κ m c +
          (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            ((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, ω), γ)).1)
        ω) - (γ * a) • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ := by rfl

/-- Integrated finite-dimensional map
`H_c(a, (ω, γ)) = ∫_0^1 D_a F_c^0(a α, (ω, γ)) dα` into `ZcSpace (s := 0) κ m c`. -/
def HcLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ℝ × (ℝ × ℝ) → ZcSpace (s := 0) κ m c :=
  fun q ↦ ∫ α in (0 : ℝ)..1,
    projZcLC κ m c (PhibFDerivFst V₁ V₂ m c
      ((q.1 * α) • nub1 κ m c +
        (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
          (((q.1 * α) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, q.2.1), q.2.2)).1)
      q.2.1
      (nub1 κ m c +
        (fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            ((ν', q.2.1), q.2.2))
          ((q.1 * α) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩)
          ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1)) -
      q.2.2 • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩

theorem HcLC_def (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc = fun q ↦ ∫ α in (0 : ℝ)..1,
      projZcLC κ m c (PhibFDerivFst V₁ V₂ m c
        ((q.1 * α) • nub1 κ m c +
          (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            (((q.1 * α) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, q.2.1), q.2.2)).1)
        q.2.1
        (nub1 κ m c +
          (fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
              ((ν', q.2.1), q.2.2))
            ((q.1 * α) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩)
            ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1)) -
        q.2.2 • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ := by rfl

theorem HcLC_crit (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (0, (criticalFreq κ m c, 0)) = 0 := by
  rw [HcLC_def]
  have hzero (α : ℝ) : projZcLC κ m c (PhibFDerivFst V₁ V₂ m c
      ((0 * α) • nub1 κ m c +
        (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
          (((0 * α) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, criticalFreq κ m c), 0)).1)
      (criticalFreq κ m c)
      (nub1 κ m c +
        (fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            ((ν', criticalFreq κ m c), 0))
          ((0 * α) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩)
          ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1)) -
      (0 : ℝ) • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ = 0 := by
    rw [zero_mul, zero_smul, zero_smul, PsibLC_crit, Submodule.coe_zero, add_zero,
      fderiv_PsibLC_fst_at_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc,
      zero_apply, Submodule.coe_zero, add_zero,
      PhibFDerivFst_zero_eq_linL hV₁ hV₂ hV₁'' hV₂'', linL_nub1, map_zero, zero_smul, sub_zero]
  dsimp only
  simp_rw [hzero, intervalIntegral.integral_zero]

private def HcLCIntegrand (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (a : ℝ) (p : ℝ × ℝ) : ZcSpace (s := 0) κ m c :=
  projZcLC κ m c
    (PhibFDerivFst V₁ V₂ m c
      (a • nub1 κ m c +
        (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
          ((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1), p.2)).1)
      p.1
      (nub1 κ m c +
        (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
          ((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1), p.2)
          ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1)) -
    p.2 • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩

private theorem contDiffOn_HcLCIntegrand_gen (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ}
    (Ψf : (ZcSpace (s := 2) κ m c × ℝ) × ℝ → XcInfty κ m c)
    (Dnuf : (ZcSpace (s := 2) κ m c × ℝ) × ℝ → ZcSpace (s := 2) κ m c →L[ℝ] XcInfty κ m c)
    {U : Set ((ZcSpace (s := 2) κ m c × ℝ) × ℝ)} {S : Set ((ℝ × (ℝ × ℝ)) × ℝ)}
    (hΨ : ContDiffOn ℝ (1 : ℕ∞) Ψf U) (hDnu : ContDiffOn ℝ (1 : ℕ∞) Dnuf U)
    (hmaps : Set.MapsTo (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      (((p.1.1 * p.2) • (⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ : ZcSpace (s := 2) κ m c),
        p.1.2.1), p.1.2.2)) S U) :
    ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      projZcLC κ m c (PhibFDerivFst V₁ V₂ m c ((p.1.1 * p.2) • nub1 κ m c +
        (Ψf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1), p.1.2.2)).1)
        p.1.2.1
        (nub1 κ m c + (Dnuf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1),
          p.1.2.2) ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1)) -
        p.1.2.2 • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩) S := by
  have hμ : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      (((p.1.1 * p.2) • (⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ : ZcSpace (s := 2) κ m c),
        p.1.2.1), p.1.2.2)) S :=
    ((((contDiff_fst.comp contDiff_fst).mul contDiff_snd).smul contDiff_const).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)) |>.contDiffOn
  have hΨ_comp : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      Ψf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1), p.1.2.2)) S :=
    hΨ.comp hμ hmaps
  have hDnu_comp : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      Dnuf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1), p.1.2.2)) S :=
    hDnu.comp hμ hmaps
  have hbase : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      ((p.1.1 * p.2) • nub1 κ m c +
        (Ψf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1), p.1.2.2)).1,
        p.1.2.1)) S :=
    (((((contDiff_fst.comp contDiff_fst).mul contDiff_snd).smul contDiff_const).contDiffOn.add
      ((XcInfty κ m c).subtypeL.contDiff.contDiffOn.comp hΨ_comp (Set.mapsTo_univ _ _))).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn)
  have hPhibF : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      PhibFDerivFst V₁ V₂ m c ((p.1.1 * p.2) • nub1 κ m c +
        (Ψf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1), p.1.2.2)).1)
        p.1.2.1) S :=
    (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).contDiffOn.comp hbase
      (Set.mapsTo_univ _ _)
  have hvec : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      nub1 κ m c + (Dnuf (((p.1.1 * p.2) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.1.2.1),
        p.1.2.2) ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1) S :=
    contDiffOn_const.add ((XcInfty κ m c).subtypeL.contDiff.contDiffOn.comp
      (hDnu_comp.clm_apply contDiffOn_const) (Set.mapsTo_univ _ _))
  have hterm1 :=
    (projZcLC κ m c).contDiff.contDiffOn.comp (hPhibF.clm_apply hvec) (Set.mapsTo_univ _ _)
  have hterm2 : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      p.1.2.2 • (⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ : ZcSpace (s := 0) κ m c)) S :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).smul contDiff_const |>.contDiffOn
  exact hterm1.sub hterm2

private theorem contDiffOn_HcLC_on_ball (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {U : Set ((ZcSpace (s := 2) κ m c × ℝ) × ℝ)}
    (hU_cdΨ : ContDiffOn ℝ (1 : ℕ∞) (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) U)
    (hU_cdDnu : ContDiffOn ℝ (1 : ℕ∞) (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) U)
    (hfd_on : ∀ q ∈ U, fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
      ((ν', q.1.2), q.2)) q.1.1 = DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q)
    {a₀ δ₀ : ℝ}
    (hmap_U : ∀ a ω γ : ℝ, |a| < a₀ → |ω - criticalFreq κ m c| < δ₀ → |γ| < δ₀ →
      ((a • (⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ : ZcSpace (s := 2) κ m c), ω), γ) ∈ U) :
    let V : Set (ℝ × (ℝ × ℝ)) :=
      Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)
    ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (p.1.1 * p.2) p.1.2)
      (V ×ˢ Set.uIcc 0 1) ∧
    (∀ q ∈ V, HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q =
      ∫ α in (0 : ℝ)..1,
        HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (q.1 * α) q.2) ∧
    ContDiffOn ℝ (1 : ℕ∞) (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) V := by
  let V : Set (ℝ × (ℝ × ℝ)) :=
    Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)
  have hV_open : IsOpen V := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hV_maps : Set.MapsTo (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      (((p.1.1 * p.2) • (⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ : ZcSpace (s := 2) κ m c),
        p.1.2.1), p.1.2.2)) (V ×ˢ Set.uIcc 0 1) U := by
    rintro ⟨⟨a, ⟨ω, γ⟩⟩, α⟩ ⟨⟨ha, hω, hγ⟩, hα⟩
    rw [Set.uIcc_of_le zero_le_one] at hα
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha hγ
    rw [Metric.mem_ball, Real.dist_eq] at hω
    refine hmap_U (a * α) ω γ ?_ hω hγ
    rw [abs_mul, abs_of_nonneg hα.1]
    exact (mul_le_of_le_one_right (abs_nonneg a) hα.2).trans_lt ha
  have hInt_cd : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (p.1.1 * p.2) p.1.2)
      (V ×ˢ Set.uIcc 0 1) := by
    have hInt_cd' := contDiffOn_HcLCIntegrand_gen V₁ V₂ hV₁ hV₂
      (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)
      (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) hU_cdΨ hU_cdDnu hV_maps
    dsimp only [HcLCIntegrand]
    convert hInt_cd'
  have hEq_on_V : ∀ q ∈ V, HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q =
      ∫ α in (0 : ℝ)..1,
        HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (q.1 * α) q.2 := by
    intro q hq; rw [HcLC_def]
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    have hqαU := hV_maps (Set.mk_mem_prod hq hα)
    simp only [HcLCIntegrand]; rw [hfd_on _ hqαU]
  exact ⟨hInt_cd, hEq_on_V, (hInt_cd.parametric_intervalIntegral hV_open).congr hEq_on_V⟩

private theorem fc0LC_eq_smul_of_mem (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|)
    {U : Set ((ZcSpace (s := 2) κ m c × ℝ) × ℝ)} (hU_open : IsOpen U)
    (hU_cdΨ : ContDiffOn ℝ (1 : ℕ∞) (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) U)
    (hZero_on : ∀ q ∈ U, q.1.1 = 0 → PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q = 0)
    (hfd_on : ∀ q ∈ U, fderiv ℝ (fun ν' ↦ PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
      ((ν', q.1.2), q.2)) q.1.1 = DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q)
    {a₀ δ₀ : ℝ}
    (hmap_U : ∀ a ω γ : ℝ, |a| < a₀ → |ω - criticalFreq κ m c| < δ₀ → |γ| < δ₀ →
      ((a • (⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ : ZcSpace (s := 2) κ m c), ω), γ) ∈ U)
    (hInt_cd : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (p.1.1 * p.2) p.1.2)
      ((Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)) ×ˢ
        Set.uIcc 0 1))
    (hEq_on_V : ∀ q ∈ Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀),
      HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q =
        ∫ α in (0 : ℝ)..1,
          HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (q.1 * α) q.2)
    {a ω γ : ℝ}
    (hq : (a, (ω, γ)) ∈
      Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)) :
    Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, (ω, γ)) =
      a • HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, (ω, γ)) := by
  have hq' := hq; rcases hq with ⟨ha, hω, hγ⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha hγ
  rw [Metric.mem_ball, Real.dist_eq] at hω
  let ν₁Z : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let Ψ := PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun α : ℝ ↦ Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a * α, (ω, γ)))
        (a • HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a * t) (ω, γ)) t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hqt : (((a * t) • ν₁Z, ω), γ) ∈ U := hmap_U (a * t) ω γ
      (by rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_right (abs_nonneg a) ht.2).trans_lt ha)
      hω hγ
    have hdiff_ν : HasFDerivAt (fun ν' ↦ Ψ ((ν', ω), γ))
        (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (((a * t) • ν₁Z, ω), γ))
        ((a * t) • ν₁Z) := by
      rw [← hfd_on _ hqt]
      have harg_cd : ContDiffAt ℝ (1 : ℕ∞)
          (fun ν' : ZcSpace (s := 2) κ m c ↦ ((ν', ω), γ)) ((a * t) • ν₁Z) :=
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt
      exact (((hU_cdΨ _ hqt).contDiffAt (hU_open.mem_nhds hqt)).comp ((a * t) • ν₁Z) harg_cd
        ).differentiableAt one_ne_zero |>.hasFDerivAt
    have hΨ_coe : HasFDerivAt (fun ν' ↦ (Ψ ((ν', ω), γ) : SobolevPair 2))
        ((XcInfty κ m c).subtypeL.comp
          (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (((a * t) • ν₁Z, ω), γ)))
        ((a * t) • ν₁Z) :=
      (XcInfty κ m c).subtypeL.hasFDerivAt.comp ((a * t) • ν₁Z) hdiff_ν
    have hμ_t := ((hasFDerivAt_id (a * t)).smul_const ν₁Z).comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).const_mul a :
        HasDerivAt (fun α : ℝ ↦ a * α) a t)
    have harg_f : HasFDerivAt (fun ν' : ZcSpace (s := 2) κ m c ↦ ν'.1 + (Ψ ((ν', ω), γ)).1)
        ((ZcSpace (s := 2) κ m c).subtypeL + (XcInfty κ m c).subtypeL.comp
          (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (((a * t) • ν₁Z, ω), γ)))
        ((a * t) • ν₁Z) :=
      (ZcSpace (s := 2) κ m c).subtypeL.hasFDerivAt.add hΨ_coe
    have harg_t := harg_f.comp_hasDerivAt t hμ_t
    have hPhib_t := (hasFDerivAt_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c _ ω
      ).comp_hasDerivAt t harg_t
    have hgam_t := ((hasFDerivAt_id (γ * (a * t))).smul_const
        (⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ : ZcSpace (s := 0) κ m c)).comp_hasDerivAt t
      (by simpa [mul_assoc] using (hasDerivAt_id t).const_mul (γ * a) :
        HasDerivAt (fun α : ℝ ↦ γ * (a * α)) (γ * a) t)
    refine (((projZcLC κ m c).hasFDerivAt.comp_hasDerivAt t hPhib_t).sub hgam_t).congr_deriv ?_
    have h1 : ((ZcSpace (s := 2) κ m c).subtypeL + (XcInfty κ m c).subtypeL.comp
        (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (((a * t) • ν₁Z, ω), γ)))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight ν₁Z) a) =
        a • (nub1 κ m c + (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
          (((a * t) • ν₁Z, ω), γ) ν₁Z).1) := by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, add_apply,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        map_smul, smul_add]
      dsimp only [ν₁Z]
    have h2 : ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ : ZcSpace (s := 0) κ m c)) (γ * a) =
        a • (γ • (⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ : ZcSpace (s := 0) κ m c)) := by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_smul, mul_comm γ a]
    rw [h1, h2, map_smul, map_smul, ← smul_sub]
    dsimp only [HcLCIntegrand, Ψ, Function.comp_apply, id_eq, ν₁Z]
    rfl
  have hg_cont : ContinuousOn (fun α : ℝ ↦
      a • HcLCIntegrand V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a * α) (ω, γ))
      (Set.uIcc 0 1) := by
    have hg_cont' := (hInt_cd.continuousOn.comp ((continuous_const (y := (a, (ω, γ)))).prodMk
      continuous_id).continuousOn fun α hα ↦ Set.mk_mem_prod hq' hα).const_smul a
    convert hg_cont'
    rfl
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable
  have h0 : Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (0, (ω, γ)) = 0 := by
    have h0U : (((0 : ZcSpace (s := 2) κ m c), ω), γ) ∈ U := by
      simpa using hmap_U 0 ω γ (by simpa using (abs_nonneg a).trans_lt ha) hω hγ
    simp only [Fc0LC_apply, zero_smul, hZero_on _ h0U rfl, Submodule.coe_zero, add_zero,
      Phib_zero hV₁' hV₂' m c ω, map_zero, mul_zero, sub_zero]
  rw [intervalIntegral.integral_smul, mul_one, mul_zero, h0, sub_zero] at hint
  rw [hEq_on_V _ hq', hint]

private theorem exists_open_box_HcLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ∃ a₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < δ₀ ∧
      let V : Set (ℝ × (ℝ × ℝ)) :=
        Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)
      IsOpen V ∧ (0, (criticalFreq κ m c, 0)) ∈ V ∧
      ContDiffOn ℝ (1 : ℕ∞) (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) V ∧
      (∀ q ∈ V, Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q =
        q.1 • HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q) ∧
      (∀ ω γ, ω ∈ Metric.ball (criticalFreq κ m c) δ₀ → γ ∈ Metric.ball 0 δ₀ →
        HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (0, (ω, γ)) =
          projZcLC κ m c (linL 0 2 (by norm_num) κ m c ω
            (nub1 κ m c + (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, ω), γ)
              ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩).1)) -
            γ • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩) ∧
      ContDiffOn ℝ (1 : ℕ∞) (fun ω ↦ DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
        ((0, ω), 0)) (Metric.ball (criticalFreq κ m c) δ₀) ∧
      DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, criticalFreq κ m c), 0) = 0 ∧
      (∀ a ω γ, (a, (ω, γ)) ∈ V →
        FcInftyLC V₁ V₂ κ m c hκ hm hhet hc
          (((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, ω), γ),
            PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
              ((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, ω), γ)) = 0) := by
  obtain ⟨U, hU_open, hU_mem, hU_cdΨ, hU_cdDnu, hFc_on, hZero_on, hfd_on⟩ :=
    exists_open_nhd_PsibLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.isOpen_iff.1 hU_open _ hU_mem
  let ν₁Z : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let C_ν : ℝ := max 1 ‖ν₁Z‖
  have hCν_pos : 0 < C_ν := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a₀ : ℝ := δ₀ / C_ν
  have ha₀_pos : 0 < a₀ := div_pos hδ₀_pos hCν_pos
  let V : Set (ℝ × (ℝ × ℝ)) :=
    Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)
  have hV_open : IsOpen V := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hV_mem : (0, (criticalFreq κ m c, 0)) ∈ V := by simp [V, ha₀_pos, hδ₀_pos]
  have hmap_U : ∀ a ω γ : ℝ, |a| < a₀ → |ω - criticalFreq κ m c| < δ₀ → |γ| < δ₀ →
      ((a • (⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ : ZcSpace (s := 2) κ m c), ω), γ) ∈ U := by
    intro a ω γ ha hω hγ; apply hball_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨⟨?_, by simpa [Real.dist_eq] using hω⟩, by simpa [Real.dist_eq] using hγ⟩
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc |a| * ‖ν₁Z‖ ≤ |a| * C_ν := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg a)
      _ < a₀ * C_ν := mul_lt_mul_of_pos_right ha hCν_pos
      _ = δ₀ := div_mul_cancel₀ δ₀ hCν_pos.ne'
  obtain ⟨hInt_cd, hEq_on_V, hHc_cd⟩ := contDiffOn_HcLC_on_ball V₁ V₂ hV₁ hV₂ hV₁'' hV₂''
    hκ hm hhet hc hU_cdΨ hU_cdDnu hfd_on hmap_U
  refine ⟨a₀, δ₀, ha₀_pos, hδ₀_pos, hV_open, hV_mem, hHc_cd, fun ⟨a, ⟨ω, γ⟩⟩ hq ↦
    fc0LC_eq_smul_of_mem V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc hU_open hU_cdΨ
      hZero_on hfd_on hmap_U hInt_cd hEq_on_V hq,
    fun ω γ hω hγ ↦ ?_, ?_, ?_, fun a ω γ hq ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hγ
    rw [Metric.mem_ball, Real.dist_eq] at hω
    have h0V : (0, (ω, γ)) ∈ V := ⟨by simp [Metric.mem_ball, ha₀_pos],
      by simpa [Metric.mem_ball, Real.dist_eq] using hω,
      by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hγ⟩
    have hΨ0 : PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, ω), γ) = 0 :=
      hZero_on _ (by simpa using hmap_U 0 ω γ (by simpa) hω hγ) rfl
    rw [hEq_on_V _ h0V]
    simp only [HcLCIntegrand, zero_mul, zero_smul, hΨ0, Submodule.coe_zero, add_zero,
      PhibFDerivFst_zero_eq_linL hV₁ hV₂ hV₁'' hV₂'', intervalIntegral.integral_const,
      sub_zero, one_smul]
  · refine hU_cdDnu.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn ?_
    intro ω hω; rw [Metric.mem_ball, Real.dist_eq] at hω
    simpa using hmap_U 0 ω 0 (by simpa) hω (by simpa)
  · rw [← hfd_on _ hU_mem]
    exact fderiv_PsibLC_fst_at_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  · rcases hq with ⟨ha, hω, hγ⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha hγ
    rw [Metric.mem_ball, Real.dist_eq] at hω
    exact hFc_on _ (hmap_U a ω γ ha hω hγ)

theorem contDiffOn_HcLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ∃ a₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < δ₀ ∧
      ContDiffOn ℝ (1 : ℕ∞) (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)
        (Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀)) := by
  obtain ⟨a₀, δ₀, ha₀, hδ₀, _, _, hcd, _, _, _, _, _⟩ :=
    exists_open_box_HcLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  exact ⟨a₀, δ₀, ha₀, hδ₀, hcd⟩

theorem contDiffAt_HcLC_crit (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiffAt ℝ 1 (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) (0, (criticalFreq κ m c, 0)) := by
  obtain ⟨a₀, δ₀, ha₀, hδ₀, hcd⟩ :=
    contDiffOn_HcLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hnhds : Metric.ball 0 a₀ ×ˢ
      (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀) ∈
      𝓝 ((0 : ℝ), (criticalFreq κ m c, (0 : ℝ))) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds _ ha₀)
      (Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ₀) (Metric.ball_mem_nhds _ hδ₀))
  exact hcd.contDiffAt hnhds

theorem fderiv_HcLC_inr_at_crit (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (ω' γ' : ℝ) :
    (fderiv ℝ (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) (0, (criticalFreq κ m c, 0)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (ω', γ') =
      (ω' * inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
        (nub1 κ m c)) • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩ -
        γ' • ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩ := by
  obtain ⟨_, δ₀, _, hδ₀, _, _, _, _, hp_eq, hD_cd, hD0, _⟩ :=
    exists_open_box_HcLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let H := HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  let ν₁Z : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let ν₁Z0 : ZcSpace (s := 0) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let ν₂Z0 : ZcSpace (s := 0) κ m c := ⟨nub2 κ m c, nub2_mem_ZcSpace κ m c⟩
  have hH_diff : DifferentiableAt ℝ H (0, (criticalFreq κ m c, 0)) :=
    (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc).differentiableAt
      one_ne_zero
  let p_fn : ℝ × ℝ → ZcSpace (s := 0) κ m c := fun p ↦ H (0, p)
  have hp_fderiv : fderiv ℝ p_fn (criticalFreq κ m c, 0) =
      fderiv ℝ H (0, (criticalFreq κ m c, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) :=
    (hH_diff.hasFDerivAt.comp (criticalFreq κ m c, 0)
      (hasFDerivAt_prodMk_right (0 : ℝ) (criticalFreq κ m c, (0 : ℝ)))).fderiv
  have hderiv_ω : HasDerivAt (fun ω ↦ p_fn (ω, 0))
      (inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
        (nub1 κ m c) • ν₁Z0) (criticalFreq κ m c) := by
    let v : ℝ → SobolevPair 2 := fun ω ↦ nub1 κ m c +
      (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, ω), 0) ν₁Z).1
    have hv_crit : v (criticalFreq κ m c) = nub1 κ m c := by simp [v, hD0]
    have hv_diff : DifferentiableAt ℝ v (criticalFreq κ m c) := by
      have hD_cdAt : ContDiffAt ℝ 1
          (fun ω ↦ DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc ((0, ω), 0))
          (criticalFreq κ m c) :=
        (hD_cd _ (Metric.mem_ball_self hδ₀)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
      exact (differentiableAt_const _).add ((XcInfty κ m c).subtypeL.differentiableAt.comp _
        ((hD_cdAt.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)))
    have hproj_deriv := (projZcLC κ m c).hasFDerivAt.comp_hasDerivAt (criticalFreq κ m c)
      ((hasDerivAt_linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)).clm_apply
        hv_diff.hasDerivAt)
    have hev_eq : (fun ω ↦ projZcLC κ m c (linL 0 2 (by norm_num) κ m c ω (v ω))) =ᶠ[𝓝
        (criticalFreq κ m c)] (fun ω ↦ p_fn (ω, 0)) := by
      filter_upwards [Metric.ball_mem_nhds (criticalFreq κ m c) hδ₀] with ω hω
      simpa [v] using (hp_eq ω 0 hω (Metric.mem_ball_self hδ₀)).symm
    refine (hproj_deriv.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
    ext1
    have hpi0 : projPi κ m c (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)
        (deriv v (criticalFreq κ m c))) = 0 := projPi_linL_eq_zero κ m c _
    simp only [map_add, Submodule.coe_add, coe_projZcLC_apply, hv_crit, hpi0, add_zero,
      projPi_apply, inner_linLPrime_nub1_nub2_eq_zero_direct, zero_smul, SetLike.val_smul, ν₁Z0]
  have hderiv_γ : HasDerivAt (fun γ ↦ p_fn (criticalFreq κ m c, γ)) (-ν₂Z0) 0 := by
    have hev_eq : (fun γ ↦ -(γ • ν₂Z0)) =ᶠ[𝓝 0] (fun γ ↦ p_fn (criticalFreq κ m c, γ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀] with γ hγ
      dsimp only [p_fn, H]
      rw [hp_eq (criticalFreq κ m c) γ (Metric.mem_ball_self hδ₀) hγ]
      have hpi0 : projZcLC κ m c (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)
          (nub1 κ m c + (DnuPsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            ((0, criticalFreq κ m c), γ) ν₁Z).1)) = 0 := by
        ext1; exact projPi_linL_eq_zero κ m c _
      rw [hpi0, zero_sub]
    refine (((hasFDerivAt_id (0 : ℝ)).smul_const ν₂Z0).neg.hasDerivAt.congr_deriv (by simp)
      ).congr_of_eventuallyEq hev_eq.symm
  have hp_diff : DifferentiableAt ℝ p_fn (criticalFreq κ m c, 0) :=
    hH_diff.comp _
      ((hasFDerivAt_prodMk_right (0 : ℝ) (criticalFreq κ m c, (0 : ℝ))).differentiableAt)
  have h10 : fderiv ℝ p_fn (criticalFreq κ m c, 0) (1, 0) =
      inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
        (nub1 κ m c) • ν₁Z0 := by
    have hcmp := hp_diff.hasFDerivAt.comp_hasDerivAt (criticalFreq κ m c)
      ((hasDerivAt_id (criticalFreq κ m c)).prodMk
        (hasDerivAt_const (criticalFreq κ m c) (0 : ℝ)))
    have hcmp' : HasDerivAt (fun ω ↦ p_fn (ω, 0))
        (fderiv ℝ p_fn (criticalFreq κ m c, 0) (1, 0)) (criticalFreq κ m c) := hcmp
    exact hcmp'.unique hderiv_ω
  have h01 : fderiv ℝ p_fn (criticalFreq κ m c, 0) (0, 1) = -ν₂Z0 := by
    have hcmp := hp_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (criticalFreq κ m c)).prodMk (hasDerivAt_id (0 : ℝ)))
    have hcmp' : HasDerivAt (fun γ ↦ p_fn (criticalFreq κ m c, γ))
        (fderiv ℝ p_fn (criticalFreq κ m c, 0) (0, 1)) 0 := hcmp
    exact hcmp'.unique hderiv_γ
  rw [← hp_fderiv, show (ω', γ') = ω' • (1, 0) + γ' • (0, 1) by simp, map_add, map_smul,
    map_smul, h10, h01, smul_smul, smul_neg, sub_eq_add_neg, mul_comm]

theorem isInvertible_fderiv_HcLC_inr (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    (fderiv ℝ (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) (0, (criticalFreq κ m c, 0)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  let L := fderiv ℝ (HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)
    (0, (criticalFreq κ m c, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let α : ℝ := inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
    (nub1 κ m c)
  have hα_ne : α ≠ 0 := (inner_linLPrime_nub1_self_lt_zero hκ hm hhet hc).ne
  obtain ⟨_, h11, h22, _, _, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by rw [real_inner_comm]; exact h12
  let invCLM : ZcSpace (s := 0) κ m c →L[ℝ] ℝ × ℝ :=
    (((1 / α) • (innerSL ℝ (nub1 (s := 0) κ m c))).comp (ZcSpace (s := 0) κ m c).subtypeL).prod
      (-((innerSL ℝ (nub2 (s := 0) κ m c)).comp (ZcSpace (s := 0) κ m c).subtypeL))
  refine ⟨{
    toFun := L
    invFun := invCLM
    map_add' := L.map_add
    map_smul' := L.map_smul
    left_inv := fun ⟨ω', γ'⟩ ↦ by
      have hL := fderiv_HcLC_inr_at_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc ω' γ'
      have hα_ne' : inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
          (nub1 κ m c) ≠ 0 := hα_ne
      ext
      · simp only [invCLM, ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          innerSL_apply_apply, smul_eq_mul]
        rw [hL, Submodule.coe_sub, SetLike.val_smul, SetLike.val_smul, inner_sub_right,
          inner_smul_right, inner_smul_right, h11, h12]
        dsimp only [α]; field_simp [hα_ne']; ring
      · simp only [invCLM, ContinuousLinearMap.prod_apply, neg_apply,
          ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          innerSL_apply_apply]
        rw [hL, Submodule.coe_sub, SetLike.val_smul, SetLike.val_smul, inner_sub_right,
          inner_smul_right, inner_smul_right, h21, h22]
        ring
    right_inv := fun z ↦ by
      have hL := fderiv_HcLC_inr_at_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
        (invCLM z).1 (invCLM z).2
      have hα_ne' : inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
          (nub1 κ m c) ≠ 0 := hα_ne
      ext1; rw [hL]
      simp only [invCLM, ContinuousLinearMap.prod_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        innerSL_apply_apply, smul_eq_mul, Submodule.coe_sub, SetLike.val_smul]
      rw [show (1 / α * inner ℝ (nub1 (s := 0) κ m c) z.1 * α) =
          inner ℝ z.1 (nub1 (s := 0) κ m c) by
        rw [real_inner_comm]; dsimp only [α]; field_simp [hα_ne']]
      have hcomm : inner ℝ (nub2 (s := 0) κ m c) (z : SobolevPair 0) =
          inner ℝ (z : SobolevPair 0) (nub2 (s := 0) κ m c) := real_inner_comm _ _
      rw [neg_smul, sub_neg_eq_add, hcomm, ← projPi_apply, projPi_def]
      exact projPiCLM_eq_self_of_mem_ZcSpace le_rfl hκ hm hhet hc z.2
    continuous_toFun := L.continuous
    continuous_invFun := invCLM.continuous }, rfl⟩

/-- Frequency-dissipation branch `(Ω_c(a), Γ_c(a))` obtained from `HcLC (a, (ω, γ)) = 0`. -/
def branchLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) : ℝ → ℝ × ℝ :=
  ContDiffAt.implicitFunction
    (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc) one_ne_zero
    (isInvertible_fderiv_HcLC_inr V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc)

theorem branchLC_def (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc =
      ContDiffAt.implicitFunction
        (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc) one_ne_zero
        (isInvertible_fderiv_HcLC_inr V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc) := by rfl

/-- Frequency branch `Ω_c(a)` obtained from the augmented Lyapunov–Schmidt equation `H_c = 0`. -/
def Ω_cLC (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (a : ℝ) : ℝ :=
  (branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a).1

theorem Ω_cLC_def (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    Ω_cLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc =
      fun a ↦ (branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a).1 := by rfl

/-- Dissipation branch `Γ_c(a)` obtained from the augmented Lyapunov–Schmidt equation `H_c = 0`.
-/
def Γ_c (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (a : ℝ) : ℝ :=
  (branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a).2

theorem Γ_c_def (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    Γ_c V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc =
      fun a ↦ (branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a).2 := by rfl

theorem Γ_c_eq_zero_eventually (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ∃ a₁ > 0, ∀ a : ℝ, |a| ≤ a₁ →
      Γ_c V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a = 0 ∧
      0 < Ω_cLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a ∧
      Phib V₁ V₂ m c
        (a • nub1 κ m c +
          (PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            ((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩,
              Ω_cLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a), 0)).1)
        (Ω_cLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a) = 0 := by
  obtain ⟨a₀, δ₀, _, _, hV_open, hV_mem, _, hFc0_eq, _, _, _, hFcInfty_eq⟩ :=
    exists_open_box_HcLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let Ω := Ω_cLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let Γ := Γ_c V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let br := branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hbr_0 : br 0 = (criticalFreq κ m c, 0) :=
    (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
      ).implicitFunction_apply_self one_ne_zero _
  have hbr_cd : ContDiffAt ℝ 1 br 0 :=
    (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
      ).contDiffAt_implicitFunction one_ne_zero _
  have hbr_ev : ∀ᶠ a in 𝓝 0, HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, br a) =
      HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (0, (criticalFreq κ m c, 0)) :=
    (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
      ).eventually_apply_implicitFunction one_ne_zero _
  have hbr_tend : Tendsto (fun a ↦ (a, br a)) (𝓝 0) (𝓝 (0, (criticalFreq κ m c, 0))) := by
    simpa [hbr_0] using (continuousAt_id.prodMk hbr_cd.continuousAt).tendsto
  have hω_pos_tend : ∀ᶠ a in 𝓝 0, 0 < Ω a :=
    (continuous_fst.continuousAt.comp hbr_cd.continuousAt).eventually
      (isOpen_Ioi.mem_nhds (by
        dsimp only [Function.comp_apply]; rw [hbr_0]; exact criticalFreq_pos hκ hm hhet hc))
  have hall_ev : ∀ᶠ a in 𝓝 0, (a, br a) ∈
      Metric.ball 0 a₀ ×ˢ (Metric.ball (criticalFreq κ m c) δ₀ ×ˢ Metric.ball 0 δ₀) ∧
      HcLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, br a) = 0 ∧ 0 < Ω a := by
    refine (hbr_tend.eventually (hV_open.mem_nhds hV_mem)).and
      ((hbr_ev.mono fun a ha ↦ ?_).and hω_pos_tend)
    rwa [HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc] at ha
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 hall_ev
  refine ⟨r / 2, half_pos hr_pos, fun a ha ↦ ?_⟩
  have har : a ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  obtain ⟨haV, hHc_a, hΩ_pos⟩ := hr har
  let ψ := PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
    ((a • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, Ω a), Γ a)
  let φ : SobolevPair 2 := a • nub1 κ m c + ψ.1
  have hFcInfty_0 := hFcInfty_eq a (Ω a) (Γ a) haV
  have hFc0_0 : Fc0LC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, (Ω a, Γ a)) = 0 := by
    have hq := hFc0_eq (a, (Ω a, Γ a)) haV
    change _ = a • HcLC _ _ _ _ _ _ _ _ _ _ (a, br a) at hq
    rw [hq, hHc_a, smul_zero]
  have hcomb : Phib V₁ V₂ m c φ (Ω a) +
      Γ a • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ = 0 := by
    have hinf_coe : (Phib V₁ V₂ m c φ (Ω a) - projPi κ m c (Phib V₁ V₂ m c φ (Ω a))) +
        Γ a • pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ.1 = 0 := by
      have h0 := congrArg Subtype.val hFcInfty_0
      rw [coe_FcInftyLC_apply, ZeroMemClass.coe_zero] at h0
      simpa [φ, ψ] using h0
    have hfin_coe : projPi κ m c (Phib V₁ V₂ m c φ (Ω a)) -
        (Γ a * a) • nub2 (s := 0) κ m c = 0 := by
      have h0 := congrArg Subtype.val hFc0_0
      rw [Fc0LC_apply, Submodule.coe_sub, coe_projZcLC_apply, Submodule.coe_zero,
        SetLike.val_smul] at h0
      simpa [φ, ψ] using h0
    have hderiv_split : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ =
        -(a • nub2 (s := 0) κ m c) + pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ.1 := by
      simp only [φ, map_add, map_smul, pairDeriv_nub1, smul_neg]
    have hsum := congrArg₂ (· + ·) hinf_coe hfin_coe
    rw [add_zero] at hsum
    rw [hderiv_split, smul_add, smul_neg, smul_smul, ← hsum]
    abel
  have hΓ0 : Γ a = 0 := by
    rcases eq_or_ne a 0 with rfl | ha_ne
    · have h0 : Γ 0 = (br 0).2 := rfl; rw [h0, hbr_0]
    · obtain ⟨_, _, h22, _, _, _⟩ :=
        nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
      have hψ_orth : inner ℝ (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ.1) (nub2 κ m c) = 0 :=
        ((mem_YcInfty_iff κ m c _).1 (pairDeriv_mem_YcInfty κ m c ψ.2)).2.2
      have hd_ne : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ ≠ 0 := by
        intro h0
        have hin := congrArg (fun u ↦ inner ℝ u (nub2 (s := 0) κ m c)) h0
        simp only [φ, map_add, map_smul, pairDeriv_nub1, inner_add_left, inner_smul_left,
          inner_neg_left, conj_trivial, h22, hψ_orth, inner_zero_left, add_zero] at hin
        exact ha_ne (by linarith)
      exact gamma_eq_zero_of_dissipative_eq (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num))
        (m := m) (c := c) (ω := Ω a) hd_ne (by rwa [pairInclusion_refl])
  refine ⟨hΓ0, hΩ_pos, ?_⟩
  simpa [φ, ψ, Ω, Γ, hΓ0] using hcomb

end LyapunovCenterReduction

end Papers.arxiv_2412_17733
