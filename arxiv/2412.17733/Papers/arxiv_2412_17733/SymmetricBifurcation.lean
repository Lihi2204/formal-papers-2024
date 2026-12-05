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

public import Papers.arxiv_2412_17733.Symmetry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Bifurcation Proof of Theorem 1

This module formalizes under standard Lean axioms the one-dimensional symmetric Lyapunov–Schmidt
bifurcation proof of Theorem 1 (`thm_main_via_symmetry`, Section 5.2) of `arXiv:2412.17733v1`.

## Main declarations

* `Papers.arxiv_2412_17733.thm_main_via_symmetry`: Proof 3 of `thm: main` via 1D symmetric
  Lyapunov–Schmidt reduction on `XSym S`, giving smooth `S`-symmetric traveling-wave branches with
  uniform `H^r` regularity for every `r ≥ 0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace Interval NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Section 5.2 (part 2): Symmetric Lyapunov–Schmidt reduction (Proof 3 of `thm: main`) -/

section SymmetricBifurcation

private theorem op2_mem_XcInfty {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (S : DimerSymmetry V₁ V₂ m) {ψ : SobolevPair 2}
    (hψ : ψ ∈ XcInfty κ m c) : S.op2 ψ ∈ XcInfty κ m c := by
  rw [mem_XcInfty_iff] at hψ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [S.incl_op2, S.selfAdjoint]
    rcases op0_nub0_eq_pos_or_neg hV₁ hV₂ hV₁'' hV₂'' hκ S with h | h
    · rw [h]; exact hψ.1
    · rw [h, inner_neg_right, hψ.1, neg_zero]
  · rw [S.incl_op2, S.selfAdjoint, ← pairInclusion_nub1 (by norm_num : (0 : ℝ) ≤ 2),
      ← S.incl_op2]
    have hZ := op2_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (nub1_mem_ZcSpace κ m c)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 ((mem_ZcSpace_iff κ m c _).1 hZ)
    rw [← hab, map_add, map_smul, map_smul, pairInclusion_nub1, pairInclusion_nub2,
      inner_add_right, inner_smul_right, inner_smul_right, hψ.2.1, hψ.2.2]
    ring
  · rw [S.incl_op2, S.selfAdjoint, ← pairInclusion_nub2 (by norm_num : (0 : ℝ) ≤ 2),
      ← S.incl_op2]
    have hZ := op2_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (nub2_mem_ZcSpace κ m c)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 ((mem_ZcSpace_iff κ m c _).1 hZ)
    rw [← hab, map_add, map_smul, map_smul, pairInclusion_nub1, pairInclusion_nub2,
      inner_add_right, inner_smul_right, inner_smul_right, hψ.2.1, hψ.2.2]
    ring

private theorem projYcCompl_op0_eq_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (S : DimerSymmetry V₁ V₂ m) {η : SobolevPair 0}
    (hη0 : inner ℝ η nub0 = 0) (hF : projYcCompl hκ hm hhet hc η = 0) :
    projYcCompl hκ hm hhet hc (S.op0 η) = 0 := by
  have hval : (projYcCompl hκ hm hhet hc η : SobolevPair 0) = 0 := congrArg Subtype.val hF
  rw [coe_projYcCompl_of_inner_nub0_eq_zero hκ hm hhet hc hη0] at hval
  have hη_pi : η = projPi κ m c η := sub_eq_zero.1 hval
  have hη_Z2 : (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
      (inner ℝ η (nub1 κ m c) • nub1 (s := 2) κ m c +
        inner ℝ η (nub2 κ m c) • nub2 (s := 2) κ m c)) = η := by
    conv_rhs => rw [hη_pi, projPi_apply]
    simp [map_add, map_smul]
  have hZ2 : (inner ℝ η (nub1 κ m c) • nub1 (s := 2) κ m c +
      inner ℝ η (nub2 κ m c) • nub2 (s := 2) κ m c) ∈ ZcSpace (s := 2) κ m c :=
    add_mem (Submodule.smul_mem _ _ (nub1_mem_ZcSpace κ m c))
      (Submodule.smul_mem _ _ (nub2_mem_ZcSpace κ m c))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 ((mem_ZcSpace_iff κ m c _).1
    (op2_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S hZ2))
  have hSη : S.op0 η = a • nub1 (s := 0) κ m c + b • nub2 (s := 0) κ m c := by
    rw [← hη_Z2, ← S.incl_op2, ← hab, map_add, map_smul, map_smul, pairInclusion_nub1,
      pairInclusion_nub2]
  have hS0 : inner ℝ (S.op0 η) nub0 = 0 := by
    rw [S.selfAdjoint]
    rcases op0_nub0_eq_pos_or_neg hV₁ hV₂ hV₁'' hV₂'' hκ S with h | h
    · rw [h, hη0]
    · rw [h, inner_neg_right, hη0, neg_zero]
  ext1
  rw [coe_projYcCompl_of_inner_nub0_eq_zero hκ hm hhet hc hS0, ZeroMemClass.coe_zero, sub_eq_zero]
  obtain ⟨_, h11, h22, _, _, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by rw [real_inner_comm]; exact h12
  rw [hSη, projPi_apply]
  simp only [inner_add_left, inner_smul_left, conj_trivial, h11, h12, h21, h22]
  module

private theorem pairShift_polar_eq {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) {ν : SobolevPair 2} (hνZ : ν ∈ ZcSpace (s := 2) κ m c)
    (hν1 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν)
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν) = 1) :
    ∃ θ : ℝ, pairShift θ (nub1 (s := 2) κ m c) = ν := by
  obtain ⟨_, h11, h22, _, _, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by rw [real_inner_comm]; exact h12
  obtain ⟨c₁, c₂, hc12⟩ := Submodule.mem_span_pair.1 ((mem_ZcSpace_iff κ m c ν).1 hνZ)
  have hinc : pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν =
      c₁ • nub1 (s := 0) κ m c + c₂ • nub2 (s := 0) κ m c := by
    rw [← hc12, map_add, map_smul, map_smul, pairInclusion_nub1, pairInclusion_nub2]
  have hsq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    rw [hinc] at hν1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      h11, h12, h21, h22] at hν1
    linarith
  let z : ℂ := (c₁ : ℂ) - I * (c₂ : ℂ)
  have hz_norm : ‖z‖ = 1 := by
    have hz_sq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
        zero_sub]
      linarith
    nlinarith [norm_nonneg z]
  let θ : ℝ := z.arg
  have hpolar : Complex.exp (I * (θ : ℂ)) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz_norm, Complex.ofReal_one, one_mul, mul_comm (θ : ℂ) I] at h
  have hpolar_conj : Complex.exp (-I * (θ : ℂ)) = (c₁ : ℂ) + I * (c₂ : ℂ) := by
    have h := congrArg (starRingEnd ℂ) hpolar
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal] at h
    simpa [z, neg_mul] using h
  refine ⟨θ, (ext_coeffPair fun n ↦ ?_).trans hc12⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · ext i
    simp only [coeffPair_pairShift, Int.cast_one, mul_one, coeffPair_add, coeffPair_smul,
      nub1_def, nub2_def, coeffPair_pairRealMode_self one_ne_zero, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, Complex.real_smul]
    have h0 : ∀ (x y : ℂ) (h : 0 < 2), ![x, y] ⟨0, h⟩ = x := fun _ _ _ ↦ rfl
    have h1' : ∀ (x y : ℂ) (h : 1 < 2), ![x, y] ⟨1, h⟩ = y := fun _ _ _ ↦ rfl
    fin_cases i <;>
    · change Complex.exp (I * ↑θ) * _ = ↑c₁ * _ + ↑c₂ * _
      simp only [h0, h1']; rw [hpolar]; dsimp [z]; ring
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · ext i
      simp only [coeffPair_pairShift, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
        coeffPair_add, coeffPair_smul, nub1_def, nub2_def,
        coeffPair_pairRealMode_neg one_ne_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        Complex.real_smul, star_div₀, star_mul, Complex.star_def, map_neg, Complex.conj_I,
        neg_neg, Complex.conj_ofReal]
      have h0 : ∀ (x y : ℂ) (h : 0 < 2), ![x, y] ⟨0, h⟩ = x := fun _ _ _ ↦ rfl
      have h1' : ∀ (x y : ℂ) (h : 1 < 2), ![x, y] ⟨1, h⟩ = y := fun _ _ _ ↦ rfl
      fin_cases i <;>
      · change Complex.exp (-I * ↑θ) * _ = ↑c₁ * _ + ↑c₂ * _
        simp only [h0, h1']; rw [hpolar_conj]; ring
    · simp [nub1_def, nub2_def, coeffPair_pairRealMode_of_ne hn1 hnm1]

private noncomputable def FcSym {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (S : DimerSymmetry V₁ V₂ m) (p : ℝ × ℝ) : ℝ :=
  let np : ZcSpace (s := 2) κ m c :=
    ⟨nubPlus S κ c, nubPlus_mem_ZcSpace (hV₁.of_le (by simp)) (hV₂.of_le (by simp))
      hV₁'' hV₂'' hκ hm hhet hc S⟩
  let Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  inner ℝ (Phib V₁ V₂ m c (p.1 • nubPlus S κ c + (Ψ (p.1 • np, p.2)).1) p.2)
    (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))

private noncomputable def dFcSym {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (S : DimerSymmetry V₁ V₂ m) (p : ℝ × ℝ) : ℝ :=
  let np : ZcSpace (s := 2) κ m c :=
    ⟨nubPlus S κ c, nubPlus_mem_ZcSpace (hV₁.of_le (by simp)) (hV₂.of_le (by simp))
      hV₁'' hV₂'' hκ hm hhet hc S⟩
  let Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  let dPsi : SobolevPair 2 := (fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (p.1 • np) np).1
  inner ℝ (PhibFDerivFst V₁ V₂ m c (p.1 • nubPlus S κ c + (Ψ (p.1 • np, p.2)).1) p.2
    (nubPlus S κ c + dPsi)) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))

private noncomputable def HSym {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (S : DimerSymmetry V₁ V₂ m) (p : ℝ × ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (p.1 * α, p.2)

private theorem HSym_properties {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (S : DimerSymmetry V₁ V₂ m) :
    let ω_c := criticalFreq κ m c
    let ν_plus := nubPlus S κ c
    let np : ZcSpace (s := 2) κ m c :=
      ⟨ν_plus, nubPlus_mem_ZcSpace (hV₁.of_le (by simp)) (hV₂.of_le (by simp))
        hV₁'' hV₂'' hκ hm hhet hc S⟩
    let Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
    ∃ δ_s > 0, ∃ r_c > 0,
      (∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
        (p.1 • np, p.2) ∈ Metric.ball ((0 : ZcSpace (s := 2) κ m c), ω_c) δ_s) ∧
      (∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
        S.op2 (Ψ (p.1 • np, p.2)).1 = (Ψ (p.1 • np, p.2)).1) ∧
      ContDiffOn ℝ 1 (HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S)
        (Metric.ball ((0 : ℝ), ω_c) r_c) ∧
      (∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
        FcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S p =
          p.1 * HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S p) ∧
      HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω_c) = 0 ∧
      HasDerivAt (fun ω ↦ HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω))
        (inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω_c ν_plus)
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)) ω_c := by
  have hV₁_4 : ContDiff ℝ 4 V₁ := hV₁.of_le (by simp)
  have hV₂_4 : ContDiff ℝ 4 V₂ := hV₂.of_le (by simp)
  have hV₁_3 : ContDiff ℝ 3 V₁ := hV₁.of_le (by simp)
  have hV₂_3 : ContDiff ℝ 3 V₂ := hV₂.of_le (by simp)
  set ω_c := criticalFreq κ m c
  set ν_plus : SobolevPair 2 := nubPlus S κ c
  have hνp_mem := nubPlus_mem_ZcSpace hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet hc S
  let np : ZcSpace (s := 2) κ m c := ⟨ν_plus, hνp_mem⟩
  obtain ⟨hp_norm, _, _, _⟩ := lem_nub_pm_orthonormal hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet hc S
  have hsym_pm := lem_nub_pm_sym S κ c
  have hnp_ne : np ≠ 0 := fun h0 ↦ by
    have hv : ν_plus = 0 := congrArg Subtype.val h0
    have hi : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) = 1 := hp_norm
    rw [hv, map_zero, inner_zero_left] at hi; norm_num at hi
  set Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨δ_c, hδ_c, ε_c, hε_c, hcd_Ψ, hfeq_Ψ, huniq_Ψ, _, hii_Ψ, hiii_Ψ, hcd_DΨ⟩ :=
    lem_Psib hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let K_S : ℝ := max 1 ‖S.op2‖
  have hK_S : 0 < K_S := lt_max_of_lt_left zero_lt_one
  have hΨ_small_ev : ∀ᶠ q in 𝓝 ((0 : ZcSpace (s := 2) κ m c), ω_c), ‖Ψ q‖ < ε_c / K_S := by
    have hcont : ContinuousAt Ψ (0, ω_c) :=
      ((hcd_Ψ (0, ω_c) (Metric.mem_ball_self hδ_c)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_c))).continuousAt
    have h0 : Ψ (0, ω_c) = 0 := hii_Ψ ω_c (Metric.mem_ball_self hδ_c)
    have hb : Metric.ball (0 : XcInfty κ m c) (ε_c / K_S) ∈ 𝓝 (Ψ (0, ω_c)) := by
      rw [h0]; exact Metric.ball_mem_nhds 0 (div_pos hε_c hK_S)
    exact Filter.Eventually.mono (hcont.preimage_mem_nhds hb) fun q hq ↦ by
      rwa [Metric.mem_ball, dist_zero_right] at hq
  rw [Metric.eventually_nhds_iff_ball] at hΨ_small_ev
  obtain ⟨δ_s0, hδs0_pos, hΨ_small⟩ := hΨ_small_ev
  let δ_s : ℝ := min δ_c δ_s0
  have hδ_s : 0 < δ_s := lt_min hδ_c hδs0_pos
  let r_c : ℝ := δ_s / max 1 ‖np‖
  have hr_c : 0 < r_c := div_pos hδ_s (lt_max_of_lt_left zero_lt_one)
  have hr_le : r_c ≤ δ_s := div_le_self hδ_s.le (le_max_left _ _)
  let toQ : ℝ × ℝ → ZcSpace (s := 2) κ m c × ℝ := fun p ↦ (p.1 • np, p.2)
  have htoQ_cd : ContDiff ℝ (1 : WithTop ℕ∞) toQ :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have htoQs : ∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
      toQ p ∈ Metric.ball ((0 : ZcSpace (s := 2) κ m c), ω_c) δ_s := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, norm_smul,
      Real.norm_eq_abs]
    refine ⟨?_, hp.2.trans_le hr_le⟩
    calc |p.1| * ‖np‖ ≤ |p.1| * max 1 ‖np‖ := mul_le_mul_of_nonneg_left (le_max_right _ _)
          (abs_nonneg _)
      _ < r_c * max 1 ‖np‖ := mul_lt_mul_of_pos_right hp.1 (lt_max_of_lt_left zero_lt_one)
      _ = δ_s := div_mul_cancel₀ _ (lt_max_of_lt_left zero_lt_one).ne'
  have htoQ : Set.MapsTo toQ (Metric.ball ((0 : ℝ), ω_c) r_c) (Metric.ball (0, ω_c) δ_c) :=
    fun p hp ↦ Metric.ball_subset_ball (min_le_left _ _) (htoQs p hp)
  have hS_Psi : ∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
      S.op2 (Ψ (p.1 • np, p.2)).1 = (Ψ (p.1 • np, p.2)).1 := by
    intro p hp
    have hq := htoQ hp
    have hqs : (p.1 • np, p.2) ∈ Metric.ball (0, ω_c) δ_s0 :=
      Metric.ball_subset_ball (min_le_right _ _) (htoQs p hp)
    let ψ := Ψ (p.1 • np, p.2)
    have hS_mem : S.op2 ψ.1 ∈ XcInfty κ m c :=
      op2_mem_XcInfty hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet hc S ψ.2
    let ψS : XcInfty κ m c := ⟨S.op2 ψ.1, hS_mem⟩
    have hnorm : ‖ψS‖ < ε_c := by
      have hn : ‖ψ‖ < ε_c / K_S := hΨ_small _ hqs
      calc ‖ψS‖ = ‖S.op2 ψ.1‖ := rfl
        _ ≤ ‖S.op2‖ * ‖ψ.1‖ := S.op2.le_opNorm ψ.1
        _ ≤ K_S * ‖ψ‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < K_S * (ε_c / K_S) := mul_lt_mul_of_pos_left hn hK_S
        _ = ε_c := mul_div_cancel₀ _ hK_S.ne'
    have hFS : FcInfty V₁ V₂ hκ hm hhet hc ((p.1 • np, p.2), ψS) = 0 := by
      rw [FcInfty_apply]
      have harg : p.1 • ν_plus + S.op2 ψ.1 = S.op2 (p.1 • ν_plus + ψ.1) := by
        rw [map_add, map_smul, hsym_pm.1]
      have hfp : projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c (p.1 • ν_plus + ψ.1) p.2) = 0 := by
        have h1 := (hfeq_Ψ (p.1 • np, p.2) hq).1
        rwa [FcInfty_apply] at h1
      change projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c (p.1 • ν_plus + S.op2 ψ.1) p.2) = 0
      rw [harg, lem_Scal_phib hV₁_3 hV₂_3 S c p.2]
      exact projYcCompl_op0_eq_zero hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet hc S
        (inner_Phib_nub0_eq_zero V₁ V₂ m c _ _) hfp
    have hball : ψS ∈ Metric.ball (0 : XcInfty κ m c) ε_c := by
      rw [Metric.mem_ball, dist_zero_right]; exact hnorm
    exact congrArg Subtype.val (huniq_Ψ (p.1 • np, p.2) hq ψS hball hFS)
  have hdFc_cd : ContDiffOn ℝ (1 : ℕ∞)
      (dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S) (Metric.ball ((0 : ℝ), ω_c) r_c) := by
    have hΨ_on : ContDiffOn ℝ 1 (fun p ↦ Ψ (toQ p)) (Metric.ball ((0 : ℝ), ω_c) r_c) :=
      hcd_Ψ.comp htoQ_cd.contDiffOn htoQ
    have hDΨ_on : ContDiffOn ℝ 1 (fun p ↦ fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (toQ p).1)
        (Metric.ball ((0 : ℝ), ω_c) r_c) :=
      hcd_DΨ.comp htoQ_cd.contDiffOn htoQ
    have harg1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 • ν_plus + (Ψ (toQ p)).1)
        (Metric.ball ((0 : ℝ), ω_c) r_c) :=
      (contDiff_fst.smul contDiff_const).contDiffOn.add
        ((XcInfty κ m c).subtypeL.contDiff.comp_contDiffOn hΨ_on)
    have hPF_on : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ PhibFDerivFst V₁ V₂ m c (p.1 • ν_plus + (Ψ (toQ p)).1) p.2)
        (Metric.ball ((0 : ℝ), ω_c) r_c) :=
      (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).comp_contDiffOn
        (harg1.prodMk contDiff_snd.contDiffOn)
    have hvec_on : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        ν_plus + (fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (toQ p).1 np).1)
        (Metric.ball ((0 : ℝ), ω_c) r_c) :=
      contDiffOn_const.add ((XcInfty κ m c).subtypeL.contDiff.comp_contDiffOn
        (hDΨ_on.clm_apply contDiffOn_const))
    have hev : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        innerSL ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)
          (PhibFDerivFst V₁ V₂ m c (p.1 • ν_plus + (Ψ (toQ p)).1) p.2
            (ν_plus + (fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (toQ p).1 np).1)))
        (Metric.ball ((0 : ℝ), ω_c) r_c) :=
      (innerSL ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)).contDiff.comp_contDiffOn
        (hPF_on.clm_apply hvec_on)
    refine hev.congr fun p _ ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm]
    rfl
  have hdFc_deriv : ∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
      HasDerivAt (fun a ↦ FcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (a, p.2))
        (dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S p) p.1 := by
    intro ⟨a, ω⟩ hp
    have hq := htoQ hp
    have hΨ_diff : DifferentiableAt ℝ Ψ (a • np, ω) :=
      ((hcd_Ψ.contDiffWithinAt hq).contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt
        one_ne_zero
    have hg_diff : DifferentiableAt ℝ (fun ν' ↦ Ψ (ν', ω)) (a • np) :=
      hΨ_diff.comp (a • np) (differentiableAt_id.prodMk (differentiableAt_const ω))
    have hg_line : HasDerivAt (fun t ↦ Ψ (t • np, ω))
        (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) (a • np) np) a := by
      have hf : HasFDerivAt (fun t : ℝ ↦ t • np) ((ContinuousLinearMap.id ℝ ℝ).smulRight np) a :=
        (hasFDerivAt_id a).smul_const np
      refine (hg_diff.hasFDerivAt.comp a hf).hasDerivAt.congr_deriv ?_
      simp
    have hφ_line : HasDerivAt (fun t ↦ t • ν_plus + (Ψ (t • np, ω)).1)
        (ν_plus + (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) (a • np) np).1) a :=
      (((hasDerivAt_id' a).smul_const ν_plus).congr_deriv (one_smul ℝ _)).add
        ((XcInfty κ m c).subtypeL.hasFDerivAt.comp_hasDerivAt a hg_line)
    have hP_line := (hasFDerivAt_Phib_fst hV₁_4 hV₂_4 m c
      (a • ν_plus + (Ψ (a • np, ω)).1) ω).comp_hasDerivAt a hφ_line
    have hinn := (innerSL ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)).hasFDerivAt
      |>.comp_hasDerivAt a hP_line
    refine (hinn.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [Function.comp_apply, Function.comp_apply, innerSL_apply_apply, real_inner_comm]; rfl
    · rw [innerSL_apply_apply, real_inner_comm]; rfl
  have hH_cd : ContDiffOn ℝ 1 (HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S)
      (Metric.ball ((0 : ℝ), ω_c) r_c) := by
    let f : (ℝ × ℝ) → ℝ → ℝ :=
      fun p α ↦ dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (p.1 * α, p.2)
    have hmaps : Set.MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * q.2, q.1.2))
        (Metric.ball ((0 : ℝ), ω_c) r_c ×ˢ [[(0 : ℝ), 1]]) (Metric.ball ((0 : ℝ), ω_c) r_c) := by
      rintro ⟨⟨a, ω⟩, α⟩ ⟨hp, hα⟩
      rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hα
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp ⊢
      rw [abs_mul, abs_of_nonneg hα.1]
      exact ⟨(mul_le_of_le_one_right (abs_nonneg a) hα.2).trans_lt hp.1, hp.2⟩
    have hf_cd : ContDiffOn ℝ (1 : ℕ∞) f.uncurry
        (Metric.ball ((0 : ℝ), ω_c) r_c ×ˢ [[(0 : ℝ), 1]]) :=
      hdFc_cd.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd).contDiffOn hmaps
    exact hf_cd.parametric_intervalIntegral Metric.isOpen_ball
  have hFc_eq : ∀ p : ℝ × ℝ, p ∈ Metric.ball ((0 : ℝ), ω_c) r_c →
      FcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S p =
        p.1 * HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S p := by
    rintro ⟨a, ω⟩ hp
    have hmaps_α : ∀ α ∈ [[(0 : ℝ), 1]], (a * α, ω) ∈ Metric.ball ((0 : ℝ), ω_c) r_c := by
      intro α hα
      rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hα
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp ⊢
      exact ⟨by rw [abs_mul, abs_of_nonneg hα.1]; exact (mul_le_of_le_one_right
        (abs_nonneg a) hα.2).trans_lt hp.1, hp.2⟩
    have hderiv_α : ∀ α ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun β ↦ FcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (a * β, ω))
          (a * dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (a * α, ω)) α := by
      intro α hα
      have hlin : HasDerivAt (fun β : ℝ ↦ a * β) a α := by
        simpa using (hasDerivAt_id α).const_mul a
      exact ((hdFc_deriv (a * α, ω) (hmaps_α α hα)).scomp α hlin).congr_deriv
        (by simp [smul_eq_mul])
    have hint_cont : ContinuousOn
        (fun α ↦ a * dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (a * α, ω)) [[(0 : ℝ), 1]] :=
      continuousOn_const.mul (hdFc_cd.continuousOn.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn hmaps_α)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_α
      hint_cont.intervalIntegrable
    have h0_mem : ((0 : ℝ), ω) ∈ Metric.ball ((0 : ℝ), ω_c) r_c := by
      simpa only [mul_zero] using hmaps_α 0 Set.left_mem_uIcc
    have hF0 : FcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω) = 0 := by
      have h0_δ : ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, ω_c) δ_c := by
        simpa [toQ] using htoQ h0_mem
      simp [FcSym, hii_Ψ ω h0_δ, Phib_zero hV₁' hV₂']
    rw [mul_one, mul_zero, hF0, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hH_zero_snd : ∀ ω : ℝ, |ω - ω_c| < r_c →
      HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω) =
        inner ℝ (linL 0 2 (by norm_num) κ m c ω
          (ν_plus + (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) 0 np).1))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) := by
    intro ω hω
    have h0_mem : ((0 : ℝ), ω) ∈ Metric.ball ((0 : ℝ), ω_c) r_c := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
      exact ⟨hr_c, hω⟩
    have h0_δ : ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, ω_c) δ_c := by
      simpa [toQ] using htoQ h0_mem
    have hL0 : PhibFDerivFst V₁ V₂ m c 0 ω = linL 0 2 (by norm_num) κ m c ω := by
      rw [← fderiv_Phib_fst hV₁_4 hV₂_4 m c 0 _, fderiv_Phib_zero hV₁_4 hV₂_4 hV₁'' hV₂'']
    rw [show HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω) =
      ∫ α in (0 : ℝ)..1, dFcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0 * α, ω) from rfl]
    simp only [dFcSym, zero_mul, zero_smul, add_zero, hii_Ψ ω h0_δ, Submodule.coe_zero, hL0]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hH0 : HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω_c) = 0 := by
    rw [hH_zero_snd ω_c (by simpa using hr_c), hiii_Ψ, zero_apply,
      Submodule.coe_zero, add_zero]
    obtain ⟨c₁, c₂, hc12⟩ := Submodule.mem_span_pair.1 ((mem_ZcSpace_iff κ m c ν_plus).1 hνp_mem)
    rw [← hc12, map_add, map_smul, map_smul, linL_nub1, linL_nub2, smul_zero, smul_zero, add_zero,
      inner_zero_left]
  have hH_deriv : HasDerivAt (fun ω ↦ HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω))
      (inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω_c ν_plus)
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)) ω_c := by
    let v : ℝ → SobolevPair 2 := fun ω ↦ ν_plus + (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) 0 np).1
    have hv_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) v ω_c := by
      have h0ω : ((0 : ZcSpace (s := 2) κ m c), ω_c) ∈ Metric.ball (0, ω_c) δ_c :=
        Metric.mem_ball_self hδ_c
      have hDΨ_ω : ContDiffAt ℝ (1 : WithTop ℕ∞)
          (fun ω ↦ fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) 0) ω_c :=
        ((hcd_DΨ _ h0ω).contDiffAt (Metric.isOpen_ball.mem_nhds h0ω)).comp ω_c
          (contDiffAt_const.prodMk contDiffAt_id)
      exact contDiffAt_const.add
        ((XcInfty κ m c).subtypeL.contDiff.contDiffAt.comp _ (hDΨ_ω.clm_apply contDiffAt_const))
    have hL_deriv : HasDerivAt (fun ω ↦ linL 0 2 (by norm_num) κ m c ω)
        (linLPrime 0 2 (by norm_num) κ m c ω_c) ω_c :=
      hasDerivAt_linL 0 2 (by norm_num) κ m c ω_c
    have hLv := hL_deriv.clm_apply (hv_cd.differentiableAt (by simp)).hasDerivAt
    have hv0 : v ω_c = ν_plus := by
      dsimp only [v]; rw [hiii_Ψ, zero_apply, Submodule.coe_zero, add_zero]
    rw [hv0] at hLv
    have hinn := (innerSL ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)).hasFDerivAt
      |>.comp_hasDerivAt ω_c hLv
    have hkill : inner ℝ (linL 0 2 (by norm_num) κ m c ω_c (deriv v ω_c))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) = 0 := by
      rw [inner_linL_eq 2 le_rfl κ m c ω_c (deriv v ω_c) ν_plus]
      obtain ⟨c₁, c₂, hc12⟩ := Submodule.mem_span_pair.1
        ((mem_ZcSpace_iff κ m c ν_plus).1 hνp_mem)
      rw [← hc12, map_add, map_smul, map_smul, linL_nub1, linL_nub2, smul_zero, smul_zero,
        add_zero, inner_zero_right]
    have hev : (fun ω ↦ HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (0, ω)) =ᶠ[𝓝 ω_c]
        (⇑(innerSL ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)) ∘
          fun y ↦ (linL 0 2 (by norm_num) κ m c y) (v y)) :=
      Eventually.mono (Metric.ball_mem_nhds ω_c hr_c) fun ω hω ↦ by
        dsimp only [Function.comp_apply]
        rw [innerSL_apply_apply, real_inner_comm]
        exact hH_zero_snd ω (by simpa [Real.dist_eq] using hω)
    refine (hinn.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [innerSL_apply_apply, real_inner_comm, inner_add_left, hkill, add_zero]
  exact ⟨δ_s, hδ_s, r_c, hr_c, htoQs, hS_Psi, hH_cd, hFc_eq, hH0, hH_deriv⟩

/-- **Proof 3 of Theorem 1 (`thm: main`, Symmetric Bifurcation, Section 5.2)**:
when `(V₁, V₂, m)` admits a symmetry `S : DimerSymmetry V₁ V₂ m`, for every `|c| > c_⋆` there
exists a smooth `S`-symmetric periodic traveling-wave branch
`p_c^a(X) = a ν_+^c(ω_c^a X) + a² ψ_c^a(ω_c^a X)` (`|a| ≤ a_c`) solving both the advance-delay
ODE and Newton's equations of motion, with `S(ν_+^c + a ψ_c^a) = ν_+^c + a ψ_c^a`, `ψ_c^a ∈ X_c^∞`,
`ω_c^a = ω_c + a ξ_c^a`, uniform `|ξ_c^a|` bound, and uniform `H^r` bounds on `ψ_c^a` for all
`r ≥ 0`. -/
theorem thm_main_via_symmetry {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (S : DimerSymmetry V₁ V₂ m) :
    ∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      let ω : ℝ → ℝ := fun a ↦ criticalFreq κ m c + a * ξ a
      let p : ℝ → ℝ → ℝ × ℝ := fun a X ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nubPlus S κ c) (ω a * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a) (ω a * X)
      (∀ a : ℝ, |a| ≤ a_c →
        0 < ω a ∧
        S.op2 (ψ a) = ψ a ∧
        a • (nubPlus S κ c + a • ψ a) ∈ XSym S ∧
        ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (p a) ∧
        IsPositionTravelingWave V₁ V₂ m c (p a) ∧
        IsDimerLatticeSolution V₁ V₂ m (travelingWaveAnsatz c (p a)) ∧
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c)) = 0 ∧
        ψ a ∈ XcInfty κ m c) ∧
      (∃ C₀ > 0, ∀ a : ℝ, |a| ≤ a_c → |ξ a| ≤ C₀) ∧
      (∀ r : ℝ, ∀ hr : 0 ≤ r, ∃ C_r > 0, ∀ a : ℝ, |a| ≤ a_c →
        ∃ ψ_r : SobolevPair r,
          pairInclusion hr ψ_r = pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a) ∧
          (∀ hr2 : 2 ≤ r, pairInclusion hr2 ψ_r = ψ a) ∧
          ‖ψ_r‖ ≤ C_r) := by
  have hV₁_4 : ContDiff ℝ 4 V₁ := hV₁.of_le (by simp)
  have hV₂_4 : ContDiff ℝ 4 V₂ := hV₂.of_le (by simp)
  have hV₁_3 : ContDiff ℝ 3 V₁ := hV₁.of_le (by simp)
  have hV₂_3 : ContDiff ℝ 3 V₂ := hV₂.of_le (by simp)
  set ω_c := criticalFreq κ m c
  have hω_c_pos : 0 < ω_c := criticalFreq_pos hκ hm hhet hc
  set ν_plus : SobolevPair 2 := nubPlus S κ c
  have hνp_mem := nubPlus_mem_ZcSpace hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet hc S
  obtain ⟨hp_norm, _, _, hspan_pm⟩ :=
    lem_nub_pm_orthonormal hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet hc S
  have hsym_pm := lem_nub_pm_sym S κ c
  let np : ZcSpace (s := 2) κ m c := ⟨ν_plus, hνp_mem⟩
  have hnp_ne : np ≠ 0 := fun h0 ↦ by
    have hv : ν_plus = 0 := congrArg Subtype.val h0
    have hi : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) = 1 := hp_norm
    rw [hv, map_zero, inner_zero_left] at hi; norm_num at hi
  have hnp_norm : 0 < ‖np‖ := norm_pos_iff.2 hnp_ne
  set Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨δ_c, hδ_c, _, _, hcd_Ψ, hfeq_Ψ, _, _, hii_Ψ, hiii_Ψ, hcd_DΨ⟩ :=
    lem_Psib hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨δ_s, hδ_s, r_c, hr_c, _, hS_Psi, hH_cd, hFc_eq, hH0, hH_deriv⟩ :=
    HSym_properties hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc S
  set H := HSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S
  let d_tr := inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω_c ν_plus)
    (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus)
  have hd_tr_lt : d_tr < 0 := (lem_nub_pm_transv hV₁_4 hV₂_4 hV₁'' hV₂'' hκ hm hhet S).1 hc |>.2
  have hH_at : ContDiffAt ℝ (1 : WithTop ℕ∞) H (0, ω_c) :=
    (hH_cd _ (Metric.mem_ball_self hr_c)).contDiffAt (Metric.ball_mem_nhds _ hr_c)
  have hinv : (fderiv ℝ H (0, ω_c) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    have hcomp : HasFDerivAt (fun ω ↦ H (0, ω)) (fderiv ℝ H (0, ω_c) ∘L .inr ℝ ℝ ℝ) ω_c :=
      (hH_at.differentiableAt one_ne_zero).hasFDerivAt.comp ω_c
        ((hasFDerivAt_const 0 _).prodMk (hasFDerivAt_id _))
    set T := fderiv ℝ H (0, ω_c) ∘L .inr ℝ ℝ ℝ
    have hd_eq : T 1 = d_tr := by
      have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.unique hH_deriv.hasFDerivAt)
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
      exact h
    have hT_eq : T = d_tr • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun t ↦ by
      have hmul : T t = t * T 1 := by simpa [smul_eq_mul] using T.map_smul t 1
      rw [hmul, hd_eq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
    rw [hT_eq]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := d_tr⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> refine ContinuousLinearMap.ext fun t ↦ ?_
    · simp [← mul_assoc, inv_mul_cancel₀ hd_tr_lt.ne]
    · simp [← mul_assoc, mul_inv_cancel₀ hd_tr_lt.ne]
  let Ω_sym : ℝ → ℝ := hH_at.implicitFunction (by simp) hinv
  have hΩ0 : Ω_sym 0 = ω_c := hH_at.implicitFunction_apply_self (by simp) hinv
  have hΩ_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) Ω_sym 0 :=
    hH_at.contDiffAt_implicitFunction (by simp) hinv
  obtain ⟨K_Ω, t_Ω, ht_Ω, hlip_Ω⟩ := hΩ_cd.exists_lipschitzOnWith
  have h0_mem_tΩ : (0 : ℝ) ∈ t_Ω := mem_of_mem_nhds ht_Ω
  have hDΨ0 : ContDiffAt ℝ (1 : WithTop ℕ∞)
      (fun q : ZcSpace (s := 2) κ m c × ℝ ↦ fderiv ℝ (fun ν' ↦ Ψ (ν', q.2)) q.1) (0, ω_c) :=
    (hcd_DΨ (0, ω_c) (Metric.mem_ball_self hδ_c)).contDiffAt (Metric.ball_mem_nhds _ hδ_c)
  obtain ⟨K_D, t_D, ht_D, hlip_D⟩ := hDΨ0.exists_lipschitzOnWith
  have h0_mem_tD : ((0 : ZcSpace (s := 2) κ m c), ω_c) ∈ t_D := mem_of_mem_nhds ht_D
  have hev_H : ∀ᶠ a in 𝓝 (0 : ℝ), H (a, Ω_sym a) = 0 :=
    (hH_at.eventually_apply_implicitFunction (by simp) hinv).mono fun a ha ↦ ha.trans hH0
  have hev_ball : ∀ᶠ a : ℝ in 𝓝 0, (a, Ω_sym a) ∈ Metric.ball ((0 : ℝ), ω_c) r_c :=
    (continuousAt_id.prodMk hΩ_cd.continuousAt).preimage_mem_nhds (by
      change Metric.ball ((0 : ℝ), ω_c) r_c ∈ 𝓝 (0, Ω_sym 0)
      rw [hΩ0]; exact Metric.ball_mem_nhds _ hr_c)
  have hev_half : ∀ᶠ a : ℝ in 𝓝 0, ω_c / 2 ≤ Ω_sym a ∧ Ω_sym a ≤ 3 * ω_c / 2 := by
    have ht := Metric.tendsto_nhds.1 hΩ_cd.continuousAt.tendsto (ω_c / 2) (half_pos hω_c_pos)
    exact ht.mono fun a ha ↦ by
      rw [hΩ0, Real.dist_eq] at ha; rw [abs_lt] at ha; constructor <;> linarith
  have hev_tD : ∀ᶠ a : ℝ in 𝓝 0, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ((a * α) • np, Ω_sym a) ∈ t_D ∩ Metric.ball (0, ω_c) δ_c := by
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.nhds_basis_ball.mem_iff.1
      (inter_mem ht_D (Metric.ball_mem_nhds _ hδ_c))
    have h1' : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |a| * ‖np‖ < η :=
      Metric.eventually_nhds_iff.2 ⟨η / ‖np‖, div_pos hη_pos hnp_norm, fun y hy ↦ by
        rw [Real.dist_eq, sub_zero, lt_div_iff₀ hnp_norm] at hy; exact hy⟩
    have h2' : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |Ω_sym a - ω_c| < η := by
      rw [← hΩ0]; exact Metric.tendsto_nhds.1 hΩ_cd.continuousAt.tendsto η hη_pos
    refine (h1'.and h2').mono fun a ⟨ha1, ha2⟩ α hα ↦ hη_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hα.1]
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg a) hα.2)
      (norm_nonneg np)).trans_lt ha1, ha2⟩
  obtain ⟨a₁, ha₁_pos, ha_spec⟩ := Metric.eventually_nhds_iff.1
    (hev_H.and ((show ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ t_Ω from ht_Ω).and
      (hev_ball.and (hev_half.and hev_tD))))
  let a_c : ℝ := a₁ / 2
  have ha_c_pos : 0 < a_c := half_pos ha₁_pos
  have ha_closed : ∀ a : ℝ, |a| ≤ a_c →
      H (a, Ω_sym a) = 0 ∧ a ∈ t_Ω ∧ (a, Ω_sym a) ∈ Metric.ball ((0 : ℝ), ω_c) r_c ∧
        (ω_c / 2 ≤ Ω_sym a ∧ Ω_sym a ≤ 3 * ω_c / 2) ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ((a * α) • np, Ω_sym a) ∈ t_D ∩ Metric.ball (0, ω_c) δ_c :=
    fun a ha ↦ ha_spec (by
      dsimp only [a_c] at ha; rw [Real.dist_eq, sub_zero]; linarith only [ha, ha₁_pos])
  let ψ : ℝ → SobolevPair 2 := fun a ↦ if a = 0 then 0 else a⁻¹ ^ 2 • (Ψ (a • np, Ω_sym a)).1
  let ξ : ℝ → ℝ := fun a ↦ if a = 0 then 0 else a⁻¹ * (Ω_sym a - ω_c)
  let C_ξ : ℝ := max 1 (K_Ω : ℝ)
  have hC_ξ : 0 < C_ξ := lt_max_of_lt_left zero_lt_one
  let C_ψ : ℝ := max 1 ((K_D : ℝ) * max ‖np‖ (K_Ω : ℝ) * ‖np‖)
  have hC_ψ : 0 < C_ψ := lt_max_of_lt_left zero_lt_one
  have hξ_bd : ∀ a : ℝ, |a| ≤ a_c → |ξ a| ≤ C_ξ := fun a ha ↦ by
    by_cases ha_z : a = 0
    · simp [ξ, ha_z, hC_ξ.le]
    · have hlip := hlip_Ω.dist_le_mul a (ha_closed a ha).2.1 0 h0_mem_tΩ
      rw [hΩ0, Real.dist_eq, Real.dist_eq, sub_zero] at hlip
      have hξa : ξ a = a⁻¹ * (Ω_sym a - ω_c) := ite_eq_right_iff.2 fun h ↦ (ha_z h).elim
      rw [hξa, abs_mul, abs_inv]
      have h1 : |a|⁻¹ * |Ω_sym a - ω_c| ≤ |a|⁻¹ * (↑K_Ω * |a|) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.2 ha_z), mul_one] at h1
      exact h1.trans (le_max_right _ _)
  have hω_eq : ∀ a : ℝ, ω_c + a * ξ a = Ω_sym a := fun a ↦ by
    by_cases ha_z : a = 0
    · simp [ξ, ha_z, hΩ0]
    · have hξa : ξ a = a⁻¹ * (Ω_sym a - ω_c) := ite_eq_right_iff.2 fun h ↦ (ha_z h).elim
      rw [hξa, ← mul_assoc, mul_inv_cancel₀ ha_z, one_mul]; ring
  have hΨ_quad : ∀ a : ℝ, |a| ≤ a_c → ‖(Ψ (a • np, Ω_sym a)).1‖ ≤ C_ψ * a ^ 2 := by
    intro a ha
    obtain ⟨_, ha_tΩ, _, _, ha_tD⟩ := ha_closed a ha
    have hΩ_lip : |Ω_sym a - ω_c| ≤ (K_Ω : ℝ) * |a| := by
      have h := hlip_Ω.dist_le_mul a ha_tΩ 0 h0_mem_tΩ
      rwa [hΩ0, Real.dist_eq, Real.dist_eq, sub_zero] at h
    let f : ℝ → XcInfty κ m c := fun α ↦ Ψ ((a * α) • np, Ω_sym a)
    have hf_deriv : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt f (a • fderiv ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np) np)
          (Set.Icc 0 1) α := by
      intro α hα
      have hq := (ha_tD α hα).2
      have hΨ_diff : DifferentiableAt ℝ Ψ ((a * α) • np, Ω_sym a) :=
        ((hcd_Ψ.contDiffWithinAt hq).contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt
          one_ne_zero
      have hν_diff : DifferentiableAt ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np) :=
        hΨ_diff.comp ((a * α) • np) (differentiableAt_id.prodMk (differentiableAt_const _))
      have hlin : HasDerivAt (fun β : ℝ ↦ (a * β) • np) (a • np) α := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id α).const_mul a).smul_const np
      exact ((hν_diff.hasFDerivAt.comp_hasDerivAt α hlin).congr_deriv
        (map_smul _ _ _)).hasDerivWithinAt
    have hf_bd : ∀ α ∈ Set.Ico (0 : ℝ) 1,
        ‖a • fderiv ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np) np‖ ≤ C_ψ * a ^ 2 := by
      intro α hα
      have hα_icc := Set.Ico_subset_Icc_self hα
      have hD_lip := hlip_D.dist_le_mul _ (ha_tD α hα_icc).1 _ h0_mem_tD
      rw [dist_eq_norm, hiii_Ψ, sub_zero, Prod.dist_eq, dist_zero_right, Real.dist_eq,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_icc.1] at hD_lip
      have hmax_le : max (|a| * α * ‖np‖) |Ω_sym a - ω_c| ≤ max ‖np‖ (K_Ω : ℝ) * |a| := by
        refine max_le ?_ (hΩ_lip.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg a)))
        calc |a| * α * ‖np‖ ≤ |a| * 1 * ‖np‖ := by gcongr; exact hα_icc.2
          _ = ‖np‖ * |a| := by ring
          _ ≤ max ‖np‖ (K_Ω : ℝ) * |a| := by gcongr; exact le_max_left _ _
      have hD_norm : ‖fderiv ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np)‖ ≤
          (K_D : ℝ) * (max ‖np‖ (K_Ω : ℝ) * |a|) :=
        hD_lip.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      calc ‖a • fderiv ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np) np‖
          = |a| * ‖fderiv ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np) np‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |a| * (‖fderiv ℝ (fun ν' ↦ Ψ (ν', Ω_sym a)) ((a * α) • np)‖ * ‖np‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ |a| * ((K_D : ℝ) * (max ‖np‖ (K_Ω : ℝ) * |a|) * ‖np‖) := by gcongr
        _ = (K_D : ℝ) * max ‖np‖ (K_Ω : ℝ) * ‖np‖ * |a| ^ 2 := by ring
        _ ≤ C_ψ * a ^ 2 := by rw [sq_abs]; gcongr; exact le_max_right _ _
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hf_deriv hf_bd
    have h0_mem_δ : ((0 : ZcSpace (s := 2) κ m c), Ω_sym a) ∈ Metric.ball (0, ω_c) δ_c := by
      simpa using (ha_tD 0 (Set.left_mem_Icc.2 zero_le_one)).2
    have hf0 : f 0 = 0 := by dsimp [f]; rw [mul_zero, zero_smul]; exact hii_Ψ (Ω_sym a) h0_mem_δ
    rw [hf0, sub_zero] at hmvt
    dsimp only [f] at hmvt
    rwa [mul_one] at hmvt
  have hψ_sym : ∀ a : ℝ, |a| ≤ a_c → S.op2 (ψ a) = ψ a := fun a ha ↦ by
    by_cases ha_z : a = 0
    · simp [ψ, ha_z]
    · simp only [ψ, ha_z, ↓reduceIte, map_smul]
      rw [hS_Psi (a, Ω_sym a) (ha_closed a ha).2.2.1]
  have hψ_mem : ∀ a : ℝ, ψ a ∈ XcInfty κ m c := fun a ↦ by
    by_cases ha_z : a = 0
    · simp [ψ, ha_z]
    · simp only [ψ, ha_z, ↓reduceIte]; exact (XcInfty κ m c).smul_mem _ (Ψ (a • np, Ω_sym a)).2
  have hψ_bd : ∀ a : ℝ, |a| ≤ a_c → ‖ψ a‖ ≤ C_ψ := fun a ha ↦ by
    by_cases ha_z : a = 0
    · simp [ψ, ha_z, hC_ψ.le]
    · simp only [ψ, ha_z, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
      calc (|a|⁻¹) ^ 2 * ‖(Ψ (a • np, Ω_sym a)).1‖ ≤ (|a|⁻¹) ^ 2 * (C_ψ * a ^ 2) :=
            mul_le_mul_of_nonneg_left (hΨ_quad a ha) (by positivity)
        _ = C_ψ := by rw [← sq_abs a]; field_simp [abs_ne_zero.2 ha_z]
  have hPhib_sol : ∀ a : ℝ, |a| ≤ a_c →
      Phib V₁ V₂ m c (a • (ν_plus + a • ψ a)) (Ω_sym a) = 0 := by
    intro a ha
    by_cases ha_z : a = 0
    · simp [ha_z, Phib_zero hV₁' hV₂']
    · have haψ : a • (ν_plus + a • ψ a) = a • ν_plus + (Ψ (a • np, Ω_sym a)).1 := by
        simp only [ψ, ha_z, ↓reduceIte, smul_add, smul_smul]
        rw [show a * (a * (a⁻¹ ^ 2)) = 1 by field_simp [ha_z], one_smul]
      rw [haψ]
      obtain ⟨hHS, _, hrc, _, ha_tD⟩ := ha_closed a ha
      have hq : (a • np, Ω_sym a) ∈ Metric.ball (0, ω_c) δ_c := by
        simpa using (ha_tD 1 (Set.right_mem_Icc.2 zero_le_one)).2
      have hFc_0 : FcSym hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (a, Ω_sym a) = 0 := by
        rw [hFc_eq (a, Ω_sym a) hrc, hHS, mul_zero]
      have hSym_mem : a • ν_plus + (Ψ (a • np, Ω_sym a)).1 ∈ XSym S := by
        rw [mem_XSym_iff]
        refine ⟨?_, ?_⟩
        · have hnp0 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) nub0 = 0 :=
            (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) ν_plus).1
              (ZcSpace_le_XScale 2 (by norm_num) κ m c hνp_mem)
          have hψ0 := ((mem_XcInfty_iff κ m c (Ψ (a • np, Ω_sym a)).1).1
            (Ψ (a • np, Ω_sym a)).2).1
          rw [map_add, map_smul, inner_add_left, inner_smul_left, hnp0, hψ0]; ring
        · rw [map_add, map_smul, hsym_pm.1, hS_Psi (a, Ω_sym a) hrc]
      have hm_0 := inner_Phib_nubMinus_eq_zero hV₁_3 hV₂_3 S κ c (Ω_sym a) hSym_mem
      have hp_0 : inner ℝ (Phib V₁ V₂ m c (a • ν_plus + (Ψ (a • np, Ω_sym a)).1) (Ω_sym a))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) = 0 := hFc_0
      have hF_0 : FcInfty V₁ V₂ hκ hm hhet hc ((a • np, Ω_sym a), Ψ (a • np, Ω_sym a)) = 0 :=
        (hfeq_Ψ _ hq).1
      have hval := congrArg Subtype.val hF_0
      rw [FcInfty_apply, coe_projYcCompl_of_inner_nub0_eq_zero hκ hm hhet hc
        (inner_Phib_nub0_eq_zero V₁ V₂ m c _ _)] at hval
      have hpi : projPi κ m c (Phib V₁ V₂ m c (a • ν_plus + (Ψ (a • np, Ω_sym a)).1) (Ω_sym a)) =
          0 := by
        have h1 : inner ℝ (Phib V₁ V₂ m c (a • ν_plus + (Ψ (a • np, Ω_sym a)).1) (Ω_sym a))
            (nub1 (s := 0) κ m c) = 0 := by
          have hn1 : nub1 (s := 2) κ m c ∈ ZcSpace (s := 2) κ m c := nub1_mem_ZcSpace κ m c
          rw [← hspan_pm] at hn1
          obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.1 hn1
          rw [← pairInclusion_nub1 (by norm_num : (0 : ℝ) ≤ 2), ← hab, map_add, map_smul,
            map_smul, inner_add_right, inner_smul_right, inner_smul_right, hp_0, hm_0]
          ring
        have h2 : inner ℝ (Phib V₁ V₂ m c (a • ν_plus + (Ψ (a • np, Ω_sym a)).1) (Ω_sym a))
            (nub2 (s := 0) κ m c) = 0 := by
          have hn2 : nub2 (s := 2) κ m c ∈ ZcSpace (s := 2) κ m c := nub2_mem_ZcSpace κ m c
          rw [← hspan_pm] at hn2
          obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.1 hn2
          rw [← pairInclusion_nub2 (by norm_num : (0 : ℝ) ≤ 2), ← hab, map_add, map_smul,
            map_smul, inner_add_right, inner_smul_right, inner_smul_right, hp_0, hm_0]
          ring
        rw [projPi_apply, h1, h2, zero_smul, zero_smul, add_zero]
      rw [Submodule.coe_smul] at hval
      dsimp only [np] at hval
      rwa [hpi, sub_zero] at hval
  obtain ⟨θ₀, hθ₀⟩ := pairShift_polar_eq hκ hm hhet hc hνp_mem hp_norm
  let c_min : ℝ := (speedOfSound κ (1 / m) + |c|) / 2
  have hs_nn : 0 ≤ speedOfSound κ (1 / m) := by rw [speedOfSound_def]; positivity
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; linarith
  have hcs_min : speedOfSound κ (1 / m) < c_min := by dsimp [c_min]; linarith
  have hc_min_le : c_min ≤ |c| := by dsimp [c_min]; linarith
  let R : ℝ := max C_ψ C_ξ
  have hR_pos : 0 < R := lt_of_lt_of_le hC_ψ (le_max_left _ _)
  have h_lift := exists_norm_scaled_lift_le hκ hm hhet hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂''
    hc_min_pos hc_min_le (half_pos hω_c_pos) (by linarith : ω_c / 2 ≤ 3 * ω_c / 2)
    hcs_min ha_c_pos hR_pos
  have hc_ne : c ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hc)
  have h_lift_all : ∀ n : ℕ, ∃ C_n > 0, ∀ a : ℝ, |a| ≤ a_c →
      ∃ ψ_n : SobolevPair ((2 * n + 2 : ℕ) : ℝ),
        pairInclusion (by push_cast; linarith : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n = ψ a ∧
        ‖ψ_n‖ ≤ C_n := by
    intro n
    obtain ⟨C_n, hCn, hstep⟩ := h_lift n
    refine ⟨C_n, hCn, fun a ha ↦ ?_⟩
    by_cases ha_z : a = 0
    · refine ⟨0, by simp [ψ, ha_z], by simp [hCn.le]⟩
    · obtain ⟨hω_lo, hω_hi⟩ := (ha_closed a ha).2.2.2.1
      have hω_pos : 0 < Ω_sym a := by linarith
      have hP_shift : Phib V₁ V₂ m c
          (a • (nub1 κ m c + a • pairShift (-θ₀) (ψ a))) (Ω_sym a) = 0 := by
        have harg : a • (nub1 κ m c + a • pairShift (-θ₀) (ψ a)) =
            pairShift (-θ₀) (a • (ν_plus + a • ψ a)) := by
          dsimp only [ν_plus]; rw [← hθ₀]
          simp only [map_smul, map_add, ← pairShift_add, neg_add_cancel, pairShift_zero]
        rw [harg, Phib_pairShift, hPhib_sol a ha, map_zero]
      have hω_lip : |Ω_sym a - ω_c| ≤ R * |a| := by
        rw [← hω_eq a, add_sub_cancel_left, abs_mul]
        exact (mul_le_mul_of_nonneg_left ((hξ_bd a ha).trans (le_max_right _ _))
          (abs_nonneg a)).trans_eq (mul_comm _ _)
      have hψ_sh : ‖pairShift (-θ₀) (ψ a)‖ ≤ R := by
        rw [(pairShift (-θ₀)).norm_map]; exact (hψ_bd a ha).trans (le_max_left _ _)
      obtain ⟨ψ_n', hinc', hnorm'⟩ := hstep hc_min_le le_rfl (by rwa [abs_of_pos hω_pos])
        (by rwa [abs_of_pos hω_pos]) ha_z ha hψ_sh hω_lip hP_shift
      refine ⟨pairShift θ₀ ψ_n', ?_, ?_⟩
      · rw [pairInclusion_pairShift, hinc', ← pairShift_add, add_neg_cancel, pairShift_zero]
      · rwa [(pairShift θ₀).norm_map]
  refine ⟨a_c, ha_c_pos, ψ, ξ, ?_, ⟨C_ξ, hC_ξ, hξ_bd⟩, ?_⟩
  · intro a ha
    have hω_pos : 0 < Ω_sym a := by linarith [(ha_closed a ha).2.2.2.1.1]
    have hP_sm := phib_solution_smooth_travelingWave hV₁ hV₂ hm.ne' hc_ne hω_pos.ne'
      (a • (ν_plus + a • ψ a)) (hPhib_sol a ha)
    have hωa : ω_c + a * ξ a = Ω_sym a := hω_eq a
    have hp_eq : (fun X : ℝ ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) ν_plus ((ω_c + a * ξ a) * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a) ((ω_c + a * ξ a) * X)) =
        fun X : ℝ ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (a • (ν_plus + a • ψ a)) (Ω_sym a * X) := by
      funext X; rw [hωa]
      simp only [evalSobolevPair_apply, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
        WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
        map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, pow_two]
      ext <;> ring
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)) := by
      refine contDiff_infty_evalSobolevPair (ψ a) fun n ↦ ?_
      obtain ⟨_, _, hln⟩ := h_lift_all n
      obtain ⟨ψ_n, hinc_n, _⟩ := hln a ha
      refine ⟨pairInclusion (by push_cast; linarith :
          (n : ℝ) + 2 ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n, ?_⟩
      rwa [pairInclusion_pairInclusion]
    have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun X : ℝ ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) ν_plus ((ω_c + a * ξ a) * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a) ((ω_c + a * ξ a) * X)) := by
      rw [hp_eq]; exact hP_sm.1.comp (contDiff_const.mul contDiff_id)
    have hXSym : a • (ν_plus + a • ψ a) ∈ XSym S := by
      rw [mem_XSym_iff]
      have hnp0 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) nub0 = 0 :=
        (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) ν_plus).1
          (ZcSpace_le_XScale 2 (by norm_num) κ m c hνp_mem)
      have hψ0 := ((mem_XcInfty_iff κ m c (ψ a)).1 (hψ_mem a)).1
      refine ⟨?_, ?_⟩
      · rw [map_smul, map_add, map_smul, inner_smul_left, inner_add_left, inner_smul_left,
          hnp0, hψ0]; ring
      · rw [map_smul, map_add, map_smul, hsym_pm.1, hψ_sym a ha]
    have hinner_np : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν_plus) = 0 := by
      have hψ_mem' := (mem_XcInfty_iff κ m c (ψ a)).1 (hψ_mem a)
      obtain ⟨c₁, c₂, hc12⟩ := Submodule.mem_span_pair.1
        ((mem_ZcSpace_iff κ m c ν_plus).1 hνp_mem)
      rw [← hc12, map_add, map_smul, map_smul, pairInclusion_nub1, pairInclusion_nub2,
        inner_add_right, inner_smul_right, inner_smul_right, hψ_mem'.2.1, hψ_mem'.2.2]; ring
    dsimp only
    refine ⟨hωa.symm ▸ hω_pos, hψ_sym a ha, hXSym, hψ_smooth, hp_smooth, ?_, ?_, hinner_np,
      hψ_mem a⟩
    · rw [hp_eq]; exact hP_sm.2.1
    · rw [hp_eq]; exact hP_sm.2.2
  · intro r hr
    obtain ⟨C_n, hCn, hln⟩ := h_lift_all (Nat.ceil r)
    have hle : r ≤ ((2 * Nat.ceil r + 2 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil r; push_cast; linarith
    refine ⟨C_n, hCn, fun a ha ↦ ?_⟩
    obtain ⟨ψ_n, hinc_n, hnorm_n⟩ := hln a ha
    refine ⟨pairInclusion hle ψ_n, ?_, ?_, (norm_pairInclusion_le hle ψ_n).trans hnorm_n⟩
    · rw [pairInclusion_pairInclusion,
        ← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (by push_cast; linarith : (2 : ℝ) ≤ ((2 * Nat.ceil r + 2 : ℕ) : ℝ)) ψ_n, hinc_n]
    · intro hr2; rw [pairInclusion_pairInclusion, hinc_n]

end SymmetricBifurcation

end Papers.arxiv_2412_17733
