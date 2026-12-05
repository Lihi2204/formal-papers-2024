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
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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
# Lyapunov–Schmidt Reduction and First Existence Proof for Dimer FPUT Waves

This module establishes under standard Lean axioms the infinite-dimensional and finite-dimensional
Lyapunov–Schmidt reductions for `2π`-periodic traveling waves in general heterogeneous dimer
Fermi–Pasta–Ulam–Tsingou lattices (`arXiv:2412.17733v1`), giving the first proof of the main
existence theorem (`thm: main`) and the solution structure lemmas of Section 3.5.

## Main declarations

* `Papers.arxiv_2412_17733.projYcCompl`, `FcInfty`, `Psib`, `lem_Psib`: infinite-dimensional
  Lyapunov–Schmidt operator, implicit solution branch `Psib`, and joint `C¹` regularity of
  `D_ν Psib` via `PhibFDerivFst`.
* `Papers.arxiv_2412_17733.Fc0`, `eqn_LS_3`, `Fc0DerivA`, `Hc`, `Ω_c`,
  `thm_main_via_lyapunovSchmidt`: finite-dimensional reduction, automatic `ν₂^c` orthogonality,
  factorization `Fc0 = a * Hc`, frequency branch `Ω_c`, and Proof 1 of `thm: main`.
* `Papers.arxiv_2412_17733.lem_soln_structure_1`, `eqn_transverse_on_nub2`, `tildeFcInfty`,
  `PsibInfty`, `lem_soln_structure_2`: phase-shift reduction to `a ν₁^c + ψ`, `H³` commutator
  derivation of transversality on `ν₂^c`, and smallness triviality in `X_c^∞`.

## Source correspondence

* `arXiv:2412.17733v1`, Theorem 1 (`thm: main`), Sections 3.3 (`sec: LS ID`, `lem: Psib`), 3.4
  (`sec: LS FD`, `eqn: LS 2`, `eqn: LS 3`), and 3.5 (`sec: the choice`, `lem: soln structure 1`,
  `eqn: transverse on nub2`, `lem: soln structure 2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace Interval NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Section 3.3: Infinite-dimensional Lyapunov–Schmidt decomposition -/

section InfiniteDimensionalLS

theorem mem_YcInfty_projYcCompl {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (η : SobolevPair 0) :
    (ContinuousLinearMap.id ℝ (SobolevPair 0) -
      (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) -
      projPi κ m c) η ∈ YcInfty κ m c := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  have h10 : inner ℝ (nub1 (s := 0) κ m c) nub0 = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ (nub2 (s := 0) κ m c) nub0 = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by
    rw [real_inner_comm]; exact h12
  rw [mem_YcInfty_iff]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, projPi_apply, inner_sub_left, inner_add_left, inner_smul_left,
    conj_trivial]
  refine ⟨by rw [h00, h10, h20, real_inner_comm (nub0 (s := 0)) η]; ring,
    by rw [h01, h11, h21]; ring, by rw [h02, h12, h22]; ring⟩

/-- Bounded projection from `SobolevPair 0` onto `YcInfty κ m c` subtracting the `{ν₀, ν₁^c, ν₂^c}`
components; on `YSpace` this coincides with `(1 - Π_c)`. -/
def projYcCompl {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    SobolevPair 0 →L[ℝ] YcInfty κ m c :=
  (ContinuousLinearMap.id ℝ (SobolevPair 0) -
    (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) -
    projPi κ m c).codRestrict (YcInfty κ m c) (mem_YcInfty_projYcCompl hκ hm hhet hc)

theorem projYcCompl_def {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    projYcCompl hκ hm hhet hc =
      (ContinuousLinearMap.id ℝ (SobolevPair 0) -
        (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) -
        projPi κ m c).codRestrict (YcInfty κ m c) (mem_YcInfty_projYcCompl hκ hm hhet hc) := by
  rfl

@[simp]
theorem coe_projYcCompl_apply {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (η : SobolevPair 0) :
    (projYcCompl hκ hm hhet hc η : SobolevPair 0) =
      η - inner ℝ η (nub0 (s := 0)) • nub0 - projPi κ m c η := by
  change (ContinuousLinearMap.id ℝ (SobolevPair 0) -
    (innerSL ℝ (nub0 (s := 0))).smulRight (nub0 (s := 0)) - projPi κ m c) η = _
  simp [innerSL_apply_apply, real_inner_comm]

theorem coe_projYcCompl_of_inner_nub0_eq_zero {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) {η : SobolevPair 0}
    (hη : inner ℝ η (nub0 (s := 0)) = 0) :
    (projYcCompl hκ hm hhet hc η : SobolevPair 0) = η - projPi κ m c η := by
  simp [coe_projYcCompl_apply, hη]

theorem projYcCompl_linL_at_criticalFreq {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (φ : SobolevPair 2) :
    (projYcCompl hκ hm hhet hc
      (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ) : SobolevPair 0) =
      linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ := by
  have h0 : inner ℝ (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ) nub0 = 0 :=
    (mem_YcInfty_iff κ m c _).1 (linL_mem_YcInfty κ m c φ) |>.1
  rw [coe_projYcCompl_of_inner_nub0_eq_zero hκ hm hhet hc h0, projPi_linL_eq_zero, sub_zero]

private def fcInftyArgCLM (κ m c : ℝ) :
    (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c →L[ℝ] SobolevPair 2 × ℝ :=
  (((ZcSpace (s := 2) κ m c).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    (XcInfty κ m c).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

private theorem fcInftyArgCLM_apply (κ m c : ℝ)
    (p : (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c) :
    fcInftyArgCLM κ m c p = (p.1.1.1 + p.2.1, p.1.2) := by
  rfl

/-- Infinite-dimensional Lyapunov–Schmidt map
`F_c^∞((ν, ω), ψ) = (1 - Π_c) Φ_c(ν + ψ, ω)` from `(Z_c × ℝ) × X_c^∞` to `Y_c^∞`. -/
def FcInfty (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c → YcInfty κ m c :=
  fun p ↦ projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c (p.1.1.1 + p.2.1) p.1.2)

theorem FcInfty_def (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    FcInfty V₁ V₂ hκ hm hhet hc =
      fun p ↦ projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c (p.1.1.1 + p.2.1) p.1.2) := by
  rfl

@[simp]
theorem FcInfty_apply (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (p : (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c) :
    FcInfty V₁ V₂ hκ hm hhet hc p =
      projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c (p.1.1.1 + p.2.1) p.1.2) := by
  rfl

theorem contDiff_FcInfty {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiff ℝ 1 (FcInfty V₁ V₂ hκ hm hhet hc) := by
  have heq : FcInfty V₁ V₂ hκ hm hhet hc =
      (projYcCompl hκ hm hhet hc) ∘ (fun q : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c q.1 q.2) ∘
        fcInftyArgCLM κ m c := by
    ext1 p; rfl
  rw [heq]
  exact (projYcCompl hκ hm hhet hc).contDiff.comp
    ((contDiff_Phib_of_contDiff_top hV₁ hV₂ m c).comp (fcInftyArgCLM κ m c).contDiff)

theorem FcInfty_zero {V₁ V₂ : ℝ → ℝ} (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (ω : ℝ) :
    FcInfty V₁ V₂ hκ hm hhet hc ((0, ω), 0) = 0 := by
  simp [FcInfty_apply, Phib_zero hV₁' hV₂']

private def dPsiFcInfty (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (q : (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c) :
    XcInfty κ m c →L[ℝ] YcInfty κ m c :=
  (projYcCompl hκ hm hhet hc).comp
    ((PhibFDerivFst V₁ V₂ m c (q.1.1.1 + q.2.1) q.1.2).comp (XcInfty κ m c).subtypeL)

private def dNuFcInfty (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (q : (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c) :
    ZcSpace (s := 2) κ m c →L[ℝ] YcInfty κ m c :=
  (projYcCompl hκ hm hhet hc).comp
    ((PhibFDerivFst V₁ V₂ m c (q.1.1.1 + q.2.1) q.1.2).comp (ZcSpace (s := 2) κ m c).subtypeL)

private theorem contDiff_dPsiFcInfty {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiff ℝ 1 (dPsiFcInfty V₁ V₂ hκ hm hhet hc) := by
  have hP := (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).comp
    (fcInftyArgCLM κ m c).contDiff
  exact (contDiff_const (c := projYcCompl hκ hm hhet hc)).clm_comp
    (hP.clm_comp (contDiff_const (c := (XcInfty κ m c).subtypeL)))

private theorem contDiff_dNuFcInfty {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiff ℝ 1 (dNuFcInfty V₁ V₂ hκ hm hhet hc) := by
  have hP := (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).comp
    (fcInftyArgCLM κ m c).contDiff
  exact (contDiff_const (c := projYcCompl hκ hm hhet hc)).clm_comp
    (hP.clm_comp (contDiff_const (c := (ZcSpace (s := 2) κ m c).subtypeL)))

private theorem fderiv_FcInfty_inr_eq {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (q : (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c) :
    fderiv ℝ (FcInfty V₁ V₂ hκ hm hhet hc) q ∘L
        .inr ℝ (ZcSpace (s := 2) κ m c × ℝ) (XcInfty κ m c) =
      dPsiFcInfty V₁ V₂ hκ hm hhet hc q := by
  have hP := (hasFDerivAt_Phib (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c
    (fcInftyArgCLM κ m c q)).comp q (fcInftyArgCLM κ m c).hasFDerivAt
  have hF := (projYcCompl hκ hm hhet hc).hasFDerivAt.comp q hP
  have hFc : FcInfty V₁ V₂ hκ hm hhet hc =
      (projYcCompl hκ hm hhet hc) ∘ (fun q : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c q.1 q.2) ∘
        fcInftyArgCLM κ m c :=
    rfl
  rw [hFc, hF.fderiv]
  ext1 ψ
  simp [dPsiFcInfty, fcInftyArgCLM_apply]

theorem fderiv_FcInfty_inr_at_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ}
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    fderiv ℝ (FcInfty V₁ V₂ hκ hm hhet hc) ((0, criticalFreq κ m c), 0) ∘L
        .inr ℝ (ZcSpace (s := 2) κ m c × ℝ) (XcInfty κ m c) =
      (linLEquiv hκ hm hhet hc).toContinuousLinearMap := by
  rw [fderiv_FcInfty_inr_eq hV₁ hV₂ hκ hm hhet hc]
  have hL0 : PhibFDerivFst V₁ V₂ m c 0 (criticalFreq κ m c) =
      linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) := by
    rw [← fderiv_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c 0 _,
      fderiv_Phib_zero (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) hV₁'' hV₂'']
  ext ψ : 2
  simp only [dPsiFcInfty, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, ZeroMemClass.coe_zero, add_zero, hL0, ContinuousLinearEquiv.coe_coe,
    linLEquiv_apply, coe_linLRestr_apply]
  exact projYcCompl_linL_at_criticalFreq hκ hm hhet hc ψ.1

theorem isInvertible_fderiv_FcInfty_inr_at_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ}
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    (fderiv ℝ (FcInfty V₁ V₂ hκ hm hhet hc) ((0, criticalFreq κ m c), 0) ∘L
      .inr ℝ (ZcSpace (s := 2) κ m c × ℝ) (XcInfty κ m c)).IsInvertible := by
  rw [fderiv_FcInfty_inr_at_zero hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Implicit infinite-dimensional Lyapunov–Schmidt branch `Psib : Z_c × ℝ → X_c^∞` solving
`FcInfty ((ν, ω), Psib (ν, ω)) = 0` near `(0, ω_c)`. -/
def Psib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ZcSpace (s := 2) κ m c × ℝ → XcInfty κ m c :=
  (contDiff_FcInfty hV₁ hV₂ hκ hm hhet hc).contDiffAt.implicitFunction (by simp)
    (isInvertible_fderiv_FcInfty_inr_at_zero hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)

theorem Psib_def {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc =
      (contDiff_FcInfty hV₁ hV₂ hκ hm hhet hc).contDiffAt.implicitFunction (by simp)
        (isInvertible_fderiv_FcInfty_inr_at_zero hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) := by
  rfl

private theorem linL_coe_zcSpace_eq_zero (κ m c : ℝ) {ν : SobolevPair 2}
    (hν : ν ∈ ZcSpace (s := 2) κ m c) :
    linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ν = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (by rwa [← mem_ZcSpace_iff])
  simp [map_add, map_smul, linL_nub1, linL_nub2]

/-- Properties of the implicit infinite-dimensional branch `Psib` (`lem: Psib`): local `C¹`
regularity, uniqueness, `(i)` orthogonality to `∂_x ν`, `(ii)` `Psib (0, ω) = 0`, `(iii)`
`D_ν Psib (0, ω_c) = 0`, and `(iv)` `D_ν Psib ∈ C¹(B((0, ω_c); δ_c))`. -/
theorem lem_Psib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    let ω_c := criticalFreq κ m c
    let Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
    ∃ δ_c > 0, ∃ ε_c > 0,
      ContDiffOn ℝ 1 Ψ (Metric.ball (0, ω_c) δ_c) ∧
      (∀ p ∈ Metric.ball (0, ω_c) δ_c,
        FcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p) = 0 ∧ ‖Ψ p‖ < ε_c) ∧
      (∀ p ∈ Metric.ball (0, ω_c) δ_c, ∀ ψ ∈ Metric.ball (0 : XcInfty κ m c) ε_c,
        FcInfty V₁ V₂ hκ hm hhet hc (p, ψ) = 0 → ψ = Ψ p) ∧
      (∀ p ∈ Metric.ball (0, ω_c) δ_c,
        inner ℝ (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2)
          (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.1.1) = 0) ∧
      (∀ ω : ℝ, ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, ω_c) δ_c → Ψ (0, ω) = 0) ∧
      fderiv ℝ (fun ν' ↦ Ψ (ν', ω_c)) 0 = 0 ∧
      ContDiffOn ℝ 1 (fun p : ZcSpace (s := 2) κ m c × ℝ ↦
        fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) p.1) (Metric.ball (0, ω_c) δ_c) := by
  dsimp only
  set ω_c := criticalFreq κ m c
  set F := FcInfty V₁ V₂ hκ hm hhet hc
  set Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hcdf : ContDiffAt ℝ (1 : WithTop ℕ∞) F ((0, ω_c), 0) :=
    (contDiff_FcInfty hV₁ hV₂ hκ hm hhet hc).contDiffAt
  have hinv0 : (fderiv ℝ F ((0, ω_c), 0) ∘L
      .inr ℝ (ZcSpace (s := 2) κ m c × ℝ) (XcInfty κ m c)).IsInvertible :=
    isInvertible_fderiv_FcInfty_inr_at_zero hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hF0 : F ((0, ω_c), 0) = 0 := FcInfty_zero hV₁' hV₂' hκ hm hhet hc ω_c
  have heq_iff := hcdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv0
  rw [Metric.eventually_nhds_iff_ball] at heq_iff
  obtain ⟨ε_c, hε_pos, huniq⟩ := heq_iff
  have hΨ_cd0 : ContDiffAt ℝ (1 : WithTop ℕ∞) Ψ (0, ω_c) :=
    hcdf.contDiffAt_implicitFunction (by simp) hinv0
  have hΨ_self : Ψ (0, ω_c) = 0 := hcdf.implicitFunction_apply_self (by simp) hinv0
  have hΨ_ev_cd : ∀ᶠ p in 𝓝 (0, ω_c), ContDiffAt ℝ (1 : WithTop ℕ∞) Ψ p :=
    hΨ_cd0.eventually (by simp)
  have hΨ_ev_eq : ∀ᶠ p in 𝓝 (0, ω_c), F (p, Ψ p) = 0 := by
    have hev := hcdf.eventually_apply_implicitFunction (by simp) hinv0
    change ∀ᶠ p in 𝓝 (0, ω_c), F (p, Ψ p) = F ((0, ω_c), 0) at hev
    rwa [hF0] at hev
  have hΨ_ev_norm : ∀ᶠ p in 𝓝 (0, ω_c), ‖Ψ p‖ < ε_c := by
    have ht : ContinuousAt Ψ (0, ω_c) := hΨ_cd0.continuousAt
    have hb : Metric.ball (0 : XcInfty κ m c) ε_c ∈ 𝓝 (Ψ (0, ω_c)) := by
      rw [hΨ_self]; exact Metric.ball_mem_nhds 0 hε_pos
    exact Filter.Eventually.mono (ht.preimage_mem_nhds hb) fun p hp ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact hp
  have hdPsi_inv : ∀ᶠ p in 𝓝 (0, ω_c),
      (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).IsInvertible := by
    have hinv_at : (dPsiFcInfty V₁ V₂ hκ hm hhet hc ((0, ω_c), Ψ (0, ω_c))).IsInvertible := by
      rw [hΨ_self, ← fderiv_FcInfty_inr_eq hV₁ hV₂ hκ hm hhet hc]
      exact hinv0
    have hcont : ContinuousAt (fun p ↦ dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)) (0, ω_c) :=
      (contDiff_dPsiFcInfty hV₁ hV₂ hκ hm hhet hc).continuous.continuousAt.comp
        (continuousAt_id.prodMk hΨ_cd0.continuousAt)
    exact hcont.eventually hinv_at.eventually_nhds
  have hall := (hΨ_ev_cd.and hΨ_ev_eq).and (hΨ_ev_norm.and hdPsi_inv)
  rw [Metric.eventually_nhds_iff_ball] at hall
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := hall
  let δ_c := min δ₀ ε_c
  have hδ_pos : 0 < δ_c := lt_min hδ₀_pos hε_pos
  have hsub : Metric.ball ((0 : ZcSpace (s := 2) κ m c), ω_c) δ_c ⊆
      Metric.ball ((0 : ZcSpace (s := 2) κ m c), ω_c) δ₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hcd_on : ContDiffOn ℝ 1 Ψ (Metric.ball (0, ω_c) δ_c) := fun p hp ↦
    (hball p (hsub hp)).1.1.contDiffWithinAt
  have hfeq_on : ∀ p ∈ Metric.ball (0, ω_c) δ_c, F (p, Ψ p) = 0 ∧ ‖Ψ p‖ < ε_c := fun p hp ↦
    ⟨(hball p (hsub hp)).1.2, (hball p (hsub hp)).2.1⟩
  have huniq_on : ∀ p ∈ Metric.ball (0, ω_c) δ_c, ∀ ψ ∈ Metric.ball (0 : XcInfty κ m c) ε_c,
      F (p, ψ) = 0 → ψ = Ψ p := by
    intro p hp ψ hψ hFp
    have hdist : (p, ψ) ∈ Metric.ball ((0, ω_c), (0 : XcInfty κ m c)) ε_c := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.1 hp).trans_le (min_le_right _ _), Metric.mem_ball.1 hψ⟩
    have hiff := huniq _ hdist
    rw [hF0] at hiff
    exact (hiff.1 hFp).symm
  have hi_ortho : ∀ p ∈ Metric.ball (0, ω_c) δ_c,
      inner ℝ (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2)
        (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.1.1) = 0 := by
    intro p hp
    have hF0p := (hfeq_on p hp).1
    have hpi : Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2 =
        projPi κ m c (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2) := by
      have h0 : (F (p, Ψ p) : SobolevPair 0) = 0 := congrArg Subtype.val hF0p
      rw [show F = FcInfty V₁ V₂ hκ hm hhet hc from rfl, FcInfty_apply,
        coe_projYcCompl_of_inner_nub0_eq_zero hκ hm hhet hc
          (inner_Phib_nub0_eq_zero V₁ V₂ m c _ _)] at h0
      exact sub_eq_zero.1 h0
    have h_ortho_full := inner_Phib_pairDeriv_eq_zero (hV₁.of_le (by norm_num))
      (hV₂.of_le (by norm_num)) m c (p.1.1 + (Ψ p).1) p.2
    have hpi_deriv : projPi κ m c (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (p.1.1 + (Ψ p).1)) =
        pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.1.1 := by
      have hΨ_mem : (Ψ p).1 ∈ XcScale 2 (by norm_num : (0 : ℝ) ≤ 2) κ m c := by
        rw [← XcInfty_def]; exact (Ψ p).2
      rw [projPi_def, projPiCLM_pairDeriv le_rfl (by norm_num : (0 : ℝ) + 1 ≤ 2), map_add,
        projPiCLM_eq_self_of_mem_ZcSpace (by norm_num) hκ hm hhet hc p.1.2,
        ((mem_XcScale_iff_projPiCLM (by norm_num : (0 : ℝ) ≤ 2) hκ hm hhet hc
          (Ψ p).1).1 hΨ_mem).2, add_zero]
    calc inner ℝ (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2)
          (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) p.1.1)
        = inner ℝ (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2)
            (projPi κ m c (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (p.1.1 + (Ψ p).1))) := by
            rw [hpi_deriv]
      _ = inner ℝ (projPi κ m c (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2))
            (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (p.1.1 + (Ψ p).1)) := by
            rw [← inner_projPi_left]
      _ = inner ℝ (Phib V₁ V₂ m c (p.1.1 + (Ψ p).1) p.2)
            (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (p.1.1 + (Ψ p).1)) := by
            rw [← hpi]
      _ = 0 := h_ortho_full
  have hii_zero : ∀ ω : ℝ, ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, ω_c) δ_c →
      Ψ (0, ω) = 0 := fun ω hω ↦
    (huniq_on (0, ω) hω 0 (Metric.mem_ball_self hε_pos)
      (FcInfty_zero hV₁' hV₂' hκ hm hhet hc ω)).symm
  have hformula : ∀ p ∈ Metric.ball (0, ω_c) δ_c,
      fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) p.1 =
        -((dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).inverse.comp
          (dNuFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p))) := by
    intro p hp
    have hcd_p : ContDiffAt ℝ (1 : WithTop ℕ∞) Ψ p := (hball p (hsub hp)).1.1
    have hdiff_p : DifferentiableAt ℝ Ψ p := hcd_p.differentiableAt (by simp)
    let g : ZcSpace (s := 2) κ m c → XcInfty κ m c := fun ν' ↦ Ψ (ν', p.2)
    have hdiff_g : DifferentiableAt ℝ g p.1 :=
      hdiff_p.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
    have hg_fd : HasFDerivAt g (fderiv ℝ g p.1) p.1 := hdiff_g.hasFDerivAt
    have harg : HasFDerivAt (fun ν' ↦ fcInftyArgCLM κ m c ((ν', p.2), g ν'))
        (((ZcSpace (s := 2) κ m c).subtypeL +
          (XcInfty κ m c).subtypeL.comp (fderiv ℝ g p.1)).prod (0 : _ →L[ℝ] ℝ)) p.1 := by
      have h1 : HasFDerivAt (fun ν' : ZcSpace (s := 2) κ m c ↦ ν'.1 + (g ν').1)
          ((ZcSpace (s := 2) κ m c).subtypeL +
            (XcInfty κ m c).subtypeL.comp (fderiv ℝ g p.1)) p.1 :=
        (ZcSpace (s := 2) κ m c).subtypeL.hasFDerivAt.add
          ((XcInfty κ m c).subtypeL.hasFDerivAt.comp p.1 hg_fd)
      exact h1.prodMk (hasFDerivAt_const p.2 p.1)
    have hP_fd : HasFDerivAt (fun ν' ↦ F ((ν', p.2), g ν'))
        (dNuFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p) +
          (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).comp (fderiv ℝ g p.1)) p.1 := by
      have hP := (hasFDerivAt_Phib (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c
        (fcInftyArgCLM κ m c (p, Ψ p))).comp p.1 harg
      refine ((projYcCompl hκ hm hhet hc).hasFDerivAt.comp p.1 hP).congr_fderiv ?_
      ext1 dν
      simp only [dNuFcInfty, dPsiFcInfty, g, fcInftyArgCLM_apply,
        add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, zero_apply, zero_smul, add_zero, map_add]
    have hev0 : (fun ν' ↦ F ((ν', p.2), g ν')) =ᶠ[𝓝 p.1] fun _ ↦ 0 := by
      have hmem : (fun ν' ↦ (ν', p.2)) ⁻¹' Metric.ball (0, ω_c) δ_c ∈ 𝓝 p.1 :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hp)
      exact Eventually.mono hmem fun ν' hν' ↦ (hfeq_on (ν', p.2) hν').1
    have hzero_fd : fderiv ℝ (fun ν' ↦ F ((ν', p.2), g ν')) p.1 = 0 := by
      rw [hev0.fderiv_eq]; exact fderiv_const_apply (0 : YcInfty κ m c)
    rw [hP_fd.fderiv] at hzero_fd
    have hcomp_eq : (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).comp (fderiv ℝ g p.1) =
        -dNuFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p) :=
      eq_neg_of_add_eq_zero_right hzero_fd
    have hinv_p := (hball p (hsub hp)).2.2
    calc fderiv ℝ g p.1
        = (ContinuousLinearMap.id ℝ (XcInfty κ m c)).comp (fderiv ℝ g p.1) := by simp
      _ = ((dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).inverse.comp
            (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p))).comp (fderiv ℝ g p.1) := by
          rw [hinv_p.inverse_comp_self]
      _ = (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).inverse.comp
            ((dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).comp (fderiv ℝ g p.1)) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = -((dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).inverse.comp
            (dNuFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p))) := by
          rw [hcomp_eq, ContinuousLinearMap.comp_neg]
  have hiii_zero : fderiv ℝ (fun ν' ↦ Ψ (ν', ω_c)) 0 = 0 := by
    have h0_mem : ((0 : ZcSpace (s := 2) κ m c), ω_c) ∈ Metric.ball (0, ω_c) δ_c :=
      Metric.mem_ball_self hδ_pos
    rw [hformula (0, ω_c) h0_mem, hΨ_self]
    have hNu0 : dNuFcInfty V₁ V₂ hκ hm hhet hc ((0, ω_c), 0) = 0 := by
      have hL0 : PhibFDerivFst V₁ V₂ m c 0 ω_c = linL 0 2 (by norm_num) κ m c ω_c := by
        rw [← fderiv_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c 0 _,
          fderiv_Phib_zero (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) hV₁'' hV₂'']
      ext1 ν
      simp only [dNuFcInfty, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, ZeroMemClass.coe_zero, add_zero, hL0, zero_apply]
      rw [linL_coe_zcSpace_eq_zero κ m c ν.2, map_zero]
    rw [hNu0, ContinuousLinearMap.comp_zero, neg_zero]
  have hiv_cd : ContDiffOn ℝ 1 (fun p : ZcSpace (s := 2) κ m c × ℝ ↦
      fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) p.1) (Metric.ball (0, ω_c) δ_c) := by
    have hpair : ContDiffOn ℝ 1 (fun p ↦ (p, Ψ p)) (Metric.ball (0, ω_c) δ_c) :=
      contDiffOn_id.prodMk hcd_on
    have hA : ContDiffOn ℝ 1 (fun p ↦ dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p))
        (Metric.ball (0, ω_c) δ_c) :=
      (contDiff_dPsiFcInfty hV₁ hV₂ hκ hm hhet hc).comp_contDiffOn hpair
    have hB : ContDiffOn ℝ 1 (fun p ↦ dNuFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p))
        (Metric.ball (0, ω_c) δ_c) :=
      (contDiff_dNuFcInfty hV₁ hV₂ hκ hm hhet hc).comp_contDiffOn hpair
    have hAinv : ContDiffOn ℝ 1 (fun p ↦ (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)).inverse)
        (Metric.ball (0, ω_c) δ_c) := by
      intro p hp
      have hg : ContDiffAt ℝ 1 ContinuousLinearMap.inverse
          (dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)) :=
        (hball p (hsub hp)).2.2.contDiffAt_map_inverse
      have hf : ContDiffAt ℝ 1 (fun p ↦ dPsiFcInfty V₁ V₂ hκ hm hhet hc (p, Ψ p)) p :=
        (hA p hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
      exact (hg.comp p hf).contDiffWithinAt
    exact ((hAinv.clm_comp hB).neg).congr hformula
  exact ⟨δ_c, hδ_pos, ε_c, hε_pos, hcd_on, hfeq_on, huniq_on, hi_ortho, hii_zero, hiii_zero,
    hiv_cd⟩

end InfiniteDimensionalLS

/-! ### Section 3.4: Finite-dimensional reduction and Proof 1 of `thm: main` -/

section FiniteDimensionalLS

/-- Finite-dimensional Lyapunov–Schmidt scalar equation
`F_c^0(a, ω) = ⟨Φ_c(a ν₁^c + Ψ_c(a ν₁^c, ω), ω), ν₁^c⟩`. -/
def Fc0 {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (p : ℝ × ℝ) : ℝ :=
  let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  inner ℝ (Phib V₁ V₂ m c (p.1 • nub1 κ m c +
      (Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (p.1 • n1, p.2)).1) p.2)
    (nub1 (s := 0) κ m c)

theorem Fc0_def {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (p : ℝ × ℝ) :
    Fc0 hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc p =
      inner ℝ (Phib V₁ V₂ m c (p.1 • nub1 κ m c +
          (Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
            (p.1 • ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩, p.2)).1) p.2)
        (nub1 (s := 0) κ m c) := by
  rfl

/-- Automatic vanishing of the `ν₂^c` projection component (`eqn: LS 3`) from `lem: Psib (i)`. -/
theorem eqn_LS_3_of_inner_pairDeriv {V₁ V₂ : ℝ → ℝ} (hV₁' : deriv V₁ 0 = 0)
    (hV₂' : deriv V₂ 0 = 0) {κ m c : ℝ} {ψ : SobolevPair 2} {a ω : ℝ}
    (h0 : a = 0 → ψ = 0)
    (hpd : inner ℝ (Phib V₁ V₂ m c (a • nub1 κ m c + ψ) ω)
      (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (a • nub1 (s := 2) κ m c)) = 0) :
    inner ℝ (Phib V₁ V₂ m c (a • nub1 κ m c + ψ) ω) (nub2 (s := 0) κ m c) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [h0 rfl, Phib_zero hV₁' hV₂']
  · have hd : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (a • nub1 (s := 2) κ m c) =
        (-a) • nub2 (s := 0) κ m c := by
      rw [map_smul, pairDeriv_nub1, smul_neg, neg_smul]
    rw [hd, inner_smul_right, mul_eq_zero] at hpd
    exact hpd.resolve_left (neg_ne_zero.2 ha)

/-- Automatic vanishing (`eqn: LS 3`) on a neighborhood of `(0, ω_c)`. -/
theorem eqn_LS_3 {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
    ∃ r_c > 0, ∀ a ω : ℝ, |a| < r_c → |ω - criticalFreq κ m c| < r_c →
      inner ℝ (Phib V₁ V₂ m c (a • nub1 κ m c +
          (Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a • n1, ω)).1) ω)
        (nub2 (s := 0) κ m c) = 0 := by
  dsimp only
  obtain ⟨δ_c, hδ_c, _, _, _, _, _, hi, hii, _, _⟩ :=
    lem_Psib hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let r_c := δ_c / max 1 ‖n1‖
  have hr_pos : 0 < r_c := div_pos hδ_c (lt_max_of_lt_left zero_lt_one)
  refine ⟨r_c, hr_pos, fun a ω ha hω ↦ ?_⟩
  have hmem : (a • n1, ω) ∈ Metric.ball (0, criticalFreq κ m c) δ_c := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq]
    refine ⟨?_, hω.trans_le (div_le_self hδ_c.le (le_max_left _ _))⟩
    calc ‖a • n1‖ = |a| * ‖n1‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |a| * max 1 ‖n1‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg a)
      _ < r_c * max 1 ‖n1‖ := mul_lt_mul_of_pos_right ha (lt_max_of_lt_left zero_lt_one)
      _ = δ_c := div_mul_cancel₀ _ (lt_max_of_lt_left zero_lt_one).ne'
  refine eqn_LS_3_of_inner_pairDeriv hV₁' hV₂' (fun h0 ↦ ?_) ?_
  · subst h0
    have h0m : ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, criticalFreq κ m c) δ_c := by
      simpa using hmem
    simp [hii ω h0m]
  · exact hi (a • n1, ω) hmem

private theorem phib_eq_zero_of_FcInfty_of_inners {V₁ V₂ : ℝ → ℝ}
    {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) {ν : ZcSpace (s := 2) κ m c} {ψ : XcInfty κ m c}
    {ω : ℝ} (hF : FcInfty V₁ V₂ hκ hm hhet hc ((ν, ω), ψ) = 0)
    (h1 : inner ℝ (Phib V₁ V₂ m c (ν.1 + ψ.1) ω) (nub1 (s := 0) κ m c) = 0)
    (h2 : inner ℝ (Phib V₁ V₂ m c (ν.1 + ψ.1) ω) (nub2 (s := 0) κ m c) = 0) :
    Phib V₁ V₂ m c (ν.1 + ψ.1) ω = 0 := by
  have hval : (FcInfty V₁ V₂ hκ hm hhet hc ((ν, ω), ψ) : SobolevPair 0) = 0 :=
    congrArg Subtype.val hF
  rw [FcInfty_apply, coe_projYcCompl_of_inner_nub0_eq_zero hκ hm hhet hc
    (inner_Phib_nub0_eq_zero V₁ V₂ m c _ _), projPi_apply, h1, h2, zero_smul, zero_smul,
    add_zero, sub_zero] at hval
  exact hval

/-- Explicit `a`-derivative integrand `D_a F_c^0(a, ω)` via `PhibFDerivFst` and `D_ν Psib`. -/
def Fc0DerivA {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (p : ℝ × ℝ) : ℝ :=
  let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let q : ZcSpace (s := 2) κ m c × ℝ := (p.1 • n1, p.2)
  inner ℝ
    (PhibFDerivFst V₁ V₂ m c (p.1 • nub1 κ m c +
        (Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc q).1) p.2
      (nub1 κ m c +
        (fderiv ℝ (fun ν' ↦ Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (ν', p.2)) q.1 n1).1))
    (nub1 (s := 0) κ m c)

/-- Factored finite-dimensional bifurcation function `H_c(a, ω) = ∫_0^1 D_a F_c^0(a α, ω) dα`. -/
def Hc {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (p : ℝ × ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, Fc0DerivA hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (p.1 * α, p.2)

theorem Hc_def {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (p : ℝ × ℝ) :
    Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc p =
      ∫ α in (0 : ℝ)..1, Fc0DerivA hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (p.1 * α, p.2) := by
  rfl

private theorem norm_nub1_ge_one {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    1 ≤ ‖nub1 (s := 2) κ m c‖ := by
  have h11 := (nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne').2.1
  have hnorm0 : ‖nub1 (s := 0) κ m c‖ = 1 := by
    have hsq : ‖nub1 (s := 0) κ m c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; exact h11
    nlinarith [norm_nonneg (nub1 (s := 0) κ m c)]
  calc (1 : ℝ) = ‖nub1 (s := 0) κ m c‖ := hnorm0.symm
    _ = ‖pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nub1 (s := 2) κ m c)‖ := by
        rw [pairInclusion_nub1]
    _ ≤ ‖nub1 (s := 2) κ m c‖ := norm_pairInclusion_le _ _

private theorem Hc_properties {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    let ω_c := criticalFreq κ m c
    let H := Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
    ∃ r_c > 0,
      ContDiffOn ℝ 1 H (Metric.ball (0, ω_c) r_c) ∧
      (∀ p ∈ Metric.ball (0, ω_c) r_c,
        Fc0 hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc p = p.1 * H p) ∧
      H (0, ω_c) = 0 ∧
      HasDerivAt (fun ω ↦ H (0, ω))
        (inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω_c (nub1 κ m c))
          (nub1 (s := 0) κ m c)) ω_c := by
  dsimp only
  set ω_c := criticalFreq κ m c
  set Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  set F0 := Fc0 hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  set dF0 := Fc0DerivA hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  set H := Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  obtain ⟨δ_c, hδ_c, _, _, hcd_Ψ, _, _, _, hii_zero, hiii_zero, hcd_DΨ⟩ :=
    lem_Psib hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hn1_ge : (1 : ℝ) ≤ ‖n1‖ := norm_nub1_ge_one hκ hm hhet hc
  have hn1_pos : 0 < ‖n1‖ := zero_lt_one.trans_le hn1_ge
  let r_c := δ_c / ‖n1‖
  have hr_pos : 0 < r_c := div_pos hδ_c hn1_pos
  have hr_le : r_c ≤ δ_c := div_le_self hδ_c.le hn1_ge
  let toQ : ℝ × ℝ → ZcSpace (s := 2) κ m c × ℝ := fun p ↦ (p.1 • n1, p.2)
  have htoQ_cd : ContDiff ℝ (1 : WithTop ℕ∞) toQ :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have htoQ_maps : Set.MapsTo toQ (Metric.ball (0, ω_c) r_c) (Metric.ball (0, ω_c) δ_c) := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq] at hp ⊢
    refine ⟨?_, hp.2.trans_le hr_le⟩
    calc ‖p.1 • n1‖ = |p.1| * ‖n1‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < r_c * ‖n1‖ := mul_lt_mul_of_pos_right hp.1 hn1_pos
      _ = δ_c := div_mul_cancel₀ _ hn1_pos.ne'
  have hdF0_cd : ContDiffOn ℝ (1 : ℕ∞) dF0 (Metric.ball (0, ω_c) r_c) := by
    have hΨ_q : ContDiffOn ℝ 1 (fun p ↦ Ψ (toQ p)) (Metric.ball (0, ω_c) r_c) :=
      hcd_Ψ.comp htoQ_cd.contDiffOn htoQ_maps
    have hDΨ_q : ContDiffOn ℝ 1
        (fun p ↦ fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (toQ p).1) (Metric.ball (0, ω_c) r_c) :=
      hcd_DΨ.comp htoQ_cd.contDiffOn htoQ_maps
    have harg1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 • nub1 (s := 2) κ m c + (Ψ (toQ p)).1)
        (Metric.ball (0, ω_c) r_c) :=
      (contDiff_fst.smul contDiff_const).contDiffOn.add
        ((XcInfty κ m c).subtypeL.contDiff.comp_contDiffOn hΨ_q)
    have hP_q : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ PhibFDerivFst V₁ V₂ m c (p.1 • nub1 κ m c + (Ψ (toQ p)).1) p.2)
        (Metric.ball (0, ω_c) r_c) :=
      (contDiff_PhibFDerivFst_of_contDiff_top hV₁ hV₂ m c).comp_contDiffOn
        (harg1.prodMk contDiff_snd.contDiffOn)
    have harg2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        nub1 (s := 2) κ m c + (fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (toQ p).1 n1).1)
        (Metric.ball (0, ω_c) r_c) :=
      contDiffOn_const.add ((XcInfty κ m c).subtypeL.contDiff.comp_contDiffOn
        (hDΨ_q.clm_apply contDiffOn_const))
    have hev : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        innerSL ℝ (nub1 (s := 0) κ m c)
          (PhibFDerivFst V₁ V₂ m c (p.1 • nub1 κ m c + (Ψ (toQ p)).1) p.2
            (nub1 κ m c + (fderiv ℝ (fun ν' ↦ Ψ (ν', p.2)) (toQ p).1 n1).1)))
        (Metric.ball (0, ω_c) r_c) :=
      (innerSL ℝ (nub1 (s := 0) κ m c)).contDiff.comp_contDiffOn (hP_q.clm_apply harg2)
    refine hev.congr fun p _ ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm]
    rfl
  have hH_cd : ContDiffOn ℝ 1 H (Metric.ball (0, ω_c) r_c) := by
    let f : (ℝ × ℝ) → ℝ → ℝ := fun p α ↦ dF0 (p.1 * α, p.2)
    have hmul_maps : Set.MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * q.2, q.1.2))
        (Metric.ball (0, ω_c) r_c ×ˢ [[(0 : ℝ), 1]]) (Metric.ball (0, ω_c) r_c) := by
      rintro ⟨⟨a, ω⟩, α⟩ ⟨hp, hα⟩
      rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hα
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp ⊢
      refine ⟨?_, hp.2⟩
      rw [abs_mul, abs_of_nonneg hα.1]
      exact (mul_le_of_le_one_right (abs_nonneg a) hα.2).trans_lt hp.1
    have hf_cd : ContDiffOn ℝ (1 : ℕ∞) f.uncurry
        (Metric.ball (0, ω_c) r_c ×ˢ [[(0 : ℝ), 1]]) :=
      hdF0_cd.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd).contDiffOn
        hmul_maps
    exact hf_cd.parametric_intervalIntegral Metric.isOpen_ball
  have hdF0_deriv : ∀ p ∈ Metric.ball (0, ω_c) r_c,
      HasDerivAt (fun t ↦ F0 (t, p.2)) (dF0 p) p.1 := by
    intro ⟨a, ω⟩ hp
    have hq_mem : toQ (a, ω) ∈ Metric.ball (0, ω_c) δ_c := htoQ_maps hp
    have hΨ_diff : DifferentiableAt ℝ Ψ (toQ (a, ω)) :=
      ((hcd_Ψ.contDiffWithinAt hq_mem).contDiffAt
        (Metric.isOpen_ball.mem_nhds hq_mem)).differentiableAt one_ne_zero
    have hg_diff : DifferentiableAt ℝ (fun ν' ↦ Ψ (ν', ω)) (a • n1) :=
      hΨ_diff.comp (a • n1) (differentiableAt_id.prodMk (differentiableAt_const ω))
    have hg_line : HasDerivAt (fun t ↦ Ψ (t • n1, ω))
        (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) (a • n1) n1) a := by
      have hf : HasFDerivAt (fun t : ℝ ↦ t • n1)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight n1) a :=
        (hasFDerivAt_id a).smul_const n1
      refine (hg_diff.hasFDerivAt.comp a hf).hasDerivAt.congr_deriv ?_
      simp
    have hφ_line : HasDerivAt (fun t ↦ t • nub1 (s := 2) κ m c + (Ψ (t • n1, ω)).1)
        (nub1 κ m c + (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) (a • n1) n1).1) a :=
      ((((hasDerivAt_id' a).smul_const (nub1 (s := 2) κ m c)).congr_deriv
        (one_smul ℝ _)).add
        ((XcInfty κ m c).subtypeL.hasFDerivAt.comp_hasDerivAt a hg_line))
    have hP_line := (hasFDerivAt_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c
      (a • nub1 κ m c + (Ψ (a • n1, ω)).1) ω).comp_hasDerivAt a hφ_line
    have hinn := (innerSL ℝ (nub1 (s := 0) κ m c)).hasFDerivAt.comp_hasDerivAt a hP_line
    refine (hinn.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [Function.comp_apply, Function.comp_apply, innerSL_apply_apply, real_inner_comm]; rfl
    · rw [innerSL_apply_apply, real_inner_comm]; rfl
  have hF0_eq : ∀ p ∈ Metric.ball (0, ω_c) r_c, F0 p = p.1 * H p := by
    rintro ⟨a, ω⟩ hp
    have hmaps_α : ∀ α ∈ [[(0 : ℝ), 1]], (a * α, ω) ∈ Metric.ball (0, ω_c) r_c := by
      intro α hα
      rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hα
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp ⊢
      exact ⟨by rw [abs_mul, abs_of_nonneg hα.1]; exact (mul_le_of_le_one_right
        (abs_nonneg a) hα.2).trans_lt hp.1, hp.2⟩
    have hderiv_α : ∀ α ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun β ↦ F0 (a * β, ω)) (a * dF0 (a * α, ω)) α := by
      intro α hα
      have hlin : HasDerivAt (fun β : ℝ ↦ a * β) a α := by
        simpa using (hasDerivAt_id α).const_mul a
      have hc := (hdF0_deriv (a * α, ω) (hmaps_α α hα)).scomp α hlin
      exact hc.congr_deriv (by simp [smul_eq_mul])
    have hint_cont : ContinuousOn (fun α ↦ a * dF0 (a * α, ω)) (Set.uIcc 0 1) :=
      continuousOn_const.mul (hdF0_cd.continuousOn.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn hmaps_α)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_α
      hint_cont.intervalIntegrable
    have h0_mem : ((0 : ℝ), ω) ∈ Metric.ball ((0 : ℝ), ω_c) r_c := by
      simpa only [mul_zero] using hmaps_α 0 Set.left_mem_uIcc
    have hF0_zero : F0 (0, ω) = 0 := by
      have h0_δ : ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, ω_c) δ_c := by
        simpa [toQ] using htoQ_maps h0_mem
      simp [F0, Fc0, hii_zero ω h0_δ, Phib_zero hV₁' hV₂']
    rw [mul_one, mul_zero, hF0_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hH_zero_snd : ∀ ω : ℝ, |ω - ω_c| < r_c →
      H (0, ω) = inner ℝ (linL 0 2 (by norm_num) κ m c ω
        (nub1 κ m c + (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) 0 n1).1)) (nub1 (s := 0) κ m c) := by
    intro ω hω
    have h0_δ : ((0 : ZcSpace (s := 2) κ m c), ω) ∈ Metric.ball (0, ω_c) δ_c := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ_c, by simpa [Real.dist_eq] using hω.trans_le hr_le⟩
    have hL0 : PhibFDerivFst V₁ V₂ m c 0 ω = linL 0 2 (by norm_num) κ m c ω := by
      rw [← fderiv_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c 0 _,
        fderiv_Phib_zero (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) hV₁'' hV₂'']
    rw [show H (0, ω) = ∫ α in (0 : ℝ)..1,
      Fc0DerivA hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (0 * α, ω) from rfl]
    simp only [Fc0DerivA, zero_mul, zero_smul, add_zero, hii_zero ω h0_δ, Submodule.coe_zero, hL0]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hH0 : H (0, ω_c) = 0 := by
    rw [hH_zero_snd ω_c (by simpa using hr_pos),
      show fderiv ℝ (fun ν' ↦ Ψ (ν', ω_c)) 0 = 0 from hiii_zero,
      zero_apply, Submodule.coe_zero, add_zero, linL_nub1, inner_zero_left]
  have hH_deriv : HasDerivAt (fun ω ↦ H (0, ω))
      (inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω_c (nub1 κ m c))
        (nub1 (s := 0) κ m c)) ω_c := by
    let v : ℝ → SobolevPair 2 :=
      fun ω ↦ nub1 κ m c + (fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) 0 n1).1
    have hv_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) v ω_c := by
      have h0ω : ((0 : ZcSpace (s := 2) κ m c), ω_c) ∈ Metric.ball (0, ω_c) δ_c :=
        Metric.mem_ball_self hδ_c
      have hDΨ_at := (hcd_DΨ _ h0ω).contDiffAt (Metric.isOpen_ball.mem_nhds h0ω)
      have hDΨ_ω : ContDiffAt ℝ (1 : WithTop ℕ∞)
          (fun ω ↦ fderiv ℝ (fun ν' ↦ Ψ (ν', ω)) 0) ω_c :=
        hDΨ_at.comp ω_c (contDiffAt_const.prodMk contDiffAt_id)
      exact contDiffAt_const.add
        ((XcInfty κ m c).subtypeL.contDiff.contDiffAt.comp _ (hDΨ_ω.clm_apply contDiffAt_const))
    have hv_diff : DifferentiableAt ℝ v ω_c := hv_cd.differentiableAt (by simp)
    have hL_deriv : HasDerivAt (fun ω ↦ linL 0 2 (by norm_num) κ m c ω)
        (linLPrime 0 2 (by norm_num) κ m c ω_c) ω_c :=
      hasDerivAt_linL 0 2 (by norm_num) κ m c ω_c
    have hLv := hL_deriv.clm_apply hv_diff.hasDerivAt
    have hv0 : v ω_c = nub1 κ m c := by
      dsimp only [v]
      rw [show fderiv ℝ (fun ν' ↦ Ψ (ν', ω_c)) 0 = 0 from hiii_zero,
        zero_apply, Submodule.coe_zero, add_zero]
    rw [hv0] at hLv
    have hinn := (innerSL ℝ (nub1 (s := 0) κ m c)).hasFDerivAt.comp_hasDerivAt ω_c hLv
    have hkill : inner ℝ (linL 0 2 (by norm_num) κ m c ω_c (deriv v ω_c))
        (nub1 (s := 0) κ m c) = 0 := by
      have hsym := inner_linL_eq 2 le_rfl κ m c ω_c (deriv v ω_c) (nub1 κ m c)
      rw [pairInclusion_nub1, linL_nub1, inner_zero_right] at hsym
      exact hsym
    have hev : (fun ω ↦ H (0, ω)) =ᶠ[𝓝 ω_c]
        (⇑(innerSL ℝ (nub1 (s := 0) κ m c)) ∘ fun y ↦ (linL 0 2 (by norm_num) κ m c y) (v y)) :=
      Eventually.mono (Metric.ball_mem_nhds ω_c hr_pos) fun ω hω ↦ by
        dsimp only [Function.comp_apply]
        rw [innerSL_apply_apply, real_inner_comm]
        exact hH_zero_snd ω (by simpa [Real.dist_eq] using hω)
    refine (hinn.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [innerSL_apply_apply, real_inner_comm, inner_add_left, hkill, add_zero]
  exact ⟨r_c, hr_pos, hH_cd, hF0_eq, hH0, hH_deriv⟩

theorem contDiffAt_Hc {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiffAt ℝ (1 : WithTop ℕ∞) (Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)
      (0, criticalFreq κ m c) := by
  obtain ⟨r_c, hr_pos, hcd, _, _, _⟩ :=
    Hc_properties hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  exact (hcd _ (Metric.mem_ball_self hr_pos)).contDiffAt (Metric.ball_mem_nhds _ hr_pos)

theorem isInvertible_fderiv_Hc_inr {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    (fderiv ℝ (Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) (0, criticalFreq κ m c) ∘L
      .inr ℝ ℝ ℝ).IsInvertible := by
  obtain ⟨r_c, hr_pos, hcd, _, _, hderiv⟩ :=
    Hc_properties hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hdiff : DifferentiableAt ℝ (Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)
      (0, criticalFreq κ m c) :=
    ((hcd _ (Metric.mem_ball_self hr_pos)).contDiffAt
      (Metric.ball_mem_nhds _ hr_pos)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun ω ↦ Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (0, ω))
      (fderiv ℝ (Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) (0, criticalFreq κ m c) ∘L
        .inr ℝ ℝ ℝ) (criticalFreq κ m c) :=
    hdiff.hasFDerivAt.comp (criticalFreq κ m c)
      ((hasFDerivAt_const 0 _).prodMk (hasFDerivAt_id _))
  set T := fderiv ℝ (Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) (0, criticalFreq κ m c) ∘L
    .inr ℝ ℝ ℝ
  let d := inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
    (nub1 (s := 0) κ m c)
  have hd_eq : T 1 = d := by
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.unique hderiv.hasFDerivAt)
    simpa [T, d] using h1
  have hd_ne : d ≠ 0 := (inner_linLPrime_nub1_self_lt_zero hκ hm hhet hc).ne
  have hT_eq : T = d • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    have hmul : T t = t * T 1 := by simpa [smul_eq_mul] using T.map_smul t 1
    rw [hmul, hd_eq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
  rw [hT_eq]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · refine ContinuousLinearMap.ext fun t ↦ ?_
    simp [← mul_assoc, inv_mul_cancel₀ hd_ne]
  · refine ContinuousLinearMap.ext fun t ↦ ?_
    simp [← mul_assoc, mul_inv_cancel₀ hd_ne]

/-- Implicit frequency branch `Ω_c : ℝ → ℝ` solving `H_c(a, Ω_c a) = 0` near `(0, ω_c)`. -/
def Ω_c {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) : ℝ → ℝ :=
  (contDiffAt_Hc hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc).implicitFunction (by simp)
    (isInvertible_fderiv_Hc_inr hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc)

theorem Ω_c_def {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc =
      (contDiffAt_Hc hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc).implicitFunction (by simp)
        (isInvertible_fderiv_Hc_inr hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc) := by
  rfl

theorem Ω_c_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc 0 = criticalFreq κ m c :=
  (contDiffAt_Hc hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc).implicitFunction_apply_self
    (by simp) (isInvertible_fderiv_Hc_inr hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc)

theorem contDiffAt_Ω_c {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiffAt ℝ (1 : WithTop ℕ∞) (Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc) 0 :=
  (contDiffAt_Hc hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc).contDiffAt_implicitFunction
    (by simp) (isInvertible_fderiv_Hc_inr hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc)

theorem eventually_Hc_Ω_c {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
        (a, Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc a) = 0 := by
  obtain ⟨_, _, _, _, hH0, _⟩ := Hc_properties hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hev := (contDiffAt_Hc hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
    ).eventually_apply_implicitFunction
    (by simp) (isInvertible_fderiv_Hc_inr hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc)
  simpa [hH0, Ω_c_def] using hev

private theorem ls_branch_bounds {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ) :
    let ω_c : ℝ := criticalFreq κ m c
    let Ω : ℝ → ℝ := Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
    let Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
    let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
    ∃ a₀ > 0, ∃ C_ψ > 0, ∃ C_ξ > 0,
      let ψ : ℝ → SobolevPair 2 := fun a ↦ if a = 0 then 0 else a⁻¹ ^ 2 • (Ψ (a • n1, Ω a)).1
      let ξ : ℝ → ℝ := fun a ↦ if a = 0 then 0 else a⁻¹ * (Ω a - ω_c)
      (∀ a : ℝ, criticalFreq κ m c + a * ξ a = Ω a) ∧
      (∀ a : ℝ, ψ a ∈ XcInfty κ m c) ∧
      (∀ a : ℝ, |a| ≤ a₀ → |ξ a| ≤ C_ξ) ∧
      (∀ a : ℝ, |a| ≤ a₀ → ‖ψ a‖ ≤ C_ψ) ∧
      (∀ a : ℝ, |a| ≤ a₀ → ω_c / 2 ≤ Ω a ∧ Ω a ≤ 3 * ω_c / 2) ∧
      (∀ a : ℝ, |a| ≤ a₀ → Phib V₁ V₂ m c (a • (nub1 κ m c + a • ψ a)) (Ω a) = 0) := by
  set ω_c := criticalFreq κ m c
  set Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  set Ω := Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  obtain ⟨δ_c, hδ_c, _, _, hcd_Ψ, hfeq_Ψ, _, hi_Ψ, hii_Ψ, hiii_Ψ, hcd_DΨ⟩ :=
    lem_Psib hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨r_c, hr_pos, _, hF0_eq, _, _⟩ :=
    Hc_properties hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hω_c_pos : 0 < ω_c := criticalFreq_pos hκ hm hhet hc
  have hΩ0 : Ω 0 = ω_c := Ω_c_zero hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hΩ_cd := contDiffAt_Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  obtain ⟨K_Ω, t_Ω, ht_Ω, hlip_Ω⟩ := hΩ_cd.exists_lipschitzOnWith
  have h0_mem_tΩ : (0 : ℝ) ∈ t_Ω := mem_of_mem_nhds ht_Ω
  have hDΨ0 : ContDiffAt ℝ (1 : WithTop ℕ∞)
      (fun q : ZcSpace (s := 2) κ m c × ℝ ↦ fderiv ℝ (fun ν' ↦ Ψ (ν', q.2)) q.1) (0, ω_c) :=
    (hcd_DΨ (0, ω_c) (Metric.mem_ball_self hδ_c)).contDiffAt (Metric.ball_mem_nhds _ hδ_c)
  obtain ⟨K_D, t_D, ht_D, hlip_D⟩ := hDΨ0.exists_lipschitzOnWith
  have h0_mem_tD : ((0 : ZcSpace (s := 2) κ m c), ω_c) ∈ t_D := mem_of_mem_nhds ht_D
  have hev_H := eventually_Hc_Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  have hev_tD : ∀ᶠ a : ℝ in 𝓝 0, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ((a * α) • n1, Ω a) ∈ t_D ∩ Metric.ball (0, ω_c) δ_c := by
    have hpre : (t_D ∩ Metric.ball (0, ω_c) δ_c) ∈ 𝓝 (0, ω_c) :=
      inter_mem ht_D (Metric.ball_mem_nhds _ hδ_c)
    rw [Metric.nhds_basis_ball.mem_iff] at hpre
    obtain ⟨η, hη_pos, hη_sub⟩ := hpre
    have hn1_pos : 0 < ‖n1‖ := zero_lt_one.trans_le (norm_nub1_ge_one hκ hm hhet hc)
    have h1' : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |a| * ‖n1‖ < η :=
      Metric.eventually_nhds_iff.2 ⟨η / ‖n1‖, div_pos hη_pos hn1_pos, fun y hy ↦ by
        rw [Real.dist_eq, sub_zero, lt_div_iff₀ hn1_pos] at hy; exact hy⟩
    have h2' : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |Ω a - ω_c| < η := by
      rw [← hΩ0]
      exact Metric.tendsto_nhds.1 hΩ_cd.continuousAt.tendsto η hη_pos
    refine (h1'.and h2').mono fun a ⟨ha1, ha2⟩ α hα ↦ hη_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hα.1]
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg a) hα.2)
      (norm_nonneg n1)).trans_lt ha1, ha2⟩
  have ha_all : ∀ᶠ a : ℝ in 𝓝 0,
      Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, Ω a) = 0 ∧
      a ∈ t_Ω ∧
      (a, Ω a) ∈ Metric.ball (0, ω_c) r_c ∧
      |Ω a - ω_c| ≤ ω_c / 2 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ((a * α) • n1, Ω a) ∈ t_D ∩ Metric.ball (0, ω_c) δ_c := by
    have hball_rc : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), (a, Ω a) ∈ Metric.ball (0, ω_c) r_c :=
      (continuousAt_id.prodMk hΩ_cd.continuousAt).preimage_mem_nhds (by
        change Metric.ball (0, ω_c) r_c ∈ 𝓝 (0, Ω 0)
        rw [hΩ0]; exact Metric.ball_mem_nhds _ hr_pos)
    have hhalf : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |Ω a - ω_c| ≤ ω_c / 2 := by
      have ht := Metric.tendsto_nhds.1 hΩ_cd.continuousAt.tendsto (ω_c / 2) (half_pos hω_c_pos)
      exact Filter.Eventually.mono ht fun a ha ↦ by
        rw [show Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc = Ω from rfl,
          hΩ0, Real.dist_eq] at ha
        exact ha.le
    exact hev_H.and ((show ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ t_Ω from ht_Ω).and
      (hball_rc.and (hhalf.and hev_tD)))
  obtain ⟨a_c, ha_c_pos, ha_spec⟩ := Metric.eventually_nhds_iff.1 ha_all
  have ha_closed : ∀ a : ℝ, |a| ≤ a_c / 2 →
      Hc hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, Ω a) = 0 ∧
      a ∈ t_Ω ∧
      (a, Ω a) ∈ Metric.ball (0, ω_c) r_c ∧
      |Ω a - ω_c| ≤ ω_c / 2 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ((a * α) • n1, Ω a) ∈ t_D ∩ Metric.ball (0, ω_c) δ_c :=
    fun a ha ↦ ha_spec (by rw [Real.dist_eq, sub_zero]; linarith only [ha, ha_c_pos])
  let a₀ : ℝ := a_c / 2
  have ha₀_pos : 0 < a₀ := half_pos ha_c_pos
  let ψ : ℝ → SobolevPair 2 := fun a ↦ if a = 0 then 0 else a⁻¹ ^ 2 • (Ψ (a • n1, Ω a)).1
  let ξ : ℝ → ℝ := fun a ↦ if a = 0 then 0 else a⁻¹ * (Ω a - ω_c)
  let C_ξ : ℝ := max 1 (K_Ω : ℝ)
  have hC_ξ_pos : 0 < C_ξ := lt_max_of_lt_left zero_lt_one
  have hξ_bd : ∀ a : ℝ, |a| ≤ a₀ → |ξ a| ≤ C_ξ := by
    intro a ha
    by_cases ha_z : a = 0
    · simp [ξ, ha_z, hC_ξ_pos.le]
    · have hmem := (ha_closed a ha).2.1
      have hlip := hlip_Ω.dist_le_mul a hmem 0 h0_mem_tΩ
      rw [show Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc = Ω from rfl,
        hΩ0, Real.dist_eq, Real.dist_eq, sub_zero] at hlip
      have hξa : ξ a = a⁻¹ * (Ω a - ω_c) := ite_eq_right_iff.2 fun h ↦ (ha_z h).elim
      rw [hξa, abs_mul, abs_inv]
      have h1 : |a|⁻¹ * |Ω a - ω_c| ≤ |a|⁻¹ * (↑K_Ω * |a|) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.2 ha_z), mul_one] at h1
      exact h1.trans (le_max_right _ _)
  have hω_eq : ∀ a : ℝ, criticalFreq κ m c + a * ξ a = Ω a := fun a ↦ by
    by_cases ha_z : a = 0
    · simp [ξ, ha_z, hΩ0, ω_c]
    · have hξa : ξ a = a⁻¹ * (Ω a - ω_c) := ite_eq_right_iff.2 fun h ↦ (ha_z h).elim
      rw [hξa, ← mul_assoc, mul_inv_cancel₀ ha_z, one_mul]
      change ω_c + (Ω a - ω_c) = Ω a; ring
  let C_ψ : ℝ := max 1 ((K_D : ℝ) * max ‖n1‖ (K_Ω : ℝ) * ‖n1‖)
  have hC_ψ_pos : 0 < C_ψ := lt_max_of_lt_left zero_lt_one
  have hΨ_quad : ∀ a : ℝ, |a| ≤ a₀ → ‖(Ψ (a • n1, Ω a)).1‖ ≤ C_ψ * a ^ 2 := by
    intro a ha
    obtain ⟨_, ha_tΩ, _, _, ha_tD⟩ := ha_closed a ha
    have hΩ_lip : |Ω a - ω_c| ≤ (K_Ω : ℝ) * |a| := by
      have h := hlip_Ω.dist_le_mul a ha_tΩ 0 h0_mem_tΩ
      rwa [show Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc = Ω from rfl,
        hΩ0, Real.dist_eq, Real.dist_eq, sub_zero] at h
    let f : ℝ → XcInfty κ m c := fun α ↦ Ψ ((a * α) • n1, Ω a)
    have hf_deriv : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt f (a • fderiv ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1) n1)
          (Set.Icc 0 1) α := by
      intro α hα
      have hq := (ha_tD α hα).2
      have hΨ_diff : DifferentiableAt ℝ Ψ ((a * α) • n1, Ω a) :=
        ((hcd_Ψ.contDiffWithinAt hq).contDiffAt
          (Metric.isOpen_ball.mem_nhds hq)).differentiableAt one_ne_zero
      have hν_diff : DifferentiableAt ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1) :=
        hΨ_diff.comp ((a * α) • n1) (differentiableAt_id.prodMk (differentiableAt_const (Ω a)))
      have hlin : HasDerivAt (fun β : ℝ ↦ (a * β) • n1) (a • n1) α := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id α).const_mul a).smul_const n1
      exact ((hν_diff.hasFDerivAt.comp_hasDerivAt α hlin).congr_deriv
        (map_smul _ _ _)).hasDerivWithinAt
    have hf_bd : ∀ α ∈ Set.Ico (0 : ℝ) 1,
        ‖a • fderiv ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1) n1‖ ≤ C_ψ * a ^ 2 := by
      intro α hα
      have hα_icc := Set.Ico_subset_Icc_self hα
      have hD_mem := (ha_tD α hα_icc).1
      have hD_lip := hlip_D.dist_le_mul _ hD_mem _ h0_mem_tD
      rw [dist_eq_norm, hiii_Ψ, sub_zero, Prod.dist_eq, dist_zero_right, Real.dist_eq,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_icc.1] at hD_lip
      have hmax_le : max (|a| * α * ‖n1‖) |Ω a - ω_c| ≤ max ‖n1‖ (K_Ω : ℝ) * |a| := by
        refine max_le ?_ (hΩ_lip.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg a)))
        calc |a| * α * ‖n1‖ ≤ |a| * 1 * ‖n1‖ := by
              gcongr; exact hα_icc.2
          _ = ‖n1‖ * |a| := by ring
          _ ≤ max ‖n1‖ (K_Ω : ℝ) * |a| := by
              gcongr; exact le_max_left _ _
      have hD_norm : ‖fderiv ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1)‖ ≤
          (K_D : ℝ) * (max ‖n1‖ (K_Ω : ℝ) * |a|) :=
        hD_lip.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      calc ‖a • fderiv ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1) n1‖
          = |a| * ‖fderiv ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1) n1‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |a| * (‖fderiv ℝ (fun ν' ↦ Ψ (ν', Ω a)) ((a * α) • n1)‖ * ‖n1‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ |a| * ((K_D : ℝ) * (max ‖n1‖ (K_Ω : ℝ) * |a|) * ‖n1‖) := by gcongr
        _ = (K_D : ℝ) * max ‖n1‖ (K_Ω : ℝ) * ‖n1‖ * |a| ^ 2 := by ring
        _ ≤ C_ψ * a ^ 2 := by rw [sq_abs]; gcongr; exact le_max_right _ _
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hf_deriv hf_bd
    have h0_mem_δ : ((0 : ZcSpace (s := 2) κ m c), Ω a) ∈ Metric.ball (0, ω_c) δ_c := by
      simpa using (ha_tD 0 (Set.left_mem_Icc.2 zero_le_one)).2
    have hf0 : f 0 = 0 := by
      dsimp [f]; rw [mul_zero, zero_smul]; exact hii_Ψ (Ω a) h0_mem_δ
    rw [hf0, sub_zero] at hmvt
    dsimp only [f] at hmvt
    rwa [mul_one] at hmvt
  have hψ_mem : ∀ a : ℝ, ψ a ∈ XcInfty κ m c := fun a ↦ by
    by_cases ha_z : a = 0
    · simp [ψ, ha_z]
    · simp only [ψ, ha_z, ↓reduceIte]; exact (XcInfty κ m c).smul_mem _ (Ψ (a • n1, Ω a)).2
  have hψ_bd : ∀ a : ℝ, |a| ≤ a₀ → ‖ψ a‖ ≤ C_ψ := fun a ha ↦ by
    by_cases ha_z : a = 0
    · simp [ψ, ha_z, hC_ψ_pos.le]
    · simp only [ψ, ha_z, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
      calc (|a|⁻¹) ^ 2 * ‖(Ψ (a • n1, Ω a)).1‖ ≤ (|a|⁻¹) ^ 2 * (C_ψ * a ^ 2) :=
            mul_le_mul_of_nonneg_left (hΨ_quad a ha) (by positivity)
        _ = C_ψ := by rw [← sq_abs a]; field_simp [abs_ne_zero.2 ha_z]
  have hPhib_sol : ∀ a : ℝ, |a| ≤ a₀ →
      Phib V₁ V₂ m c (a • (nub1 κ m c + a • ψ a)) (Ω a) = 0 := by
    intro a ha
    by_cases ha_z : a = 0
    · simp [ha_z, Phib_zero hV₁' hV₂']
    · have haψ : a • (nub1 κ m c + a • ψ a) = a • nub1 κ m c + (Ψ (a • n1, Ω a)).1 := by
        simp only [ψ, ha_z, ↓reduceIte, smul_add, smul_smul]
        rw [show a * (a * (a⁻¹ ^ 2)) = 1 by field_simp [ha_z], one_smul]
      rw [haψ]
      obtain ⟨hHc0, _, hrc, _, ha_tD⟩ := ha_closed a ha
      have hδ_mem : (a • n1, Ω a) ∈ Metric.ball (0, ω_c) δ_c := by
        simpa using (ha_tD 1 (Set.right_mem_Icc.2 zero_le_one)).2
      have hFc0_0 : Fc0 hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc (a, Ω a) = 0 := by
        rw [hF0_eq (a, Ω a) hrc, hHc0, mul_zero]
      have hLS3 : inner ℝ (Phib V₁ V₂ m c (a • nub1 κ m c + (Ψ (a • n1, Ω a)).1) (Ω a))
          (nub2 (s := 0) κ m c) = 0 :=
        eqn_LS_3_of_inner_pairDeriv hV₁' hV₂' (fun h ↦ (ha_z h).elim) (by
          simpa using hi_Ψ (a • n1, Ω a) hδ_mem)
      exact phib_eq_zero_of_FcInfty_of_inners hκ hm hhet hc (hfeq_Ψ (a • n1, Ω a) hδ_mem).1
        hFc0_0 hLS3
  have hω_bounds : ∀ a : ℝ, |a| ≤ a₀ → ω_c / 2 ≤ Ω a ∧ Ω a ≤ 3 * ω_c / 2 := fun a ha ↦ by
    have h := (ha_closed a ha).2.2.2.1
    rw [abs_le] at h; constructor <;> linarith only [h.1, h.2]
  exact ⟨a₀, ha₀_pos, C_ψ, hC_ψ_pos, C_ξ, hC_ξ_pos, hω_eq, hψ_mem, hξ_bd, hψ_bd,
    hω_bounds, hPhib_sol⟩

/-- Proof 1 of Theorem 1 (`thm: main`) via the Lyapunov–Schmidt reduction: for every `|c| > c_⋆`,
there exists a smooth branch of `2π`-periodic traveling-wave profiles
`p_c^a(X) = a ν₁^c(ω_c^a X) + a² ψ_c^a(ω_c^a X)` solving both the advance-delay traveling-wave
ODE and Newton's dimer lattice equations, with `⟨ν₁^c, ψ_c^a⟩_{L²} = 0`, uniform `H^r` bounds on
`ψ_c^a` for all `r ≥ 0`, and `ω_c^a = ω_c + a ξ_c^a` uniformly bounded. -/
theorem thm_main_via_lyapunovSchmidt {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ) :
    ∃ a_c > 0, ∃ (ψ : ℝ → SobolevPair 2) (ξ : ℝ → ℝ),
      let ω : ℝ → ℝ := fun a ↦ criticalFreq κ m c + a * ξ a
      let p : ℝ → ℝ → ℝ × ℝ := fun a X ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c) (ω a * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a) (ω a * X)
      (∀ a : ℝ, |a| ≤ a_c →
        0 < ω a ∧
        ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (p a) ∧
        IsPositionTravelingWave V₁ V₂ m c (p a) ∧
        IsDimerLatticeSolution V₁ V₂ m (travelingWaveAnsatz c (p a)) ∧
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a)) (nub1 κ m c) = 0 ∧
        ψ a ∈ XcInfty κ m c) ∧
      (∃ C₀ > 0, ∀ a : ℝ, |a| ≤ a_c → |ξ a| ≤ C₀) ∧
      (∀ r : ℝ, ∀ hr : 0 ≤ r, ∃ C_r > 0, ∀ a : ℝ, |a| ≤ a_c →
        ∃ ψ_r : SobolevPair r,
          pairInclusion hr ψ_r =
            pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ a) ∧
          (∀ hr2 : 2 ≤ r, pairInclusion hr2 ψ_r = ψ a) ∧
          ‖ψ_r‖ ≤ C_r) := by
  set ω_c := criticalFreq κ m c
  set Ψ := Psib hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  set Ω := Ω_c hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let n1 : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  obtain ⟨a₀, ha₀_pos, C_ψ, hC_ψ_pos, C_ξ, hC_ξ_pos, hω_eq, hψ_mem, hξ_bd, hψ_bd,
    hω_bounds, hPhib_sol⟩ :=
    ls_branch_bounds hκ hm hhet hc hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂''
  let ψ : ℝ → SobolevPair 2 := fun a ↦ if a = 0 then 0 else a⁻¹ ^ 2 • (Ψ (a • n1, Ω a)).1
  let ξ : ℝ → ℝ := fun a ↦ if a = 0 then 0 else a⁻¹ * (Ω a - ω_c)
  have hω_c_pos : 0 < ω_c := criticalFreq_pos hκ hm hhet hc
  let c_min : ℝ := (speedOfSound κ (1 / m) + |c|) / 2
  have hs_nn : 0 ≤ speedOfSound κ (1 / m) := by rw [speedOfSound_def]; positivity
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; linarith only [hs_nn, hc]
  have hcs_min : speedOfSound κ (1 / m) < c_min := by dsimp [c_min]; linarith only [hc]
  have hc_min_le : c_min ≤ |c| := by dsimp [c_min]; linarith only [hc]
  let R : ℝ := max C_ψ C_ξ
  have hR_pos : 0 < R := lt_of_lt_of_le hC_ψ_pos (le_max_left _ _)
  have h_lift := exists_norm_scaled_lift_le hκ hm hhet hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂''
    hc_min_pos hc_min_le (half_pos hω_c_pos) (by linarith only [hω_c_pos] : ω_c / 2 ≤ 3 * ω_c / 2)
    hcs_min ha₀_pos hR_pos
  have hc_ne : c ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hc)
  have h_lift_all : ∀ n : ℕ, ∃ C_n > 0, ∀ a : ℝ, |a| ≤ a₀ →
      ∃ ψ_n : SobolevPair ((2 * n + 2 : ℕ) : ℝ),
        pairInclusion (by push_cast; linarith only : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n = ψ a ∧
        ‖ψ_n‖ ≤ C_n := by
    intro n
    obtain ⟨C_n, hCn, hstep⟩ := h_lift n
    refine ⟨C_n, hCn, fun a ha ↦ ?_⟩
    by_cases ha_z : a = 0
    · refine ⟨0, by simp [ψ, ha_z], by simp [hCn.le]⟩
    · obtain ⟨hω_lo, hω_hi⟩ := hω_bounds a ha
      have hω_pos : 0 < Ω a := by linarith only [hω_c_pos, hω_lo]
      refine hstep hc_min_le le_rfl (by rwa [abs_of_pos hω_pos]) (by rwa [abs_of_pos hω_pos])
        ha_z ha ((hψ_bd a ha).trans (le_max_left _ _)) ?_ (hPhib_sol a ha)
      have hωa : criticalFreq κ m c + a * ξ a = Ω a := hω_eq a
      change |Ω a - criticalFreq κ m c| ≤ R * |a|
      rw [← hωa, add_sub_cancel_left, abs_mul]
      exact (mul_le_mul_of_nonneg_left ((hξ_bd a ha).trans (le_max_right _ _))
        (abs_nonneg a)).trans_eq (mul_comm _ _)
  refine ⟨a₀, ha₀_pos, ψ, ξ, ?_, ⟨C_ξ, hC_ξ_pos, hξ_bd⟩, ?_⟩
  · intro a ha
    have hω_pos : 0 < Ω a := by linarith only [hω_c_pos, (hω_bounds a ha).1]
    have hP_sm := phib_solution_smooth_travelingWave hV₁ hV₂ hm.ne' hc_ne hω_pos.ne'
      (a • (nub1 κ m c + a • ψ a)) (hPhib_sol a ha)
    have hωa : criticalFreq κ m c + a * ξ a = Ω a := hω_eq a
    have hp_eq : (fun X : ℝ ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c)
            ((criticalFreq κ m c + a * ξ a) * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)
            ((criticalFreq κ m c + a * ξ a) * X)) =
        fun X : ℝ ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (a • (nub1 κ m c + a • ψ a)) (Ω a * X) := by
      funext X
      rw [hωa]
      simp only [evalSobolevPair_apply, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
        WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
        map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, pow_two]
      ext <;> ring
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)) := by
      refine contDiff_infty_evalSobolevPair (ψ a) fun n ↦ ?_
      obtain ⟨_, _, hln⟩ := h_lift_all n
      obtain ⟨ψ_n, hinc_n, _⟩ := hln a ha
      refine ⟨pairInclusion (by push_cast; linarith only :
          (n : ℝ) + 2 ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n, ?_⟩
      rwa [pairInclusion_pairInclusion]
    have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun X : ℝ ↦
        a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c)
            ((criticalFreq κ m c + a * ξ a) * X) +
          a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ a)
            ((criticalFreq κ m c + a * ξ a) * X)) := by
      rw [hp_eq]
      exact hP_sm.1.comp (contDiff_const.mul contDiff_id)
    dsimp only
    refine ⟨hωa.symm ▸ hω_pos, hψ_smooth, hp_smooth, ?_, ?_,
      ((mem_XcInfty_iff κ m c (ψ a)).1 (hψ_mem a)).2.1, hψ_mem a⟩
    · rw [hp_eq]; exact hP_sm.2.1
    · rw [hp_eq]; exact hP_sm.2.2
  · intro r hr
    obtain ⟨C_n, hCn, hln⟩ := h_lift_all (Nat.ceil r)
    have hle : r ≤ ((2 * Nat.ceil r + 2 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil r; push_cast; linarith only [hceil]
    refine ⟨C_n, hCn, fun a ha ↦ ?_⟩
    obtain ⟨ψ_n, hinc_n, hnorm_n⟩ := hln a ha
    refine ⟨pairInclusion hle ψ_n, ?_, ?_, (norm_pairInclusion_le hle ψ_n).trans hnorm_n⟩
    · rw [pairInclusion_pairInclusion,
        ← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (by push_cast; linarith only : (2 : ℝ) ≤ ((2 * Nat.ceil r + 2 : ℕ) : ℝ)) ψ_n, hinc_n]
    · intro hr2; rw [pairInclusion_pairInclusion, hinc_n]

end FiniteDimensionalLS

/-! ### Section 3.5: Solution structure and alternative kernel direction -/

section SolutionStructure

/-- Every solution `φ ∈ XSpace` of `Φ_c(φ, ω) = 0` decomposes up to a spatial shift `S^θ` as
`φ = S^θ(a ν₁^c + ψ)` with `ψ ∈ X_c^∞` and `Φ_c(a ν₁^c + ψ, ω) = 0` (`lem: soln structure 1`). -/
theorem lem_soln_structure_1 {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {V₁ V₂ : ℝ → ℝ} {ω : ℝ} {φ : SobolevPair 2}
    (hφ : φ ∈ XSpace) (hPhib : Phib V₁ V₂ m c φ ω = 0) :
    ∃ (a θ : ℝ) (ψ : SobolevPair 2),
      ψ ∈ XcInfty κ m c ∧
        φ = pairShift θ (a • nub1 κ m c + ψ) ∧
        Phib V₁ V₂ m c (a • nub1 κ m c + ψ) ω = 0 := by
  let a₁ : ℝ := inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) (nub1 κ m c)
  let a₂ : ℝ := inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) (nub2 κ m c)
  let ψ_tilde : SobolevPair 2 := φ - projPiCLM (by norm_num : (0 : ℝ) ≤ 2) κ m c φ
  have hψ_tilde : ψ_tilde ∈ XcInfty κ m c := by
    rw [XcInfty_def, ← XcScale_eq_map_sub_projPiCLM (by norm_num) hκ hm hhet hc]
    exact ⟨φ, by rwa [← XSpace_def], rfl⟩
  let z : ℂ := (a₁ : ℂ) - I * (a₂ : ℂ)
  let a : ℝ := ‖z‖
  let θ : ℝ := z.arg
  let ψ : SobolevPair 2 := pairShift (-θ) ψ_tilde
  have hψ_mem : ψ ∈ XcInfty κ m c := by
    rw [XcInfty_def] at hψ_tilde ⊢
    exact pairShift_mem_XcScale (by norm_num) κ m c (-θ) hψ_tilde
  have hlin_shift : pairShift θ (a • nub1 (s := 2) κ m c) =
      a₁ • nub1 (s := 2) κ m c + a₂ • nub2 (s := 2) κ m c := by
    have hpolar : (a : ℂ) * Complex.exp (I * (θ : ℂ)) = z := by
      rw [mul_comm I (θ : ℂ)]
      exact Complex.norm_mul_exp_arg_mul_I z
    apply ext_coeffPair; intro n
    rcases eq_or_ne n 1 with rfl | hn1
    · ext i
      simp only [coeffPair_pairShift, coeffPair_smul, coeffPair_add, Int.cast_one, mul_one,
        nub1_def, nub2_def, coeffPair_pairRealMode_self one_ne_zero, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, Complex.real_smul]
      have hc0 : ∀ (x y : ℂ) (h : 0 < 2), ![x, y] ⟨0, h⟩ = x := fun _ _ _ ↦ rfl
      have hc1 : ∀ (x y : ℂ) (h : 1 < 2), ![x, y] ⟨1, h⟩ = y := fun _ _ _ ↦ rfl
      fin_cases i <;>
      · change Complex.exp (I * ↑θ) * (↑a * _) = ↑a₁ * _ + ↑a₂ * _
        simp only [hc0, hc1]
        rw [← mul_assoc, mul_comm (Complex.exp (I * ↑θ)) (a : ℂ), hpolar]; dsimp [z]; ring
    · rcases eq_or_ne n (-1) with rfl | hnm1
      · ext i
        simp only [coeffPair_pairShift, coeffPair_smul, coeffPair_add, Int.cast_neg, Int.cast_one,
          mul_neg, mul_one, nub1_def, nub2_def, coeffPair_pairRealMode_neg one_ne_zero,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.real_smul, star_div₀, star_mul,
          Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
        have hpolar_conj : (a : ℂ) * Complex.exp (-I * (θ : ℂ)) = (a₁ : ℂ) + I * (a₂ : ℂ) := by
          have hc := congrArg (starRingEnd ℂ) hpolar
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal] at hc
          simpa [z, neg_mul] using hc
        have hc0 : ∀ (x y : ℂ) (h : 0 < 2), ![x, y] ⟨0, h⟩ = x := fun _ _ _ ↦ rfl
        have hc1 : ∀ (x y : ℂ) (h : 1 < 2), ![x, y] ⟨1, h⟩ = y := fun _ _ _ ↦ rfl
        fin_cases i <;>
        · rw [← mul_assoc, mul_comm (Complex.exp (-I * (θ : ℂ))) (a : ℂ), hpolar_conj]
          simp only [hc0, hc1]; ring
      · simp [nub1_def, nub2_def, coeffPair_pairRealMode_of_ne hn1 hnm1]
  have hψ_shift : pairShift θ ψ = ψ_tilde := by
    dsimp [ψ]; rw [← pairShift_add, add_neg_cancel, pairShift_zero]
  have hφ_eq : φ = pairShift θ (a • nub1 κ m c + ψ) := by
    rw [map_add, hlin_shift, hψ_shift]; simp [ψ_tilde, projPiCLM_apply, a₁, a₂]
  have hPhib_eq : Phib V₁ V₂ m c (a • nub1 κ m c + ψ) ω = 0 := by
    have hinv : a • nub1 κ m c + ψ = pairShift (-θ) φ := by
      rw [hφ_eq, ← pairShift_add, neg_add_cancel, pairShift_zero]
    rw [hinv, Phib_pairShift, hPhib, map_zero]
  exact ⟨a, θ, ψ, hψ_mem, hφ_eq, hPhib_eq⟩

/-- Commutation of spatial differentiation `pairDeriv` and the frequency derivative `linLPrime` on
`SobolevPair 3`. -/
theorem pairDeriv_linLPrime (κ m c ω : ℝ) (φ : SobolevPair 3) :
    pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1) (linLPrime 1 3 (by norm_num) κ m c ω φ) =
      linLPrime 0 2 (by norm_num) κ m c ω (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) := by
  apply ext_coeffPair; intro n; simp only [coeffPair_pairDeriv, coeffPair_linLPrime]
  rw [map_smul, smul_comm]

/-- Alternative `H³` commutator derivation (`eqn: transverse on nub2`):
`⟨L_c'[ω] ν₂^c, ν₂^c⟩ = ⟨L_c'[ω] ν₁^c, ν₁^c⟩`. -/
theorem eqn_transverse_on_nub2 (κ m c ω : ℝ) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub2 κ m c)) (nub2 (s := 0) κ m c) =
      inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c)) (nub1 (s := 0) κ m c) := by
  let n1_3 : SobolevPair 3 := nub1 (s := 3) κ m c
  let dn1_2 : SobolevPair 2 := pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) n1_3
  let dn1_1 : SobolevPair 1 := pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 3) n1_3
  have hdn1_2 : dn1_2 = -nub2 (s := 2) κ m c := pairDeriv_nub1 (by norm_num) κ m c
  have hdn1_1 : dn1_1 = -nub2 (s := 1) κ m c := pairDeriv_nub1 (by norm_num) κ m c
  have hcomm := pairDeriv_linLPrime κ m c ω n1_3
  calc inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub2 κ m c)) (nub2 (s := 0) κ m c)
      = inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω dn1_2)
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 1) dn1_1) := by
          rw [hdn1_2, hdn1_1, map_neg, map_neg, pairInclusion_nub2, inner_neg_left, inner_neg_right,
            neg_neg]
    _ = inner ℝ (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (linLPrime 1 3 (by norm_num) κ m c ω n1_3))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 1) dn1_1) := by rw [hcomm]
    _ = -inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 1)
            (linLPrime 1 3 (by norm_num) κ m c ω n1_3))
          (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1) dn1_1) :=
          inner_pairDeriv_eq_neg (by norm_num : (0 : ℝ) + 1 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) _ _
    _ = inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c)) (nub1 (s := 0) κ m c) := by
          have hinc : pairInclusion (by norm_num : (0 : ℝ) ≤ 1)
              (linLPrime 1 3 (by norm_num) κ m c ω n1_3) =
              linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c) := by
            apply ext_coeffPair; intro n
            simp only [coeffPair_pairInclusion, coeffPair_linLPrime, n1_3,
              ← pairInclusion_nub1 (by norm_num : (2 : ℝ) ≤ 3) κ m c, coeffPair_pairInclusion]
          have h2nd : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1) dn1_1 = -nub1 (s := 0) κ m c := by
            rw [hdn1_1, map_neg, pairDeriv_nub2]
          rw [hinc, h2nd, inner_neg_right, neg_neg]

/-- Restricted Lyapunov–Schmidt operator `F̃_c^∞ : ℝ × X_c^∞ → Y_c^∞` for zero-kernel solutions. -/
def tildeFcInfty (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ℝ × XcInfty κ m c → YcInfty κ m c :=
  fun p ↦ projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c p.2.1 p.1)

theorem tildeFcInfty_def (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    tildeFcInfty V₁ V₂ hκ hm hhet hc =
      fun p ↦ projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c p.2.1 p.1) := by rfl

@[simp]
theorem tildeFcInfty_apply (V₁ V₂ : ℝ → ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (p : ℝ × XcInfty κ m c) :
    tildeFcInfty V₁ V₂ hκ hm hhet hc p =
      projYcCompl hκ hm hhet hc (Phib V₁ V₂ m c p.2.1 p.1) := by rfl

theorem contDiff_tildeFcInfty {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ContDiff ℝ 1 (tildeFcInfty V₁ V₂ hκ hm hhet hc) := by
  have heq : tildeFcInfty V₁ V₂ hκ hm hhet hc =
      (FcInfty V₁ V₂ hκ hm hhet hc) ∘ fun p : ℝ × XcInfty κ m c ↦ ((0, p.1), p.2) := by
    funext p; dsimp only [Function.comp_apply]
    rw [tildeFcInfty_apply, FcInfty_apply, Submodule.coe_zero, zero_add]
  rw [heq]
  exact (contDiff_FcInfty hV₁ hV₂ hκ hm hhet hc).comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

theorem isInvertible_fderiv_tildeFcInfty_inr {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ}
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    (fderiv ℝ (tildeFcInfty V₁ V₂ hκ hm hhet hc) (criticalFreq κ m c, 0) ∘L
      .inr ℝ ℝ (XcInfty κ m c)).IsInvertible := by
  let emb : ℝ × XcInfty κ m c →L[ℝ] (ZcSpace (s := 2) κ m c × ℝ) × XcInfty κ m c :=
    ((0 : ℝ →L[ℝ] ZcSpace (s := 2) κ m c).prod (ContinuousLinearMap.id ℝ ℝ)).prodMap
      (ContinuousLinearMap.id ℝ (XcInfty κ m c))
  have heq : tildeFcInfty V₁ V₂ hκ hm hhet hc = (FcInfty V₁ V₂ hκ hm hhet hc) ∘ emb := by
    funext p; simp [emb]
  have hdiff : DifferentiableAt ℝ (FcInfty V₁ V₂ hκ hm hhet hc)
      ((0, criticalFreq κ m c), 0) :=
    (contDiff_FcInfty hV₁ hV₂ hκ hm hhet hc).differentiable (by simp) _
  have hfd : fderiv ℝ (tildeFcInfty V₁ V₂ hκ hm hhet hc) (criticalFreq κ m c, 0) =
      (fderiv ℝ (FcInfty V₁ V₂ hκ hm hhet hc) ((0, criticalFreq κ m c), 0)).comp emb := by
    rw [heq]; exact (hdiff.hasFDerivAt.comp (criticalFreq κ m c, 0) emb.hasFDerivAt).fderiv
  have hemb_inr : emb ∘L .inr ℝ ℝ (XcInfty κ m c) =
      .inr ℝ (ZcSpace (s := 2) κ m c × ℝ) (XcInfty κ m c) := by ext1 ψ; rfl
  rw [hfd, ContinuousLinearMap.comp_assoc, hemb_inr]
  exact isInvertible_fderiv_FcInfty_inr_at_zero hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc

/-- Implicit branch `Ψ_c^∞ : ℝ → X_c^∞` for zero-kernel solutions (`lem: soln structure 2`). -/
def PsibInfty {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) : ℝ → XcInfty κ m c :=
  (contDiff_tildeFcInfty hV₁ hV₂ hκ hm hhet hc).contDiffAt.implicitFunction (by simp)
    (isInvertible_fderiv_tildeFcInfty_inr hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc)

theorem PsibInfty_def {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {κ m c : ℝ}
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    PsibInfty hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc =
      (contDiff_tildeFcInfty hV₁ hV₂ hκ hm hhet hc).contDiffAt.implicitFunction (by simp)
        (isInvertible_fderiv_tildeFcInfty_inr hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc) := by rfl

/-- Triviality of small zero-kernel solutions (`lem: soln structure 2`): there exists `δ_c^∞ > 0`
such that any `ψ ∈ X_c^∞` with `‖ψ‖ + |ω - ω_c| < δ_c^∞` and `Φ_c(ψ, ω) = 0` satisfies `ψ = 0`. -/
theorem lem_soln_structure_2 {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ) :
    ∃ δ_inf > 0, ∀ (ψ : SobolevPair 2) (ω : ℝ),
      ψ ∈ XcInfty κ m c → ‖ψ‖ + |ω - criticalFreq κ m c| < δ_inf →
      Phib V₁ V₂ m c ψ ω = 0 → ψ = 0 := by
  set ω_c := criticalFreq κ m c
  set F := tildeFcInfty V₁ V₂ hκ hm hhet hc
  set Ψ := PsibInfty hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hcdf : ContDiffAt ℝ (1 : WithTop ℕ∞) F (ω_c, 0) :=
    (contDiff_tildeFcInfty hV₁ hV₂ hκ hm hhet hc).contDiffAt
  have hinv := isInvertible_fderiv_tildeFcInfty_inr hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hF0 : F (ω_c, 0) = 0 := by simp [F, Phib_zero hV₁' hV₂']
  have heq_iff := hcdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  rw [Metric.eventually_nhds_iff_ball] at heq_iff
  obtain ⟨δ_inf, hδ_pos, huniq⟩ := heq_iff
  refine ⟨δ_inf, hδ_pos, fun ψ ω hψ_mem hsmall hPhib ↦ ?_⟩
  have hdist0 : (ω, (0 : XcInfty κ m c)) ∈ Metric.ball (ω_c, (0 : XcInfty κ m c)) δ_inf := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_self]
    exact ⟨by linarith [norm_nonneg ψ], hδ_pos⟩
  have hΨ_zero : Ψ ω = 0 := by
    have hiff := huniq _ hdist0; have hFw0 : F (ω, 0) = 0 := by simp [F, Phib_zero hV₁' hV₂']
    rw [hF0, hFw0] at hiff; exact hiff.1 rfl
  have hdistψ : (ω, (⟨ψ, hψ_mem⟩ : XcInfty κ m c)) ∈
      Metric.ball (ω_c, (0 : XcInfty κ m c)) δ_inf := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
    change |ω - ω_c| < δ_inf ∧ ‖ψ‖ < δ_inf
    exact ⟨by linarith [norm_nonneg ψ], by linarith [abs_nonneg (ω - ω_c)]⟩
  have hiffψ := huniq _ hdistψ; have hFwψ : F (ω, ⟨ψ, hψ_mem⟩) = 0 := by simp [F, hPhib]
  rw [hF0, hFwψ] at hiffψ
  have hsub : (⟨ψ, hψ_mem⟩ : XcInfty κ m c) = 0 := by rw [← hΨ_zero]; exact (hiffψ.1 rfl).symm
  exact congrArg Subtype.val hsub

end SolutionStructure

end Papers.arxiv_2412_17733
