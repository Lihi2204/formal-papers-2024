module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.InstabilityCriteria
public import Papers.arxiv_2401_14689.InstabilityCurve
public import Papers.arxiv_2401_14689.InstabilityIsola
public import Papers.arxiv_2401_14689.KatoReduction
public import Papers.arxiv_2401_14689.KatoSymmetries
public import Papers.arxiv_2401_14689.MatrixEntryExpansions

import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Papers.arxiv_2401_14689.AnalyticBigOExt
import Papers.arxiv_2401_14689.BivariateTaylor
import Papers.arxiv_2401_14689.EntanglementCoeffs
import Papers.arxiv_2401_14689.EntanglementEvaluation
import Papers.arxiv_2401_14689.OperatorJets
import Papers.arxiv_2401_14689.UnperturbedResolvent

/-!
# First Isola of Modulational Instability of Deep-Water Stokes Waves (`thm:main`)

Main results of Berti–Maspero–Ventura (*"First isola of modulational instability of Stokes waves
in deep water"*, `arXiv:2401.14689`, `PD7.tex`, L332–375):

1. Exact spectral identification (`spectrum_LUnbounded_inter_ball_eq`): on the Kato neighborhood of
   `(1/4, 0)`, `σ(L_{μ,ε}) ∩ B_{1/8}(i · 3/4) = {λ⁺(μ, ε), λ⁻(μ, ε)}`.
2. **Theorem 1.1 (`thm_main`, `\label{thm:main}`)**: existence of `ε₁, δ₀ > 0` and real-analytic
   curves `μ₀, μ₊, μ₋` satisfying `μ₊(ε) ≤ μ₀(ε) ≤ μ₋(ε)` on `[0, ε₁)` (with strict inequalities on
   `(0, ε₁)`), expansions `\label{mupm}` (`μ₀(ε) = 1/4 - (57/64) ε² + r(ε³)` and
   `μ_±(ε) = μ₀(ε) ∓ (111 √3 / 1024) ε⁴ + r(ε⁵)`), eigenvalue branches `\label{final.eig}` and
   discriminant expansion `\label{degenerateexpD0}` inside `σ(L_{μ,ε})`, and the closed analytic
   curve of unstable eigenvalues intersecting the imaginary axis orthogonally and encircling a
   convex region for every `ε ∈ (0, ε₁)`.
3. **Approximating ellipse (`thm_main_approximating_ellipse`, `\label{isola.intro}`)**:
   `x² + (1/4) (y - y₀(ε))² (1 + r(ε²)) = (4107 / 262144) ε⁸ (1 + r(ε))` with
   `y₀(ε) = 3/4 - (55/32) ε² + r(ε⁴)`.
4. Machine-checked counterexamples for Erratum 1 (`not_differentiableAt_LOp_odd_muBar`,
   `not_analyticAt_LOp_odd_muBar`) and Erratum 2 (`entCoeff_BJetMode_one_two_ne_literal_entexp2`).
5. Explicit canonical Stokes wave family `canonicalStokesWaveFamily` satisfying
   `HasStokesExpansion` and unconditional non-vacuity witness
   `exists_first_isola_stokes_waves_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set TauCeti TauCeti.Contour Topology
open scoped Topology ComplexConjugate

/-! ### 1. Exact local spectral identification for `L_{μ,ε}` around `i · 3/4` -/

private def spectralSubspaceEquivRange {S : StokesWaveFamily} {μ ε : ℝ}
    (hspec : KatoSpectralAt S 2 r0Default μ ε) :
    spectralSubspaceY S 2 r0Default μ ε ≃ₗ[ℂ]
      LinearMap.range
        ((LUnbounded S μ ε).rieszProjection
          (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap where
  toFun u :=
    ⟨inclYX u.1, by
      rw [← hspec.katoPX_eq_rieszProjection]
      have hu : u.1 ∈ LinearMap.range (katoP S 2 r0Default μ ε).toLinearMap := by
        rw [← spectralSubspaceY_def]; exact u.2
      obtain ⟨w, hw⟩ := hu
      refine ⟨inclYX w, ?_⟩
      change katoPX S 2 r0Default μ ε (inclYX w) = inclYX u.1
      rw [← inclYX_katoP]
      exact congrArg inclYX hw⟩
  map_add' u v := Subtype.ext (map_add inclYX u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul inclYX c u.1)
  invFun y :=
    ⟨katoPXY S 2 r0Default μ ε y.1, by
      rw [spectralSubspaceY_def]
      refine ⟨katoPXY S 2 r0Default μ ε y.1, ?_⟩
      change katoP S 2 r0Default μ ε (katoPXY S 2 r0Default μ ε y.1) =
        katoPXY S 2 r0Default μ ε y.1
      apply inclYX_injective
      have hcomp_y : inclYX (katoPXY S 2 r0Default μ ε y.1) = katoPX S 2 r0Default μ ε y.1 :=
        congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T y.1) (inclYX_comp_katoPXY S 2 r0Default μ ε)
      rw [inclYX_katoP, hcomp_y]
      exact congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T y.1) hspec.katoPX_mul_self⟩
  left_inv u := Subtype.ext <| inclYX_injective <| by
    have hu : u.1 ∈ LinearMap.range (katoP S 2 r0Default μ ε).toLinearMap := by
      rw [← spectralSubspaceY_def]; exact u.2
    obtain ⟨w, hw⟩ := hu
    have hw' : katoP S 2 r0Default μ ε w = u.1 := hw
    have hPu : katoP S 2 r0Default μ ε u.1 = u.1 := by
      rw [← hw']
      exact congrArg (fun T : YSpace →L[ℂ] YSpace ↦ T w) hspec.katoP_mul_self
    calc inclYX (katoPXY S 2 r0Default μ ε (inclYX u.1))
        = katoPX S 2 r0Default μ ε (inclYX u.1) :=
          congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T (inclYX u.1))
            (inclYX_comp_katoPXY S 2 r0Default μ ε)
      _ = inclYX (katoP S 2 r0Default μ ε u.1) := (inclYX_katoP S 2 r0Default μ ε u.1).symm
      _ = inclYX u.1 := by rw [hPu]
  right_inv y := Subtype.ext <| by
    obtain ⟨x, hx⟩ := y.2
    have hx' : katoPX S 2 r0Default μ ε x = y.1 :=
      (congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T x) hspec.katoPX_eq_rieszProjection).trans hx
    change inclYX (katoPXY S 2 r0Default μ ε y.1) = y.1
    calc inclYX (katoPXY S 2 r0Default μ ε y.1)
        = katoPX S 2 r0Default μ ε y.1 :=
          congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T y.1)
            (inclYX_comp_katoPXY S 2 r0Default μ ε)
      _ = katoPX S 2 r0Default μ ε (katoPX S 2 r0Default μ ε x) := by rw [← hx']
      _ = katoPX S 2 r0Default μ ε x :=
          congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T x) hspec.katoPX_mul_self
      _ = y.1 := hx'

/-- Exact local spectral equality: under `KatoSpectralAt S 2 r0Default μ ε`, the spectrum of
`L_{μ,ε}` inside `ball (i · 3/4) r0Default` consists precisely of the two eigenvalues
`eigPlus` and `eigMinus` of `stokesAssumptionH S hS`. -/
theorem spectrum_LUnbounded_inter_ball_eq (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    {μ ε : ℝ} (hspec : KatoSpectralAt S 2 r0Default μ ε) :
    let H := stokesAssumptionH S hS
    (LUnbounded S μ ε).spectrum ∩ Metric.ball (I * (3 / 4 : ℂ)) r0Default =
      {eigPlus H μ ε, eigMinus H μ ε} := by
  intro H
  have hω2 : (omegaStar 2 : ℂ) = (3 / 4 : ℂ) := by rw [omegaStar_def]; norm_num
  rw [← hω2, ← hspec.spectrum_spectralPartOnRange]
  let e := spectralSubspaceEquivRange hspec
  let b := basisFSubspace S (by decide) hspec
  let A_M := LinearPMap.spectralPartOnRange hspec.isSpectralCycle
  have : FiniteDimensional ℂ (spectralSubspaceY S 2 r0Default μ ε) :=
    Module.finite_of_finrank_pos (by rw [hspec.finrank_Y]; exact two_pos)
  have : FiniteDimensional ℂ
      (LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap) :=
    Module.Finite.equiv e
  let clmEquiv : (LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap →ₗ[ℂ]
      LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap) ≃ₐ[ℂ]
      (LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap →L[ℂ]
      LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap) :=
    AlgEquiv.ofLinearEquiv LinearMap.toContinuousLinearMap
      (ContinuousLinearMap.ext fun _ ↦ by simp [LinearMap.coe_toContinuousLinearMap'])
      (fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [LinearMap.coe_toContinuousLinearMap'])
  let conjEquiv : (spectralSubspaceY S 2 r0Default μ ε →ₗ[ℂ]
        spectralSubspaceY S 2 r0Default μ ε) ≃ₐ[ℂ]
      (LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap →ₗ[ℂ]
      LinearMap.range ((LUnbounded S μ ε).rieszProjection
        (circleCycle (I * (omegaStar 2 : ℂ)) r0Default)).toLinearMap) :=
    AlgEquiv.ofLinearEquiv (LinearEquiv.conj e)
      (LinearMap.ext fun x ↦ by simp) (fun _ _ ↦ LinearMap.ext fun x ↦ by simp)
  have hconj : clmEquiv (conjEquiv (restrictedLOp S hspec)) = A_M := by
    ext1 y
    apply Subtype.ext
    rw [LinearPMap.coe_spectralPartOnRange_apply]
    dsimp only [clmEquiv, conjEquiv]
    rw [AlgEquiv.ofLinearEquiv_apply, AlgEquiv.ofLinearEquiv_apply,
      LinearMap.coe_toContinuousLinearMap']
    change (e (restrictedLOp S hspec (e.symm y)) : XSpace) = _
    have hy_val : inclYX (e.symm y : YSpace) = (y : XSpace) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    have hdom : (⟨(y : XSpace), LinearPMap.range_rieszProjection_le_domain
        hspec.isSpectralCycle y.2⟩ : (LUnbounded S μ ε).domain) =
        ⟨inclYX (e.symm y : YSpace), (mem_domain_LUnbounded S μ ε _).2 ⟨(e.symm y).1, rfl⟩⟩ :=
      Subtype.ext hy_val.symm
    rw [hdom, LUnbounded_apply]
    exact inclYX_restrictedLOp S hspec (e.symm y)
  have hsp1 : _root_.spectrum ℂ A_M = _root_.spectrum ℂ (restrictedLOp S hspec) := by
    rw [← hconj, AlgEquiv.spectrum_eq clmEquiv, AlgEquiv.spectrum_eq conjEquiv]
  have hsp2 : _root_.spectrum ℂ (restrictedLOp S hspec) =
      _root_.spectrum ℂ (matL H μ ε) := by
    rw [← AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv b) (restrictedLOp S hspec)]
    change _root_.spectrum ℂ (LinearMap.toMatrix b b (restrictedLOp S hspec)) = _
    rw [matrix_rep_LOp S (by decide) hspec, matL_stokesAssumptionH S hS μ ε]
  rw [hsp1, hsp2]
  ext z
  rw [mem_spectrum_matL_iff H μ ε z, Set.mem_insert_iff, Set.mem_singleton_iff]

/-! ### 2. Ordering `μ₊(ε) ≤ μ₀(ε) ≤ μ₋(ε)` and parameter constants at `p = 2` -/

/-- Non-vanishing denominator `γ₁ - α₁ = 8 / 3 ≠ 0` for deep-water Stokes waves at `p = 2`. -/
theorem stokes_gamma1_sub_alpha1_ne_zero (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).γ₁ - (stokesAssumptionH S hS).α₁ ≠ 0 := by
  rw [stokesAssumptionH_γ₁, stokesAssumptionH_α₁, gamma1Val_def, alpha1Val_def]
  norm_num

private theorem stokes_muPlus_lt_muMinus_near_zero (S : StokesWaveFamily)
    (hS : HasStokesExpansion S) :
    let H := stokesAssumptionH S hS
    ∀ᶠ ε : ℝ in 𝓝 0,
      (ε ≠ 0 → muPlusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muMinusFun H ε) ∧
      muPlusFun H ε ≤ mu0Fun H ε ∧ mu0Fun H ε ≤ muMinusFun H ε ∧
      muWedge H ε = muPlusFun H ε ∧ muVee H ε = muMinusFun H ε ∧
      nuWedge H ε = nuPlusFun H ε ∧ nuVee H ε = nuMinusFun H ε := by
  intro H
  have hκ_pos : 0 < H.β₃ - H.β₂ * (T₂ H / T₁ H) := stokes_kappa_pos S hS
  have hβ_exp := beta_mu0_expansion H
  have hβ₁0 : H.β₁ = 0 := by dsimp only [H]; rw [stokesAssumptionH_β₁, beta1Val_def]
  rcases (IsAnalyticBigO1_def _ _).1 hβ_exp with ⟨_, C, hC, hbd⟩
  obtain ⟨ε_m, hε_m, hmax⟩ := maxalternative H
  let rad : ℝ := min ε_m ((H.β₃ - H.β₂ * (T₂ H / T₁ H)) / (2 * C))
  have hrad : 0 < rad := lt_min hε_m (div_pos hκ_pos (by positivity))
  filter_upwards [hbd, Metric.ball_mem_nhds (0 : ℝ) hrad] with ε hε_bd hε_ball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hε_ball
  obtain ⟨hpos_imp, _, _, _, _⟩ := hmax ε hε_ball.1
  by_cases hε0 : ε = 0
  · subst hε0
    have hm0 := mu0Fun_zero H
    have hmp := muPlusFun_zero H
    have hmm := muMinusFun_zero H
    refine ⟨fun h ↦ (h rfl).elim, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · rw [muWedge_def, hmp, hmm, min_self]
    · rw [muVee_def, hmp, hmm, max_self]
    · rw [nuWedge_def, nuPlusFun_def, nuMinusFun_def, hmp, hmm, min_self]
    · rw [nuVee_def, nuPlusFun_def, nuMinusFun_def, hmp, hmm, max_self]
  · have hε4_pos : 0 < ε ^ 4 := by
      have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_pos (sq_pos_of_ne_zero hε0)
    have hε_abs4 : |ε| ^ 5 = |ε| * ε ^ 4 := by
      have hev : |ε| ^ 4 = ε ^ 4 := by
        calc |ε| ^ 4 = (|ε| ^ 2) ^ 2 := by ring
          _ = (ε ^ 2) ^ 2 := by rw [sq_abs]
          _ = ε ^ 4 := by ring
      rw [pow_succ', hev]
    rw [Real.norm_eq_abs, hβ₁0, zero_mul, zero_add, hε_abs4] at hε_bd
    have hC_lt : C * |ε| < (H.β₃ - H.β₂ * (T₂ H / T₁ H)) / 2 := by
      have h1 := (mul_lt_mul_of_pos_left hε_ball.2 hC)
      have h2 : C * ((H.β₃ - H.β₂ * (T₂ H / T₁ H)) / (2 * C)) =
          (H.β₃ - H.β₂ * (T₂ H / T₁ H)) / 2 := by field_simp [hC.ne']
      rwa [h2] at h1
    have hβ_pos : 0 < H.β (mu0Fun H ε, ε) := by
      have hl := (abs_sub_le_iff.1 hε_bd).2
      have hKε4 : 0 < (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4 := mul_pos hκ_pos hε4_pos
      have hmul : C * (|ε| * ε ^ 4) < ((H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) / 2 := by
        have hm := mul_lt_mul_of_pos_right hC_lt hε4_pos
        linarith [show C * (|ε| * ε ^ 4) = C * |ε| * ε ^ 4 by ring,
          show (H.β₃ - H.β₂ * (T₂ H / T₁ H)) / 2 * ε ^ 4 =
            ((H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) / 2 by ring]
      linarith
    obtain ⟨h1, h2⟩ := hpos_imp hβ_pos
    have hlt : muPlusFun H ε < muMinusFun H ε := h1.trans h2
    refine ⟨fun _ ↦ ⟨h1, h2⟩, h1.le, h2.le, ?_, ?_, ?_, ?_⟩
    · rw [muWedge_def, min_eq_left hlt.le]
    · rw [muVee_def, max_eq_right hlt.le]
    · rw [nuWedge_def, nuPlusFun_def, nuMinusFun_def, min_eq_left (by linarith)]
    · rw [nuVee_def, nuPlusFun_def, nuMinusFun_def, max_eq_right (by linarith)]

/-! ### 3. Theorem 1.1 (`\label{thm:main}`) and Approximating Ellipse (`\label{isola.intro}`) -/

/-- **Theorem 1.1 (`\label{thm:main}`, `\label{mupm}`, `\label{final.eig}`,
`\label{degenerateexpD0}`, `PD7.tex` L332–358)**:
First isola of modulational instability of deep-water Stokes waves around `(μ, ε) = (1/4, 0)`. -/
theorem thm_main (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    let H := stokesAssumptionH S hS
    let hγα := stokes_gamma1_sub_alpha1_ne_zero S hS
    ∃ ε₁ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ r_S r_D : ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ (mu0Fun H) (Metric.ball 0 ε₁) ∧
      AnalyticOnNhd ℝ (muPlusFun H) (Metric.ball 0 ε₁) ∧
      AnalyticOnNhd ℝ (muMinusFun H) (Metric.ball 0 ε₁) ∧
      IsAnalyticBigO1 (fun ε ↦ mu0Fun H ε - (1 / 4 - (57 / 64) * ε ^ 2)) 3 ∧
      IsAnalyticBigO1
        (fun ε ↦ muPlusFun H ε - (mu0Fun H ε - (111 * Real.sqrt 3 / 1024) * ε ^ 4)) 5 ∧
      IsAnalyticBigO1
        (fun ε ↦ muMinusFun H ε - (mu0Fun H ε + (111 * Real.sqrt 3 / 1024) * ε ^ 4)) 5 ∧
      IsAnalyticBigO r_S [(0, 3), (1, 2), (2, 0)] ∧
      IsAnalyticBigO r_D [(0, 9), (1, 7), (2, 2), (3, 0)] ∧
      (∀ ε ∈ Set.Ico (0 : ℝ) ε₁,
        |mu0Fun H ε - 1 / 4| < δ₀ ∧ |muPlusFun H ε - 1 / 4| < δ₀ ∧
        |muMinusFun H ε - 1 / 4| < δ₀ ∧
        muPlusFun H ε ≤ mu0Fun H ε ∧ mu0Fun H ε ≤ muMinusFun H ε ∧
        (0 < ε → muPlusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muMinusFun H ε)) ∧
      (∀ ε ∈ Set.Ico (0 : ℝ) ε₁, ∀ ν : ℝ, |mu0Fun H ε + ν - 1 / 4| < δ₀ →
        (LUnbounded S (mu0Fun H ε + ν) ε).spectrum ∩
            Metric.ball (I * (3 / 4 : ℂ)) r0Default =
          {eigPlus H (mu0Fun H ε + ν) ε, eigMinus H (mu0Fun H ε + ν) ε} ∧
        discrD H (mu0Fun H ε + ν) ε =
          (4107 / 65536) * ε ^ 8 - (16 / 9) * ν ^ 2 - (37 / 128) * ν * ε ^ 6 + r_D (ν, ε) ∧
        (ν ∈ Set.Ioo (nuPlusFun H ε) (nuMinusFun H ε) →
          0 < discrD H (mu0Fun H ε + ν) ε ∧
          0 < (eigPlus H (mu0Fun H ε + ν) ε).re ∧
          (eigMinus H (mu0Fun H ε + ν) ε).re < 0 ∧
          eigPlus H (mu0Fun H ε + ν) ε =
            I * ((3 / 4 + (4 / 3) * ν - (55 / 32) * ε ^ 2 + r_S (ν, ε) : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (Real.sqrt (discrD H (mu0Fun H ε + ν) ε) : ℂ) ∧
          eigMinus H (mu0Fun H ε + ν) ε =
            I * ((3 / 4 + (4 / 3) * ν - (55 / 32) * ε ^ 2 + r_S (ν, ε) : ℝ) : ℂ) -
              (1 / 2 : ℂ) * (Real.sqrt (discrD H (mu0Fun H ε + ν) ε) : ℂ)) ∧
        (ν ∉ Set.Ioo (nuPlusFun H ε) (nuMinusFun H ε) →
          discrD H (mu0Fun H ε + ν) ε ≤ 0 ∧
          (eigPlus H (mu0Fun H ε + ν) ε).re = 0 ∧
          (eigMinus H (mu0Fun H ε + ν) ε).re = 0 ∧
          eigPlus H (mu0Fun H ε + ν) ε =
            I * ((3 / 4 + (4 / 3) * ν - (55 / 32) * ε ^ 2 + r_S (ν, ε) : ℝ) : ℂ) +
              (I / 2) * (Real.sqrt |discrD H (mu0Fun H ε + ν) ε| : ℂ) ∧
          eigMinus H (mu0Fun H ε + ν) ε =
            I * ((3 / 4 + (4 / 3) * ν - (55 / 32) * ε ^ 2 + r_S (ν, ε) : ℝ) : ℂ) -
              (I / 2) * (Real.sqrt |discrD H (mu0Fun H ε + ν) ε| : ℂ))) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
        yWedge H ε < yVee H ε ∧
        ContinuousOn (fun y ↦ isolaX H hγα y ε) (Set.Icc (yWedge H ε) (yVee H ε)) ∧
        AnalyticOnNhd ℝ (fun y ↦ isolaX H hγα y ε) (Set.Ioo (yWedge H ε) (yVee H ε)) ∧
        (∀ y ∈ Set.Ioo (yWedge H ε) (yVee H ε),
          0 < isolaX H hγα y ε ∧
          eigPlus H (mu0Fun H ε + nuOfY H hγα y ε) ε = (isolaX H hγα y ε : ℂ) + I * (y : ℂ) ∧
          eigMinus H (mu0Fun H ε + nuOfY H hγα y ε) ε = -(isolaX H hγα y ε : ℂ) + I * (y : ℂ)) ∧
        (∀ y : ℝ, y = yWedge H ε ∨ y = yVee H ε →
          isolaX H hγα y ε = 0 ∧
          eigPlus H (mu0Fun H ε + nuOfY H hγα y ε) ε = I * (y : ℂ) ∧
          eigMinus H (mu0Fun H ε + nuOfY H hγα y ε) ε = I * (y : ℂ)) ∧
        Tendsto (fun y ↦ |deriv (fun t ↦ isolaX H hγα t ε) y|) (𝓝[>] (yWedge H ε)) atTop ∧
        Tendsto (fun y ↦ |deriv (fun t ↦ isolaX H hγα t ε) y|) (𝓝[<] (yVee H ε)) atTop ∧
        Convex ℝ (isolaRegion H hγα ε) ∧
        (∀ μ ∈ Set.Icc (muPlusFun H ε) (muMinusFun H ε),
          eigPlus H μ ε ∈ isolaRegion H hγα ε ∧ eigMinus H μ ε ∈ isolaRegion H hγα ε)) := by
  intro H hγα
  have hβ₁ : H.β₁ = 0 := by dsimp only [H]; rw [stokesAssumptionH_β₁, beta1Val_def]
  have hκ_val : H.β₃ - H.β₂ * (T₂ H / T₁ H) = 37 * Real.sqrt 3 / 512 := stokes_kappa_val S hS
  have hκ_ne : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0 := (stokes_kappa_pos S hS).ne'
  have hT₁_val : T₁ H = 4 / 3 := T₁_stokesAssumptionH S hS
  have hT₂_val : T₂ H = 19 / 16 := T₂_stokesAssumptionH S hS
  have hmu0_exp : IsAnalyticBigO1 (fun ε ↦ mu0Fun H ε - (1 / 4 - (57 / 64) * ε ^ 2)) 3 :=
    (stokes_mu0_and_sumS_exp_four S hS).1.mono (by decide : 3 ≤ 4)
  obtain ⟨hnu_p, hnu_m⟩ := expnuends H hβ₁
  have hmup_exp : IsAnalyticBigO1
      (fun ε ↦ muPlusFun H ε - (mu0Fun H ε - (111 * Real.sqrt 3 / 1024) * ε ^ 4)) 5 := by
    refine hnu_p.congr (.of_forall fun ε ↦ ?_)
    dsimp only
    rw [nuPlusFun_def, hκ_val, hT₁_val]; ring
  have hmum_exp : IsAnalyticBigO1
      (fun ε ↦ muMinusFun H ε - (mu0Fun H ε + (111 * Real.sqrt 3 / 1024) * ε ^ 4)) 5 := by
    refine hnu_m.congr (.of_forall fun ε ↦ ?_)
    dsimp only
    rw [nuMinusFun_def, hκ_val, hT₁_val]; ring
  let r_S : ℝ × ℝ → ℝ := fun p ↦
    sumS H (mu0Fun H p.2 + p.1) p.2 / 2 - (3 / 4 + (4 / 3) * p.1 - (55 / 32) * p.2 ^ 2)
  let r_D : ℝ × ℝ → ℝ := fun p ↦
    discrD H (mu0Fun H p.2 + p.1) p.2 -
      ((4107 / 65536) * p.2 ^ 8 - (16 / 9) * p.1 ^ 2 - (37 / 128) * p.1 * p.2 ^ 6)
  have hr_S : IsAnalyticBigO r_S [(0, 3), (1, 2), (2, 0)] := by
    refine ((degenerate_expS H).smul (1 / 2)).congr (.of_forall fun p ↦ ?_)
    dsimp only [r_S, H]
    rw [T₁_stokesAssumptionH, T₂_stokesAssumptionH, stokesAssumptionH_omegaStar,
      stokesAssumptionH_α₁, stokesAssumptionH_γ₁, stokesAssumptionH_α₂, stokesAssumptionH_γ₂,
      alpha1Val_def, gamma1Val_def, alpha2Val_def, gamma2Val_def, smul_eq_mul]
    ring
  have hr_D : IsAnalyticBigO r_D [(0, 9), (1, 7), (2, 2), (3, 0)] := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    refine (degenerate_expD H hβ₁).congr (.of_forall fun p ↦ ?_)
    dsimp only [r_D]
    rw [hκ_val, hT₁_val]
    have hb2 : H.β₂ = -1 / (2 * Real.sqrt 3) := by
      dsimp only [H]; rw [stokesAssumptionH_β₂, beta2Val_def]
    rw [hb2]
    field_simp [hs3]
    rw [hsq3]
    ring
  obtain ⟨δ_kato, hδ_kato, _, _, _, _, _, _, hspec_kato⟩ :=
    katoReduction_analytic_even S (p := 2) (by decide) (by decide) isSpectralGapRadius_r0Default
  obtain ⟨δ_deg, hδ_deg, ε_deg, hε_deg, hdeg_eigs⟩ := degenerate_eigenvalues H hβ₁ hκ_ne
  obtain ⟨ε_a0, hε_a0, ha_mu0⟩ :=
    Metric.eventually_nhds_iff_ball.1 (analyticAt_mu0Fun H).eventually_analyticAt
  obtain ⟨ε_ap, hε_ap, ha_mup⟩ :=
    Metric.eventually_nhds_iff_ball.1 (analyticAt_muPlusFun H).eventually_analyticAt
  obtain ⟨ε_am, hε_am, ha_mum⟩ :=
    Metric.eventually_nhds_iff_ball.1 (analyticAt_muMinusFun H).eventually_analyticAt
  let δ₀ : ℝ := min (δ_kato / 2) (δ_deg / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ_kato) (half_pos hδ_deg)
  have hev_box0 : ∀ᶠ ε : ℝ in 𝓝 0, |mu0Fun H ε - 1 / 4| < δ₀ := by
    have hc : ContinuousAt (fun ε ↦ |mu0Fun H ε - 1 / 4|) 0 :=
      ((analyticAt_mu0Fun H).continuousAt.sub continuousAt_const).abs
    refine hc.tendsto.eventually (gt_mem_nhds ?_)
    rw [mu0Fun_zero H]; dsimp only [H]; rw [stokesAssumptionH_muStar, sub_self, abs_zero]
    exact hδ₀
  have hev_boxp : ∀ᶠ ε : ℝ in 𝓝 0, |muPlusFun H ε - 1 / 4| < δ₀ := by
    have hc : ContinuousAt (fun ε ↦ |muPlusFun H ε - 1 / 4|) 0 :=
      ((analyticAt_muPlusFun H).continuousAt.sub continuousAt_const).abs
    refine hc.tendsto.eventually (gt_mem_nhds ?_)
    rw [muPlusFun_zero H]; dsimp only [H]; rw [stokesAssumptionH_muStar, sub_self, abs_zero]
    exact hδ₀
  have hev_boxm : ∀ᶠ ε : ℝ in 𝓝 0, |muMinusFun H ε - 1 / 4| < δ₀ := by
    have hc : ContinuousAt (fun ε ↦ |muMinusFun H ε - 1 / 4|) 0 :=
      ((analyticAt_muMinusFun H).continuousAt.sub continuousAt_const).abs
    refine hc.tendsto.eventually (gt_mem_nhds ?_)
    rw [muMinusFun_zero H]; dsimp only [H]; rw [stokesAssumptionH_muStar, sub_self, abs_zero]
    exact hδ₀
  have hev_all := hev_box0.and (hev_boxp.and (hev_boxm.and
    ((stokes_muPlus_lt_muMinus_near_zero S hS).and
      ((isola_graphs H hβ₁ hκ_ne hγα).and
        ((isolaX_vertical_tangent H hβ₁ hκ_ne hγα).and
          (convex_isolaRegion H hβ₁ hκ_ne hγα))))))
  obtain ⟨ε_ev, hε_ev, hall⟩ := Metric.eventually_nhds_iff_ball.1 hev_all
  let ε₁ : ℝ := min (min (min ε_a0 ε_ap) (min ε_am ε_deg)) (min ε_ev δ_kato)
  have hε₁ : 0 < ε₁ := lt_min (lt_min (lt_min hε_a0 hε_ap) (lt_min hε_am hε_deg))
    (lt_min hε_ev hδ_kato)
  have hε₁_a0 : ε₁ ≤ ε_a0 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₁_ap : ε₁ ≤ ε_ap :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₁_am : ε₁ ≤ ε_am :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁_deg : ε₁ ≤ ε_deg :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₁_ev : ε₁ ≤ ε_ev := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_kato : ε₁ ≤ δ_kato := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₁, hε₁, δ₀, hδ₀, r_S, r_D,
    fun x hx ↦ ha_mu0 x (Metric.ball_subset_ball hε₁_a0 hx),
    fun x hx ↦ ha_mup x (Metric.ball_subset_ball hε₁_ap hx),
    fun x hx ↦ ha_mum x (Metric.ball_subset_ball hε₁_am hx),
    hmu0_exp, hmup_exp, hmum_exp, hr_S, hr_D, ?_, ?_, ?_⟩
  · intro ε hε
    have hε_abs : |ε| < ε₁ := by rw [abs_of_nonneg hε.1]; exact hε.2
    have hmem_ev : ε ∈ Metric.ball (0 : ℝ) ε_ev := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hε_abs.trans_le hε₁_ev
    obtain ⟨hb0, hbp, hbm, hord, _, _, _⟩ := hall ε hmem_ev
    exact ⟨hb0, hbp, hbm, hord.2.1, hord.2.2.1, fun hpos ↦ hord.1 hpos.ne'⟩
  · intro ε hε ν hμ_lt
    have hε_abs : |ε| < ε₁ := by rw [abs_of_nonneg hε.1]; exact hε.2
    have hmem_ev : ε ∈ Metric.ball (0 : ℝ) ε_ev := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hε_abs.trans_le hε₁_ev
    obtain ⟨hb0, _, _, hord, _, _, _⟩ := hall ε hmem_ev
    have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
    have hμ_kato : |mu0Fun H ε + ν - muBar 2| < δ_kato := by
      rw [hm2]; exact hμ_lt.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_kato))
    have hε_kato : |ε| < δ_kato := hε_abs.trans_le hε₁_kato
    have hspec : KatoSpectralAt S 2 r0Default (mu0Fun H ε + ν) ε :=
      hspec_kato (mu0Fun H ε + ν) ε hμ_kato hε_kato
    have hsp := spectrum_LUnbounded_inter_ball_eq S hS hspec
    have hD_eq : discrD H (mu0Fun H ε + ν) ε =
        (4107 / 65536) * ε ^ 8 - (16 / 9) * ν ^ 2 - (37 / 128) * ν * ε ^ 6 + r_D (ν, ε) := by
      dsimp [r_D]; ring
    have hS_eq : (I / 2) * (sumS H (mu0Fun H ε + ν) ε : ℂ) =
        I * ((3 / 4 + (4 / 3) * ν - (55 / 32) * ε ^ 2 + r_S (ν, ε) : ℝ) : ℂ) := by
      have hs : sumS H (mu0Fun H ε + ν) ε / 2 =
          3 / 4 + (4 / 3) * ν - (55 / 32) * ε ^ 2 + r_S (ν, ε) := by dsimp [r_S]; ring
      rw [← hs]; push_cast; ring
    have hε_deg' : |ε| < ε_deg := hε_abs.trans_le hε₁_deg
    obtain ⟨_, _, hin_deg, hout_deg⟩ := hdeg_eigs ε hε_deg'
    have hν_deg : |ν| < δ_deg := by
      have h1 : |ν| ≤ |mu0Fun H ε + ν - 1 / 4| + |mu0Fun H ε - 1 / 4| := by
        have : ν = (mu0Fun H ε + ν - 1 / 4) - (mu0Fun H ε - 1 / 4) := by ring
        conv_lhs => rw [this]
        exact abs_sub _ _
      have h2 : δ₀ ≤ δ_deg / 2 := min_le_right _ _
      linarith
    have hnw_eq : nuWedge H ε = nuPlusFun H ε := hord.2.2.2.2.2.1
    have hnv_eq : nuVee H ε = nuMinusFun H ε := hord.2.2.2.2.2.2
    refine ⟨hsp, hD_eq, ?_, ?_⟩
    · intro hν_in
      rw [Set.mem_Ioo, ← hnw_eq, ← hnv_eq] at hν_in
      obtain ⟨hDpos, hrep, hrem, hep, hem⟩ := hin_deg ν hν_in
      rw [hS_eq] at hep hem
      exact ⟨hDpos, hrep, hrem, hep, hem⟩
    · intro hν_out
      have hν_out' : ν ≤ nuWedge H ε ∨ nuVee H ε ≤ ν := by
        rw [hnw_eq, hnv_eq]
        rcases le_or_gt ν (nuPlusFun H ε) with hle | hgt
        · exact Or.inl hle
        · exact Or.inr (le_of_not_gt fun hlt ↦ hν_out ⟨hgt, hlt⟩)
      obtain ⟨hDnonpos, hrep, hrem, hep, hem⟩ := hout_deg ν hν_deg hν_out'
      rw [hS_eq] at hep hem
      exact ⟨hDnonpos, hrep, hrem, hep, hem⟩
  · intro ε hε
    have hε_abs : |ε| < ε₁ := by rw [abs_of_pos hε.1]; exact hε.2
    have hmem_ev : ε ∈ Metric.ball (0 : ℝ) ε_ev := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hε_abs.trans_le hε₁_ev
    obtain ⟨_, _, _, hord, hgr, hvt, hcv⟩ := hall ε hmem_ev
    obtain ⟨hy_lt, hcont, hana, hin_y, hend_y⟩ := hgr hε.1.ne'
    obtain ⟨hvt_L, hvt_R⟩ := hvt hε.1.ne'
    obtain ⟨hconv, hmem_reg⟩ := hcv hε.1.ne'
    refine ⟨hy_lt, hcont, hana,
      fun y hy ↦ ⟨(hin_y y hy).2.1, (hin_y y hy).2.2.1, (hin_y y hy).2.2.2⟩,
      fun y hy ↦ ⟨(hend_y y hy).2.1, (hend_y y hy).2.2.1, (hend_y y hy).2.2.2⟩,
      hvt_L, hvt_R, hconv, fun μ hμ ↦ ?_⟩
    have hν : μ - mu0Fun H ε ∈ Set.Icc (nuWedge H ε) (nuVee H ε) := by
      rw [hord.2.2.2.2.2.1, hord.2.2.2.2.2.2, nuPlusFun_def, nuMinusFun_def]
      exact ⟨sub_le_sub_right hμ.1 _, sub_le_sub_right hμ.2 _⟩
    have hm := hmem_reg (μ - mu0Fun H ε) hν
    rwa [add_sub_cancel] at hm

/-- **Approximating ellipse of the first instability isola (`\label{isola.intro}`,
`PD7.tex` L373–375)**:
Discarding the cubic/quadratic `ν`-remainders yields approximate eigenvalues `λ̃^±(ν, ε)` whose
real and imaginary parts satisfy
`x² + (1/4) (1 + r_ell2(ε)) (y - y₀(ε))² = (4107 / 262144) ε⁸ (1 + r_ell0(ε))`
with `y₀(ε) = 3/4 - (55/32) ε² + r(ε⁴)`. -/
theorem thm_main_approximating_ellipse (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    let H := stokesAssumptionH S hS
    ∃ rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ, ∃ qD₃ qS₂ : ℝ × ℝ → ℝ, ∃ y₀ r_ell2 r_ell0 : ℝ → ℝ,
      IsAnalyticBigO1 rD₀ 1 ∧ IsAnalyticBigO1 rD₁ 1 ∧ IsAnalyticBigO1 rD₂ 2 ∧
      IsAnalyticBigO1 rS₀ 2 ∧ IsAnalyticBigO1 rS₁ 2 ∧
      AnalyticAt ℝ qD₃ 0 ∧ AnalyticAt ℝ qS₂ 0 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 0,
        discrD H (mu0Fun H p.2 + p.1) p.2 = approxD H rD₀ rD₁ rD₂ p.1 p.2 + qD₃ p * p.1 ^ 3) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 0,
        sumS H (mu0Fun H p.2 + p.1) p.2 = approxS H rS₀ rS₁ p.1 p.2 + qS₂ p * p.1 ^ 2) ∧
      AnalyticAt ℝ y₀ 0 ∧
      IsAnalyticBigO1 (fun ε ↦ y₀ ε - (3 / 4 - (55 / 32) * ε ^ 2)) 4 ∧
      IsAnalyticBigO1 r_ell2 2 ∧ IsAnalyticBigO1 r_ell0 1 ∧
      (∀ᶠ ε in 𝓝 0, ∀ ν : ℝ, (0 ≤ approxD H rD₀ rD₁ rD₂ ν ε ↔
        tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν ∧ ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε)) ∧
      (∀ᶠ ε in 𝓝 0, ∀ ν : ℝ, tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν →
        ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε →
        (let lp := approxTildeLamPlus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε
         let lm := approxTildeLamMinus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε
         lp.re ^ 2 + ((1 / 4) * (1 + r_ell2 ε)) * (lp.im - y₀ ε) ^ 2 =
           (4107 / 262144) * ε ^ 8 * (1 + r_ell0 ε) ∧
         lm.re ^ 2 + ((1 / 4) * (1 + r_ell2 ε)) * (lm.im - y₀ ε) ^ 2 =
           (4107 / 262144) * ε ^ 8 * (1 + r_ell0 ε))) := by
  intro H
  have hβ₁ : H.β₁ = 0 := by dsimp only [H]; rw [stokesAssumptionH_β₁, beta1Val_def]
  have hκ_val : H.β₃ - H.β₂ * (T₂ H / T₁ H) = 37 * Real.sqrt 3 / 512 := stokes_kappa_val S hS
  have hκ_ne : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0 := (stokes_kappa_pos S hS).ne'
  have hγα : H.γ₁ - H.α₁ ≠ 0 := stokes_gamma1_sub_alpha1_ne_zero S hS
  have hβ₂ : H.β₂ ≠ 0 := by
    dsimp only [H]; rw [stokesAssumptionH_β₂, beta2Val_def]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    exact div_ne_zero (by norm_num) (by positivity)
  have hT₁_val : T₁ H = 4 / 3 := T₁_stokesAssumptionH S hS
  have hT₂_val : T₂ H = 19 / 16 := T₂_stokesAssumptionH S hS
  have hcS_val : H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H = -55 / 16 := by
    rw [hT₁_val, hT₂_val]
    dsimp only [H]
    rw [stokesAssumptionH_α₁, stokesAssumptionH_γ₁, stokesAssumptionH_α₂, stokesAssumptionH_γ₂,
      alpha1Val_def, gamma1Val_def, alpha2Val_def, gamma2Val_def]
    norm_num
  have hcS : H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H ≠ 0 := by rw [hcS_val]; norm_num
  have hS₀_4 : IsAnalyticBigO1 (fun ε ↦ sumS H (mu0Fun H ε) ε -
      (2 * H.omegaStar + (H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H) * ε ^ 2)) 4 := by
    refine (stokes_mu0_and_sumS_exp_four S hS).2.congr (.of_forall fun ε ↦ ?_)
    dsimp only [H]
    rw [hcS_val, stokesAssumptionH_omegaStar]; ring
  obtain ⟨rD₀, rD₁, rD₂, rS₀, rS₁, qD₃, qS₂, y₀, r_ell2, r_ell0,
    hrD₀, hrD₁, hrD₂, hrS₀, hrS₁, hqD₃, hqS₂, hevD, hevS, hay₀, hy₀_exp,
    hr_e2, hr_e0, hdom, hell⟩ :=
    truncation_approximating_ellipse H hβ₁ hκ_ne hγα hβ₂ hcS hS₀_4
  have hy₀_exp' : IsAnalyticBigO1 (fun ε ↦ y₀ ε - (3 / 4 - (55 / 32) * ε ^ 2)) 4 := by
    refine hy₀_exp.congr (.of_forall fun ε ↦ ?_)
    dsimp only [H]
    rw [hT₁_val, hT₂_val, stokesAssumptionH_omegaStar, stokesAssumptionH_α₁, stokesAssumptionH_γ₁,
      stokesAssumptionH_α₂, stokesAssumptionH_γ₂, alpha1Val_def, gamma1Val_def, alpha2Val_def,
      gamma2Val_def]; ring
  have haspect (ε : ℝ) : T₁ H ^ 2 * (1 + r_ell2 ε) / (H.γ₁ - H.α₁) ^ 2 =
      (1 / 4) * (1 + r_ell2 ε) := by
    rw [hT₁_val]; dsimp only [H]
    rw [stokesAssumptionH_α₁, stokesAssumptionH_γ₁, alpha1Val_def, gamma1Val_def]; ring
  have hκ_sq : (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 = 4107 / 262144 := by
    rw [hκ_val]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1369 / 262144) * hsq3
  refine ⟨rD₀, rD₁, rD₂, rS₀, rS₁, qD₃, qS₂, y₀, r_ell2, r_ell0,
    hrD₀, hrD₁, hrD₂, hrS₀, hrS₁, hqD₃, hqS₂, hevD, hevS, hay₀, hy₀_exp',
    hr_e2, hr_e0, hdom, ?_⟩
  filter_upwards [hell] with ε hε ν hν1 hν2
  have hpair := hε ν hν1 hν2
  rw [haspect ε, hκ_sq] at hpair
  exact hpair

/-! ### 4. Machine-checked counterexamples for Erratum 1 and Erratum 2 -/

/-- **Erratum 1 counterexample (`PD7.tex` L576, L764–766)**:
At any odd `p` (`μ̄_p = 0`), `μ ↦ L_{μ,0}` is not differentiable at `μ̄_p = 0` because `|D + μ|`
acts on Fourier mode `j = 0` as multiplication by `|μ|`. -/
theorem not_differentiableAt_LOp_odd_muBar (S : StokesWaveFamily) {p : ℕ} (hodd : Odd p) :
    ¬ DifferentiableAt ℝ (fun μ : ℝ ↦ LOp S μ 0) (muBar p) := by
  have hm0 : muBar p = 0 := by simp [muBar_def, Nat.not_even_iff_odd.2 hodd]
  rw [hm0]
  intro hdiff
  let u₀ : YSpace := CircleSobolev.single 0 (WithLp.toLp 2 ![0, 1])
  let eval00 : (YSpace →L[ℂ] XSpace) →L[ℝ] ℝ :=
    Complex.reCLM.comp
      (((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ).comp
        (((CircleSobolev.coeffCLM (0 : ℤ)).restrictScalars ℝ).comp
          ((ContinuousLinearMap.apply ℂ XSpace u₀).restrictScalars ℝ)))
  have habs_diff : DifferentiableAt ℝ (fun μ : ℝ ↦ |μ|) 0 := by
    have hcomp := eval00.differentiableAt.comp (0 : ℝ) hdiff
    refine hcomp.congr_of_eventuallyEq (.of_forall fun μ ↦ ?_)
    dsimp only [eval00]
    simp [LOp_zero, coeff_L0_zero, u₀]
  exact not_differentiableAt_abs_zero habs_diff

/-- **Erratum 1 bivariate counterexample (`PD7.tex` L576, L764–766)**:
At any odd `p` (`μ̄_p = 0`), `(μ, ε) ↦ L_{μ,ε}` is not two-sided real-analytic at `(μ̄_p, 0)`. -/
theorem not_analyticAt_LOp_odd_muBar (S : StokesWaveFamily) {p : ℕ} (hodd : Odd p) :
    ¬ AnalyticAt ℝ (fun q : ℝ × ℝ ↦ LOp S q.1 q.2) (muBar p, 0) := by
  intro ha
  have ha1 : AnalyticAt ℝ (fun μ : ℝ ↦ LOp S μ 0) (muBar p) :=
    ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  exact not_differentiableAt_LOp_odd_muBar S hodd ha1.differentiableAt

/-- **Erratum 2 counterexample (`PD7.tex` L1710–1714, L1745–1747, `paritymatters` / `entexp2`)**:
The literal `(entexp2)` formula prints `p_{n-1}^{[κ]} δ ε^{n-1}` restricted to `κ ≢ n (mod 2)` and
`|κ| ≤ n - 1`, which evaluates to `0` at `(n, κ, j, σ', σ, δ, ε) = (2, 2, 0, +, -, 1, 1)`, whereas
the actual entanglement coefficient `\mathcal{B}_{1,2}^{[2]}(0, -; 2, +)` equals `-i / √3 ≠ 0`
(consistent with `PD7.tex` L2165 `Θ = -i / √3`). -/
theorem entCoeff_BJetMode_one_two_ne_literal_entexp2 :
    let literalRHS : ℂ :=
      if ((2 : ℤ) - (2 : ℤ)) % 2 ≠ 0 ∧ |(2 : ℤ)| ≤ (2 : ℤ) - 1 then
        -(1 / 4 : ℂ) * Sign.neg.cSqrt * star Sign.pos.cSqrt /
          (Real.sqrt (OmegaVal 0 (1 / 4) * OmegaVal 2 (1 / 4)) : ℂ) *
          (Sign.neg.toComplex * (OmegaVal 2 (1 / 4) : ℂ) +
            Sign.pos.toComplex * (OmegaVal 0 (1 / 4) : ℂ)) *
          (stokesPCoeff (2 - 1) 2 : ℂ) * ((1 : ℂ) * (1 : ℂ) ^ (2 - 1))
      else 0
    literalRHS = 0 ∧
      entCoeff 2 (BJetMode 2 1 2 2 1 1) (0 + 2) 0 .pos .neg = -I / (Real.sqrt 3 : ℂ) ∧
      entCoeff 2 (BJetMode 2 1 2 2 1 1) (0 + 2) 0 .pos .neg ≠ literalRHS := by
  intro literalRHS
  have hlit : literalRHS = 0 := by dsimp [literalRHS]
  have hent : entCoeff 2 (BJetMode 2 1 2 2 1 1) (0 + 2) 0 .pos .neg =
      -I / (Real.sqrt 3 : ℂ) := by
    rw [entCoeff_BJetMode_one_succ (by decide) (by decide) 1 1 2 0 .pos .neg]
    have hO0 : OmegaVal 0 (1 / 4) = 1 / 2 := by
      rw [OmegaVal_def]; push_cast
      rw [zero_add, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hO2 : OmegaVal (0 + 2) (1 / 4) = 3 / 2 := by
      rw [OmegaVal_def]; push_cast
      rw [show (2 : ℝ) + 1 / 4 = (3 / 2) ^ 2 by norm_num,
        abs_of_pos (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq : Real.sqrt ((1 / 2 : ℝ) * (3 / 2)) = Real.sqrt 3 / 2 := by
      rw [show (1 / 2 : ℝ) * (3 / 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hp22 : stokesPCoeff 2 2 = -2 := by rw [stokesPCoeff_def]; norm_num
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [hO0, hO2, hsq, hp22]
    simp only [Sign.cSqrt_neg, Sign.cSqrt_pos, star_one, Sign.toComplex_neg, Sign.toComplex_pos]
    push_cast
    field_simp [hs3]
    ring
  refine ⟨hlit, hent, ?_⟩
  rw [hent, hlit]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  exact div_ne_zero (neg_ne_zero.2 I_ne_zero) hs3

/-! ### 5. Canonical Stokes wave family and unconditional non-vacuity witness -/

private theorem isRealEvenCoeff_add {f g : CircleSobolev 2 ℂ}
    (hf : IsRealEvenCoeff f) (hg : IsRealEvenCoeff g) :
    IsRealEvenCoeff (f + g) := by
  rw [isRealEvenCoeff_def] at hf hg ⊢
  intro n
  simp [(hf n).1, (hg n).1, (hf n).2, (hg n).2]

private theorem isRealEvenCoeff_smul (c : ℝ) {f : CircleSobolev 2 ℂ}
    (hf : IsRealEvenCoeff f) :
    IsRealEvenCoeff (c • f) := by
  rw [isRealEvenCoeff_def] at hf ⊢
  intro n
  simp [← Complex.coe_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, (hf n).1,
    (hf n).2]

private theorem analyticAt_quartic_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₁ c₂ c₃ c₄ : E) :
    AnalyticAt ℝ (fun ε : ℝ ↦ ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃ + ε ^ 4 • c₄) 0 := by
  have hid : AnalyticAt ℝ (fun ε : ℝ ↦ ε) 0 := analyticAt_id
  have h1 : AnalyticAt ℝ (fun ε : ℝ ↦ ε • c₁) 0 := hid.smul analyticAt_const
  have h2 : AnalyticAt ℝ (fun ε : ℝ ↦ ε ^ 2 • c₂) 0 := (hid.pow 2).smul analyticAt_const
  have h3 : AnalyticAt ℝ (fun ε : ℝ ↦ ε ^ 3 • c₃) 0 := (hid.pow 3).smul analyticAt_const
  have h4 : AnalyticAt ℝ (fun ε : ℝ ↦ ε ^ 4 • c₄) 0 := (hid.pow 4).smul analyticAt_const
  exact ((h1.add h2).add h3).add h4

/-- Canonical degree-4 polynomial deep-water Stokes wave coefficient family `(p_ε, a_ε)`
realizing `(apexp)` (`PD7.tex` L513–520). -/
def canonicalStokesWaveFamily : StokesWaveFamily where
  p ε := ε • stokesP 1 + ε ^ 2 • stokesP 2 + ε ^ 3 • stokesP 3 + ε ^ 4 • stokesP 4
  a ε := ε • stokesA 1 + ε ^ 2 • stokesA 2 + ε ^ 3 • stokesA 3 + ε ^ 4 • stokesA 4
  analytic_p := analyticAt_quartic_poly _ _ _ _
  analytic_a := analyticAt_quartic_poly _ _ _ _
  p_zero := by simp
  a_zero := by simp
  realEven_p ε :=
    isRealEvenCoeff_add
      (isRealEvenCoeff_add
        (isRealEvenCoeff_add
          (isRealEvenCoeff_smul ε (isRealEvenCoeff_stokesP 1))
          (isRealEvenCoeff_smul (ε ^ 2) (isRealEvenCoeff_stokesP 2)))
        (isRealEvenCoeff_smul (ε ^ 3) (isRealEvenCoeff_stokesP 3)))
      (isRealEvenCoeff_smul (ε ^ 4) (isRealEvenCoeff_stokesP 4))
  realEven_a ε :=
    isRealEvenCoeff_add
      (isRealEvenCoeff_add
        (isRealEvenCoeff_add
          (isRealEvenCoeff_smul ε (isRealEvenCoeff_stokesA 1))
          (isRealEvenCoeff_smul (ε ^ 2) (isRealEvenCoeff_stokesA 2)))
        (isRealEvenCoeff_smul (ε ^ 3) (isRealEvenCoeff_stokesA 3)))
      (isRealEvenCoeff_smul (ε ^ 4) (isRealEvenCoeff_stokesA 4))

private theorem poly_iteratedDeriv_four (c : ℕ → CircleSobolev 2 ℂ) :
    let f : ℝ → CircleSobolev 2 ℂ :=
      fun ε ↦ ε • c 1 + ε ^ 2 • c 2 + ε ^ 3 • c 3 + ε ^ 4 • c 4
    ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ),
      iteratedDeriv n f 0 = (n.factorial : ℝ) • c n := by
  intro f
  have hf : AnalyticAt ℝ f 0 := analyticAt_quartic_poly _ _ _ _
  have htay := IsAnalyticBigO1.of_analyticAt_sub_taylor hf 5
  let c₀ : ℕ → CircleSobolev 2 ℂ := fun j ↦
    if j ∈ ({1, 2, 3, 4} : Finset ℕ) then c j else 0
  have hf_sum (ε : ℝ) : f ε = ∑ j ∈ Finset.range 5, ε ^ j • c₀ j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [f, c₀]
  let a : ℕ → ℕ → CircleSobolev 2 ℂ := fun i j ↦
    if i = 0 then c₀ j - (1 / (j.factorial : ℝ)) • iteratedDeriv j f 0 else 0
  have hbig : IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ ∑ j ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal j,
        (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2)
      (Finset.antidiagonal 5).toList := by
    have h1 := (IsAnalyticBigO.of_isAnalyticBigO1_snd htay).mono_monomial
      (M₂ := (Finset.antidiagonal 5).toList) fun mn hmn ↦ by
        rw [List.mem_singleton.1 hmn]
        exact ⟨(0, 5), Finset.mem_toList.2 (Finset.mem_antidiagonal.2 rfl), le_rfl, le_rfl⟩
    refine h1.congr (.of_forall fun q ↦ ?_)
    dsimp only
    rw [hf_sum q.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (0, j)]
    · dsimp only [a]
      simp only [pow_zero, one_mul, ↓reduceIte, smul_sub, smul_smul, div_eq_mul_inv]
    · intro ij hij hne
      have hij1 : ij.1 ≠ 0 := by
        have := Finset.mem_antidiagonal.1 hij
        intro h0; apply hne; ext <;> omega
      simp [a, hij1]
    · intro h
      exact (h (Finset.mem_antidiagonal.2 (Nat.zero_add j))).elim
  intro n hn
  have hn5 : 0 + n < 5 := by fin_cases hn <;> decide
  have hz := IsAnalyticBigO.poly_coeff_eq_zero 5 a
    (fun mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge) hbig 0 n hn5
  dsimp only [a, c₀] at hz
  simp only [↓reduceIte, hn, sub_eq_zero] at hz
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  calc iteratedDeriv n f 0
      = ((n.factorial : ℝ) * (1 / (n.factorial : ℝ))) • iteratedDeriv n f 0 := by
        rw [mul_one_div_cancel hfac, one_smul]
    _ = (n.factorial : ℝ) • ((1 / (n.factorial : ℝ)) • iteratedDeriv n f 0) :=
        (smul_smul _ _ _).symm
    _ = (n.factorial : ℝ) • c n := by rw [← hz]

/-- `canonicalStokesWaveFamily` satisfies the fourth-order deep-water Stokes expansion `(apexp)`. -/
theorem hasStokesExpansion_canonicalStokesWaveFamily :
    HasStokesExpansion canonicalStokesWaveFamily :=
  (hasStokesExpansion_def canonicalStokesWaveFamily).2 fun n hn ↦
    ⟨poly_iteratedDeriv_four stokesP n hn, poly_iteratedDeriv_four stokesA n hn⟩

/-- Unconditional non-vacuity witness for `thm_main`: there exists an explicit `StokesWaveFamily`
satisfying `HasStokesExpansion` whose linearized water-wave operator `L_{μ,ε}` exhibits the first
modulational instability isola near `(μ, ε) = (1/4, 0)` with strictly positive unstable real part
for every `ε ∈ (0, ε₁)` and `μ ∈ (μ₊(ε), μ₋(ε))`. -/
theorem exists_first_isola_stokes_waves_witness :
    ∃ (S : StokesWaveFamily) (hS : HasStokesExpansion S) (ε₁ δ₀ : ℝ),
      0 < ε₁ ∧ 0 < δ₀ ∧
      let H := stokesAssumptionH S hS
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
        muPlusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muMinusFun H ε ∧
        ∀ μ ∈ Set.Ioo (muPlusFun H ε) (muMinusFun H ε),
          ∃ z ∈ (LUnbounded S μ ε).spectrum, 0 < z.re := by
  let S := canonicalStokesWaveFamily
  let hS := hasStokesExpansion_canonicalStokesWaveFamily
  obtain ⟨ε₁, hε₁, δ₀, hδ₀, _, _, _, _, _, _, _, _, _, _, hcurves, hspec, _⟩ := thm_main S hS
  refine ⟨S, hS, ε₁, δ₀, hε₁, hδ₀, fun ε hε ↦ ?_⟩
  have hε_ico : ε ∈ Set.Ico (0 : ℝ) ε₁ := ⟨hε.1.le, hε.2⟩
  obtain ⟨_, hbp, hbm, _, _, hlt⟩ := hcurves ε hε_ico
  obtain ⟨hp0, h0m⟩ := hlt hε.1
  refine ⟨hp0, h0m, fun μ hμ ↦ ?_⟩
  let ν : ℝ := μ - mu0Fun (stokesAssumptionH S hS) ε
  have hμ_eq : mu0Fun (stokesAssumptionH S hS) ε + ν = μ := add_sub_cancel _ _
  have hμ_ball : |μ - 1 / 4| < δ₀ := by
    rw [abs_lt] at hbp hbm ⊢
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hν_in : ν ∈ Set.Ioo (nuPlusFun (stokesAssumptionH S hS) ε)
      (nuMinusFun (stokesAssumptionH S hS) ε) := by
    dsimp [ν]; rw [nuPlusFun_def, nuMinusFun_def]
    exact ⟨sub_lt_sub_right hμ.1 _, sub_lt_sub_right hμ.2 _⟩
  obtain ⟨hsp_eq, _, hin, _⟩ := hspec ε hε_ico ν (by rwa [hμ_eq])
  obtain ⟨_, hre_pos, _, _, _⟩ := hin hν_in
  have hmem : eigPlus (stokesAssumptionH S hS) (mu0Fun (stokesAssumptionH S hS) ε + ν) ε ∈
      (LUnbounded S (mu0Fun (stokesAssumptionH S hS) ε + ν) ε).spectrum ∩
        Metric.ball (I * (3 / 4 : ℂ)) r0Default := by
    rw [hsp_eq]; exact Set.mem_insert _ _
  rw [hμ_eq] at hmem hre_pos
  exact ⟨eigPlus (stokesAssumptionH S hS) μ ε, hmem.1, hre_pos⟩

end Papers.arxiv_2401_14689

end
