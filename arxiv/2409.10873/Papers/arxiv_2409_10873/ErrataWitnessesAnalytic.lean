module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.NonlocalApplications

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexamples for Radial Commutator Formula `(BpDef)` and Appendix A `(lemA.1)`

This module constructs concrete, compiling counterexamples on `L²(ℝ)` (`EuclideanSpace ℝ (Fin 1)`)
for two nonlocal integral-operator statement discrepancies in Jingxuan Zhang, *"Spectral
localization estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean
with standard axioms (see `ErrataWitnessesTail.lean` for Section 1 `(locEstL2)` and `(tailEst)`
counterexamples):

1. **Radial cancellation of the literal `B_p` formula (`BpDef`, Section 4, lines 1518, 1529):**
   for `d = 1`, `n = 2`, `a = 6`, `J(z) = (1 + ‖z‖²)^{-3}`, `K(x, y) = J(x - y)`, and `φ(x) = x₀`,
   Eq. `(BpDef)` prints `f(x)` instead of `f(y)`, making the `p = 1` integral
   `∫ K(x, y)(φ(x) - φ(y)) dy = 0` identically by oddness, whereas the actual commutator `[H₀, M_φ]`
   is nonzero on `(mulRealLp volume φ).domain`.
2. **Missing square root in Appendix A (`lemA.1`, Eq. `(CommEst)`, lines 2030, 2040):**
   for `d = 1`, `n = 1`, `L = 1`, `φ(x) = x₀`, and `J(z) = 1_{[-2, 2]}(z) / 2000`, Eq. `(A.1)`
   gives `M ≤ (1 / 125)² = 1 / 15625`, whereas `‖[A, M_φ]‖ ≥ 1 / 8000 > L¹ M`, refuting
   `‖ad^k_f(A)‖ ≤ L^k M` (whose sharp bound in `lemA1_lipschitz_schur` is `L^k √M`).

## Main declarations

* `erratum_BpDef_vanishes_for_radial_kernel`
* `erratum_lemA1_missing_sqrt`

## Source correspondence

* `MVENonLoc7.tex`, Section 4 (`BpDef`, lines 1516–1542) and Appendix A (`lemA.1`, Eqs. `(A.0)`–
  `(A.1)` and `(CommEst)`, lines 2021–2042).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal ContDiff BigOperators Interval

/-! ### 1. Shared 1D Euclidean Indicator and Kernel Inner-Product Helpers -/

section EuclidOneHelpers

private def euclidOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volumePreserving_euclidOneEquiv :
    MeasurePreserving euclidOneEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private def coordIcc (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc a b}

private lemma measurableSet_coordIcc (a b : ℝ) : MeasurableSet (coordIcc a b) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Icc

private lemma coordIcc_eq_preimage (a b : ℝ) :
    coordIcc a b = euclidOneEquiv ⁻¹' Set.Icc a b := by
  ext x
  simp [coordIcc, euclidOneEquiv, MeasurableEquiv.funUnique]

private lemma volume_coordIcc (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (coordIcc a b) = ENNReal.ofReal (b - a) := by
  rw [coordIcc_eq_preimage,
    volumePreserving_euclidOneEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]

private lemma volumeReal_coordIcc (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (coordIcc a b) =
      (ENNReal.ofReal (b - a)).toReal := by
  rw [Measure.real_def, volume_coordIcc]

private lemma volume_coordIcc_ne_top (a b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (coordIcc a b) ≠ ⊤ := by
  rw [volume_coordIcc]
  exact ENNReal.ofReal_ne_top

private lemma norm_euclidOne (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

private def coordLp (a b : ℝ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  indicatorConstLp (s := coordIcc a b) 2 (measurableSet_coordIcc a b)
    (volume_coordIcc_ne_top a b) (1 : ℂ)

private lemma norm_coordLp {a b : ℝ} (hab : a ≤ b) : ‖coordLp a b‖ = Real.sqrt (b - a) := by
  dsimp only [coordLp]
  rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
    volumeReal_coordIcc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow]

private lemma coordLp_mem_domain (a b : ℝ) :
    coordLp a b ∈
      (mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin 1))) (fun x ↦ x 0)).domain := by
  rw [mem_mulRealLp_domain_iff]
  set M : ℝ := max |a| |b|
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((x 0 : ℝ) : ℂ) * (coordLp a b : _ → ℂ) x)
      volume :=
    (Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine ((Lp.memLp (coordLp a b)).norm.const_mul M).mono' hmeas ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (s := coordIcc a b)
    (hs := measurableSet_coordIcc a b) (hμs := volume_coordIcc_ne_top a b) (c := (1 : ℂ))] with
    x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hmem : x ∈ coordIcc a b
  · have hbd : |x 0| ≤ M := abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hmem.2, le_abs_self b, le_max_right |a| |b|]⟩
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  · have h0 : (coordLp a b : EuclideanSpace ℝ (Fin 1) → ℂ) x = 0 := by
      change (indicatorConstLp (s := coordIcc a b) 2 (measurableSet_coordIcc a b)
        (volume_coordIcc_ne_top a b) (1 : ℂ) : _ → ℂ) x = 0
      rw [hx, Set.indicator_of_notMem hmem]
    simp [h0]

private lemma re_inner_coordLp_scalarKernelCLM_ge
    {K' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ}
    (hK' : AEStronglyMeasurable (uncurry K') (volume.prod volume)) {A B : ℝ≥0}
    (hA' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K' x y‖ₑ ∂volume ≤ A)
    (hB' : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K' x y‖ₑ ∂volume ≤ B)
    {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' c : ℝ}
    (ha₁ : a₁ ≤ a₁') (ha₁' : a₁' ≤ b₁') (hb₁ : b₁' ≤ b₁)
    (ha₂ : a₂ ≤ a₂') (ha₂' : a₂' ≤ b₂') (hb₂ : b₂' ≤ b₂)
    (hnonneg : ∀ x ∈ coordIcc a₁ b₁, ∀ y ∈ coordIcc a₂ b₂,
      (K' x y).im = 0 ∧ 0 ≤ (K' x y).re)
    (hlower : ∀ x ∈ coordIcc a₁' b₁', ∀ y ∈ coordIcc a₂' b₂', c ≤ (K' x y).re) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    c * (b₁' - a₁') * (b₂' - a₂') ≤
      (⟪coordLp a₁ b₁, scalarKernelCLM K' 2 hK' hA' hB' (coordLp a₂ b₂)⟫_ℂ).re := by
  intro _
  set T := scalarKernelCLM K' 2 hK' hA' hB'
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := (coordIcc a₁ b₁).indicator fun x ↦
    ∫ y, (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume
  have h_ae : (fun x ↦ Complex.reCLM ⟪(coordLp a₁ b₁ : _ → ℂ) x, (T (coordLp a₂ b₂) : _ → ℂ) x⟫_ℂ)
      =ᵐ[volume] F := by
    filter_upwards [coeFn_scalarKernelCLM (hK := hK') (hA := hA') (hB := hB') (coordLp a₂ b₂),
      ae_integrable_scalarKernel_mul hK' hA' hB' (coordLp a₂ b₂),
      indicatorConstLp_coeFn (p := 2) (s := coordIcc a₁ b₁) (hs := measurableSet_coordIcc a₁ b₁)
        (hμs := volume_coordIcc_ne_top a₁ b₁) (c := (1 : ℂ))] with x hTx hint hx1
    have hx1' : (coordLp a₁ b₁ : EuclideanSpace ℝ (Fin 1) → ℂ) x =
        (coordIcc a₁ b₁).indicator (fun _ ↦ (1 : ℂ)) x := hx1
    rw [Complex.reCLM_apply, RCLike.inner_apply, hx1']
    dsimp only [F]
    by_cases hmem : x ∈ coordIcc a₁ b₁
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, map_one, mul_one, hTx,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      rfl
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, map_zero, mul_zero,
        Complex.zero_re]
  have hF_int : Integrable F volume :=
    (Complex.reCLM.integrable_comp (L2.integrable_inner _ _)).congr h_ae
  rw [integral_congr_ae h_ae]
  have hF_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), 0 ≤ F x := by
    refine .of_forall fun x ↦ ?_
    dsimp only [F]
    by_cases hmem : x ∈ coordIcc a₁ b₁
    · rw [Set.indicator_of_mem hmem]
      refine integral_nonneg_of_ae (show ∀ᵐ y ∂volume,
          0 ≤ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re from ?_)
      filter_upwards [indicatorConstLp_coeFn (p := 2) (s := coordIcc a₂ b₂)
        (hs := measurableSet_coordIcc a₂ b₂) (hμs := volume_coordIcc_ne_top a₂ b₂)
        (c := (1 : ℂ))] with y hy
      have hy' : (coordLp a₂ b₂ : EuclideanSpace ℝ (Fin 1) → ℂ) y =
          (coordIcc a₂ b₂).indicator (fun _ ↦ (1 : ℂ)) y := hy
      rw [hy']
      by_cases hym : y ∈ coordIcc a₂ b₂
      · rw [Set.indicator_of_mem hym, mul_one]
        exact (hnonneg x hmem y hym).2
      · rw [Set.indicator_of_notMem hym, mul_zero, Complex.zero_re]
    · rw [Set.indicator_of_notMem hmem]
  have hF_ae : ∀ᵐ x ∂(volume.restrict (coordIcc a₁' b₁')), c * (b₂' - a₂') ≤ F x := by
    rw [ae_restrict_iff' (measurableSet_coordIcc a₁' b₁')]
    filter_upwards [ae_integrable_scalarKernel_mul hK' hA' hB' (coordLp a₂ b₂)] with x hint_c hx
    have hmem1 : x ∈ coordIcc a₁ b₁ := ⟨ha₁.trans hx.1, hx.2.trans hb₁⟩
    dsimp only [F]
    rw [Set.indicator_of_mem hmem1]
    have hint_y : Integrable (fun y ↦ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re) volume :=
      Complex.reCLM.integrable_comp hint_c
    have hsub : coordIcc a₂' b₂' ⊆ coordIcc a₂ b₂ := fun y hy ↦ ⟨ha₂.trans hy.1, hy.2.trans hb₂⟩
    have hy_nonneg : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        0 ≤ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (s := coordIcc a₂ b₂)
        (hs := measurableSet_coordIcc a₂ b₂) (hμs := volume_coordIcc_ne_top a₂ b₂)
        (c := (1 : ℂ))] with y hy
      have hy' : (coordLp a₂ b₂ : EuclideanSpace ℝ (Fin 1) → ℂ) y =
          (coordIcc a₂ b₂).indicator (fun _ ↦ (1 : ℂ)) y := hy
      rw [hy']
      by_cases hym : y ∈ coordIcc a₂ b₂
      · rw [Set.indicator_of_mem hym, mul_one]
        exact (hnonneg x hmem1 y hym).2
      · rw [Set.indicator_of_notMem hym, mul_zero, Complex.zero_re]
    have hmono1 : ∫ y in coordIcc a₂' b₂',
          (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume ≤
        ∫ y, (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume :=
      setIntegral_le_integral hint_y hy_nonneg
    have hconst : ∫ _ in coordIcc a₂' b₂', c ∂volume = c * (b₂' - a₂') := by
      rw [setIntegral_const, smul_eq_mul, volumeReal_coordIcc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ha₂'), mul_comm]
    have hmono2 : ∫ _ in coordIcc a₂' b₂', c ∂volume ≤
        ∫ y in coordIcc a₂' b₂', (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re ∂volume := by
      refine setIntegral_mono_ae_restrict
        (integrableOn_const (volume_coordIcc_ne_top a₂' b₂') (by simp)) hint_y.integrableOn ?_
      change ∀ᵐ y ∂(volume.restrict (coordIcc a₂' b₂')),
        c ≤ (K' x y * (coordLp a₂ b₂ : _ → ℂ) y).re
      rw [ae_restrict_iff' (measurableSet_coordIcc a₂' b₂')]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (s := coordIcc a₂ b₂)
        (hs := measurableSet_coordIcc a₂ b₂) (hμs := volume_coordIcc_ne_top a₂ b₂)
        (c := (1 : ℂ))] with y hy hym'
      have hy' : (coordLp a₂ b₂ : EuclideanSpace ℝ (Fin 1) → ℂ) y =
          (coordIcc a₂ b₂).indicator (fun _ ↦ (1 : ℂ)) y := hy
      rw [hy', Set.indicator_of_mem (hsub hym'), mul_one]
      exact hlower x hx y hym'
    linarith
  calc c * (b₁' - a₁') * (b₂' - a₂')
      = ∫ _ in coordIcc a₁' b₁', (c * (b₂' - a₂')) ∂volume := by
        rw [setIntegral_const, smul_eq_mul, volumeReal_coordIcc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁')]
        ring
    _ ≤ ∫ x in coordIcc a₁' b₁', F x ∂volume :=
        setIntegral_mono_ae_restrict
          (integrableOn_const (volume_coordIcc_ne_top a₁' b₁') eNorm_ne_top)
          hF_int.integrableOn hF_ae
    _ ≤ ∫ x, F x ∂volume := setIntegral_le_integral hF_int hF_nonneg

end EuclidOneHelpers

/-! ### 2. Radial Cancellation of the Literal `(BpDef)` Formula -/

section Erratum3BpDef

/-- **Erratum #3 (Section 4, `MVENonLoc7.tex`, Eq. `(BpDef)`, line 1518 & line 1529):**
for `d = 1`, `n = 2`, `a = 6`, `J(z) = (1 + ‖z‖²)^{-3}`, `K(x, y) = J(x - y)`, and `φ(x) = x₀`,
`H₀ = nonlocalPMap 0 K` satisfies all radial moment conditions `(j-cond)` and `φ ∈ \dot{W}^{1,∞}`
is `1`-Lipschitz, and the literal `(BpDef)` integral `x ↦ ∫ y, K(x, y)(φ(x) - φ(y)) dy` is
identically `0` (by oddness of `z ↦ J(z) z₀`), yet `[H₀, M_φ]` fails to vanish on
`(mulRealLp volume φ).domain` (`HasBoundedFormCommutator (mulRealLp volume φ) H₀ 0` fails). -/
theorem erratum_BpDef_vanishes_for_radial_kernel :
    let J : EuclideanSpace ℝ (Fin 1) → ℂ := fun z ↦ (((1 + ‖z‖ ^ 2) ^ (-(6 : ℝ) / 2) : ℝ) : ℂ)
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ := fun x y ↦ J (x - y)
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let hJ : ∀ m ∈ Finset.Icc 0 (2 + 1),
        Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ m * ‖J z‖) volume :=
      fun _ hm ↦ integrable_japaneseBracket_rpow_moment (by norm_num) (Finset.mem_Icc.mp hm).2
    let hschur := radialConvolution_moment_schur hJ
    let H₀ := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K
      (aestronglyMeasurable_sub_kernel (by fun_prop)) hschur.1 hschur.2.1
    IsSelfAdjoint H₀ ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1), |φ y - φ x| ≤ 1 * dist x y) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      ∫ y : EuclideanSpace ℝ (Fin 1), K x y * ((φ x - φ y : ℝ) : ℂ) ∂volume = 0) ∧
    ¬ LinearPMap.HasBoundedFormCommutator (mulRealLp volume φ) H₀ 0 := by
  intro J K φ hJ hschur H₀
  have hφ_meas : Measurable φ := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hφ_lip : ∀ x y : EuclideanSpace ℝ (Fin 1), |φ y - φ x| ≤ 1 * dist x y := by
    intro x y
    rw [one_mul, dist_eq_norm, norm_euclidOne]
    simp only [φ, PiLp.sub_apply, abs_sub_comm, le_rfl]
  have hK_sym : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin 1))).prod volume),
      K p.2 p.1 = starRingEnd ℂ (K p.1 p.2) := .of_forall fun p ↦ by
    simp [K, J, norm_sub_rev]
  have hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_nonlocalPMap (by simp)
    (aestronglyMeasurable_sub_kernel (by fun_prop)) hschur.1 hschur.2.1 hK_sym
  refine ⟨hH₀, hφ_lip, fun x ↦ ?_, fun hzero ↦ ?_⟩
  · have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ K x y * ((φ x - φ y : ℝ) : ℂ)) =
        fun y ↦ (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * ((z 0 : ℝ) : ℂ)) (x - y) := by
      ext y; simp [K, φ]
    rw [heq, integral_sub_left_eq_self (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * ((z 0 : ℝ) : ℂ))
      volume x]
    set I_val : ℂ := ∫ z : EuclideanSpace ℝ (Fin 1), J z * ((z 0 : ℝ) : ℂ) ∂volume
    have hneg : I_val = -I_val := by
      calc I_val
          = ∫ z : EuclideanSpace ℝ (Fin 1), J (-z) * (((-z) 0 : ℝ) : ℂ) ∂volume :=
            (integral_neg_eq_self _ volume).symm
        _ = ∫ z : EuclideanSpace ℝ (Fin 1), -(J z * ((z 0 : ℝ) : ℂ)) ∂volume := by
            congr 1; ext z; simp [J]
        _ = -I_val := integral_neg _
    have h2 : (2 : ℂ) * I_val = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hKm₁ : AEStronglyMeasurable (uncurry (mulCommKernel φ K 1)) (volume.prod volume) :=
      aestronglyMeasurable_mulCommKernel hφ_meas (aestronglyMeasurable_sub_kernel (by fun_prop)) 1
    have hA₁ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        ∫⁻ y, ‖mulCommKernel φ K 1 x y‖ₑ ∂volume ≤
          ((NNReal.mk 1 zero_le_one ^ 1 *
            Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 1 * ‖J z‖ ∂volume) : ℝ≥0) :
            ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_row_le zero_le_one hφ_lip
        (hschur.2.2.1 1 (by simp))
    have hB₁ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        ∫⁻ x, ‖mulCommKernel φ K 1 x y‖ₑ ∂volume ≤
          ((NNReal.mk 1 zero_le_one ^ 1 *
            Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 1 * ‖J z‖ ∂volume) : ℝ≥0) :
            ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_col_le zero_le_one hφ_lip
        (hschur.2.2.2 1 (by simp))
    have hfc := hasBoundedFormCommutator_nonlocalPMap (W := (0 : Lp ℂ ∞ volume)) (by simp)
      (aestronglyMeasurable_sub_kernel (by fun_prop)) hschur.1 hschur.2.1 hK_sym hKm₁ hA₁ hB₁
    have hu_mem := coordLp_mem_domain 0 1
    have hv_mem := coordLp_mem_domain 1 2
    have h0 := hzero (coordLp 0 1) (coordLp 1 2) trivial hu_mem trivial hv_mem
    have h1 := hfc (coordLp 0 1) (coordLp 1 2) trivial hu_mem trivial hv_mem
    have heq_inner : ⟪coordLp 0 1, scalarKernelCLM (mulCommKernel φ K 1) 2 hKm₁ hA₁ hB₁
        (coordLp 1 2)⟫_ℂ = 0 := by
      have hz0 : ⟪coordLp 0 1, (0 : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume) (coordLp 1 2)⟫_ℂ = 0 := by
        simp
      rw [hz0] at h0
      rw [h0] at h1
      simpa using h1.symm
    have hge : (1 / 125 : ℝ) * (1 / 2 - 0) * (2 - 3 / 2) ≤
        (⟪coordLp 0 1, scalarKernelCLM (mulCommKernel φ K 1) 2 hKm₁ hA₁ hB₁
          (coordLp 1 2)⟫_ℂ).re := by
      refine re_inner_coordLp_scalarKernelCLM_ge hKm₁ hA₁ hB₁
        (le_refl 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 2)
        (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
      · have hpos_j : 0 ≤ (1 + ‖x - y‖ ^ 2) ^ (-(6 : ℝ) / 2) := by positivity
        have hdiff : 0 ≤ φ y - φ x := by dsimp only [φ]; linarith [hx.2, hy.1]
        have hreal : mulCommKernel φ K 1 x y =
            (((φ y - φ x) * (1 + ‖x - y‖ ^ 2) ^ (-(6 : ℝ) / 2) : ℝ) : ℂ) := by
          rw [mulCommKernel_one]; dsimp only [K, J]; push_cast; ring
        rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, mul_nonneg hdiff hpos_j⟩
      · have hreal : (mulCommKernel φ K 1 x y).re =
            (y 0 - x 0) * (1 + ‖x - y‖ ^ 2) ^ (-(3 : ℝ)) := by
          rw [mulCommKernel_one]; dsimp only [K, J, φ]
          have h6 : -(6 : ℝ) / 2 = -(3 : ℝ) := by norm_num
          rw [← Complex.ofReal_mul, Complex.ofReal_re, h6]
        rw [hreal]
        have hdiff : 1 ≤ y 0 - x 0 := by linarith [hx.2, hy.1]
        have hdist : ‖x - y‖ ^ 2 ≤ 4 := by
          rw [norm_euclidOne]; simp only [PiLp.sub_apply]
          have hab : |x 0 - y 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2],
            by linarith [hx.2, hy.1]⟩
          nlinarith [abs_nonneg (x 0 - y 0)]
        have hbase : 1 + ‖x - y‖ ^ 2 ≤ 5 := by linarith
        have hpos_b : 0 < 1 + ‖x - y‖ ^ 2 := by positivity
        have hpow : (5 : ℝ) ^ (-(3 : ℝ)) ≤ (1 + ‖x - y‖ ^ 2) ^ (-(3 : ℝ)) := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_b.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_natCast, Real.rpow_natCast]
          exact inv_anti₀ (by positivity) (by gcongr)
        have h5 : (1 / 125 : ℝ) ≤ (1 + ‖x - y‖ ^ 2) ^ (-(3 : ℝ)) :=
          (by norm_num : (1 / 125 : ℝ) = (5 : ℝ) ^ (-(3 : ℝ))).trans_le hpow
        nlinarith
    rw [heq_inner, Complex.zero_re] at hge
    norm_num at hge

end Erratum3BpDef

/-! ### 3. Missing Square Root in Appendix A (`lemA.1`, Eq. `(CommEst)`) -/

section Erratum4LemA1

/-- **Erratum #4 (Appendix A, Lemma A.1 `lemA.1`, Eqs. `(A.1)` & `(CommEst)`, lines 2030, 2040):**
for `d = 1`, `n = 1`, `L = 1`, `φ(x) = x₀`, and `J(z) = 1_{[-2, 2]}(z) / 2000`, `A = nonlocalOp 0 K`
(`A u = -T_K u`) satisfies Eq. `(A.1)` with supremum `M ≤ (1 / 125)² = 1 / 15625`, yet the actual
commutator `[A, M_φ] = -T_{K_1}` has operator norm `≥ 1 / 8000 > L¹ M`, refuting Eq. `(CommEst)`.
(The sharp Schur bound is `L^k √M`, proved in `lemA1_lipschitz_schur`.) -/
theorem erratum_lemA1_missing_sqrt :
    let J : EuclideanSpace ℝ (Fin 1) → ℂ :=
      fun z ↦ if |z 0| ≤ 2 then ((1 / 2000 : ℝ) : ℂ) else 0
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ := fun x y ↦ J (x - y)
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let M : ℝ := ⨆ p : {p : ℕ // p ∈ Finset.Icc 1 (1 + 1)},
      (⨆ x : EuclideanSpace ℝ (Fin 1), ∫ y, ‖K x y‖ * dist x y ^ p.1 ∂volume) *
        (⨆ y : EuclideanSpace ℝ (Fin 1), ∫ x, ‖K x y‖ * dist x y ^ p.1 ∂volume)
    (∀ x y : EuclideanSpace ℝ (Fin 1), |φ y - φ x| ≤ 1 * dist x y) ∧
    (∀ m ∈ Finset.Icc 0 (1 + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ m * ‖J z‖) volume) ∧
    M ≤ (1 / 125 : ℝ) ^ 2 ∧
    ∀ (hK₀ : AEStronglyMeasurable (uncurry K) (volume.prod volume)) {A₀ B₀ : ℝ≥0}
      (hA₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A₀)
      (hB₀ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B₀),
      ∃ B₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        LinearPMap.HasBoundedCommutatorCLM (mulRealLp volume φ)
          (nonlocalOp 0 K hK₀ hA₀ hB₀) B₁ ∧
        (1 : ℝ) ^ 1 * M < ‖B₁‖ := by
  intro J K φ M
  have hφ_meas : Measurable φ := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hφ_lip : ∀ x y : EuclideanSpace ℝ (Fin 1), |φ y - φ x| ≤ 1 * dist x y := by
    intro x y; rw [one_mul, dist_eq_norm, norm_euclidOne]
    simp only [φ, PiLp.sub_apply, abs_sub_comm, le_rfl]
  have hJ_eq : J = (coordIcc (-2) 2).indicator (fun _ ↦ ((1 / 2000 : ℝ) : ℂ)) := by
    ext z
    by_cases hz : |z 0| ≤ 2
    · have hmem : z ∈ coordIcc (-2) 2 := abs_le.mp hz
      rw [Set.indicator_of_mem hmem]
      simp [J, hz]
    · have hnot : z ∉ coordIcc (-2) 2 := fun hm ↦ hz (abs_le.mpr hm)
      rw [Set.indicator_of_notMem hnot]
      simp [J, hz]
  have hJ_meas : AEStronglyMeasurable J volume := by
    rw [hJ_eq]
    exact aestronglyMeasurable_const.indicator (measurableSet_coordIcc (-2) 2)
  have hJ_int : ∀ m ∈ Finset.Icc 0 (1 + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ m * ‖J z‖) volume := by
    intro m _
    have hdom : Integrable ((coordIcc (-2) 2).indicator
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) ^ m / 2000)) volume :=
      (integrableOn_const (volume_coordIcc_ne_top (-2) 2) (by simp)).integrable_indicator
        (measurableSet_coordIcc (-2) 2)
    refine hdom.mono' ((continuous_norm.aestronglyMeasurable.pow m).mul hJ_meas.norm)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_euclidOne]
    by_cases hz : |z 0| ≤ 2
    · have hmem : z ∈ coordIcc (-2) 2 := abs_le.mp hz
      rw [Set.indicator_of_mem hmem]
      have hJz : ‖J z‖ = 1 / 2000 := by simp [J, hz]
      rw [hJz, one_div, ← div_eq_mul_inv]
      gcongr
    · have hnot : z ∉ coordIcc (-2) 2 := fun hm ↦ hz (abs_le.mpr hm)
      rw [Set.indicator_of_notMem hnot]
      have hJz : ‖J z‖ = 0 := by simp [J, hz]
      simp [hJz]
  have hmom_le : ∀ m ∈ Finset.Icc 1 (1 + 1),
      ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ m * ‖J z‖ ∂volume ≤ 1 / 125 := by
    intro m hm
    have hm2 : m ≤ 2 := (Finset.mem_Icc.mp hm).2
    have hdom : Integrable ((coordIcc (-2) 2).indicator
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (4 : ℝ) / 2000)) volume :=
      (integrableOn_const (volume_coordIcc_ne_top (-2) 2) (by simp)).integrable_indicator
        (measurableSet_coordIcc (-2) 2)
    have hint_val : ∫ z : EuclideanSpace ℝ (Fin 1),
        (coordIcc (-2) 2).indicator (fun _ ↦ (4 : ℝ) / 2000) z ∂volume = 1 / 125 := by
      rw [integral_indicator (measurableSet_coordIcc (-2) 2), setIntegral_const, smul_eq_mul,
        volumeReal_coordIcc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [← hint_val]
    refine integral_mono (hJ_int m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm2⟩)) hdom fun z ↦ ?_
    rw [norm_euclidOne]
    by_cases hz : |z 0| ≤ 2
    · have hmem : z ∈ coordIcc (-2) 2 := abs_le.mp hz
      rw [Set.indicator_of_mem hmem]
      have hJz : ‖J z‖ = 1 / 2000 := by simp [J, hz]
      rw [hJz]
      have hpow : |z 0| ^ m ≤ 4 :=
        (pow_le_pow_left₀ (abs_nonneg _) hz m).trans (by
          have : (2 : ℝ) ^ m ≤ 2 ^ 2 := by gcongr; norm_num
          linarith)
      nlinarith
    · have hnot : z ∉ coordIcc (-2) 2 := fun hm' ↦ hz (abs_le.mpr hm')
      rw [Set.indicator_of_notMem hnot]
      have hJz : ‖J z‖ = 0 := by simp [J, hz]
      simp [hJz]
  have hM_le : M ≤ (1 / 125 : ℝ) ^ 2 := by
    have _ : Nonempty {p : ℕ // p ∈ Finset.Icc 1 (1 + 1)} := ⟨⟨1, by simp⟩⟩
    refine ciSup_le fun p ↦ ?_
    have hp : p.1 ∈ Finset.Icc 1 (1 + 1) := p.2
    have hconst_row : ∀ x : EuclideanSpace ℝ (Fin 1),
        ∫ y, ‖K x y‖ * dist x y ^ p.1 ∂volume =
          ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ p.1 * ‖J z‖ ∂volume := fun x ↦ by
      simp_rw [K, dist_eq_norm, mul_comm (‖J (x - _)‖)]
      exact integral_sub_left_eq_self (fun z ↦ ‖z‖ ^ p.1 * ‖J z‖) volume x
    have hconst_col : ∀ y : EuclideanSpace ℝ (Fin 1),
        ∫ x, ‖K x y‖ * dist x y ^ p.1 ∂volume =
          ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ p.1 * ‖J z‖ ∂volume := fun y ↦ by
      simp_rw [K, dist_eq_norm, mul_comm (‖J (_ - y)‖)]
      exact integral_sub_right_eq_self (fun z ↦ ‖z‖ ^ p.1 * ‖J z‖) y
    simp only [hconst_row, hconst_col, ciSup_const]
    have hbd := hmom_le p.1 hp
    have hnn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ p.1 * ‖J z‖ ∂volume :=
      integral_nonneg fun z ↦ by positivity
    nlinarith
  refine ⟨hφ_lip, hJ_int, hM_le, fun hK₀ {A₀ B₀} hA₀ hB₀ ↦ ?_⟩
  have hschur := radialConvolution_moment_schur hJ_int
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hKm₁ : AEStronglyMeasurable (uncurry (mulCommKernel φ K 1)) (volume.prod volume) :=
    aestronglyMeasurable_mulCommKernel hφ_meas hK₀ 1
  have hA₁ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ∫⁻ y, ‖mulCommKernel φ K 1 x y‖ₑ ∂volume ≤
        ((NNReal.mk 1 zero_le_one ^ 1 *
          Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 1 * ‖J z‖ ∂volume) : ℝ≥0) :
          ℝ≥0∞) :=
    ae_lintegral_enorm_mulCommKernel_row_le zero_le_one hφ_lip
      (hschur.2.2.1 1 (by simp))
  have hB₁ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ∫⁻ x, ‖mulCommKernel φ K 1 x y‖ₑ ∂volume ≤
        ((NNReal.mk 1 zero_le_one ^ 1 *
          Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 1 * ‖J z‖ ∂volume) : ℝ≥0) :
          ℝ≥0∞) :=
    ae_lintegral_enorm_mulCommKernel_col_le zero_le_one hφ_lip
      (hschur.2.2.2 1 (by simp))
  set B₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    -scalarKernelCLM (mulCommKernel φ K 1) 2 hKm₁ hA₁ hB₁
  refine ⟨B₁, hasBoundedCommutatorCLM_nonlocalOp 0 hK₀ hA₀ hB₀ hKm₁ hA₁ hB₁, ?_⟩
  have hge : (1 / 2000 : ℝ) * (-1 / 2 - (-1)) * (1 - 1 / 2) ≤
      (⟪coordLp (-1) 0, scalarKernelCLM (mulCommKernel φ K 1) 2 hKm₁ hA₁ hB₁
        (coordLp 0 1)⟫_ℂ).re := by
    refine re_inner_coordLp_scalarKernelCLM_ge hKm₁ hA₁ hB₁
      (le_refl (-1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 1)
      (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
    · have habs : |x 0 - y 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2],
        by linarith [hx.2, hy.1]⟩
      have hreal : mulCommKernel φ K 1 x y =
          (((y 0 - x 0) * (1 / 2000 : ℝ) : ℝ) : ℂ) := by
        rw [mulCommKernel_one]; dsimp only [K, J, φ]
        simp only [PiLp.sub_apply, habs, ↓reduceIte]
        push_cast; ring
      rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, mul_nonneg (by linarith [hx.2, hy.1]) (by norm_num)⟩
    · have habs : |x 0 - y 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2],
        by linarith [hx.2, hy.1]⟩
      have hreal : mulCommKernel φ K 1 x y =
          (((y 0 - x 0) * (1 / 2000 : ℝ) : ℝ) : ℂ) := by
        rw [mulCommKernel_one]; dsimp only [K, J, φ]
        simp only [PiLp.sub_apply, habs, ↓reduceIte]
        push_cast; ring
      rw [hreal, Complex.ofReal_re]
      have hdiff : 1 ≤ y 0 - x 0 := by linarith [hx.2, hy.1]
      linarith
  have hge' : (1 / 8000 : ℝ) ≤ ‖⟪coordLp (-1) 0, B₁ (coordLp 0 1)⟫_ℂ‖ := by
    have hre_neg : ‖⟪coordLp (-1) 0, B₁ (coordLp 0 1)⟫_ℂ‖ ≥
        (⟪coordLp (-1) 0, scalarKernelCLM (mulCommKernel φ K 1) 2 hKm₁ hA₁ hB₁
          (coordLp 0 1)⟫_ℂ).re := by
      calc (⟪coordLp (-1) 0, scalarKernelCLM (mulCommKernel φ K 1) 2 hKm₁ hA₁ hB₁
              (coordLp 0 1)⟫_ℂ).re
          = (-⟪coordLp (-1) 0, B₁ (coordLp 0 1)⟫_ℂ).re := by simp [B₁]
        _ ≤ ‖-⟪coordLp (-1) 0, B₁ (coordLp 0 1)⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖⟪coordLp (-1) 0, B₁ (coordLp 0 1)⟫_ℂ‖ := norm_neg _
    linarith
  have hnorm_b : (1 / 8000 : ℝ) ≤ ‖B₁‖ := by
    have hu1 : ‖coordLp 0 1‖ = 1 := by rw [norm_coordLp (by norm_num)]; norm_num
    have hv1 : ‖coordLp (-1) 0‖ = 1 := by rw [norm_coordLp (by norm_num)]; norm_num
    calc (1 / 8000 : ℝ) ≤ ‖⟪coordLp (-1) 0, B₁ (coordLp 0 1)⟫_ℂ‖ := hge'
      _ ≤ ‖coordLp (-1) 0‖ * ‖B₁ (coordLp 0 1)‖ := norm_inner_le_norm _ _
      _ ≤ ‖coordLp (-1) 0‖ * (‖B₁‖ * ‖coordLp 0 1‖) := by gcongr; exact B₁.le_opNorm _
      _ = ‖B₁‖ := by rw [hu1, hv1]; ring
  linarith [show (1 : ℝ) ^ 1 * M ≤ (1 / 125 : ℝ) ^ 2 by nlinarith]

end Erratum4LemA1

end Papers.arxiv_2409_10873

end
