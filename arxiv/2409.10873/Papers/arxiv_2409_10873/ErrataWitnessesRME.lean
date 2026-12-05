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

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Papers.arxiv_2409_10873.RecursiveMonotonicity

import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Counterexamples for Differential RME (`t ≤ 0`) and Geometric Cutoff Monotonicity

This module constructs concrete, compiling counterexamples on `L²(ℝ)` (`mulRealLp volume id`)
for two abstract operator-theoretic statement discrepancies in Jingxuan Zhang, *"Spectral
localization estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean
with standard axioms:

1. **Differential RME for `t ≤ 0` (`THMRME` / `thm:RME`, lines 735–739, 942–947):**
   on `L²(ℝ)` with `H₀ = 0`, `V = 0`, and `φ = mulRealLp volume id`, `τ ↦ astlo φ hφ 1 s τ χ`
   reverses sign at `r < 0` (violating both `(RMEproto)` and `(rme)` for large `s`) and fails
   to be differentiable at `τ = 0`.
2. **Missing monotonicity `η' ≥ 0` in Proposition 3.4 (`propGeo`, Eq. `(41)`, lines 1351–1354):**
   a smooth bump supported inside `(0, 1)` vanishes on `[1, ∞)`, violating `(chi-ts-est)` on
   `L²(ℝ)`.

## Main declarations

* `erratum_THMRME_neg_time`, `erratum_thmRME_neg_time`, `erratum_astlo_not_differentiable_at_zero`
* `erratum_propGeo_missing_monotone`

## Source correspondence

* `MVENonLoc7.tex`, Section 2.3.2 (`THMRME`, lines 734–740), Section 3.1 (`thm:RME`,
  lines 939–949), and Section 3.3 (`propGeo`, Eq. `(41)`, lines 1350–1363).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal ContDiff BigOperators

/-! ### 1. Shared Multiplication Functional-Calculus Helpers -/

section SharedHelpers

private lemma spectralPVM_mulRealLp_id :
    (mulRealLp (volume : Measure ℝ) id).spectralPVM
        (isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable) =
      mulRealLpPVM (volume : Measure ℝ) id measurable_id := by
  rw [LinearPMap.spectralPVM_eq_realSpectralPVM]
  symm
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent
    (isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable)
    (hz := (by simp : (-Complex.I).im ≠ 0)) ?_
  exact (resolvent_mulRealLp_eq_integral_mulRealLpPVM volume id measurable_id
    (by simp : (-Complex.I).im ≠ 0)).symm

private lemma coeFn_scaledOp_mulRealLp_id (s α : ℝ) {η : ℝ → ℝ} (hm : Measurable η)
    (hb : ∃ M, ∀ x, |η x| ≤ M) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(scaledOp (mulRealLp volume id) (isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable)
        s α η hm hb g) =ᵐ[volume]
      fun x : ℝ ↦ (η ((x - α) / s) : ℂ) * g x := by
  rw [scaledOp_def, spectralPVM_mulRealLp_id]
  filter_upwards [coeFn_mulRealLpPVM_integral volume id measurable_id
    (boundedRealSymbol (fun r ↦ η ((r - α) / s))
      (hm.comp ((measurable_id.sub measurable_const).div_const s))
      (let ⟨M, hM⟩ := hb; ⟨M, fun r ↦ hM ((r - α) / s)⟩)) g] with x hx
  simpa using hx

private lemma coeFn_astlo_mulRealLp_id (c s t : ℝ) {η : ℝ → ℝ} (hm : Measurable η)
    (hb : ∃ M, ∀ x, |η x| ≤ M) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(astlo (mulRealLp volume id) (isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable)
        c s t η hm hb g) =ᵐ[volume]
      fun x : ℝ ↦ (η ((x - c * |t|) / s) : ℂ) * g x :=
  coeFn_scaledOp_mulRealLp_id s (c * |t|) hm hb g

end SharedHelpers

/-! ### 2. Differential RME Sign Reversal (`t < 0`) and Non-Differentiability (`t = 0`) -/

section Erratum1RME

private lemma smoothBoxBump_eq (a₁ a b b₁ x : ℝ) :
    smoothBoxBump a₁ a b b₁ x = Real.smoothTransition ((x - a₁) / (a - a₁)) *
      Real.smoothTransition ((b₁ - x) / (b₁ - b)) := rfl

private lemma stdAstloWeight_eq (δ x : ℝ) :
    stdAstloWeight δ x = smoothBoxBump (δ / 4) (3 * δ / 8) (5 * δ / 8) (3 * δ / 4) x := rfl

private lemma stdAstloCutoff_eq (δ : ℝ) :
    stdAstloCutoff δ = integralSqCutoff (stdAstloWeight δ) := rfl

private lemma stdAstloWeight_one_eq_one_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)) :
    stdAstloWeight 1 x = 1 := by
  have h1 : 1 ≤ (x - 1 / 4) / (3 * 1 / 8 - 1 / 4) :=
    (one_le_div (by norm_num)).mpr (by linarith [hx.1])
  have h2 : 1 ≤ (3 * 1 / 4 - x) / (3 * 1 / 4 - 5 * 1 / 8) :=
    (one_le_div (by norm_num)).mpr (by linarith [hx.2])
  rw [stdAstloWeight_eq, smoothBoxBump_eq, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma deriv_stdAstloCutoff_one_eq_one_on_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)) :
    deriv (stdAstloCutoff 1) x = 1 := by
  have hcont : Continuous (stdAstloWeight 1) := by
    have hfun : stdAstloWeight 1 = fun y : ℝ ↦
        Real.smoothTransition ((y - 1 / 4) / (3 * 1 / 8 - 1 / 4)) *
          Real.smoothTransition ((3 * 1 / 4 - y) / (3 * 1 / 4 - 5 * 1 / 8)) := by
      ext y; rw [stdAstloWeight_eq, smoothBoxBump_eq]
    rw [hfun]
    exact ((Real.smoothTransition.continuous.comp
      ((continuous_id.sub continuous_const).div_const _)).mul
      (Real.smoothTransition.continuous.comp
        ((continuous_const.sub continuous_id).div_const _)))
  rw [stdAstloCutoff_eq, deriv_integralSqCutoff hcont x, stdAstloWeight_one_eq_one_on_Icc hx,
    one_pow]

private lemma astlo_deriv_stdAstloCutoff_apply_band {s : ℝ} (hs : 0 < s) (r : ℝ) :
    let hφ := isSelfAdjoint_mulRealLp (volume : Measure ℝ) id measurable_id.aemeasurable
    let S : Set ℝ := Set.Icc (|r| + 3 * s / 8) (|r| + 5 * s / 8)
    let ψ : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp (s := S) 2 measurableSet_Icc measure_Icc_lt_top.ne (1 : ℂ)
    0 < ‖ψ‖ ∧
    (⟪ψ, astlo (mulRealLp volume id) hφ 1 s r (deriv (stdAstloCutoff 1))
      ((isAstloCutoff_stdAstloCutoff zero_lt_one).contDiff.continuous_deriv (by simp)).measurable
      (isAstloCutoff_stdAstloCutoff zero_lt_one).exists_abs_deriv_le ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
  intro hφ S ψ
  have hlen : 0 < (|r| + 5 * s / 8) - (|r| + 3 * s / 8) := by linarith
  have hvol_ne : (volume : Measure ℝ) S ≠ 0 := by
    simp only [S, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr hlen).ne'
  have hψ_pos : 0 < ‖ψ‖ := by
    dsimp only [ψ]
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol_ne measure_Icc_lt_top.ne) _
  refine ⟨hψ_pos, ?_⟩
  have hact : astlo (mulRealLp volume id) hφ 1 s r (deriv (stdAstloCutoff 1))
      ((isAstloCutoff_stdAstloCutoff zero_lt_one).contDiff.continuous_deriv (by simp)).measurable
      (isAstloCutoff_stdAstloCutoff zero_lt_one).exists_abs_deriv_le ψ = ψ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_astlo_mulRealLp_id 1 s r _ _ ψ,
      indicatorConstLp_coeFn (p := 2) (s := S) (hs := measurableSet_Icc)
        (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ))] with x hx hψx
    rw [hx]
    by_cases hmem : x ∈ S
    · rw [Set.mem_Icc] at hmem
      have hband : (x - 1 * |r|) / s ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) := by
        rw [one_mul, Set.mem_Icc]
        exact ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_iff₀ hs).mpr (by linarith)⟩
      rw [deriv_stdAstloCutoff_one_eq_one_on_Icc hband, Complex.ofReal_one, one_mul]
    · have h0 : (ψ : ℝ → ℂ) x = 0 := by rw [hψx, Set.indicator_of_notMem hmem]
      rw [h0, mul_zero]
  rw [hact, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

private lemma heisenbergEvol_zero_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V_zero : ℝ → H →L[ℂ] H) (hV_eq : V_zero = 0)
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V_zero τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V_zero τ‖ ≤ M) (τ : ℝ) (A : H →L[ℂ] H) :
    LinearPMap.heisenbergEvol
        (LinearPMap.interactionTimeDepPropagator (0 : H →ₗ.[ℂ] H)
          LinearPMap.isSelfAdjoint_zero V_zero hVs hVb) τ 0 A = A := by
  subst hV_eq
  ext x
  have hfree : ∀ σ : ℝ,
      LinearPMap.freePropagator (0 : H →ₗ.[ℂ] H) LinearPMap.isSelfAdjoint_zero σ = 1 := by
    intro σ
    ext y
    have hy : y ∈ (0 : H →ₗ.[ℂ] H).domain := by trivial
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun r : ℝ ↦ LinearPMap.freePropagator (0 : H →ₗ.[ℂ] H)
          LinearPMap.isSelfAdjoint_zero r y) 0 t := by
      intro t
      have hd := LinearPMap.hasDerivAt_freePropagator (0 : H →ₗ.[ℂ] H)
        LinearPMap.isSelfAdjoint_zero ⟨y, hy⟩ t
      have h0 : (0 : H →ₗ.[ℂ] H) ⟨LinearPMap.freePropagator (0 : H →ₗ.[ℂ] H)
          LinearPMap.isSelfAdjoint_zero t y,
          LinearPMap.freePropagator_mem_domain (0 : H →ₗ.[ℂ] H)
            LinearPMap.isSelfAdjoint_zero t ⟨y, hy⟩⟩ = 0 := rfl
      simpa [h0] using hd
    have hconst : LinearPMap.freePropagator (0 : H →ₗ.[ℂ] H)
        LinearPMap.isSelfAdjoint_zero σ y =
        LinearPMap.freePropagator (0 : H →ₗ.[ℂ] H) LinearPMap.isSelfAdjoint_zero 0 y :=
      is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
        (fun t ↦ (hderiv t).deriv) σ 0
    rw [hconst, LinearPMap.freePropagator_zero, one_apply_eq_self]
  have hadj : (LinearPMap.interactionTimeDepPropagator (0 : H →ₗ.[ℂ] H)
      LinearPMap.isSelfAdjoint_zero 0 hVs hVb τ 0).adjoint = 1 := by
    rw [LinearPMap.interactionTimeDepPropagator_adjoint _ _ hVs hVb
      (fun _ ↦ _root_.IsSelfAdjoint.zero _), LinearPMap.interactionTimeDepPropagator_zero,
      hfree (0 - τ)]
  have hprop : LinearPMap.interactionTimeDepPropagator (0 : H →ₗ.[ℂ] H)
      LinearPMap.isSelfAdjoint_zero 0 hVs hVb τ 0 = 1 := by
    rw [LinearPMap.interactionTimeDepPropagator_zero, hfree (τ - 0)]
  rw [LinearPMap.heisenbergEvol_apply, hadj, hprop, one_apply_eq_self, one_apply_eq_self]

/-- **Erratum #1 (`THMRME`, Section 2.3.2, `MVENonLoc7.tex` lines 735–739):**
for `H = L²(ℝ)`, `H₀ = 0`, `V = 0`, `φ = mulRealLp volume id`, `c = 1`, `κ = 0`, `n = 1`, and
`χ = stdAstloCutoff 1`, all standing assumptions `(C1)`–`(C2)` hold, yet the differential RME
inequality `(RMEproto)` fails for `r < 0` (at `r = -1` for sufficiently large `s > 0`). -/
theorem erratum_THMRME_neg_time :
    let H := Lp ℂ 2 (volume : Measure ℝ)
    let H₀ : H →ₗ.[ℂ] H := 0
    let hH₀ : IsSelfAdjoint H₀ := LinearPMap.isSelfAdjoint_zero
    let φ : H →ₗ.[ℂ] H := mulRealLp volume id
    let hφ : IsSelfAdjoint φ := isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable
    let V : ℝ → H →L[ℂ] H := 0
    let hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z) := fun _ ↦ continuous_const
    let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M :=
      fun _ _ ↦ ⟨0, fun _ _ ↦ by simp [V]⟩
    let U := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb
    let χ := stdAstloCutoff 1
    let hχ : IsAstloCutoff (1 - 0) χ := by simpa using isAstloCutoff_stdAstloCutoff zero_lt_one
    (∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain) ∧
    (∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) 0) ∧
    LinearPMap.HasBoundedFormCommutator φ H₀ 0 ∧
    LinearPMap.IsIteratedCommutatorSeq φ 0 1 ∧
    ¬ (∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (1 - 0) ξ),
      ∀ s > 0, ∀ r : ℝ, ∀ x : H, ∃ d : ℝ,
        HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
          (astlo φ hφ 1 s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d r ∧
        d ≤ -(1 - 0) * s⁻¹ * (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ 1 s r (deriv χ)
                (hχ.contDiff.continuous_deriv (by simp)).measurable
                hχ.exists_abs_deriv_le) x⟫_ℂ).re +
            C * (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ 1 s r (deriv ξ)
                (hξ.contDiff.continuous_deriv (by simp)).measurable
                hξ.exists_abs_deriv_le) x⟫_ℂ).re +
            C * s⁻¹ * ((s⁻¹) ^ 1 + (0 : ℝ)) * ‖x‖ ^ 2) := by
  intro H H₀ hH₀ φ hφ V hVs hVb U χ hχ
  refine ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ by simp [V], fun _ _ _ _ _ _ ↦ by simp [H₀],
    fun _ _ _ _ _ ↦ by simp, ?_⟩
  rintro ⟨C, hC, ξ, hξ, hbd⟩
  obtain ⟨M, hM⟩ := hξ.exists_abs_deriv_le
  set s : ℝ := max (C * max M 0 + C + 1) 1
  have hs : 0 < s := by positivity
  set S : Set ℝ := Set.Icc (|(-1 : ℝ)| + 3 * s / 8) (|(-1 : ℝ)| + 5 * s / 8)
  set ψ : H := indicatorConstLp (s := S) 2 measurableSet_Icc measure_Icc_lt_top.ne (1 : ℂ)
  obtain ⟨hψ_pos, hχ_val⟩ := astlo_deriv_stdAstloCutoff_apply_band hs (-1)
  obtain ⟨d, hd, hd_le⟩ := hbd s hs (-1) ψ
  have hderiv_actual : HasDerivAt (fun τ : ℝ ↦ (⟪ψ, LinearPMap.heisenbergEvol U τ 0
      (astlo φ hφ 1 s τ χ hχ.measurable hχ.exists_abs_le) ψ⟫_ℂ).re)
      (s⁻¹ * ‖ψ‖ ^ 2) (-1) := by
    have hfun : (fun τ : ℝ ↦ (⟪ψ, LinearPMap.heisenbergEvol U τ 0
        (astlo φ hφ 1 s τ χ hχ.measurable hχ.exists_abs_le) ψ⟫_ℂ).re) =
        fun τ : ℝ ↦ (⟪ψ, astlo φ hφ 1 s τ χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ).re := by
      ext τ; rw [heisenbergEvol_zero_op V rfl hVs hVb]
    rw [hfun]
    have hA := hasDerivAt_astlo_of_neg φ hφ 1 s (by norm_num : (-1 : ℝ) < 0)
      (hχ.contDiff.of_le (by simp)) hχ.exists_abs_le hχ.exists_abs_deriv_le
      (hχ.exists_abs_iteratedDeriv_le (by norm_num : 1 ≤ 2))
    have hvec := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (-1 : ℝ) hA
    have hinn : HasDerivAt (fun τ : ℝ ↦
        ⟪ψ, astlo φ hφ 1 s τ χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ)
        ⟪ψ, ((1 * s⁻¹ : ℂ) • astlo φ hφ 1 s (-1) (deriv χ)
          (hχ.contDiff.continuous_deriv (by simp)).measurable
          hχ.exists_abs_deriv_le) ψ⟫_ℂ (-1) :=
      LinearPMap.hasDerivAt_clm_comp (innerSL ℂ ψ) hvec
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-1 : ℝ) hinn
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, _root_.smul_apply, one_mul, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (s⁻¹ * ·) hχ_val
  have hd_eq : d = s⁻¹ * ‖ψ‖ ^ 2 := hd.unique hderiv_actual
  have hχ_ev : (⟪ψ, LinearPMap.heisenbergEvol U (-1) 0 (astlo φ hφ 1 s (-1) (deriv χ)
      (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) ψ⟫_ℂ).re =
      ‖ψ‖ ^ 2 := by
    rw [heisenbergEvol_zero_op V rfl hVs hVb]
    exact hχ_val
  have hξ_bd : (⟪ψ, LinearPMap.heisenbergEvol U (-1) 0 (astlo φ hφ 1 s (-1) (deriv ξ)
      (hξ.contDiff.continuous_deriv (by simp)).measurable hξ.exists_abs_deriv_le) ψ⟫_ℂ).re ≤
      max M 0 * ‖ψ‖ ^ 2 := by
    rw [heisenbergEvol_zero_op V rfl hVs hVb]
    have hle := astlo_le_smul_one φ hφ 1 s (-1)
      (hξ.contDiff.continuous_deriv (by simp)).measurable hξ.exists_abs_deriv_le
      fun y ↦ ((le_abs_self _).trans (hM y)).trans (le_max_left M 0)
    have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right ψ
    rw [sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right,
      inner_smul_right, RCLike.re_to_complex, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hpos
    linarith
  rw [hd_eq, hχ_ev] at hd_le
  have hrhs_le : -(1 - 0) * s⁻¹ * ‖ψ‖ ^ 2 + C * (s⁻¹) ^ 2 *
      (⟪ψ, LinearPMap.heisenbergEvol U (-1) 0 (astlo φ hφ 1 s (-1) (deriv ξ)
        (hξ.contDiff.continuous_deriv (by simp)).measurable hξ.exists_abs_deriv_le) ψ⟫_ℂ).re +
      C * s⁻¹ * ((s⁻¹) ^ 1 + (0 : ℝ)) * ‖ψ‖ ^ 2 ≤
      (-1 + (C * max M 0 + C) * s⁻¹) * s⁻¹ * ‖ψ‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hξ_bd (by positivity : 0 ≤ C * (s⁻¹) ^ 2)
    have hsimp : -(1 - 0 : ℝ) * s⁻¹ * ‖ψ‖ ^ 2 + C * (s⁻¹) ^ 2 * (max M 0 * ‖ψ‖ ^ 2) +
        C * s⁻¹ * ((s⁻¹) ^ 1 + (0 : ℝ)) * ‖ψ‖ ^ 2 =
        (-1 + (C * max M 0 + C) * s⁻¹) * s⁻¹ * ‖ψ‖ ^ 2 := by ring
    linarith
  have hs_big : C * max M 0 + C < s := by
    have hge : C * max M 0 + C + 1 ≤ s := le_max_left _ _
    linarith
  have hfrac_lt : (C * max M 0 + C) * s⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hs]; exact hs_big
  have hneg : (-1 + (C * max M 0 + C) * s⁻¹) * s⁻¹ * ‖ψ‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hs))
      (sq_pos_of_pos hψ_pos)
  have hpos_lhs : 0 < s⁻¹ * ‖ψ‖ ^ 2 := mul_pos (inv_pos.mpr hs) (sq_pos_of_pos hψ_pos)
  linarith [hd_le.trans hrhs_le]

/-- **Erratum #1 (`thm:RME`, Section 3.1, `MVENonLoc7.tex` lines 942–947):**
on the same system (`H₀ = 0`, `V = 0`, `φ = mulRealLp volume id`, `c = 1`, `κ = 0`, `n = 1`),
the free differential RME inequality `(rme)` also fails at `r = -1` for large `s > 0`. -/
theorem erratum_thmRME_neg_time :
    let H := Lp ℂ 2 (volume : Measure ℝ)
    let H₀ : H →ₗ.[ℂ] H := 0
    let hH₀ : IsSelfAdjoint H₀ := LinearPMap.isSelfAdjoint_zero
    let φ : H →ₗ.[ℂ] H := mulRealLp volume id
    let hφ : IsSelfAdjoint φ := isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable
    let V : ℝ → H →L[ℂ] H := 0
    let hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z) := fun _ ↦ continuous_const
    let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M :=
      fun _ _ ↦ ⟨0, fun _ _ ↦ by simp [V]⟩
    let U := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb
    let χ := stdAstloCutoff 1
    let hχ : IsAstloCutoff (1 - 0) χ := by simpa using isAstloCutoff_stdAstloCutoff zero_lt_one
    ¬ (∃ C > 0, ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff (1 - 0) (ξ k)),
      ∀ s > 0, ∀ r : ℝ, ∀ x : H, ∃ d : ℝ,
        HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
          (astlo φ hφ 1 s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d r ∧
        d ≤ -(1 - 0) * s⁻¹ * (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ 1 s r (deriv χ)
                (hχ.contDiff.continuous_deriv (by simp)).measurable
                hχ.exists_abs_deriv_le) x⟫_ℂ).re +
            (∑ k ∈ Finset.Icc 2 1, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
              (astlo φ hφ 1 s r (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) x⟫_ℂ).re) +
            C * (s⁻¹) ^ (1 + 1) * ‖x‖ ^ 2) := by
  intro H H₀ hH₀ φ hφ V hVs hVb U χ hχ hRME
  obtain ⟨_, _, _, _, hnot⟩ := erratum_THMRME_neg_time
  apply hnot
  obtain ⟨C, hC, ξ, hξ, hbd⟩ := hRME
  refine ⟨C, hC, ξ 2, hξ 2, fun s hs r x ↦ ?_⟩
  obtain ⟨d, hd, hle⟩ := hbd s hs r x
  have hsum_empty : Finset.Icc 2 1 = ∅ := by decide
  rw [hsum_empty, Finset.sum_empty, add_zero] at hle
  have hξ_nn : 0 ≤ (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ 1 s r (deriv (ξ 2))
      ((hξ 2).contDiff.continuous_deriv (by simp)).measurable
      (hξ 2).exists_abs_deriv_le) x⟫_ℂ).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (LinearPMap.heisenbergEvol_nonneg U r 0
      (astlo_nonneg φ hφ 1 s r _ _ (hξ 2).deriv_nonneg))).re_inner_nonneg_right x
  refine ⟨d, hd, hle.trans ?_⟩
  have h2 : 0 ≤ C * (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ 1 s r
      (deriv (ξ 2)) ((hξ 2).contDiff.continuous_deriv (by simp)).measurable
      (hξ 2).exists_abs_deriv_le) x⟫_ℂ).re := by positivity
  have hpow : C * s⁻¹ * ((s⁻¹) ^ 1 + (0 : ℝ)) * ‖x‖ ^ 2 = C * (s⁻¹) ^ (1 + 1) * ‖x‖ ^ 2 := by
    ring
  linarith

/-- **Erratum #1 (Non-differentiability at `t = 0`):** on `L²(ℝ)` with `H₀ = 0`, `V = 0`,
`φ = mulRealLp volume id`, `c = 1`, `s = 1`, and `ψ = 1_{[3/8, 5/8]}`, the expectation
`τ ↦ (⟪ψ, astlo φ hφ 1 1 τ (stdAstloCutoff 1) ψ⟫_ℂ).re` has opposite-signed one-sided derivatives
`±‖ψ‖²` at `τ = 0` and is therefore not differentiable at `τ = 0`. -/
theorem erratum_astlo_not_differentiable_at_zero :
    let H := Lp ℂ 2 (volume : Measure ℝ)
    let φ : H →ₗ.[ℂ] H := mulRealLp volume id
    let hφ : IsSelfAdjoint φ := isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable
    let χ := stdAstloCutoff 1
    let hχ : IsAstloCutoff 1 χ := isAstloCutoff_stdAstloCutoff zero_lt_one
    let ψ : H := indicatorConstLp (s := Set.Icc (3 / 8) (5 / 8)) 2 measurableSet_Icc
      measure_Icc_lt_top.ne (1 : ℂ)
    ¬ DifferentiableAt ℝ (fun τ : ℝ ↦
      (⟪ψ, astlo φ hφ 1 1 τ χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ).re) 0 := by
  intro H φ hφ χ hχ ψ hdiff
  set F : ℝ → ℝ := fun τ ↦ (⟪ψ, astlo φ hφ 1 1 τ χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ).re
  have hd := hdiff.hasDerivAt
  have hpos_aux : HasDerivAt (fun τ : ℝ ↦
      (⟪ψ, scaledOp φ hφ 1 (1 * τ) χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ).re)
      (-(1 * (1 : ℝ)⁻¹) * (⟪ψ, astlo φ hφ 1 1 0 (deriv χ)
        (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le ψ⟫_ℂ).re) 0 := by
    have hA := hasDerivAt_scaledOp_linear φ hφ 1 1 0 (hχ.contDiff.of_le (by simp))
      hχ.exists_abs_le hχ.exists_abs_deriv_le (hχ.exists_abs_iteratedDeriv_le (by norm_num : 1 ≤ 2))
    have hvec := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hA
    have hinn : HasDerivAt (fun τ ↦
        ⟪ψ, scaledOp φ hφ 1 (1 * τ) χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ)
        ⟪ψ, ((-1 * (1 : ℝ)⁻¹ : ℂ) • scaledOp φ hφ 1 (1 * 0) (deriv χ)
          (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) ψ⟫_ℂ 0 :=
      LinearPMap.hasDerivAt_clm_comp (innerSL ℂ ψ) hvec
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinn
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, _root_.smul_apply, inner_smul_right, mul_zero, inv_one,
      mul_one, neg_mul, Complex.neg_re, Complex.ofReal_one, Complex.mul_re, Complex.one_re,
      Complex.one_im, zero_mul, sub_zero, astlo_zero_time]
  have hneg_aux : HasDerivAt (fun τ : ℝ ↦
      (⟪ψ, scaledOp φ hφ 1 ((-1) * τ) χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ).re)
      (-((-1) * (1 : ℝ)⁻¹) * (⟪ψ, astlo φ hφ 1 1 0 (deriv χ)
        (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le ψ⟫_ℂ).re) 0 := by
    have hA := hasDerivAt_scaledOp_linear φ hφ (-1) 1 0 (hχ.contDiff.of_le (by simp))
      hχ.exists_abs_le hχ.exists_abs_deriv_le (hχ.exists_abs_iteratedDeriv_le (by norm_num : 1 ≤ 2))
    have hvec := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hA
    have hinn : HasDerivAt (fun τ ↦
        ⟪ψ, scaledOp φ hφ 1 ((-1) * τ) χ hχ.measurable hχ.exists_abs_le ψ⟫_ℂ)
        ⟪ψ, ((-(-1 : ℝ) * (1 : ℝ)⁻¹ : ℂ) • scaledOp φ hφ 1 ((-1) * 0) (deriv χ)
          (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) ψ⟫_ℂ 0 :=
      LinearPMap.hasDerivAt_clm_comp (innerSL ℂ ψ) hvec
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinn
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, _root_.smul_apply, inner_smul_right, neg_neg, inv_one,
      mul_one, mul_zero, Complex.ofReal_one, Complex.mul_re, astlo_zero_time]
    norm_num
  have hd_pos : HasDerivWithinAt F
      (-(1 * (1 : ℝ)⁻¹) * (⟪ψ, astlo φ hφ 1 1 0 (deriv χ)
        (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le ψ⟫_ℂ).re)
      (Set.Ici 0) 0 := by
    refine hpos_aux.hasDerivWithinAt.congr (fun τ hτ ↦ ?_) (by simp [F])
    simp only [F, astlo_of_nonneg φ hφ 1 1 (Set.mem_Ici.mp hτ)]
  have hd_neg : HasDerivWithinAt F
      (-((-1) * (1 : ℝ)⁻¹) * (⟪ψ, astlo φ hφ 1 1 0 (deriv χ)
        (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le ψ⟫_ℂ).re)
      (Set.Iic 0) 0 := by
    refine hneg_aux.hasDerivWithinAt.congr (fun τ hτ ↦ ?_) (by simp [F])
    simp only [F, astlo_of_nonpos φ hφ 1 1 (Set.mem_Iic.mp hτ), neg_mul]
  have hu1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hd_pos
  have hu2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hd_neg
  have hψ_band := astlo_deriv_stdAstloCutoff_apply_band (s := 1) zero_lt_one (r := 0)
  have hval : (⟪ψ, astlo φ hφ 1 1 0 (deriv χ)
      (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le ψ⟫_ℂ).re =
      ‖ψ‖ ^ 2 := by
    simpa [ψ, χ] using hψ_band.2
  have hpos_norm : 0 < ‖ψ‖ := by simpa [ψ] using hψ_band.1
  rw [hval] at hu1 hu2
  linarith [sq_pos_of_pos hpos_norm]

end Erratum1RME

/-! ### 3. Missing Monotonicity Hypothesis `η' ≥ 0` in `propGeo` (Eq. `(41)`) -/

section Erratum5PropGeo

/-- **Erratum #5 (`propGeo`, Section 3.3, `MVENonLoc7.tex` lines 1351–1354, Eq. `(41)`):**
without the monotonicity hypothesis `η' ≥ 0`, a smooth nonnegative bump `η` supported inside
`(0, 1)` vanishes on `[1, ∞)` while satisfying `η ≢ 0`, `tsupport η ⊆ (0, ∞)`, and
`tsupport η' ⊆ (0, 1)`, violating `P_{f(t)} ≤ ‖η‖_{L∞}⁻¹ A_s(t, η)`. -/
theorem erratum_propGeo_missing_monotone :
    let H := Lp ℂ 2 (volume : Measure ℝ)
    let φ : H →ₗ.[ℂ] H := mulRealLp volume id
    let hφ : IsSelfAdjoint φ := isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable
    let δ : ℝ := 1
    let c' : ℝ := 1
    let f : ℝ → ℝ := fun t ↦ 2 * |t|
    let t : ℝ := 1
    let η : ℝ → ℝ := smoothBoxBump (1 / 8) (1 / 4) (3 / 4) (7 / 8)
    let hη_c1 : ContDiff ℝ 1 η :=
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
    let hη_bdd : ∃ M₀, ∀ x, |η x| ≤ M₀ := ⟨1, fun x ↦ by
      have h0 : 0 ≤ η x :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have h1 : η x ≤ 1 := (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
      rw [abs_of_nonneg h0]; exact h1⟩
    c' * |t| < f t ∧
    (∀ x, 0 ≤ η x) ∧
    (∃ x, η x ≠ 0) ∧
    tsupport η ⊆ Set.Ioi 0 ∧
    tsupport (deriv η) ⊆ Set.Ioo 0 δ ∧
    ¬ (spectralUpperProj φ hφ (f t) ≤
      (((sSup (Set.range η))⁻¹ : ℝ) : ℂ) •
        astlo φ hφ c' (δ⁻¹ * (f t - c' * |t|)) t η hη_c1.continuous.measurable hη_bdd) := by
  intro H φ hφ δ c' f t η hη_c1 hη_bdd
  have hη_supp_Icc : tsupport η ⊆ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
    refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩) isClosed_Icc
    · by_contra hlt
      have hlt' : x < 1 / 8 := not_le.mp hlt
      have hle : (x - 1 / 8) / (1 / 4 - 1 / 8) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
      refine hx ?_
      dsimp only [η]
      rw [smoothBoxBump_eq, Real.smoothTransition.zero_of_nonpos hle, zero_mul]
    · by_contra hgt
      have hgt' : 7 / 8 < x := not_le.mp hgt
      have hle : (7 / 8 - x) / (7 / 8 - 3 / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
      refine hx ?_
      dsimp only [η]
      rw [smoothBoxBump_eq, Real.smoothTransition.zero_of_nonpos hle, mul_zero]
  have hη_half : η (1 / 2) = 1 := by
    have h1 : 1 ≤ ((1 / 2 : ℝ) - 1 / 8) / (1 / 4 - 1 / 8) := by norm_num
    have h2 : 1 ≤ (7 / 8 - (1 / 2 : ℝ)) / (7 / 8 - 3 / 4) := by norm_num
    rw [show η (1 / 2) = Real.smoothTransition (((1 / 2 : ℝ) - 1 / 8) / (1 / 4 - 1 / 8)) *
        Real.smoothTransition ((7 / 8 - (1 / 2 : ℝ)) / (7 / 8 - 3 / 4)) from rfl,
      Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hη_deriv_supp : tsupport (deriv η) ⊆ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hnot
    have hderiv0 : deriv η x = 0 := by
      have hev : η =ᶠ[𝓝 x] 0 := by
        refine Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hnot) fun y hy ↦ ?_
        have hnt : y ∉ tsupport η := fun hm ↦ hy (hη_supp_Icc hm)
        exact image_eq_zero_of_notMem_tsupport hnt
      rw [hev.deriv_eq]; simp
    exact hx hderiv0
  refine ⟨by norm_num [f, t, c'], fun x ↦ mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _), ⟨1 / 2, by rw [hη_half]; norm_num⟩,
    hη_supp_Icc.trans fun x hx ↦ by change (0 : ℝ) < x; linarith [hx.1],
    hη_deriv_supp.trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun hle ↦ ?_⟩
  set ψ : H := indicatorConstLp 2 (s := Set.Icc 3 4) measurableSet_Icc measure_Icc_lt_top.ne (1 : ℂ)
  have hψ_pos : 0 < ‖ψ‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    have hvol : (volume : Measure ℝ) (Set.Icc 3 4) ≠ 0 := by
      rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol measure_Icc_lt_top.ne) _
  have hproj : spectralUpperProj φ hφ (f t) ψ = ψ := by
    rw [spectralUpperProj_def, spectralPVM_mulRealLp_id]
    refine Lp.ext ?_
    filter_upwards [mulRealLpPVM_proj_apply_ae volume id measurable_id measurableSet_Ioi ψ,
      indicatorConstLp_coeFn (p := 2) (s := Set.Icc 3 4) (hs := measurableSet_Icc)
        (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ))] with x hx hψx
    rw [hx]
    by_cases hmem : x ∈ Set.Icc (3 : ℝ) 4
    · have hgt : (x : ℝ) ∈ id ⁻¹' Set.Ioi (f t) := by
        change f t < x; simp only [f, t]; norm_num; linarith [hmem.1]
      rw [Set.indicator_of_mem hgt]
    · have h0 : (ψ : ℝ → ℂ) x = 0 := by rw [hψx, Set.indicator_of_notMem hmem]
      by_cases hgt : x ∈ id ⁻¹' Set.Ioi (f t)
      · rw [Set.indicator_of_mem hgt, h0]
      · rw [Set.indicator_of_notMem hgt, h0]
  have hast :
      astlo φ hφ c' (δ⁻¹ * (f t - c' * |t|)) t η hη_c1.continuous.measurable hη_bdd ψ = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_astlo_mulRealLp_id c' (δ⁻¹ * (f t - c' * |t|)) t
        hη_c1.continuous.measurable hη_bdd ψ,
      indicatorConstLp_coeFn (p := 2) (s := Set.Icc 3 4) (hs := measurableSet_Icc)
        (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ)),
      Lp.coeFn_zero ℂ 2 volume] with x hx hψx h0
    rw [hx, h0, Pi.zero_apply]
    by_cases hmem : x ∈ Set.Icc (3 : ℝ) 4
    · have hge : (7 / 8 : ℝ) < (x - c' * |t|) / (δ⁻¹ * (f t - c' * |t|)) := by
        simp only [δ, c', f, t, abs_one, mul_one, inv_one, one_mul]; linarith [hmem.1]
      have hnt : (x - c' * |t|) / (δ⁻¹ * (f t - c' * |t|)) ∉ tsupport η :=
        fun hm ↦ not_le.mpr hge (hη_supp_Icc hm).2
      rw [image_eq_zero_of_notMem_tsupport hnt, Complex.ofReal_zero, zero_mul]
    · have hψ0 : (ψ : ℝ → ℂ) x = 0 := by rw [hψx, Set.indicator_of_notMem hmem]
      rw [hψ0, mul_zero]
  have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right ψ
  rw [sub_apply, _root_.smul_apply, hast, smul_zero, zero_sub, hproj, inner_neg_right,
    RCLike.re_to_complex, Complex.neg_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hpos
  linarith [sq_pos_of_pos hψ_pos]

end Erratum5PropGeo

end Papers.arxiv_2409_10873

end
