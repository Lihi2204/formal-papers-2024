module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Druskin, S. Moskow, M. Zaslavsky, "ROM
   inversion of monostatic data lifted to full MIMO", arXiv:2407.00822,
   https://arxiv.org/abs/2407.00822v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.NeumannRegularity
public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Wave Model, Neumann Scattering Operator, and Time-Domain Lippmann-Schwinger Equation

This module formalizes the forward acoustic wave scattering model, the MIMO and SISO data transfer
functions, reciprocity, and the time-domain Lippmann-Schwinger integral equation from Sections 1
and 2 of V. Druskin, S. Moskow, and M. Zaslavsky, *ROM inversion of monostatic data lifted to full
MIMO* (`arXiv:2407.00822v3`), under standard Lean axioms.

## Main declarations

- **Real-Hilbert spectral wave propagators**:
  - `realSpectralPVM_complexifyL2_integral_ofReal_im`: real-subspace invariance of the Borel
    functional calculus of `A.complexifyL2` for real-valued bounded Borel symbols.
  - `waveCosOp`, `waveAntiDerivOp`: bounded real operators realizing $\cos(\sqrt{\max(\lambda,0)}t)$
    and $\int_0^t \cos(\sqrt{\max(\lambda,0)}s)\,ds$ via the spectral theorem on `H`, with cosine
    angle-sum composition (`waveCosOp_comp_waveCosOp`, `inner_waveCosOp_waveCosOp`), norm bounds,
    self-adjointness, and strong continuity (`continuous_waveCosOp_apply`).
  - `waveSol`, `waveAntiDeriv`: forward wave solution $u(t) = \cos(\sqrt{A}t) g$ and background
    time anti-derivative $w^0(t) = \int_0^t u^0(s)\,ds$, together with strong second-order wave
    Cauchy-problem theorems (`waveSol_mem_domain`, `hasDerivAt_waveSol_zero`,
    `hasDerivAt_deriv_waveSol`, `deriv_deriv_waveSol_add_apply_eq_zero`,
    `waveAntiDeriv_mem_domain`, `deriv_deriv_waveAntiDeriv_add_apply_eq_zero`).
- **Homogeneous Neumann Schrödinger operator $A = -\Delta + q$ on $L^2(\Omega)$**:
  - `L2Omega`, `neumannLaplacianNeg`, `isSelfAdjoint_neumannLaplacianNeg`,
    `isNonnegative_neumannLaplacianNeg`, `neumannLaplacianNeg_apply_isNeumannH2`.
  - `potentialMulOp`, `memLp_top_of_continuous_hasCompactSupport`, `coeFn_potentialMulOp`,
    `inner_potentialMulOp`, `isSelfAdjoint_potentialMulOp`, `inner_potentialMulOp_self_nonneg`.
  - `neumannScatteringOp`, `neumannScatteringOp_domain`, `neumannScatteringOp_zero`,
    `isSelfAdjoint_neumannScatteringOp`, `isNonnegative_neumannScatteringOp`,
    `isNonnegative_neumannScatteringOp_of_hasCompactSupport`,
    `neumannScatteringOp_apply_isNeumannH2`.
- **MIMO/SISO transfer functions, reciprocity, and Lippmann-Schwinger equation**:
  - `mimoTransfer`, `sisoTransfer`, `sisoTransferMatrix`, `reciprocityExtend`,
    `isSymm_mimoTransfer`, `reciprocityExtend_mimoTransfer`, `mimoTransfer_l2Omega_apply`,
    `sisoTransfer_l2Omega_apply`.
  - `lippmann_schwinger_abstract`, `isSelfAdjoint_add_toPMap_top`, `lippmann_schwinger_time_domain`,
    `lippmann_schwinger_time_domain_of_hasCompactSupport`.

## Source correspondence

- Equations `\eqref{fullMIMO}` and `\eqref{SAR}`: `mimoTransfer`, `isSymm_mimoTransfer`,
  `reciprocityExtend`, `reciprocityExtend_mimoTransfer`, `sisoTransfer`, `sisoTransferMatrix`.
- Equations `\eqref{waveeq}`–`\eqref{exactsolution}`: `neumannLaplacianNeg`, `potentialMulOp`,
  `neumannScatteringOp`, `waveCosOp`, `waveSol`, `deriv_deriv_waveSol_add_apply_eq_zero`,
  `waveSol_zero`, `hasDerivAt_waveSol_zero`.
- Equation `\eqref{datadef}`: `sisoTransfer_l2Omega_apply`, `mimoTransfer_l2Omega_apply`.
- Equation `\eqref{waveeqic2}`: `waveAntiDeriv`, `waveAntiDeriv_zero`,
  `deriv_waveAntiDeriv_zero`, `deriv_deriv_waveAntiDeriv_add_apply_eq_zero`.
- Equation `\eqref{eq:LSTD}`: `lippmann_schwinger_abstract`, `lippmann_schwinger_time_domain`,
  `lippmann_schwinger_time_domain_of_hasCompactSupport`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00822

open Filter MeasureTheory Set TopologicalSpace Topology WithLp
open TauCeti (BoundedBorelFunction Complexification ProjValMeasure)
open TauCeti.ProjValMeasure (resolventSymbol)
open scoped ENNReal InnerProductSpace LinearPMap NNReal

/-! ### 1. Real-Subspace Invariance and Spectral Wave Propagators on Real Hilbert Spaces -/

section RealSpectralCalculus

private abbrev HC (X : Type*) := WithLp 2 (Complexification X)

section ConjBasic
variable {H : Type*} [NormedAddCommGroup H]
private def conjH (z : HC H) : HC H := toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
private lemma conjH_re (z : HC H) : (conjH z).ofLp.re = z.ofLp.re := rfl
private lemma conjH_im (z : HC H) : (conjH z).ofLp.im = -z.ofLp.im := rfl
private lemma conjH_conjH (z : HC H) : conjH (conjH z) = z := by
  apply ofLp_injective 2; ext <;> simp [conjH]
private lemma conjH_add (z w : HC H) : conjH (z + w) = conjH z + conjH w := by
  apply ofLp_injective 2; ext <;> simp [conjH]; abel
private lemma conjH_sub (z w : HC H) : conjH (z - w) = conjH z - conjH w := by
  apply ofLp_injective 2; ext <;> simp [conjH]; abel
private lemma conjH_toLp_ofReal (x : H) :
    conjH (toLp 2 (Complexification.ofReal x)) = toLp 2 (Complexification.ofReal x) := by
  apply ofLp_injective 2; ext <;> simp [conjH]
private lemma norm_conjH (z : HC H) : ‖conjH z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    WithLp.complexification_norm_sq_eq]; simp [conjH]
end ConjBasic

section ConjInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma conjH_smul (c : ℂ) (z : HC H) : conjH (c • z) = star c • conjH z := by
  apply ofLp_injective 2; ext
  · simp [conjH, Complexification.smul_re]
  · simp [conjH, Complexification.smul_im]; abel
private lemma inner_conjH (z w : HC H) : ⟪conjH z, conjH w⟫_ℂ = star ⟪z, w⟫_ℂ := by
  apply Complex.ext
  · simp [conjH, real_inner_comm]
  · simp [conjH, real_inner_comm]; ring
private lemma im_eq_zero_of_conjH_eq {z : HC H} (h : conjH z = z) : z.ofLp.im = 0 := by
  have h2 : (2 : ℝ) • z.ofLp.im = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg (fun w ↦ w.ofLp.im) h).symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
private def conjOp (T : HC H →L[ℂ] HC H) : HC H →L[ℂ] HC H :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ conjH (T (conjH z))
      map_add' := fun z w ↦ by rw [conjH_add, map_add, conjH_add]
      map_smul' := fun c z ↦ by rw [RingHom.id_apply, conjH_smul, map_smul, conjH_smul, star_star] }
    ‖T‖ fun z ↦ by
      change ‖conjH (T (conjH z))‖ ≤ ‖T‖ * ‖z‖; rw [norm_conjH]
      exact (T.le_opNorm (conjH z)).trans (by rw [norm_conjH])
private lemma conjOp_apply (T : HC H →L[ℂ] HC H) (z : HC H) :
    conjOp T z = conjH (T (conjH z)) := rfl
private lemma conjOp_id : conjOp (ContinuousLinearMap.id ℂ (HC H)) = .id ℂ (HC H) := by
  ext1 z; simp [conjOp_apply, conjH_conjH]
private lemma conjOp_add (T S : HC H →L[ℂ] HC H) : conjOp (T + S) = conjOp T + conjOp S := by
  ext1 z; simp [conjOp_apply, conjH_add]
private lemma conjOp_mul (T S : HC H →L[ℂ] HC H) : conjOp (T * S) = conjOp T * conjOp S := by
  ext1 z; simp [conjOp_apply, mul_apply_eq_comp, conjH_conjH]
private lemma conjOp_smul (c : ℂ) (T : HC H →L[ℂ] HC H) :
    conjOp (c • T) = star c • conjOp T := by ext1 z; simp [conjOp_apply, conjH_smul]
private lemma norm_conjOp_le (T : HC H →L[ℂ] HC H) : ‖conjOp T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
private def conjOpCLM : (HC H →L[ℂ] HC H) →L[ℝ] (HC H →L[ℂ] HC H) :=
  LinearMap.mkContinuous
    { toFun := conjOp, map_add' := conjOp_add
      map_smul' := fun r T ↦ by
        ext1 z; simp only [RingHom.id_apply, conjOp_apply, smul_apply]
        rw [← Complex.coe_smul, ← Complex.coe_smul, conjH_smul, RCLike.star_def,
          Complex.conj_ofReal] }
    1 fun T ↦ by rw [one_mul]; exact norm_conjOp_le T
private lemma continuous_conjOp : Continuous (conjOp (H := H)) := conjOpCLM.continuous
private lemma conjH_mem_complexifyL2_domain (A : H →ₗ.[ℝ] H) {z : HC H}
    (hz : z ∈ A.complexifyL2.domain) : conjH z ∈ A.complexifyL2.domain := by
  rw [A.mem_complexifyL2_domain] at hz ⊢; exact ⟨hz.1, A.domain.neg_mem hz.2⟩
private lemma complexifyL2_conjH (A : H →ₗ.[ℝ] H) (z : A.complexifyL2.domain) :
    A.complexifyL2 ⟨conjH (z : HC H), conjH_mem_complexifyL2_domain A z.2⟩ =
      conjH (A.complexifyL2 z) := by
  apply ofLp_injective 2; ext
  · simp [conjH]
  · simp only [LinearPMap.complexifyL2_apply_im, conjH_im]
    have him : (⟨-(z : HC H).ofLp.im, A.domain.neg_mem
        ((A.mem_complexifyL2_domain _).1 z.2).2⟩ : A.domain) =
        -⟨(z : HC H).ofLp.im, ((A.mem_complexifyL2_domain _).1 z.2).2⟩ := rfl
    rw [him, LinearPMap.map_neg]
private def ofRealCLM : H →L[ℝ] HC H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ toLp 2 (Complexification.ofReal x)
      map_add' := fun x y ↦ by apply ofLp_injective 2; ext <;> simp
      map_smul' := fun r x ↦ by apply ofLp_injective 2; ext <;> simp [← Complex.coe_smul] }
    1 fun x ↦ by simp
private def reCLM : HC H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.ofLp.re, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r z ↦ by simp [← Complex.coe_smul] }
    1 fun z ↦ by
      change ‖z.ofLp.re‖ ≤ 1 * ‖z‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq]
      linarith [sq_nonneg ‖z.ofLp.im‖]
@[simp] private lemma ofRealCLM_apply (x : H) :
    ofRealCLM x = toLp 2 (Complexification.ofReal x) := rfl
@[simp] private lemma reCLM_apply (z : HC H) : reCLM z = z.ofLp.re := rfl
private lemma isNonnegative_complexifyL2 {A : H →ₗ.[ℝ] H} (hA_nn : A.IsNonnegative) :
    A.complexifyL2.IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro z
  let zr : A.domain := ⟨(z : HC H).ofLp.re, ((A.mem_complexifyL2_domain _).1 z.2).1⟩
  let zi : A.domain := ⟨(z : HC H).ofLp.im, ((A.mem_complexifyL2_domain _).1 z.2).2⟩
  change 0 ≤ ((⟪(z : HC H), A.complexifyL2 z⟫_ℂ).re)
  rw [WithLp.complexification_re_inner, A.complexifyL2_apply_re, A.complexifyL2_apply_im]
  exact add_nonneg (hA_nn.inner_nonneg_real zr) (hA_nn.inner_nonneg_real zi)
end ConjInner

/-! #### Bounded wave symbols on `ℝ` -/

private def cosWaveSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun lam : ℝ ↦ (Real.cos (Real.sqrt (max lam 0) * t) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).mul
        continuous_const))).measurable
    ⟨1, zero_le_one, fun lam ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩

@[simp] private lemma cosWaveSymbol_apply (t lam : ℝ) :
    cosWaveSymbol t lam = (Real.cos (Real.sqrt (max lam 0) * t) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma star_cosWaveSymbol (t : ℝ) : star (cosWaveSymbol t) = cosWaveSymbol t := by
  ext lam; rw [BoundedBorelFunction.star_apply, cosWaveSymbol_apply, RCLike.star_def,
    Complex.conj_ofReal]

@[simp] private lemma cosWaveSymbol_zero : cosWaveSymbol 0 = 1 := by ext lam; simp
private lemma cosWaveSymbol_neg (t : ℝ) : cosWaveSymbol (-t) = cosWaveSymbol t := by
  ext lam; simp [mul_neg, Real.cos_neg]

private lemma cosWaveSymbol_mul (t s : ℝ) :
    cosWaveSymbol t * cosWaveSymbol s =
      ((1 / 2 : ℝ) : ℂ) • (cosWaveSymbol (t - s) + cosWaveSymbol (t + s)) := by
  ext lam
  simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.smul_apply,
    BoundedBorelFunction.add_apply, cosWaveSymbol_apply]
  set ω := Real.sqrt (max lam 0)
  have htrig : Real.cos (ω * t) * Real.cos (ω * s) =
      (1 / 2 : ℝ) * (Real.cos (ω * (t - s)) + Real.cos (ω * (t + s))) := by
    have h1 : Real.cos (ω * (t - s)) = Real.cos (ω * t) * Real.cos (ω * s) +
        Real.sin (ω * t) * Real.sin (ω * s) := by rw [mul_sub, Real.cos_sub]
    have h2 : Real.cos (ω * (t + s)) = Real.cos (ω * t) * Real.cos (ω * s) -
        Real.sin (ω * t) * Real.sin (ω * s) := by rw [mul_add, Real.cos_add]
    rw [h1, h2]; ring
  calc (Real.cos (ω * t) : ℂ) * (Real.cos (ω * s) : ℂ)
      = ((Real.cos (ω * t) * Real.cos (ω * s) : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    _ = (((1 / 2 : ℝ) * (Real.cos (ω * (t - s)) + Real.cos (ω * (t + s))) : ℝ) : ℂ) := by
        rw [htrig]
    _ = _ := by push_cast; rfl

private def sincWaveReal (ω t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.cos (ω * s)

private lemma hasDerivAt_sincWaveReal (ω t : ℝ) :
    HasDerivAt (sincWaveReal ω) (Real.cos (ω * t)) t := by
  have hc : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).hasDerivAt

private lemma norm_sincWaveReal_le (ω t : ℝ) : ‖sincWaveReal ω t‖ ≤ |t| := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := t)
    (f := fun s : ℝ ↦ Real.cos (ω * s)) fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  simpa only [sincWaveReal, one_mul, sub_zero] using hb

private lemma measurable_sincWaveReal (t : ℝ) : Measurable (fun ω : ℝ ↦ sincWaveReal ω t) := by
  refine Continuous.measurable (continuous_iff_continuousAt.2 fun ω₀ ↦ ?_)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun ω ↦
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ ↦
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt.tendsto)

private def antiDerivWaveSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun lam : ℝ ↦ (sincWaveReal (Real.sqrt (max lam 0)) t : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_sincWaveReal t).comp
        (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable))
    ⟨|t|, abs_nonneg t, fun lam ↦ by rw [Complex.norm_real]; exact norm_sincWaveReal_le _ t⟩

@[simp] private lemma antiDerivWaveSymbol_apply (t lam : ℝ) :
    antiDerivWaveSymbol t lam = (sincWaveReal (Real.sqrt (max lam 0)) t : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma star_antiDerivWaveSymbol (t : ℝ) :
    star (antiDerivWaveSymbol t) = antiDerivWaveSymbol t := by
  ext lam; rw [BoundedBorelFunction.star_apply, antiDerivWaveSymbol_apply, RCLike.star_def,
    Complex.conj_ofReal]

private lemma neg_mul_sincWaveReal_eq_neg_sqrt_mul_sin {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    -sincWaveReal (Real.sqrt lam) t * lam = -Real.sin (Real.sqrt lam * t) * Real.sqrt lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [sincWaveReal]
  · set ω := Real.sqrt lam
    have hω : ω ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hsq : lam = ω ^ 2 := (Real.sq_sqrt hlam).symm
    have hftc : sincWaveReal ω t = Real.sin (ω * t) / ω := by
      have hd : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u : ℝ ↦ Real.sin (ω * u) / ω) (Real.cos (ω * s)) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by
          simpa using (hasDerivAt_id s).const_mul ω
        simpa [mul_div_cancel_right₀ _ hω] using
          ((Real.hasDerivAt_sin (ω * s)).comp s hlin).div_const ω
      simpa [sincWaveReal] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
    rw [hftc, hsq]; field_simp [hω]

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def conjPVM (P : ProjValMeasure ℝ (HC H)) : ProjValMeasure ℝ (HC H) where
  proj B hB := conjOp (P.proj B hB)
  diag ξ := P.diag (conjH ξ)
  diag_finite ξ := P.diag_finite (conjH ξ)
  inner_proj B hB ξ := by
    rw [conjOp_apply, ← conjH_conjH ξ, inner_conjH, conjH_conjH, P.inner_proj,
      RCLike.star_def, Complex.conj_ofReal]
  proj_univ := by rw [P.proj_univ, conjOp_id]
  proj_inter B₁ B₂ hB₁ hB₂ := by rw [← conjOp_mul, P.proj_inter]

private lemma conjPVM_proj (P : ProjValMeasure ℝ (HC H)) (B : Set ℝ) (hB : MeasurableSet B) :
    (conjPVM P).proj B hB = conjOp (P.proj B hB) := rfl

private lemma integral_conjPVM (P : ProjValMeasure ℝ (HC H)) (f : BoundedBorelFunction ℝ) :
    (conjPVM P).integral f = conjOp (P.integral (star f)) := by
  refine (congrFun ((conjPVM P).eq_integral_of_continuous
    (continuous_conjOp.comp (P.continuous_integral.comp continuous_star)) fun s ↦ ?_) f).symm
  dsimp only [Function.comp_apply]
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    have hpiece : BoundedBorelFunction.ofSimpleFunc
        (SimpleFunc.piecewise B hB (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • BoundedBorelFunction.indicator B hB 1 := by
      ext x; by_cases hx : x ∈ B <;> simp [SimpleFunc.piecewise_apply, hx]
    have hstar_ind : star (BoundedBorelFunction.indicator B hB 1) =
        BoundedBorelFunction.indicator B hB 1 := by
      ext x; by_cases hx : x ∈ B <;> simp [hx]
    rw [hpiece, star_smul, hstar_ind, _root_.map_smul, _root_.map_smul, P.integral_indicator hB,
      (conjPVM P).integral_indicator hB, conjOp_smul, star_star, conjPVM_proj]
  | @add s₁ s₂ _ ih₁ ih₂ =>
    rw [_root_.map_add (BoundedBorelFunction.ofSimpleFunc (X := ℝ)), star_add,
      _root_.map_add P.integral, conjOp_add, ih₁, ih₂, _root_.map_add (conjPVM P).integral]

private lemma conjOp_resolvent_I_eq_resolvent_neg_I {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) :
    conjOp (A.complexifyL2.resolvent Complex.I) = A.complexifyL2.resolvent (-Complex.I) := by
  have hAC : IsSelfAdjoint A.complexifyL2 := (A.isSelfAdjoint_complexifyL2_iff).2 hA
  have hI : Complex.I ∈ A.complexifyL2.resolventSet := hAC.I_mem_resolventSet
  symm; refine LinearPMap.resolvent_eq_of_isResolventAt ⟨?_, ?_, ?_⟩
  · intro y; exact conjH_mem_complexifyL2_domain A (LinearPMap.resolvent_mem_domain hI (conjH y))
  · intro y
    set w : A.complexifyL2.domain :=
      ⟨A.complexifyL2.resolvent Complex.I (conjH y), LinearPMap.resolvent_mem_domain hI (conjH y)⟩
    have h1 : (-Complex.I) • conjH (w : HC H) = conjH (Complex.I • (w : HC H)) := by
      rw [conjH_smul, RCLike.star_def, Complex.conj_I]
    change (-Complex.I) • conjH (w : HC H) -
      A.complexifyL2 ⟨conjH (w : HC H), conjH_mem_complexifyL2_domain A w.2⟩ = y
    rw [h1, complexifyL2_conjH A w, ← conjH_sub,
      LinearPMap.smul_sub_apply_resolvent hI (conjH y), conjH_conjH]
  · intro x
    let xJ : A.complexifyL2.domain := ⟨conjH (x : HC H), conjH_mem_complexifyL2_domain A x.2⟩
    have hstar : star (-Complex.I) = Complex.I := by
      rw [star_neg, RCLike.star_def, Complex.conj_I, neg_neg]
    change conjH (A.complexifyL2.resolvent Complex.I
      (conjH ((-Complex.I) • (x : HC H) - A.complexifyL2 x))) = (x : HC H)
    rw [conjH_sub, conjH_smul, hstar, ← complexifyL2_conjH A x]
    change conjH (A.complexifyL2.resolvent Complex.I (Complex.I • (xJ : HC H) - A.complexifyL2 xJ))
      = (x : HC H)
    rw [LinearPMap.resolvent_smul_sub_apply hI xJ]; exact conjH_conjH (x : HC H)

private lemma conjPVM_realSpectralPVM_eq {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) :
    conjPVM (A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)) =
      A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA) := by
  have hAC : IsSelfAdjoint A.complexifyL2 := (A.isSelfAdjoint_complexifyL2_iff).2 hA
  have hIm : (-Complex.I).im ≠ 0 := by simp
  have hIp : Complex.I.im ≠ 0 := by simp
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hAC (hz := hIm) ?_
  rw [integral_conjPVM]
  have hstar : star (resolventSymbol (-Complex.I) hIm) = resolventSymbol Complex.I hIp := by
    ext t; simp [RCLike.star_def]
  rw [hstar, ← LinearPMap.resolvent_eq_integral_realSpectralPVM hAC hIp]
  exact conjOp_resolvent_I_eq_resolvent_neg_I hA

/-- For any self-adjoint operator `A : H →ₗ.[ℝ] H` on a real Hilbert space and any self-adjoint
bounded Borel symbol `f` (`star f = f`), the spectral integral of `f` against the PVM of
`A.complexifyL2` leaves the real subspace invariant (`im = 0`). -/
theorem realSpectralPVM_complexifyL2_integral_ofReal_im {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (f : BoundedBorelFunction ℝ) (hf : star f = f) (x : H) :
    (((A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral f)
      (toLp 2 (Complexification.ofReal x))).ofLp.im = 0 := by
  set P := A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)
  have hconj : conjOp (P.integral f) = P.integral f := by
    calc conjOp (P.integral f) = conjOp (P.integral (star f)) := by rw [hf]
      _ = (conjPVM P).integral f := (integral_conjPVM P f).symm
      _ = P.integral f := by rw [conjPVM_realSpectralPVM_eq hA]
  refine im_eq_zero_of_conjH_eq ?_
  have hz := congrArg (fun M : HC H →L[ℂ] HC H ↦ M (toLp 2 (Complexification.ofReal x))) hconj
  simpa only [conjOp_apply, conjH_toLp_ofReal] using hz

private def realBorelOp (A : H →ₗ.[ℝ] H) (f : BoundedBorelFunction ℝ) : H →L[ℝ] H := by
  classical
  exact if hA : IsSelfAdjoint A then
    reCLM.comp
      ((((A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral
        f).restrictScalars ℝ).comp ofRealCLM)
  else 0

private lemma realBorelOp_apply_of_isSelfAdjoint {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (f : BoundedBorelFunction ℝ) (x : H) :
    realBorelOp A f x =
      (((A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral f)
        (toLp 2 (Complexification.ofReal x))).ofLp.re := by
  simp [realBorelOp, hA]

private lemma complexifyL2_realBorelOp {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) :
    (realBorelOp A f).complexifyL2 =
      (A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral f := by
  symm; rw [ContinuousLinearMap.eq_complexifyL2_iff]; intro x
  apply ofLp_injective 2; ext
  · simp [realBorelOp_apply_of_isSelfAdjoint hA]
  · simp [realSpectralPVM_complexifyL2_integral_ofReal_im hA f hf x]

private lemma realBorelOp_toLp_ofReal {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) (x : H) :
    toLp 2 (Complexification.ofReal (realBorelOp A f x)) =
      (A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral f
        (toLp 2 (Complexification.ofReal x)) := by
  rw [← ContinuousLinearMap.complexifyL2_toLp_ofReal, complexifyL2_realBorelOp hA hf]

private lemma isSelfAdjoint_realBorelOp (A : H →ₗ.[ℝ] H)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) :
    IsSelfAdjoint (realBorelOp A f) := by
  by_cases hA : IsSelfAdjoint A
  · rw [← ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff, complexifyL2_realBorelOp hA hf,
      IsSelfAdjoint, ← map_star, hf]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
    have h0 : realBorelOp A f = 0 := by simp [realBorelOp, hA]
    simp [h0]

private lemma norm_realBorelOp_le (A : H →ₗ.[ℝ] H) {f : BoundedBorelFunction ℝ}
    (hf : star f = f) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x : ℝ, ‖f x‖ ≤ M) :
    ‖realBorelOp A f‖ ≤ M := by
  by_cases hA : IsSelfAdjoint A
  · rw [← ContinuousLinearMap.norm_complexifyL2, complexifyL2_realBorelOp hA hf]
    exact (A.complexifyL2.realSpectralPVM _).norm_integral_le hM hbound
  · simp [realBorelOp, hA, hM]

private lemma realBorelOp_mem_domain {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) {g : H} (hg : g ∈ A.domain) :
    realBorelOp A f g ∈ A.domain := by
  have hAC : IsSelfAdjoint A.complexifyL2 := (A.isSelfAdjoint_complexifyL2_iff).2 hA
  set P := A.complexifyL2.realSpectralPVM hAC
  have hint : A.complexifyL2.Intertwines A.complexifyL2 (P.integral f) :=
    (LinearPMap.intertwines_iff_forall_commute_integral_realSpectralPVM hAC (P.integral f)).2
      fun h ↦ (Commute.all f h).map P.integral
  have hz : toLp 2 (Complexification.ofReal g) ∈ A.complexifyL2.domain := by simp [hg]
  have hmem := hint.mem_domain ⟨toLp 2 (Complexification.ofReal g), hz⟩
  rw [← realBorelOp_toLp_ofReal hA hf g] at hmem
  simpa using ((A.mem_complexifyL2_domain _).1 hmem).1

private lemma apply_realBorelOp_eq {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) {g : H} (hg : g ∈ A.domain) :
    A ⟨realBorelOp A f g, realBorelOp_mem_domain hA hf hg⟩ =
      realBorelOp A f (A ⟨g, hg⟩) := by
  have hAC : IsSelfAdjoint A.complexifyL2 := (A.isSelfAdjoint_complexifyL2_iff).2 hA
  set P := A.complexifyL2.realSpectralPVM hAC
  have hint : A.complexifyL2.Intertwines A.complexifyL2 (P.integral f) :=
    (LinearPMap.intertwines_iff_forall_commute_integral_realSpectralPVM hAC (P.integral f)).2
      fun h ↦ (Commute.all f h).map P.integral
  have hz : toLp 2 (Complexification.ofReal g) ∈ A.complexifyL2.domain := by simp [hg]
  have heq := hint.apply_eq ⟨toLp 2 (Complexification.ofReal g), hz⟩
  have hAz : A.complexifyL2 ⟨toLp 2 (Complexification.ofReal g), hz⟩ =
      toLp 2 (Complexification.ofReal (A ⟨g, hg⟩)) := A.complexifyL2_ofReal ⟨g, hg⟩
  have hsub : (⟨P.integral f (toLp 2 (Complexification.ofReal g)),
      hint.mem_domain ⟨toLp 2 (Complexification.ofReal g), hz⟩⟩ : A.complexifyL2.domain) =
      ⟨toLp 2 (Complexification.ofReal (realBorelOp A f g)),
        by simp [realBorelOp_mem_domain hA hf hg]⟩ :=
    Subtype.ext (realBorelOp_toLp_ofReal hA hf g).symm
  rw [hAz, ← realBorelOp_toLp_ofReal hA hf (A ⟨g, hg⟩), hsub] at heq
  simpa using (congrArg (fun w : HC H ↦ w.ofLp.re) heq).symm

/-! #### Public wave operators and wave propagators -/

/-- Bounded spectral cosine wave propagator $\cos(\sqrt{\max(A, 0)}\, t)$ on a real Hilbert space
`H` when `IsSelfAdjoint A` (totalized to `0` otherwise). -/
def waveCosOp (A : H →ₗ.[ℝ] H) (t : ℝ) : H →L[ℝ] H := realBorelOp A (cosWaveSymbol t)

/-- Spectral integral characterization of `waveCosOp` on the real subspace of `A.complexifyL2`. -/
theorem waveCosOp_toLp_ofReal {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    toLp 2 (Complexification.ofReal (waveCosOp A t x)) =
      (A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral
        (BoundedBorelFunction.ofFunction
          (fun lam : ℝ ↦ (Real.cos (Real.sqrt (max lam 0) * t) : ℂ))
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
            ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).mul
              continuous_const))).measurable
          ⟨1, zero_le_one, fun lam ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩)
        (toLp 2 (Complexification.ofReal x)) :=
  realBorelOp_toLp_ofReal hA (star_cosWaveSymbol t) x

/-- Bounded spectral time-antiderivative operator $\int_0^t \cos(\sqrt{\max(A, 0)}\, s)\,ds$ on a
real Hilbert space `H` when `IsSelfAdjoint A` (totalized to `0` otherwise). -/
def waveAntiDerivOp (A : H →ₗ.[ℝ] H) (t : ℝ) : H →L[ℝ] H := realBorelOp A (antiDerivWaveSymbol t)

private lemma waveAntiDerivOp_toLp_ofReal {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    toLp 2 (Complexification.ofReal (waveAntiDerivOp A t x)) =
      (A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).integral
        (antiDerivWaveSymbol t) (toLp 2 (Complexification.ofReal x)) :=
  realBorelOp_toLp_ofReal hA (star_antiDerivWaveSymbol t) x

/-- At `t = 0`, the spectral cosine wave propagator of a self-adjoint operator is the identity. -/
@[simp]
theorem waveCosOp_zero {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) :
    waveCosOp A 0 = ContinuousLinearMap.id ℝ H := by
  apply (ContinuousLinearMap.complexifyL2ₗᵢ H H).injective
  rw [ContinuousLinearMap.complexifyL2ₗᵢ_apply, ContinuousLinearMap.complexifyL2ₗᵢ_apply,
    ContinuousLinearMap.complexifyL2_id, waveCosOp,
    complexifyL2_realBorelOp hA (star_cosWaveSymbol 0), cosWaveSymbol_zero, map_one,
    ContinuousLinearMap.one_def]

/-- The spectral cosine wave propagator is even in `t`. -/
@[simp]
theorem waveCosOp_neg (A : H →ₗ.[ℝ] H) (t : ℝ) : waveCosOp A (-t) = waveCosOp A t := by
  rw [waveCosOp, waveCosOp, cosWaveSymbol_neg]

/-- The spectral cosine wave propagator is a bounded self-adjoint operator on `H`. -/
theorem isSelfAdjoint_waveCosOp (A : H →ₗ.[ℝ] H) (t : ℝ) : IsSelfAdjoint (waveCosOp A t) :=
  isSelfAdjoint_realBorelOp A (star_cosWaveSymbol t)

/-- Symmetric inner-product identity for `waveCosOp A t`. -/
theorem inner_waveCosOp_left (A : H →ₗ.[ℝ] H) (t : ℝ) (x y : H) :
    ⟪waveCosOp A t x, y⟫_ℝ = ⟪x, waveCosOp A t y⟫_ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_waveCosOp A t)) x y

/-- The operator norm of `waveCosOp A t` is at most `1`. -/
theorem norm_waveCosOp_le (A : H →ₗ.[ℝ] H) (t : ℝ) : ‖waveCosOp A t‖ ≤ 1 :=
  norm_realBorelOp_le A (star_cosWaveSymbol t) zero_le_one fun lam ↦ by
    rw [cosWaveSymbol_apply, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _

/-- **Cosine angle-sum operator identity**:
$\cos(\sqrt{A}t)\cos(\sqrt{A}s) = \tfrac{1}{2}(\cos(\sqrt{A}(t-s)) + \cos(\sqrt{A}(t+s)))$. -/
theorem waveCosOp_comp_waveCosOp {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (t s : ℝ) :
    (waveCosOp A t).comp (waveCosOp A s) =
      (1 / 2 : ℝ) • (waveCosOp A (t - s) + waveCosOp A (t + s)) := by
  apply (ContinuousLinearMap.complexifyL2ₗᵢ H H).injective
  simp only [ContinuousLinearMap.complexifyL2ₗᵢ_apply, ContinuousLinearMap.complexifyL2_comp,
    ContinuousLinearMap.complexifyL2_smul, ContinuousLinearMap.complexifyL2_add, waveCosOp,
    complexifyL2_realBorelOp hA (star_cosWaveSymbol _)]
  rw [← ContinuousLinearMap.mul_def, ← map_mul, cosWaveSymbol_mul, _root_.map_smul,
    _root_.map_add, ← Complex.coe_smul]

/-- **Cosine angle-sum inner-product identity** relating inner products of wave snapshots at times
`t` and `s` to evaluations at `t - s` and `t + s`. -/
theorem inner_waveCosOp_waveCosOp {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (x y : H) (t s : ℝ) :
    ⟪waveCosOp A t x, waveCosOp A s y⟫_ℝ =
      (1 / 2 : ℝ) * (⟪x, waveCosOp A (t - s) y⟫_ℝ + ⟪x, waveCosOp A (t + s) y⟫_ℝ) := by
  rw [inner_waveCosOp_left A t, ← ContinuousLinearMap.comp_apply, waveCosOp_comp_waveCosOp hA t s,
    smul_apply, add_apply, inner_smul_right, inner_add_right]

/-- Strong continuity of `t ↦ waveCosOp A t g` for every `g : H`. -/
@[fun_prop]
theorem continuous_waveCosOp_apply (A : H →ₗ.[ℝ] H) (g : H) :
    Continuous (fun t : ℝ ↦ waveCosOp A t g) := by
  by_cases hA : IsSelfAdjoint A
  · rw [continuous_iff_continuousAt]; intro t₀
    set P := A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)
    have hlim : Tendsto (fun t : ℝ ↦ P.integral (cosWaveSymbol t)
        (toLp 2 (Complexification.ofReal g))) (𝓝 t₀)
        (𝓝 (P.integral (cosWaveSymbol t₀) (toLp 2 (Complexification.ofReal g)))) :=
      P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
        (Eventually.of_forall fun t ↦ Eventually.of_forall fun lam ↦ by
          rw [cosWaveSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _)
        (Eventually.of_forall fun lam ↦ by
          have hc : Continuous (fun n : ℝ ↦ (Real.cos (Real.sqrt (max lam 0) * n) : ℂ)) :=
            Complex.continuous_ofReal.comp (Real.continuous_cos.comp
              (continuous_const.mul continuous_id))
          simpa only [cosWaveSymbol_apply] using hc.continuousAt.tendsto)
        _
    have hre := (reCLM.continuous.tendsto _).comp hlim
    have heq : (reCLM ∘ fun t : ℝ ↦ P.integral (cosWaveSymbol t)
        (toLp 2 (Complexification.ofReal g))) = fun t : ℝ ↦ waveCosOp A t g := by
      ext t; exact (realBorelOp_apply_of_isSelfAdjoint hA (cosWaveSymbol t) g).symm
    have hval : reCLM (P.integral (cosWaveSymbol t₀) (toLp 2 (Complexification.ofReal g))) =
        waveCosOp A t₀ g :=
      (realBorelOp_apply_of_isSelfAdjoint hA (cosWaveSymbol t₀) g).symm
    rw [heq, hval] at hre; exact hre
  · have hzero : (fun t : ℝ ↦ waveCosOp A t g) = fun _ ↦ 0 := by
      ext t; simp [waveCosOp, realBorelOp, hA]
    rw [hzero]; exact continuous_const

/-- Forward wave solution $u(t) = \cos(\sqrt{A}t) g$ for initial displacement `g : H`. -/
def waveSol (A : H →ₗ.[ℝ] H) (g : H) (t : ℝ) : H := waveCosOp A t g

/-- Definitional unfolding of `waveSol`. -/
theorem waveSol_def (A : H →ₗ.[ℝ] H) (g : H) (t : ℝ) : waveSol A g t = waveCosOp A t g := by rfl

/-- Time anti-derivative $w^0(t) = \int_0^t u^0(s)\,ds$ of the wave solution. -/
def waveAntiDeriv (A₀ : H →ₗ.[ℝ] H) (g : H) (t : ℝ) : H := ∫ s in (0 : ℝ)..t, waveSol A₀ g s

/-- Definitional unfolding of `waveAntiDeriv`. -/
theorem waveAntiDeriv_def (A₀ : H →ₗ.[ℝ] H) (g : H) (t : ℝ) :
    waveAntiDeriv A₀ g t = ∫ s in (0 : ℝ)..t, waveSol A₀ g s := by rfl

/-- Initial displacement identity `u(0) = g` for a self-adjoint operator `A₀`. -/
@[simp]
theorem waveSol_zero {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀) (g : H) :
    waveSol A₀ g 0 = g := by simp [waveSol, waveCosOp_zero hA₀]

/-- Time-reversal symmetry `u(-t) = u(t)` of the forward wave solution. -/
@[simp]
theorem waveSol_neg (A₀ : H →ₗ.[ℝ] H) (g : H) (t : ℝ) :
    waveSol A₀ g (-t) = waveSol A₀ g t := by simp [waveSol]

/-- Continuity of the wave trajectory `t ↦ waveSol A g t`. -/
@[fun_prop]
theorem continuous_waveSol (A : H →ₗ.[ℝ] H) (g : H) : Continuous (waveSol A g) :=
  continuous_waveCosOp_apply A g

/-- At `t = 0`, the time anti-derivative `waveAntiDeriv` vanishes. -/
@[simp]
theorem waveAntiDeriv_zero (A₀ : H →ₗ.[ℝ] H) (g : H) : waveAntiDeriv A₀ g 0 = 0 := by
  simp [waveAntiDeriv]

/-- Fundamental theorem of calculus for `waveAntiDeriv`: $\partial_t w^0(t) = u^0(t)$. -/
theorem hasDerivAt_waveAntiDeriv (A₀ : H →ₗ.[ℝ] H) (g : H) (t : ℝ) :
    HasDerivAt (waveAntiDeriv A₀ g) (waveSol A₀ g t) t :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    ((continuous_waveSol A₀ g).intervalIntegrable 0 t)
    ((continuous_waveSol A₀ g).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_waveSol A₀ g).continuousAt).hasDerivAt

/-- Initial velocity identity $\partial_t w^0(0) = g$ for a self-adjoint operator `A₀`. -/
@[simp]
theorem deriv_waveAntiDeriv_zero {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀) (g : H) :
    deriv (waveAntiDeriv A₀ g) 0 = g := by
  rw [(hasDerivAt_waveAntiDeriv A₀ g 0).deriv, waveSol_zero hA₀]

/-- Oddness in time `w^0(-t) = -w^0(t)` of the wave anti-derivative. -/
@[simp]
theorem waveAntiDeriv_neg (A₀ : H →ₗ.[ℝ] H) (g : H) (t : ℝ) :
    waveAntiDeriv A₀ g (-t) = -waveAntiDeriv A₀ g t := by
  have hcomp := intervalIntegral.integral_comp_neg (f := waveSol A₀ g) (a := 0) (b := t)
  simp only [waveSol_neg, neg_zero] at hcomp
  rw [waveAntiDeriv, intervalIntegral.integral_symm (-t) 0, ← hcomp, waveAntiDeriv]

/-- Norm bound `‖waveAntiDeriv A₀ g t‖ ≤ |t| * ‖g‖`. -/
theorem norm_waveAntiDeriv_le (A₀ : H →ₗ.[ℝ] H) (g : H) (t : ℝ) :
    ‖waveAntiDeriv A₀ g t‖ ≤ |t| * ‖g‖ := by
  simpa [waveAntiDeriv, sub_zero, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖) (a := 0) (b := t) fun s _ ↦ by
      calc ‖waveSol A₀ g s‖ = ‖waveCosOp A₀ s g‖ := rfl
        _ ≤ ‖waveCosOp A₀ s‖ * ‖g‖ := (waveCosOp A₀ s).le_opNorm g
        _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_waveCosOp_le A₀ s) (norm_nonneg g)
        _ = ‖g‖ := one_mul _

/-- Identification of the Bochner integral `waveAntiDeriv A₀ g t` with the spectral operator
`waveAntiDerivOp A₀ t g` when `IsSelfAdjoint A₀`. -/
theorem waveAntiDerivOp_eq_waveAntiDeriv {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀)
    (g : H) (t : ℝ) :
    waveAntiDerivOp A₀ t g = waveAntiDeriv A₀ g t := by
  set P := A₀.complexifyL2.realSpectralPVM ((A₀.isSelfAdjoint_complexifyL2_iff).2 hA₀)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ waveAntiDerivOp A₀ u g) (waveSol A₀ g s) s := by
    intro s
    let z : HC H := toLp 2 (Complexification.ofReal g)
    let F : ℝ → BoundedBorelFunction ℝ := fun h ↦
      ((h : ℂ)⁻¹ • (antiDerivWaveSymbol (s + h) - antiDerivWaveSymbol s))
    have hlim : Tendsto (fun h : ℝ ↦ P.integral (F h) z) (𝓝[≠] 0)
        (𝓝 (P.integral (cosWaveSymbol s) z)) := by
      refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ?_ ?_ z
      · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        refine Eventually.of_forall fun lam ↦ ?_
        simp only [F, BoundedBorelFunction.smul_apply, BoundedBorelFunction.sub_apply,
          antiDerivWaveSymbol_apply, norm_mul, norm_inv, Complex.norm_real]
        rw [← Complex.ofReal_sub, Complex.norm_real]
        have hsub : sincWaveReal (Real.sqrt (max lam 0)) (s + h) -
            sincWaveReal (Real.sqrt (max lam 0)) s =
            ∫ u in s..(s + h), Real.cos (Real.sqrt (max lam 0) * u) := by
          have hint1 : IntervalIntegrable (fun u ↦ Real.cos (Real.sqrt (max lam 0) * u))
              volume 0 s :=
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
          have hint2 : IntervalIntegrable (fun u ↦ Real.cos (Real.sqrt (max lam 0) * u))
              volume s (s + h) :=
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
          have hadj := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
          dsimp only [sincWaveReal]; linarith
        rw [hsub, Real.norm_eq_abs]
        have hb : ‖∫ u in s..(s + h), Real.cos (Real.sqrt (max lam 0) * u)‖ ≤ 1 * |s + h - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
        rw [Real.norm_eq_abs, one_mul, add_sub_cancel_left] at hb
        exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (abs_nonneg h))).trans_eq
          (inv_mul_cancel₀ (abs_ne_zero.2 hh))
      · refine Eventually.of_forall fun lam ↦ ?_
        have hd := (hasDerivAt_sincWaveReal (Real.sqrt (max lam 0)) s).ofReal_comp
        have hsl := hasDerivAt_iff_tendsto_slope_zero.1 hd
        rw [cosWaveSymbol_apply]
        refine hsl.congr fun h ↦ ?_
        simp only [F, BoundedBorelFunction.smul_apply, BoundedBorelFunction.sub_apply,
          antiDerivWaveSymbol_apply, Complex.real_smul, Complex.ofReal_inv]
    have hre := (reCLM.continuous.tendsto _).comp hlim
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (reCLM ∘ fun h : ℝ ↦ P.integral (F h) z) =
        fun h : ℝ ↦ h⁻¹ • (waveAntiDerivOp A₀ (s + h) g - waveAntiDerivOp A₀ s g) := by
      ext h; dsimp only [Function.comp_apply, reCLM_apply, F]
      rw [_root_.map_smul P.integral, _root_.map_sub P.integral, smul_apply, sub_apply,
        ← Complex.ofReal_inv, Complex.coe_smul, ← waveAntiDerivOp_toLp_ofReal hA₀ (s + h) g,
        ← waveAntiDerivOp_toLp_ofReal hA₀ s g]
      simp [smul_sub]
    have hval : reCLM (P.integral (cosWaveSymbol s) z) = waveSol A₀ g s :=
      (realBorelOp_apply_of_isSelfAdjoint hA₀ (cosWaveSymbol s) g).symm
    rw [heq, hval] at hre; exact hre
  have h0 : waveAntiDerivOp A₀ 0 g = 0 := by
    have h0z : toLp 2 (Complexification.ofReal (waveAntiDerivOp A₀ 0 g)) = 0 := by
      rw [waveAntiDerivOp_toLp_ofReal hA₀ 0 g,
        show antiDerivWaveSymbol 0 = 0 by ext; simp [sincWaveReal], map_zero, zero_apply]
    simpa using congrArg (fun w : HC H ↦ w.ofLp.re) h0z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) ((continuous_waveSol A₀ g).intervalIntegrable 0 t)
  rw [waveAntiDeriv, hftc, h0, sub_zero]

/-! #### Strong second-order wave Cauchy problems -/

private lemma ae_nonneg_realSpectralPVM {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) :
    ∀ᶠ lam : ℝ in
      (A.complexifyL2.realSpectralPVM ((A.isSelfAdjoint_complexifyL2_iff).2 hA)).ae,
      0 ≤ lam := by
  have hAC : IsSelfAdjoint A.complexifyL2 := (A.isSelfAdjoint_complexifyL2_iff).2 hA
  have hnnC : A.complexifyL2.IsNonnegative := isNonnegative_complexifyL2 hA_nn
  have hdisj : Disjoint (Iio (0 : ℝ)) (Complex.ofReal ⁻¹' A.complexifyL2.spectrum) := by
    refine Set.disjoint_left.2 fun μ (hμ : μ < 0) hspec ↦ ?_
    have hres : (μ : ℂ) ∈ A.complexifyL2.resolventSet := by
      refine hAC.mem_resolventSet_of_norm_le (c := -μ) (by linarith) fun x ↦ ?_
      rw [norm_sub_rev]
      have hb := hnnC.mul_norm_le_norm_sub_smul μ x
      rw [zero_sub] at hb; exact hb
    exact (A.complexifyL2.mem_spectrum_iff (μ : ℂ)).1 hspec hres
  have hproj0 := LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hAC
    measurableSet_Iio hdisj
  have hcompl := ((A.complexifyL2.realSpectralPVM hAC).proj_eq_zero_iff_compl_mem_ae
    (Iio 0) measurableSet_Iio).1 hproj0
  filter_upwards [hcompl] with lam hlam; exact not_lt.1 hlam

/-- Domain invariance for `waveSol`: if `g ∈ A.domain` and `IsSelfAdjoint A`, then
`waveSol A g t ∈ A.domain` for all `t : ℝ`. -/
theorem waveSol_mem_domain {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {g : H}
    (hg : g ∈ A.domain) (t : ℝ) : waveSol A g t ∈ A.domain :=
  realBorelOp_mem_domain hA (star_cosWaveSymbol t) hg

/-- Commutation of `A` with the wave propagator on `A.domain`: `A (u(t)) = \cos(\sqrt{A}t)(A g)`. -/
theorem apply_waveSol_eq {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {g : H}
    (hg : g ∈ A.domain) (t : ℝ) :
    A ⟨waveSol A g t, waveSol_mem_domain hA hg t⟩ = waveSol A (A ⟨g, hg⟩) t :=
  apply_realBorelOp_eq hA (star_cosWaveSymbol t) hg

/-- Domain invariance for `waveAntiDeriv`: if `g ∈ A₀.domain` and `IsSelfAdjoint A₀`, then
`waveAntiDeriv A₀ g t ∈ A₀.domain` for all `t : ℝ`. -/
theorem waveAntiDeriv_mem_domain {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀) {g : H}
    (hg : g ∈ A₀.domain) (t : ℝ) : waveAntiDeriv A₀ g t ∈ A₀.domain := by
  rw [← waveAntiDerivOp_eq_waveAntiDeriv hA₀ g t]
  exact realBorelOp_mem_domain hA₀ (star_antiDerivWaveSymbol t) hg

/-- Commutation of `A₀` with `waveAntiDeriv` on `A₀.domain`:
`A₀ (w^0(t)) = waveAntiDeriv A₀ (A₀ g) t`. -/
theorem apply_waveAntiDeriv_eq {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀) {g : H}
    (hg : g ∈ A₀.domain) (t : ℝ) :
    A₀ ⟨waveAntiDeriv A₀ g t, waveAntiDeriv_mem_domain hA₀ hg t⟩ =
      waveAntiDeriv A₀ (A₀ ⟨g, hg⟩) t := by
  have hmem : realBorelOp A₀ (antiDerivWaveSymbol t) g ∈ A₀.domain :=
    realBorelOp_mem_domain hA₀ (star_antiDerivWaveSymbol t) hg
  have hsub : (⟨waveAntiDeriv A₀ g t, waveAntiDeriv_mem_domain hA₀ hg t⟩ : A₀.domain) =
      ⟨realBorelOp A₀ (antiDerivWaveSymbol t) g, hmem⟩ :=
    Subtype.ext (waveAntiDerivOp_eq_waveAntiDeriv hA₀ g t).symm
  rw [hsub, apply_realBorelOp_eq hA₀ (star_antiDerivWaveSymbol t) hg]
  exact waveAntiDerivOp_eq_waveAntiDeriv hA₀ (A₀ ⟨g, hg⟩) t

/-- First time derivative of `waveSol A g` for `g ∈ A.domain` when `A` is self-adjoint and
nonnegative: $\partial_t u(t) = -\int_0^t \cos(\sqrt{A}s)(A g)\,ds = -A w(t)$. -/
theorem hasDerivAt_waveSol {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {g : H} (hg : g ∈ A.domain) (t : ℝ) :
    HasDerivAt (waveSol A g) (-waveAntiDeriv A (A ⟨g, hg⟩) t) t := by
  have hAC : IsSelfAdjoint A.complexifyL2 := (A.isSelfAdjoint_complexifyL2_iff).2 hA
  set P := A.complexifyL2.realSpectralPVM hAC
  have hIm : (-Complex.I).im ≠ 0 := by simp
  let rNegI : BoundedBorelFunction ℝ := resolventSymbol (-Complex.I) hIm
  let z : A.complexifyL2.domain := ⟨toLp 2 (Complexification.ofReal g), by simp [hg]⟩
  let w : HC H := (-Complex.I) • (z : HC H) - A.complexifyL2 z
  have hzw : (z : HC H) = P.integral rNegI w := by
    rw [← LinearPMap.resolvent_eq_integral_realSpectralPVM hAC hIm]
    exact (LinearPMap.resolvent_smul_sub_apply hAC.neg_I_mem_resolventSet z).symm
  have hAzw : A.complexifyL2 z = P.integral ((-Complex.I) • rNegI - 1) w := by
    rw [_root_.map_sub P.integral, _root_.map_smul P.integral, map_one P.integral,
      sub_apply, smul_apply, one_apply_eq_self, ← hzw]
    dsimp only [w]; abel
  let F : ℝ → BoundedBorelFunction ℝ := fun h ↦
    ((h : ℂ)⁻¹ • (cosWaveSymbol (t + h) - cosWaveSymbol t)) * rNegI
  let G : BoundedBorelFunction ℝ := (-antiDerivWaveSymbol t) * ((-Complex.I) • rNegI - 1)
  have hlim : Tendsto (fun h : ℝ ↦ P.integral (F h) w) (𝓝[≠] 0) (𝓝 (P.integral G w)) := by
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ?_ ?_ w
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      filter_upwards [ae_nonneg_realSpectralPVM hA hA_nn] with lam hlam
      simp only [F, BoundedBorelFunction.mul_apply, BoundedBorelFunction.smul_apply,
        BoundedBorelFunction.sub_apply, cosWaveSymbol_apply, rNegI,
        TauCeti.ProjValMeasure.resolventSymbol_apply, norm_mul, norm_inv, Complex.norm_real]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        max_eq_left hlam]
      have hlip : |Real.cos (Real.sqrt lam * (t + h)) - Real.cos (Real.sqrt lam * t)| ≤
          Real.sqrt lam * |h| := by
        simpa [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg lam)] using
          Real.lipschitzWith_cos.dist_le_mul (Real.sqrt lam * (t + h)) (Real.sqrt lam * t)
      have hquot : |h|⁻¹ * |Real.cos (Real.sqrt lam * (t + h)) - Real.cos (Real.sqrt lam * t)| ≤
          Real.sqrt lam :=
        (mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 (abs_nonneg h))).trans_eq <| by
          rw [mul_comm (Real.sqrt lam), ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hh), one_mul]
      have hr : ‖-Complex.I - (lam : ℂ)‖⁻¹ = Real.sqrt ((1 + lam ^ 2)⁻¹) := by
        have hsq : ‖-Complex.I - (lam : ℂ)‖ ^ 2 = 1 + lam ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        rw [← Real.sqrt_sq (inv_nonneg.2 (norm_nonneg _)), inv_pow, hsq]
      have hprod : Real.sqrt lam * Real.sqrt ((1 + lam ^ 2)⁻¹) ≤ 1 := by
        rw [← Real.sqrt_mul hlam]
        refine (Real.sqrt_le_sqrt (y := 1) ?_).trans (by simp)
        rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (lam - 1)]
      rw [hr]; exact (mul_le_mul_of_nonneg_right hquot (Real.sqrt_nonneg _)).trans hprod
    · filter_upwards [ae_nonneg_realSpectralPVM hA hA_nn] with lam hlam
      have hd : HasDerivAt (fun s : ℝ ↦ (Real.cos (Real.sqrt (max lam 0) * s) : ℂ))
          (((-Real.sin (Real.sqrt lam * t) * Real.sqrt lam : ℝ) : ℂ)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt (max lam 0) * s)
            (Real.sqrt (max lam 0)) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.sqrt (max lam 0))
        have hr := ((Real.hasDerivAt_cos _).comp t hlin).ofReal_comp
        rw [max_eq_left hlam] at hr ⊢
        exact hr
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mul_const (rNegI lam)
      have hG_eq : (((-Real.sin (Real.sqrt lam * t) * Real.sqrt lam : ℝ) : ℂ)) * rNegI lam =
          G lam := by
        rw [← neg_mul_sincWaveReal_eq_neg_sqrt_mul_sin hlam t]
        simp only [G, BoundedBorelFunction.mul_apply, BoundedBorelFunction.neg_apply,
          antiDerivWaveSymbol_apply, max_eq_left hlam, BoundedBorelFunction.sub_apply,
          BoundedBorelFunction.smul_apply, BoundedBorelFunction.one_apply, rNegI,
          TauCeti.ProjValMeasure.resolventSymbol_apply]
        have hne : -Complex.I - (lam : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
        push_cast; field_simp [hne]; ring
      rw [hG_eq] at hsl
      refine hsl.congr fun h ↦ ?_
      simp only [F, BoundedBorelFunction.mul_apply, BoundedBorelFunction.smul_apply,
        BoundedBorelFunction.sub_apply, cosWaveSymbol_apply, Complex.real_smul,
        Complex.ofReal_inv]
  have hre := (reCLM.continuous.tendsto _).comp hlim
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : (reCLM ∘ fun h : ℝ ↦ P.integral (F h) w) =
      fun h : ℝ ↦ h⁻¹ • (waveSol A g (t + h) - waveSol A g t) := by
    ext h; dsimp only [Function.comp_apply, reCLM_apply, F]
    rw [map_mul, mul_apply_eq_comp, ← hzw, _root_.map_smul P.integral, _root_.map_sub P.integral,
      smul_apply, sub_apply, ← Complex.ofReal_inv, Complex.coe_smul]
    have h1 := realBorelOp_toLp_ofReal hA (star_cosWaveSymbol (t + h)) g
    have h2 := realBorelOp_toLp_ofReal hA (star_cosWaveSymbol t) g
    change (h⁻¹ • (P.integral (cosWaveSymbol (t + h)) (toLp 2 (Complexification.ofReal g)) -
      P.integral (cosWaveSymbol t) (toLp 2 (Complexification.ofReal g)))).ofLp.re = _
    rw [← h1, ← h2]; simp [waveSol, waveCosOp, smul_sub]
  have hval : reCLM (P.integral G w) = -waveAntiDeriv A (A ⟨g, hg⟩) t := by
    dsimp only [reCLM_apply, G]
    rw [map_mul, mul_apply_eq_comp, ← hAzw, _root_.map_neg P.integral, neg_apply,
      A.complexifyL2_ofReal ⟨g, hg⟩, ← waveAntiDerivOp_toLp_ofReal hA t (A ⟨g, hg⟩),
      waveAntiDerivOp_eq_waveAntiDeriv hA (A ⟨g, hg⟩) t]
    simp
  rw [heq, hval] at hre; exact hre

/-- Homogeneous initial velocity $u_t(0) = 0$ for `waveSol A g` when `g ∈ A.domain`. -/
theorem hasDerivAt_waveSol_zero {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {g : H} (hg : g ∈ A.domain) : HasDerivAt (waveSol A g) 0 0 := by
  simpa using hasDerivAt_waveSol hA hA_nn hg 0

/-- Vanishing initial derivative `deriv (waveSol A g) 0 = 0` when `g ∈ A.domain`. -/
@[simp]
theorem deriv_waveSol_zero {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {g : H} (hg : g ∈ A.domain) : deriv (waveSol A g) 0 = 0 :=
  (hasDerivAt_waveSol_zero hA hA_nn hg).deriv

/-- Explicit formula for the first time derivative `deriv (waveSol A g) t` when `g ∈ A.domain`. -/
theorem deriv_waveSol_eq {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {g : H} (hg : g ∈ A.domain) (t : ℝ) :
    deriv (waveSol A g) t = -waveAntiDeriv A (A ⟨g, hg⟩) t :=
  (hasDerivAt_waveSol hA hA_nn hg t).deriv

/-- Differentiability of `waveSol A g` on `ℝ` when `g ∈ A.domain`. -/
theorem differentiable_waveSol {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {g : H} (hg : g ∈ A.domain) : Differentiable ℝ (waveSol A g) :=
  fun t ↦ (hasDerivAt_waveSol hA hA_nn hg t).differentiableAt

/-- Second time derivative of `waveSol A g`: $\partial_t (\partial_t u)(t) = -A u(t)$. -/
theorem hasDerivAt_deriv_waveSol {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {g : H} (hg : g ∈ A.domain) (t : ℝ) :
    HasDerivAt (deriv (waveSol A g)) (-A ⟨waveSol A g t, waveSol_mem_domain hA hg t⟩) t := by
  rw [funext (deriv_waveSol_eq hA hA_nn hg), apply_waveSol_eq hA hg t]
  exact (hasDerivAt_waveAntiDeriv A (A ⟨g, hg⟩) t).neg

/-- Differentiability of `deriv (waveSol A g)` on `ℝ` when `g ∈ A.domain`. -/
theorem differentiable_deriv_waveSol {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {g : H} (hg : g ∈ A.domain) :
    Differentiable ℝ (deriv (waveSol A g)) :=
  fun t ↦ (hasDerivAt_deriv_waveSol hA hA_nn hg t).differentiableAt

/-- **Strong second-order homogeneous wave equation** $u_{tt}(t) + A u(t) = 0$ for `waveSol A g`
when `IsSelfAdjoint A`, `A.IsNonnegative`, and `g ∈ A.domain`. -/
theorem deriv_deriv_waveSol_add_apply_eq_zero {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {g : H} (hg : g ∈ A.domain) (t : ℝ) :
    deriv (deriv (waveSol A g)) t + A ⟨waveSol A g t, waveSol_mem_domain hA hg t⟩ = 0 := by
  rw [(hasDerivAt_deriv_waveSol hA hA_nn hg t).deriv, neg_add_cancel]

/-- Second time derivative of `waveAntiDeriv A₀ g`: $\partial_t^2 w^0(t) = -A_0 w^0(t)$. -/
theorem hasDerivAt_deriv_waveAntiDeriv {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀)
    (hA₀_nn : A₀.IsNonnegative) {g : H} (hg : g ∈ A₀.domain) (t : ℝ) :
    HasDerivAt (deriv (waveAntiDeriv A₀ g))
      (-A₀ ⟨waveAntiDeriv A₀ g t, waveAntiDeriv_mem_domain hA₀ hg t⟩) t := by
  rw [show deriv (waveAntiDeriv A₀ g) = waveSol A₀ g from
    funext fun s ↦ (hasDerivAt_waveAntiDeriv A₀ g s).deriv, apply_waveAntiDeriv_eq hA₀ hg t]
  exact hasDerivAt_waveSol hA₀ hA₀_nn hg t

/-- **Strong second-order homogeneous wave equation** $w^0_{tt}(t) + A_0 w^0(t) = 0$ for the
background anti-derivative `waveAntiDeriv A₀ g` when `g ∈ A₀.domain`. -/
theorem deriv_deriv_waveAntiDeriv_add_apply_eq_zero {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀)
    (hA₀_nn : A₀.IsNonnegative) {g : H} (hg : g ∈ A₀.domain) (t : ℝ) :
    deriv (deriv (waveAntiDeriv A₀ g)) t +
      A₀ ⟨waveAntiDeriv A₀ g t, waveAntiDeriv_mem_domain hA₀ hg t⟩ = 0 := by
  rw [(hasDerivAt_deriv_waveAntiDeriv hA₀ hA₀_nn hg t).deriv, neg_add_cancel]

/-- Bounded Kato-Rellich self-adjointness for `A₀ + B.toPMap ⊤` on a real Hilbert space. -/
theorem isSelfAdjoint_add_toPMap_top {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀)
    {B : H →L[ℝ] H} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (A₀ + (B : H →ₗ[ℝ] H).toPMap ⊤) := by
  rw [LinearPMap.add_toPMap_top_eq_vadd]; exact LinearPMap.isSelfAdjoint_perturb_bounded hA₀ hB

end Complete
end RealSpectralCalculus

/-! ### 2. Concrete Homogeneous Neumann Schrödinger Operator $A = -\Delta + q$ on $L^2(\Omega)$ -/

section NeumannScatteringOperator

/-- The real Hilbert space $L^2(\Omega)$ with respect to restricted Lebesgue measure on $\Omega$. -/
abbrev L2Omega {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- The negative homogeneous Neumann Laplacian $-\Delta_N$ on $L^2(\Omega)$. -/
def neumannLaplacianNeg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    L2Omega Ω →ₗ.[ℝ] L2Omega Ω := -TauCeti.PDE.neumannLaplacianL2 Ω

/-- Definitional unfolding of `neumannLaplacianNeg`. -/
theorem neumannLaplacianNeg_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    neumannLaplacianNeg Ω = -TauCeti.PDE.neumannLaplacianL2 Ω := by rfl

@[simp] theorem neumannLaplacianNeg_domain {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (neumannLaplacianNeg Ω).domain = (TauCeti.PDE.neumannLaplacianL2 Ω).domain := by rfl

/-- For every open set $\Omega \subseteq \mathbb{R}^d$, the negative homogeneous Neumann Laplacian
$-\Delta_N$ on $L^2(\Omega)$ is self-adjoint. -/
theorem isSelfAdjoint_neumannLaplacianNeg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsSelfAdjoint (neumannLaplacianNeg Ω) := by
  have hsym : (neumannLaplacianNeg Ω).IsFormalAdjoint (neumannLaplacianNeg Ω) := fun u v ↦ by
    change ⟪-TauCeti.PDE.neumannLaplacianL2 Ω u, (v : L2Omega Ω)⟫_ℝ =
      ⟪(u : L2Omega Ω), -TauCeti.PDE.neumannLaplacianL2 Ω v⟫_ℝ
    rw [inner_neg_left, inner_neg_right, TauCeti.PDE.neumannLaplacianL2_symm Ω u v]
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul hsym (μ := -1) fun g ↦
    ⟨⟨TauCeti.PDE.neumannResolventL2 Ω one_pos g,
      TauCeti.PDE.neumannResolventL2_mem_domain Ω g⟩, ?_⟩
  change -TauCeti.PDE.neumannLaplacianL2 Ω ⟨TauCeti.PDE.neumannResolventL2 Ω one_pos g, _⟩ -
    (-1 : ℝ) • TauCeti.PDE.neumannResolventL2 Ω one_pos g = g
  rw [TauCeti.PDE.neumannLaplacianL2_apply_resolvent_one]; module

/-- For every open set $\Omega \subseteq \mathbb{R}^d$, the negative homogeneous Neumann Laplacian
$-\Delta_N$ passes the nonnegativity bound $\langle u, -\Delta_N u \rangle_{L^2(\Omega)} \ge 0$. -/
theorem isNonnegative_neumannLaplacianNeg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (neumannLaplacianNeg Ω).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]; intro u
  obtain ⟨uW, huW, hu⟩ := TauCeti.PDE.exists_w1p_of_mem_neumannLaplacianL2_domain Ω u
  change 0 ≤ ⟪(u : L2Omega Ω), -TauCeti.PDE.neumannLaplacianL2 Ω u⟫_ℝ
  rw [inner_neg_right, real_inner_comm, ← huW, ← hu uW, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Every $u \in W^{2,2}(\Omega)$ satisfying the homogeneous Neumann boundary condition
`TauCeti.PDE.IsNeumannH2 u` belongs to the domain of `neumannLaplacianNeg Ω`. -/
theorem isNeumannH2_mem_neumannLaplacianNeg_domain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : TauCeti.Wkp volume Ω 2 2}
    (hu : TauCeti.PDE.IsNeumannH2 u) :
    TauCeti.Wkp.value 2 u ∈ (neumannLaplacianNeg Ω).domain := by
  have hres := (TauCeti.PDE.isNeumannH2_iff_firstOrder_eq_neumannResolventW1p u).1 hu
  have hval : TauCeti.Wkp.value 2 u =
      TauCeti.PDE.neumannResolventL2 Ω one_pos
        (TauCeti.Wkp.value 2 u - TauCeti.PDE.wkpWeakLaplacian u) := by
    calc TauCeti.Wkp.value 2 u = TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) :=
          (TauCeti.Wkp.value_firstOrder 1 u).symm
      _ = TauCeti.W1p.value (TauCeti.PDE.neumannResolventW1p Ω one_pos
            (TauCeti.Wkp.value 2 u - TauCeti.PDE.wkpWeakLaplacian u)) := by rw [hres]
      _ = _ := (TauCeti.PDE.neumannResolventL2_apply Ω one_pos _).symm
  rw [hval]; exact TauCeti.PDE.neumannResolventL2_mem_domain Ω _

/-- On $W^{2,2}(\Omega)$ functions satisfying `TauCeti.PDE.IsNeumannH2 u`, `neumannLaplacianNeg Ω`
agrees with the negative strong Sobolev Laplacian `-TauCeti.PDE.wkpWeakLaplacian u`. -/
theorem neumannLaplacianNeg_apply_isNeumannH2 {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : TauCeti.Wkp volume Ω 2 2}
    (hu : TauCeti.PDE.IsNeumannH2 u) :
    neumannLaplacianNeg Ω ⟨TauCeti.Wkp.value 2 u,
      isNeumannH2_mem_neumannLaplacianNeg_domain hu⟩ = -TauCeti.PDE.wkpWeakLaplacian u := by
  set g : L2Omega Ω := TauCeti.Wkp.value 2 u - TauCeti.PDE.wkpWeakLaplacian u
  have hres := (TauCeti.PDE.isNeumannH2_iff_firstOrder_eq_neumannResolventW1p u).1 hu
  have hval : TauCeti.Wkp.value 2 u = TauCeti.PDE.neumannResolventL2 Ω one_pos g := by
    calc TauCeti.Wkp.value 2 u = TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) :=
          (TauCeti.Wkp.value_firstOrder 1 u).symm
      _ = TauCeti.W1p.value (TauCeti.PDE.neumannResolventW1p Ω one_pos g) := by rw [hres]
      _ = _ := (TauCeti.PDE.neumannResolventL2_apply Ω one_pos g).symm
  have hsub : (⟨TauCeti.Wkp.value 2 u, isNeumannH2_mem_neumannLaplacianNeg_domain hu⟩ :
      (TauCeti.PDE.neumannLaplacianL2 Ω).domain) =
      ⟨TauCeti.PDE.neumannResolventL2 Ω one_pos g,
        TauCeti.PDE.neumannResolventL2_mem_domain Ω g⟩ := Subtype.ext hval
  change -TauCeti.PDE.neumannLaplacianL2 Ω ⟨TauCeti.Wkp.value 2 u, _⟩ = _
  rw [hsub, TauCeti.PDE.neumannLaplacianL2_apply_resolvent_one, ← hval]; dsimp only [g]; abel

/-- Every continuous compactly supported potential $q : \mathbb{R}^d \to \mathbb{R}$ is essentially
bounded (`MemLp q ⊤`) on $\Omega$. -/
theorem memLp_top_of_continuous_hasCompactSupport {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_cont : Continuous q) (hq_supp : HasCompactSupport q) :
    MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨C, hC⟩ := hq_supp.exists_bound_of_continuous hq_cont
  exact memLp_top_of_bound hq_cont.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Bounded multiplication operator $f \mapsto q f$ on $L^2(\Omega)$ for an essentially bounded
potential $q \in L^\infty(\Omega)$ (totalized to `0` if `¬ MemLp q ⊤ (volume.restrict Ω)`). -/
def potentialMulOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) : L2Omega Ω →L[ℝ] L2Omega Ω := by
  classical
  exact if hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) then
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hq.toLp q • f : L2Omega Ω)
        map_add' := fun f g ↦ Lp.add_smul (hq.toLp q) f g
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]
          exact (Lp.smul_comm r (hq.toLp q) f).symm }
      ‖hq.toLp q‖ fun f ↦ Lp.norm_smul_le (hq.toLp q) f
  else 0

/-- Pointwise almost-everywhere action of `potentialMulOp Ω q` on $L^2(\Omega)$. -/
theorem coeFn_potentialMulOp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : L2Omega Ω) :
    potentialMulOp Ω q f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ q x * f x := by
  have hdef : potentialMulOp Ω q f = (hq.toLp q • f : L2Omega Ω) := by
    classical simp [potentialMulOp, hq]
  rw [hdef]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hq.toLp q) f, hq.coeFn_toLp] with x hmul hqx
  rw [hmul, Pi.smul_apply', hqx, smul_eq_mul]

/-- Multiplication by the zero potential gives the zero operator. -/
@[simp]
theorem potentialMulOp_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    potentialMulOp Ω 0 = 0 := by
  have h0 : MemLp (0 : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := MemLp.zero
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_potentialMulOp h0 f,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz
  rw [hx, zero_apply, hz]; simp

/-- Integral formula for matrix elements of `potentialMulOp Ω q` on $L^2(\Omega)$. -/
theorem inner_potentialMulOp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f g : L2Omega Ω) :
    ⟪f, potentialMulOp Ω q g⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * g x * q x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_potentialMulOp hq g] with x hgx
  change ⟪f x, potentialMulOp Ω q g x⟫_ℝ = f x * g x * q x
  rw [hgx, RCLike.inner_apply, conj_trivial]; ring

/-- The potential multiplication operator `potentialMulOp Ω q` is bounded self-adjoint for all `Ω`
and `q`. -/
theorem isSelfAdjoint_potentialMulOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSelfAdjoint (potentialMulOp Ω q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro f g
  change ⟪potentialMulOp Ω q f, g⟫_ℝ = ⟪f, potentialMulOp Ω q g⟫_ℝ
  by_cases hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  · rw [real_inner_comm, inner_potentialMulOp hq, inner_potentialMulOp hq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  · have h0 : potentialMulOp Ω q = 0 := by classical simp [potentialMulOp, hq]
    simp [h0]

/-- Nonnegativity of the potential quadratic form when $q \ge 0$ on $\Omega$. -/
theorem inner_potentialMulOp_self_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (f : L2Omega Ω) :
    0 ≤ ⟪potentialMulOp Ω q f, f⟫_ℝ := by
  rw [real_inner_comm, inner_potentialMulOp hq]
  exact setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
    mul_nonneg (mul_self_nonneg (f x)) (hq_nn x hx)

/-- The homogeneous Neumann Schrödinger scattering operator $A = -\Delta_N + q$ on $L^2(\Omega)$. -/
def neumannScatteringOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) : L2Omega Ω →ₗ.[ℝ] L2Omega Ω :=
  neumannLaplacianNeg Ω + ((potentialMulOp Ω q : L2Omega Ω →ₗ[ℝ] L2Omega Ω).toPMap ⊤)

/-- Definitional unfolding of `neumannScatteringOp`. -/
theorem neumannScatteringOp_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    neumannScatteringOp Ω q =
      neumannLaplacianNeg Ω +
        ((potentialMulOp Ω q : L2Omega Ω →ₗ[ℝ] L2Omega Ω).toPMap ⊤) := by rfl

/-- The domain of `neumannScatteringOp Ω q` equals the domain of `neumannLaplacianNeg Ω`. -/
@[simp]
theorem neumannScatteringOp_domain {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    (neumannScatteringOp Ω q).domain = (neumannLaplacianNeg Ω).domain := by
  rw [neumannScatteringOp, LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq]

/-- At zero potential $q = 0$, the scattering operator reduces to the background negative Neumann
Laplacian. -/
@[simp]
theorem neumannScatteringOp_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    neumannScatteringOp Ω 0 = neumannLaplacianNeg Ω := by
  refine LinearPMap.ext (neumannScatteringOp_domain Ω 0) fun u hu₁ hu₂ ↦ ?_
  change neumannLaplacianNeg Ω ⟨u, (Submodule.mem_inf.mp hu₁).1⟩ + potentialMulOp Ω 0 u =
    neumannLaplacianNeg Ω ⟨u, hu₂⟩
  rw [potentialMulOp_zero, zero_apply, add_zero]

/-- For every open set $\Omega \subseteq \mathbb{R}^d$ and potential $q$, `neumannScatteringOp Ω q`
is self-adjoint on $L^2(\Omega)$. -/
theorem isSelfAdjoint_neumannScatteringOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSelfAdjoint (neumannScatteringOp Ω q) :=
  isSelfAdjoint_add_toPMap_top (isSelfAdjoint_neumannLaplacianNeg Ω)
    (isSelfAdjoint_potentialMulOp Ω q)

/-- For $q \in L^\infty(\Omega)$ satisfying $q(x) \ge 0$ on $\Omega$, the scattering operator
$A = -\Delta_N + q$ is nonnegative on $L^2(\Omega)$. -/
theorem isNonnegative_neumannScatteringOp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x) :
    (neumannScatteringOp Ω q).IsNonnegative := by
  refine (isNonnegative_neumannLaplacianNeg Ω).add ?_
  rw [LinearPMap.isNonnegative_iff_real]; intro u
  change 0 ≤ ⟪(u : L2Omega Ω), potentialMulOp Ω q (u : L2Omega Ω)⟫_ℝ
  rw [real_inner_comm]; exact inner_potentialMulOp_self_nonneg hq hq_nn (u : L2Omega Ω)

/-- Every continuous, compactly supported, nonnegative potential $q : \mathbb{R}^d \to \mathbb{R}$
yields a nonnegative self-adjoint scattering operator `neumannScatteringOp Ω q`. -/
theorem isNonnegative_neumannScatteringOp_of_hasCompactSupport {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_cont : Continuous q) (hq_supp : HasCompactSupport q) (hq_nn : ∀ x, 0 ≤ q x) :
    (neumannScatteringOp Ω q).IsNonnegative :=
  isNonnegative_neumannScatteringOp (memLp_top_of_continuous_hasCompactSupport Ω hq_cont hq_supp)
    fun x _ ↦ hq_nn x

/-- Every $u \in W^{2,2}(\Omega)$ satisfying `TauCeti.PDE.IsNeumannH2 u` lies in the domain of
`neumannScatteringOp Ω q`. -/
theorem isNeumannH2_mem_neumannScatteringOp_domain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : TauCeti.Wkp volume Ω 2 2} (hu : TauCeti.PDE.IsNeumannH2 u) :
    TauCeti.Wkp.value 2 u ∈ (neumannScatteringOp Ω q).domain := by
  rw [neumannScatteringOp_domain]; exact isNeumannH2_mem_neumannLaplacianNeg_domain hu

/-- Action of `neumannScatteringOp Ω q` on strong homogeneous Neumann functions
$u \in W^{2,2}(\Omega)$: $(-\Delta_N + q) u = -\Delta_w u + q u$. -/
theorem neumannScatteringOp_apply_isNeumannH2 {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : TauCeti.Wkp volume Ω 2 2} (hu : TauCeti.PDE.IsNeumannH2 u) :
    neumannScatteringOp Ω q ⟨TauCeti.Wkp.value 2 u,
      isNeumannH2_mem_neumannScatteringOp_domain q hu⟩ =
      -TauCeti.PDE.wkpWeakLaplacian u + potentialMulOp Ω q (TauCeti.Wkp.value 2 u) := by
  change neumannLaplacianNeg Ω
      ⟨TauCeti.Wkp.value 2 u, isNeumannH2_mem_neumannLaplacianNeg_domain hu⟩ +
    potentialMulOp Ω q (TauCeti.Wkp.value 2 u) = _
  rw [neumannLaplacianNeg_apply_isNeumannH2 hu]

end NeumannScatteringOperator

/-! ### 3. MIMO & SISO Transfer Functions, Reciprocity, and Time-Domain Lippmann-Schwinger -/

section TransferAndLippmannSchwinger
section AbstractHilbert

/-- Symmetric reciprocity extension of an upper-triangular $K \times K$ matrix, populating the
strict lower triangle via $U_{ji}$ for $j < i$. -/
def reciprocityExtend {K : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then U i j else U j i

/-- Definitional unfolding of `reciprocityExtend`. -/
theorem reciprocityExtend_def {K : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) :
    reciprocityExtend U = Matrix.of fun i j ↦ if i ≤ j then U i j else U j i := by rfl

@[simp, grind =] theorem reciprocityExtend_apply {K : ℕ} (U : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin K) : reciprocityExtend U i j = if i ≤ j then U i j else U j i := by rfl

/-- Every matrix produced by `reciprocityExtend` is symmetric. -/
theorem isSymm_reciprocityExtend {K : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) :
    (reciprocityExtend U).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, reciprocityExtend_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.le, not_le.2 hij]
  · simp
  · simp [hji.le, not_le.2 hji]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Full $K \times K$ MIMO matrix-valued time-domain transfer function
$F^{ij}(t) = \langle g_i, u^{(j)}(t) \rangle_H$. -/
def mimoTransfer (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ⟪g i, waveSol A (g j) t⟫_ℝ

/-- Definitional unfolding of `mimoTransfer`. -/
theorem mimoTransfer_def (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) :
    mimoTransfer A g t = Matrix.of fun i j ↦ ⟪g i, waveSol A (g j) t⟫_ℝ := by rfl

@[simp, grind =] theorem mimoTransfer_apply (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ)
    (i j : Fin K) : mimoTransfer A g t i j = ⟪g i, waveSol A (g j) t⟫_ℝ := by rfl

/-- Monostatic (SISO) transfer response $F^{ii}(t) = \langle g_i, u^{(i)}(t) \rangle_H$ at
collocated source/receiver `i`. -/
def sisoTransfer (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (i : Fin K) (t : ℝ) : ℝ :=
  mimoTransfer A g t i i

/-- Definitional unfolding of `sisoTransfer`. -/
theorem sisoTransfer_def (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (i : Fin K) (t : ℝ) :
    sisoTransfer A g i t = mimoTransfer A g t i i := by rfl

@[simp, grind =] theorem sisoTransfer_apply (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (i : Fin K)
    (t : ℝ) : sisoTransfer A g i t = ⟪g i, waveSol A (g i) t⟫_ℝ := by rfl

/-- Diagonal $K \times K$ monostatic (SAR/SISO) data matrix containing only the collocated responses
$F^{ii}(t)$ along the diagonal. -/
def sisoTransferMatrix (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) :
    Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun i ↦ sisoTransfer A g i t

/-- Definitional unfolding of `sisoTransferMatrix`. -/
theorem sisoTransferMatrix_def (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) :
    sisoTransferMatrix A g t = Matrix.diagonal fun i ↦ sisoTransfer A g i t := by rfl

@[simp, grind =] theorem sisoTransferMatrix_apply_self (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H)
    (t : ℝ) (i : Fin K) : sisoTransferMatrix A g t i i = sisoTransfer A g i t :=
  Matrix.diagonal_apply_eq _ i

theorem sisoTransferMatrix_apply_of_ne (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ)
    {i j : Fin K} (hij : i ≠ j) : sisoTransferMatrix A g t i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- At `t = 0`, the MIMO transfer matrix of a self-adjoint operator equals the source Gram matrix
$(\langle g_i, g_j \rangle_H)_{i,j}$. -/
@[simp] theorem mimoTransfer_zero_time {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {K : ℕ}
    (g : Fin K → H) : mimoTransfer A g 0 = Matrix.of fun i j ↦ ⟪g i, g j⟫_ℝ := by
  ext i j; simp [waveSol_zero hA]

/-- Evenness in time `F(-t) = F(t)` of the MIMO transfer matrix. -/
@[simp] theorem mimoTransfer_neg (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) :
    mimoTransfer A g (-t) = mimoTransfer A g t := by ext i j; simp

/-- **Reciprocity of the MIMO transfer function**: $F^{ij}(t) = F^{ji}(t)$. -/
theorem mimoTransfer_symm_apply (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ)
    (i j : Fin K) : mimoTransfer A g t i j = mimoTransfer A g t j i := by
  simp only [mimoTransfer_apply, waveSol]
  rw [← inner_waveCosOp_left A t (g i) (g j), real_inner_comm]

/-- Matrix symmetry `(mimoTransfer A g t).IsSymm` expressing source-receiver reciprocity. -/
theorem isSymm_mimoTransfer (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) :
    (mimoTransfer A g t).IsSymm := by
  ext i j; exact mimoTransfer_symm_apply A g t j i

/-- Extending the upper triangle of `mimoTransfer A g t` by reciprocity recovers the full MIMO
transfer matrix identically. -/
@[simp]
theorem reciprocityExtend_mimoTransfer (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (t : ℝ) :
    reciprocityExtend (mimoTransfer A g t) = mimoTransfer A g t := by
  ext i j; rw [reciprocityExtend_apply]
  split_ifs with hij
  · rfl
  · exact mimoTransfer_symm_apply A g t j i

/-- **Abstract Hilbert-space time-domain Lippmann-Schwinger equation**: for a nonnegative
self-adjoint background operator `A₀`, a bounded self-adjoint perturbation `B`, and nonnegative
perturbed operator `A = A₀ + B`, the difference between background and perturbed transfer responses
for arbitrary sources `g_i, g_j : H` is given by the convolution integral
$\langle g_j, u^{(i),0}(t) \rangle - \langle g_j, u^{(i)}(t) \rangle =
\int_0^t \langle w^{(j),0}(t - \tau), B u^{(i)}(\tau) \rangle\,d\tau$. -/
theorem lippmann_schwinger_abstract {A₀ : H →ₗ.[ℝ] H} (hA₀ : IsSelfAdjoint A₀)
    (hA₀_nn : A₀.IsNonnegative) {B : H →L[ℝ] H} (hB : IsSelfAdjoint B)
    (hA_nn : (A₀ + (B : H →ₗ[ℝ] H).toPMap ⊤).IsNonnegative)
    (g_i g_j : H) (t : ℝ) :
    ⟪g_j, waveSol A₀ g_i t⟫_ℝ -
        ⟪g_j, waveSol (A₀ + (B : H →ₗ[ℝ] H).toPMap ⊤) g_i t⟫_ℝ =
      ∫ τ in (0 : ℝ)..t,
        ⟪waveAntiDeriv A₀ g_j (t - τ),
          B (waveSol (A₀ + (B : H →ₗ[ℝ] H).toPMap ⊤) g_i τ)⟫_ℝ := by
  set A : H →ₗ.[ℝ] H := A₀ + (B : H →ₗ[ℝ] H).toPMap ⊤
  have hA : IsSelfAdjoint A := isSelfAdjoint_add_toPMap_top hA₀ hB
  have hdom : ∀ {u_i u_j : H}, u_i ∈ A₀.domain → u_j ∈ A₀.domain →
      ⟪u_j, waveSol A₀ u_i t⟫_ℝ - ⟪u_j, waveSol A u_i t⟫_ℝ =
        ∫ τ in (0 : ℝ)..t, ⟪waveAntiDeriv A₀ u_j (t - τ), B (waveSol A u_i τ)⟫_ℝ := by
    intro u_i u_j hui huj
    have huiA : u_i ∈ A.domain := ⟨hui, trivial⟩
    let φ : ℝ → ℝ := fun τ ↦
      -(⟪waveAntiDeriv A₀ u_j (t - τ), deriv (waveSol A u_i) τ⟫_ℝ +
        ⟪waveSol A₀ u_j (t - τ), waveSol A u_i τ⟫_ℝ)
    have hφ_deriv : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt φ ⟪waveAntiDeriv A₀ u_j (t - τ), B (waveSol A u_i τ)⟫_ℝ τ := by
      intro τ _
      have hsub_d : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id τ).neg.const_add t
      have hw_d : HasDerivAt (fun s : ℝ ↦ waveAntiDeriv A₀ u_j (t - s))
          (-waveSol A₀ u_j (t - τ)) τ := by
        simpa [Function.comp_def] using
          HasDerivAt.scomp τ (hasDerivAt_waveAntiDeriv A₀ u_j (t - τ)) hsub_d
      have hv_d : HasDerivAt (deriv (waveSol A u_i))
          (-A ⟨waveSol A u_i τ, waveSol_mem_domain hA huiA τ⟩) τ :=
        hasDerivAt_deriv_waveSol hA hA_nn huiA τ
      have hu0_d : HasDerivAt (fun s : ℝ ↦ waveSol A₀ u_j (t - s))
          (A₀ ⟨waveAntiDeriv A₀ u_j (t - τ), waveAntiDeriv_mem_domain hA₀ huj (t - τ)⟩) τ := by
        have h1 := HasDerivAt.scomp τ (hasDerivAt_waveSol hA₀ hA₀_nn huj (t - τ)) hsub_d
        rw [← apply_waveAntiDeriv_eq hA₀ huj (t - τ)] at h1
        simpa [Function.comp_def] using h1
      have hu_d : HasDerivAt (waveSol A u_i) (deriv (waveSol A u_i) τ) τ :=
        (hasDerivAt_waveSol hA hA_nn huiA τ).differentiableAt.hasDerivAt
      have hcomb := ((HasDerivAt.inner ℝ hw_d hv_d).add (HasDerivAt.inner ℝ hu0_d hu_d)).neg
      refine hcomb.congr_deriv ?_
      have hu_dom0 : waveSol A u_i τ ∈ A₀.domain :=
        (Submodule.mem_inf.mp (waveSol_mem_domain hA huiA τ)).1
      have hA_split : A ⟨waveSol A u_i τ, waveSol_mem_domain hA huiA τ⟩ =
          A₀ ⟨waveSol A u_i τ, hu_dom0⟩ + B (waveSol A u_i τ) := rfl
      have hsym : ⟪A₀ ⟨waveAntiDeriv A₀ u_j (t - τ),
            waveAntiDeriv_mem_domain hA₀ huj (t - τ)⟩, waveSol A u_i τ⟫_ℝ =
          ⟪waveAntiDeriv A₀ u_j (t - τ), A₀ ⟨waveSol A u_i τ, hu_dom0⟩⟫_ℝ :=
        hA₀.isFormalAdjoint ⟨_, waveAntiDeriv_mem_domain hA₀ huj (t - τ)⟩ ⟨_, hu_dom0⟩
      rw [hA_split, hsym, inner_neg_left, inner_neg_right, inner_add_right]; ring
    have hint : IntervalIntegrable
        (fun τ : ℝ ↦ ⟪waveAntiDeriv A₀ u_j (t - τ), B (waveSol A u_i τ)⟫_ℝ) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      have hc0 : Differentiable ℝ (waveAntiDeriv A₀ u_j) :=
        fun s ↦ (hasDerivAt_waveAntiDeriv A₀ u_j s).differentiableAt
      exact (hc0.continuous.comp (continuous_const.sub continuous_id)).inner
        (B.continuous.comp (continuous_waveSol A u_i))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint]
    dsimp only [φ]
    rw [sub_self, waveAntiDeriv_zero, inner_zero_left, zero_add, waveSol_zero hA₀,
      sub_zero, deriv_waveSol_zero hA hA_nn huiA, inner_zero_right, zero_add, waveSol_zero hA,
      waveSol_def A₀ u_i t, waveSol_def A u_i t, waveSol_def A₀ u_j t,
      inner_waveCosOp_left A₀ t u_j u_i]
    ring
  let LHS : H × H → ℝ := fun p ↦ ⟪p.2, waveCosOp A₀ t p.1⟫_ℝ - ⟪p.2, waveCosOp A t p.1⟫_ℝ
  let RHS : H × H → ℝ := fun p ↦
    ∫ τ in (0 : ℝ)..t, ⟪waveAntiDeriv A₀ p.2 (t - τ), B (waveSol A p.1 τ)⟫_ℝ
  have hLHS_cont : Continuous LHS :=
    (continuous_snd.inner ((waveCosOp A₀ t).continuous.comp continuous_fst)).sub
      (continuous_snd.inner ((waveCosOp A t).continuous.comp continuous_fst))
  have hRHS_cont : Continuous RHS := by
    rw [continuous_iff_continuousAt]; intro p₀
    let M : ℝ := (2 * |t| * (‖p₀.2‖ + 1)) * (‖B‖ * (‖p₀.1‖ + 1))
    have hball : ∀ᶠ p : H × H in 𝓝 p₀, ‖p.1‖ ≤ ‖p₀.1‖ + 1 ∧ ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      exact ⟨by linarith [norm_sub_norm_le p.1 p₀.1, dist_eq_norm p.1 p₀.1],
        by linarith [norm_sub_norm_le p.2 p₀.2, dist_eq_norm p.2 p₀.2]⟩
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun p ↦ ?_) ?_ intervalIntegrable_const ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hcdiff : Differentiable ℝ (waveAntiDeriv A₀ p.2) :=
        fun s ↦ (hasDerivAt_waveAntiDeriv A₀ p.2 s).differentiableAt
      exact (hcdiff.continuous.comp (continuous_const.sub continuous_id)).inner
        (B.continuous.comp (continuous_waveSol A p.1))
    · filter_upwards [hball] with p ⟨hp1, hp2⟩
      refine Eventually.of_forall fun τ hτ ↦ ?_
      have hτ_le : |t - τ| ≤ 2 * |t| := by
        have hmem := Set.uIoc_subset_uIcc hτ
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hmem
          rw [abs_of_nonneg h0t, abs_of_nonneg (sub_nonneg.2 hmem.2)]; linarith [hmem.1]
        · rw [Set.uIcc_of_ge ht0] at hmem
          rw [abs_of_nonpos ht0, abs_of_nonpos (sub_nonpos.2 hmem.1)]; linarith [hmem.2]
      have hw_le : ‖waveAntiDeriv A₀ p.2 (t - τ)‖ ≤ 2 * |t| * (‖p₀.2‖ + 1) :=
        (norm_waveAntiDeriv_le A₀ p.2 (t - τ)).trans
          (mul_le_mul hτ_le hp2 (norm_nonneg _) (by positivity))
      have hu_le : ‖B (waveSol A p.1 τ)‖ ≤ ‖B‖ * (‖p₀.1‖ + 1) := by
        calc ‖B (waveSol A p.1 τ)‖ ≤ ‖B‖ * ‖waveCosOp A τ p.1‖ := B.le_opNorm _
          _ ≤ ‖B‖ * (‖waveCosOp A τ‖ * ‖p.1‖) :=
              mul_le_mul_of_nonneg_left ((waveCosOp A τ).le_opNorm _) (norm_nonneg B)
          _ ≤ ‖B‖ * (1 * (‖p₀.1‖ + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (norm_waveCosOp_le A τ) hp1 (norm_nonneg _) zero_le_one)
                (norm_nonneg B)
          _ = ‖B‖ * (‖p₀.1‖ + 1) := by ring
      calc ‖⟪waveAntiDeriv A₀ p.2 (t - τ), B (waveSol A p.1 τ)⟫_ℝ‖
          ≤ ‖waveAntiDeriv A₀ p.2 (t - τ)‖ * ‖B (waveSol A p.1 τ)‖ := norm_inner_le_norm _ _
        _ ≤ M := mul_le_mul hw_le hu_le (norm_nonneg _) (by positivity)
    · refine Eventually.of_forall fun τ _ ↦ ?_
      have hcont_τ : Continuous (fun p : H × H ↦
          ⟪waveAntiDerivOp A₀ (t - τ) p.2, B (waveCosOp A τ p.1)⟫_ℝ) :=
        ((waveAntiDerivOp A₀ (t - τ)).continuous.comp continuous_snd).inner
          (B.continuous.comp ((waveCosOp A τ).continuous.comp continuous_fst))
      simpa only [waveAntiDerivOp_eq_waveAntiDeriv hA₀, waveSol] using hcont_τ.continuousAt.tendsto
  have hdense : Dense ((A₀.domain : Set H) ×ˢ (A₀.domain : Set H)) :=
    hA₀.dense_domain.prod hA₀.dense_domain
  have heq : LHS = RHS := by
    have huniv : Set.univ ⊆ {p | LHS p = RHS p} := by
      rw [← hdense.closure_eq]
      exact closure_minimal (fun ⟨_, _⟩ ⟨hui, huj⟩ ↦ hdom hui huj)
        (isClosed_eq hLHS_cont hRHS_cont)
    funext p; exact huniv (Set.mem_univ p)
  exact congrFun heq (g_i, g_j)

end AbstractHilbert

section ConcretePDE

/-- Spatial integral representation of the MIMO transfer matrix entry $F^{ij}(t)$ on
$L^2(\Omega)$: $F^{ij}(t) = \int_\Omega g_i(x)\, u^{(j)}(x, t)\,dx$. -/
theorem mimoTransfer_l2Omega_apply {d K : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : L2Omega Ω →ₗ.[ℝ] L2Omega Ω) (g : Fin K → L2Omega Ω) (t : ℝ) (i j : Fin K) :
    mimoTransfer A g t i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g i x * waveSol A (g j) t x := by
  rw [mimoTransfer_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ⟪g i x, waveSol A (g j) t x⟫_ℝ = g i x * waveSol A (g j) t x
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Spatial integral representation of the monostatic (SISO) data $F^{ii}(t)$ on $L^2(\Omega)$:
$F^{ii}(t) = \int_\Omega g_i(x)\, \cos(\sqrt{A} t) g_i(x)\,dx$. -/
theorem sisoTransfer_l2Omega_apply {d K : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : L2Omega Ω →ₗ.[ℝ] L2Omega Ω) (g : Fin K → L2Omega Ω) (i : Fin K) (t : ℝ) :
    sisoTransfer A g i t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g i x * waveSol A (g i) t x :=
  mimoTransfer_l2Omega_apply A g t i i

/-- **Time-Domain Lippmann-Schwinger Integral Equation** on $L^2(\Omega)$ for the homogeneous
Neumann Schrödinger wave model $u_{tt} + (-\Delta_N + q) u = 0$:
$$F_0^{ij}(t) - F^{ij}(t) = \int_0^t \int_\Omega w^{(j),0}(x, t - \tau)\, u^{(i)}(x, \tau)\, q(x)
\,dx\,d\tau.$$ -/
theorem lippmann_schwinger_time_domain {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (i j : Fin K) (t : ℝ) :
    mimoTransfer (neumannLaplacianNeg Ω) g t i j -
        mimoTransfer (neumannScatteringOp Ω q) g t i j =
      ∫ τ in (0 : ℝ)..t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (t - τ) x *
          waveSol (neumannScatteringOp Ω q) (g i) τ x * q x := by
  rw [mimoTransfer_symm_apply (neumannLaplacianNeg Ω) g t i j,
    mimoTransfer_symm_apply (neumannScatteringOp Ω q) g t i j,
    mimoTransfer_apply, mimoTransfer_apply, neumannScatteringOp_def]
  rw [lippmann_schwinger_abstract (isSelfAdjoint_neumannLaplacianNeg Ω)
    (isNonnegative_neumannLaplacianNeg Ω) (isSelfAdjoint_potentialMulOp Ω q)
    (isNonnegative_neumannScatteringOp hq hq_nn) (g i) (g j) t]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← neumannScatteringOp_def]
  exact inner_potentialMulOp hq (waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (t - τ))
    (waveSol (neumannScatteringOp Ω q) (g i) τ)

/-- Time-domain Lippmann-Schwinger equation for continuous, compactly supported, nonnegative
scattering potentials $q : \mathbb{R}^d \to \mathbb{R}$. -/
theorem lippmann_schwinger_time_domain_of_hasCompactSupport {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_cont : Continuous q) (hq_supp : HasCompactSupport q) (hq_nn : ∀ x, 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (i j : Fin K) (t : ℝ) :
    mimoTransfer (neumannLaplacianNeg Ω) g t i j -
        mimoTransfer (neumannScatteringOp Ω q) g t i j =
      ∫ τ in (0 : ℝ)..t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (t - τ) x *
          waveSol (neumannScatteringOp Ω q) (g i) τ x * q x :=
  lippmann_schwinger_time_domain Ω (memLp_top_of_continuous_hasCompactSupport Ω hq_cont hq_supp)
    (fun x _ ↦ hq_nn x) g i j t

end ConcretePDE

end TransferAndLippmannSchwinger

end Papers.arxiv_2407_00822
