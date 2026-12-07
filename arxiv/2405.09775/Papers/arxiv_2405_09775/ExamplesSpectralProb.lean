module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import Papers.arxiv_2405_09775.LebesgueLorentz
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Spectral Operator Approximations and Inverse Gaussian Examples

Formalization of the unbounded self-adjoint operator spectral approximation and two-parameter
inverse Gaussian distribution examples from Oleh Lopushansky, "Some exact constants for
bilateral approximations in quasi-normed groups" (`arXiv:2405.09775v2`):

1. **Operator spectral approximations:** cutoff `spectralCutoffOp`, exact `L²`/`L¹` truncation
   errors and strong convergence, bilateral Bernstein–Jackson, Lorentz, and sharp `L¹`
   Chebyshev bounds w.r.t. `μ_ψ := diag ψ` (constant `t⁻¹` and integrand `|f|`, witnessing
   failure of `2/(π t)`), plus `spectralSetIntegral` and `spectralOpValued`.
2. **Inverse Gaussian under Gaussian measure:** `inverseGaussianDensity C m l`, measurability,
   nonnegativity, boundedness on `ℝ`, `L^0_μ ∩ L^∞_μ`, `L^p_μ`, and Lorentz membership for
   `μ := gaussianReal 0 1`, bilateral bounds, and `C = 10, m = 2, l = 4, s = 2, τ = 2`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2405_09775

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace LinearPMap Topology

private lemma eLorentzNorm_ofReal_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) (p τ : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ ENNReal.ofReal ‖f x‖) p τ μ = eLorentzNorm f p τ μ := by
  refine EquimeasurableENorm.eLorentzNorm_eq (equimeasurableENorm_iff.mpr fun c ↦ ?_) p τ
  simp [_root_.ofReal_norm]

/-! ### 1. Unbounded self-adjoint operator spectral approximations -/

section SpectralApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a unit vector `ψ` (`‖ψ‖ = 1`), `(A.spectralPVM hA).diag ψ` is a probability measure. -/
theorem isProbabilityMeasure_spectralDiag {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {ψ : H}
    (hψ : ‖ψ‖ = 1) : IsProbabilityMeasure ((A.spectralPVM hA).diag ψ) :=
  ⟨by rw [ProjValMeasure.diag_univ, ← ofReal_norm, hψ, ENNReal.ofReal_one, one_pow]⟩

theorem eLpZeroFun_spectralDiag_le_norm_sq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    {E : Type*} [Zero E] (f : ℝ → E) :
    eLpZeroFun ((A.spectralPVM hA).diag ψ) f ≤ ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [eLpZeroFun_def]
  calc (A.spectralPVM hA).diag ψ {r : ℝ | f r ≠ 0}
      ≤ (A.spectralPVM hA).diag ψ Set.univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
        rw [ProjValMeasure.diag_univ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg ψ)]

/-- Bounded spectral cutoff operator `∫_{|f| ≤ n} f(λ) dP_A(λ)`. -/
def spectralCutoffOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : Measurable f)
    (n : ℕ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (LinearPMap.borelCutSymbol f hf n)

theorem spectralCutoffOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    (hf : Measurable f) (n : ℕ) :
    spectralCutoffOp A hA f hf n =
      (A.spectralPVM hA).integral (LinearPMap.borelCutSymbol f hf n) := by rfl

@[simp] theorem spectralCutoffOp_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    (hf : Measurable f) (n : ℕ) (ψ : H) :
    spectralCutoffOp A hA f hf n ψ =
      (A.spectralPVM hA).integral (LinearPMap.borelCutSymbol f hf n) ψ := by rfl

theorem isSelfAdjoint_spectralCutoffOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    (hf : Measurable f) (n : ℕ) : IsSelfAdjoint (spectralCutoffOp A hA f hf n) := by
  rw [spectralCutoffOp_def]
  change star ((A.spectralPVM hA).integral (LinearPMap.borelCutSymbol f hf n)) = _
  rw [← map_star]; congr 1; ext r
  rw [BoundedBorelFunction.star_apply, LinearPMap.borelCutSymbol_apply]; split_ifs <;> simp

theorem norm_spectralCutoffOp_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    (hf : Measurable f) (n : ℕ) : ‖spectralCutoffOp A hA f hf n‖ ≤ (n : ℝ) := by
  rw [spectralCutoffOp_def]
  refine (A.spectralPVM hA).norm_integral_le (Nat.cast_nonneg n) fun r ↦ ?_
  rw [LinearPMap.borelCutSymbol_apply]; split_ifs with hr
  · simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  · simp [Nat.cast_nonneg]

theorem integrable_of_mem_borelFunc_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : Measurable f) (ψ : (LinearPMap.borelFunc A hA f hf).domain) :
    Integrable f ((A.spectralPVM hA).diag (ψ : H)) := by
  have hsq := (LinearPMap.mem_borelFunc_domain_iff hA hf (ψ : H)).mp ψ.2
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f r| - 1), sq_abs (f r)]

/-- Exact `L²` truncation error identity for `borelFunc A hA f hf` approximated by
`spectralCutoffOp A hA f hf n`. -/
theorem norm_sq_borelFunc_sub_spectralCutoffOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (ψ : (LinearPMap.borelFunc A hA f hf).domain) (n : ℕ) :
    ‖LinearPMap.borelFunc A hA f hf ψ - spectralCutoffOp A hA f hf n (ψ : H)‖ ^ 2 =
      ∫ r : ℝ, (if (n : ℝ) < |f r| then (f r) ^ 2 else 0)
        ∂((A.spectralPVM hA).diag (ψ : H)) := by
  set P := A.spectralPVM hA; set B := LinearPMap.borelCutSymbol f hf
  have hlim : Tendsto (fun m : ℕ ↦ ‖P.integral (B m) (ψ : H) -
      spectralCutoffOp A hA f hf n (ψ : H)‖ ^ 2) atTop
      (𝓝 (‖LinearPMap.borelFunc A hA f hf ψ - spectralCutoffOp A hA f hf n (ψ : H)‖ ^ 2)) :=
    ((LinearPMap.tendsto_borelFunc_apply hA hf ψ).sub
      (tendsto_const_nhds (x := spectralCutoffOp A hA f hf n (ψ : H)))).norm.pow 2
  have hint_lim : Tendsto (fun m : ℕ ↦ ∫ r : ℝ, ‖(B m - B n) r‖ ^ 2 ∂(P.diag (ψ : H))) atTop
      (𝓝 (∫ r : ℝ, (if (n : ℝ) < |f r| then (f r) ^ 2 else 0) ∂(P.diag (ψ : H)))) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun r : ℝ ↦ (f r) ^ 2)
      (fun m ↦ ((B m - B n).measurable.norm.pow_const 2).aestronglyMeasurable)
      ((LinearPMap.mem_borelFunc_domain_iff hA hf (ψ : H)).mp ψ.2)
      (fun m ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), BoundedBorelFunction.sub_apply,
        LinearPMap.borelCutSymbol_apply, LinearPMap.borelCutSymbol_apply]
      by_cases hm : |f r| ≤ (m : ℝ) <;> by_cases hn : |f r| ≤ (n : ℝ) <;>
        simp [hm, hn, Complex.norm_real, Real.norm_eq_abs, sq_nonneg]
    · obtain ⟨N, hN⟩ := exists_nat_ge |f r|
      refine tendsto_atTop_of_eventually_const (i₀ := max N n) fun m hm ↦ ?_
      have hrm : |f r| ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr ((le_max_left N n).trans hm))
      rw [BoundedBorelFunction.sub_apply, LinearPMap.borelCutSymbol_apply,
        LinearPMap.borelCutSymbol_apply, ite_eq_left_iff.mpr fun h ↦ absurd hrm h]
      by_cases hn : |f r| ≤ (n : ℝ)
      · simp [hn, not_lt.mpr hn]
      · simp [hn, lt_of_not_ge hn, Complex.norm_real, Real.norm_eq_abs]
  have hcongr : (fun m : ℕ ↦ ‖P.integral (B m) (ψ : H) -
      spectralCutoffOp A hA f hf n (ψ : H)‖ ^ 2) =
      fun m : ℕ ↦ ∫ r : ℝ, ‖(B m - B n) r‖ ^ 2 ∂(P.diag (ψ : H)) := by
    ext m
    rw [spectralCutoffOp_apply,
      show P.integral (B m) (ψ : H) - P.integral (B n) (ψ : H) =
        P.integral (B m - B n) (ψ : H) by rw [map_sub, sub_apply],
      P.norm_sq_integral_apply]
  rw [hcongr] at hlim; exact tendsto_nhds_unique hlim hint_lim

/-- Strong convergence of `spectralCutoffOp A hA f hf n ψ` to `borelFunc A hA f hf ψ`. -/
theorem tendsto_spectralCutoffOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : Measurable f) (ψ : (LinearPMap.borelFunc A hA f hf).domain) :
    Tendsto (fun n : ℕ ↦
        ‖LinearPMap.borelFunc A hA f hf ψ - spectralCutoffOp A hA f hf n (ψ : H)‖)
      atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := LinearPMap.borelFunc A hA f hf ψ)).sub
    (LinearPMap.tendsto_borelFunc_apply hA hf ψ)).norm
  simpa only [spectralCutoffOp_apply, sub_self, norm_zero] using h

/-- Quadratic-form truncation error bound for any `f ∈ L¹(diag ψ)`. -/
theorem norm_integral_sub_inner_spectralCutoffOp_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) {ψ : H} (hf_int : Integrable f ((A.spectralPVM hA).diag ψ))
    (n : ℕ) :
    ‖(∫ r : ℝ, (f r : ℂ) ∂((A.spectralPVM hA).diag ψ)) -
        ⟪ψ, spectralCutoffOp A hA f hf n ψ⟫_ℂ‖ ≤
      ∫ r : ℝ, (if (n : ℝ) < |f r| then |f r| else 0) ∂((A.spectralPVM hA).diag ψ) := by
  set P := A.spectralPVM hA
  have hfC : Integrable (fun r : ℝ ↦ (f r : ℂ)) (P.diag ψ) :=
    Complex.ofRealCLM.integrable_comp hf_int
  have hcut : Integrable (fun r : ℝ ↦ LinearPMap.borelCutSymbol f hf n r) (P.diag ψ) :=
    (LinearPMap.borelCutSymbol f hf n).integrable (P.diag ψ)
  rw [spectralCutoffOp_apply, ← ProjValMeasure.integral_diag_eq_inner_integral,
    ← integral_sub hfC hcut]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun r ↦ ?_))
  dsimp only; rw [LinearPMap.borelCutSymbol_apply]
  by_cases hn : |f r| ≤ (n : ℝ)
  · simp [hn, not_lt.mpr hn]
  · simp [hn, lt_of_not_ge hn, Complex.norm_real, Real.norm_eq_abs]

/-- Quadratic-form truncation error bound for `ψ ∈ dom(f(A))`. -/
theorem norm_inner_borelFunc_sub_spectralCutoffOp_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (ψ : (LinearPMap.borelFunc A hA f hf).domain) (n : ℕ) :
    ‖⟪(ψ : H), LinearPMap.borelFunc A hA f hf ψ⟫_ℂ -
        ⟪(ψ : H), spectralCutoffOp A hA f hf n (ψ : H)⟫_ℂ‖ ≤
      ∫ r : ℝ, (if (n : ℝ) < |f r| then |f r| else 0) ∂((A.spectralPVM hA).diag (ψ : H)) := by
  rw [LinearPMap.inner_borelFunc_self hA hf ψ]
  exact norm_integral_sub_inner_spectralCutoffOp_le hA hf
    (integrable_of_mem_borelFunc_domain hA hf ψ) n

/-- Unconditional Lorentz-form Jackson inequality w.r.t. `(A.spectralPVM hA).diag ψ`. -/
theorem decreasingRearrangement_spectralDiag_le_eLorentzNorm {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (ψ : H) {E : Type*} [ENorm E] (f : ℝ → E) {s : ℝ} (hs : 0 < s)
    {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ s) * ((A.spectralPVM hA).diag ψ).decreasingRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal (sharpJacksonConst s τ) *
        eLorentzNorm f (ENNReal.ofReal s⁻¹) τ ((A.spectralPVM hA).diag ψ) :=
  decreasingRearrangement_le_eLorentzNorm (μ := (A.spectralPVM hA).diag ψ) f hs hτ ht

/-- Sharp `q = 2` Lorentz Jackson inequality w.r.t. `(A.spectralPVM hA).diag ψ`. -/
theorem decreasingRearrangement_spectralDiag_le_eLorentzNorm_two {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (ψ : H) {E : Type*} [ENorm E] (f : ℝ → E) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ sOfTheta θ) *
        ((A.spectralPVM hA).diag ψ).decreasingRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal ((2 * (1 - θ)) ^ (2 * θ)⁻¹) *
        eLorentzNorm f (ENNReal.ofReal (sOfTheta θ)⁻¹) (tauOfThetaQ θ 2)
          ((A.spectralPVM hA).diag ψ) :=
  decreasingRearrangement_le_eLorentzNorm_two (μ := (A.spectralPVM hA).diag ψ) f hθ0 hθ1 ht

/-- Canonical element of `L^0_{μ_ψ} ∩ L^∞_{μ_ψ}` for measurable `μ_ψ`-essentially-bounded
`f : ℝ → ℝ`. -/
def spectralZeroInfInter {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H) {f : ℝ → ℝ}
    (hf : Measurable f) (hfin : eLpInfFun ((A.spectralPVM hA).diag ψ) f < ∞) :
    (lebesgueZeroInfCouple ℝ ℝ ((A.spectralPVM hA).diag ψ)
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).InterType :=
  lebesgueZeroInfInter ((A.spectralPVM hA).diag ψ)
    (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ) hf
    ((eLpZeroFun_spectralDiag_le_norm_sq hA ψ f).trans_lt ENNReal.ofReal_lt_top) hfin

theorem norm_interFst_spectralZeroInfInter_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    {f : ℝ → ℝ} (hf : Measurable f) (hfin : eLpInfFun ((A.spectralPVM hA).diag ψ) f < ∞) :
    ‖(lebesgueZeroInfCouple ℝ ℝ ((A.spectralPVM hA).diag ψ)
        (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).interFst
          (spectralZeroInfInter hA ψ hf hfin)‖ ≤ ‖ψ‖ ^ 2 := by
  rw [spectralZeroInfInter, lebesgueZeroInfInter_fst, L0Space.norm_def,
    L0Space.toAEMeasFun_ofMeasFun, eLpZero_mk]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
    (eLpZeroFun_spectralDiag_le_norm_sq hA ψ f)

/-- Bilateral Bernstein–Jackson inequality on `L^0_{μ_ψ} ∩ L^∞_{μ_ψ}` for `μ_ψ := diag ψ`. -/
theorem bilateral_spectralDiag {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H) {f : ℝ → ℝ}
    (hf : Measurable f) (hfin : eLpInfFun ((A.spectralPVM hA).diag ψ) f < ∞) {s : ℝ}
    (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ} (ht : 0 < t) :
    let C := lebesgueZeroInfCouple ℝ ℝ ((A.spectralPVM hA).diag ψ)
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    let x := spectralZeroInfInter hA ψ hf hfin
    ENNReal.ofReal (t ^ s) *
        rearrangement ((A.spectralPVM hA).diag ψ) (C.interSnd x).toAEMeasFun t ≤
      ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ (C.interToSum x) ∧
    C.approxScaleENorm s τ (C.interToSum x) ≤ ENNReal.ofReal (sharpBernsteinConst s τ) *
      ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ (C.interToSum x) ≤
      ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) :=
  bilateral_lebesgueZeroInf (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    continuous_norm.measurable hs hτ ht (spectralZeroInfInter hA ψ hf hfin)

/-- Rescaled bilateral Bernstein–Jackson inequality in `(θ, q)` on `L^0_{μ_ψ} ∩ L^∞_{μ_ψ}`. -/
theorem bilateral_spectralDiag_rescaled {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    {f : ℝ → ℝ} (hf : Measurable f) (hfin : eLpInfFun ((A.spectralPVM hA).diag ψ) f < ∞)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) {t : ℝ} (ht : 0 < t) :
    let C := lebesgueZeroInfCouple ℝ ℝ ((A.spectralPVM hA).diag ψ)
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    let x := spectralZeroInfInter hA ψ hf hfin
    ENNReal.ofReal (2 ^ (-((sOfTheta θ + 1) / 2)) * t ^ sOfTheta θ) *
        rearrangement ((A.spectralPVM hA).diag ψ) (C.interSnd x).toAEMeasFun t ≤
      ENNReal.ofReal (sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q)) *
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (C.interToSum x) ∧
    ENNReal.ofReal (t ^ sOfTheta θ) *
        rearrangement ((A.spectralPVM hA).diag ψ) (C.interSnd x).toAEMeasFun t ≤
      ENNReal.ofReal (sharpBigCConst θ q) *
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (C.interToSum x) ∧
    ENNReal.ofReal (sharpBigCConst θ q) *
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (C.interToSum x) ≤
      ENNReal.ofReal (2 ^ (1 / (2 * θ)) * ‖C.interFst x‖ ^ sOfTheta θ * ‖C.interSnd x‖) :=
  bilateral_lebesgueZeroInf_rescaled (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    continuous_norm.measurable hθ0 hθ1 hq0 ht (spectralZeroInfInter hA ψ hf hfin)

/-- Sharp `L¹` spectral Chebyshev/Markov bound w.r.t. `μ_ψ := (A.spectralPVM hA).diag ψ`. -/
theorem chebyshev_spectralDiag_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f ((A.spectralPVM hA).diag ψ)) (t : ℝ) :
    ENNReal.ofReal t * ((A.spectralPVM hA).diag ψ).decreasingRearrangement (‖f ·‖ₑ) t ≤
      ∫⁻ r : ℝ, ‖f r‖ₑ ∂((A.spectralPVM hA).diag ψ) :=
  chebyshev_decreasingRearrangement_one hf t

/-- Sharp `L¹` spectral rearrangement bound in `ℝ` for `f ∈ L¹(diag ψ)` and `t > 0`. -/
theorem decreasingRearrangement_spectralDiag_le_inv_mul_integral {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (ψ : H) {f : ℝ → ℝ}
    (hf_int : Integrable f ((A.spectralPVM hA).diag ψ)) {t : ℝ} (ht : 0 < t) :
    (((A.spectralPVM hA).diag ψ).decreasingRearrangement (‖f ·‖ₑ) t).toReal ≤
      t⁻¹ * ∫ r : ℝ, |f r| ∂((A.spectralPVM hA).diag ψ) := by
  have h := decreasingRearrangement_le_inv_mul_eLpNorm_one hf_int.aestronglyMeasurable ht
  rw [eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf_int, ← ENNReal.ofReal_inv_of_pos ht,
    ← ENNReal.ofReal_mul (inv_pos.mpr ht).le,
    integral_congr_ae (Eventually.of_forall fun r ↦ Real.norm_eq_abs (f r))] at h
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (inv_pos.mpr ht).le (integral_nonneg fun r ↦ abs_nonneg (f r))) h

/-- Quadratic-form `L¹` bound `‖⟪ψ, f(A) ψ⟫‖ ≤ ∫ |f(λ)| dμ_ψ(λ)`. -/
theorem norm_inner_borelFunc_self_le_integral {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (ψ : (LinearPMap.borelFunc A hA f hf).domain) :
    ‖⟪(ψ : H), LinearPMap.borelFunc A hA f hf ψ⟫_ℂ‖ ≤
      ∫ r : ℝ, |f r| ∂((A.spectralPVM hA).diag (ψ : H)) := by
  rw [LinearPMap.inner_borelFunc_self hA hf ψ]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Eventually.of_forall fun r ↦ by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs]))

/-- Witness on `(0 : ℂ →ₗ.[ℂ] ℂ)` at `ψ = 1`, `f = 1`, `t = 3/4` showing that `2/(π t)` is
strictly smaller than `f*(t)` (and likewise for the operator integral norm). -/
theorem spectral_chebyshev_two_div_pi_lt_witness :
    let A : ℂ →ₗ.[ℂ] ℂ := 0
    let P := A.spectralPVM LinearPMap.isSelfAdjoint_zero
    let μ := P.diag (1 : ℂ)
    let f : ℝ → ℝ := fun _ ↦ 1
    (2 / (Real.pi * (3 / 4))) * (∫ r : ℝ, |f r| ∂μ) <
      (μ.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal ∧
    (2 / (Real.pi * (3 / 4))) * ‖P.integral (1 : BoundedBorelFunction ℝ)‖ <
      (μ.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal := by
  intro A P μ f
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_spectralDiag LinearPMap.isSelfAdjoint_zero (by simp)
  have hrearr : μ.decreasingRearrangement (‖f ·‖ₑ) (3 / 4) = 1 := by
    have hlt1 : ENNReal.ofReal (3 / 4) < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num) |>.trans_eq ENNReal.ofReal_one
    rw [show (‖f ·‖ₑ) = Set.univ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) by ext r; simp [f],
      μ.decreasingRearrangement_indicator Set.univ 1 (3 / 4), hprob.measure_univ]
    simp [hlt1]
  have hlt : 2 / (Real.pi * (3 / 4)) < 1 := by
    rw [show 2 / (Real.pi * (3 / 4)) = 8 / (3 * Real.pi) by ring, div_lt_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [hrearr, show ∫ r : ℝ, |f r| ∂μ = 1 by simp [f],
    show ‖P.integral (1 : BoundedBorelFunction ℝ)‖ = 1 by rw [map_one, norm_one],
    ENNReal.toReal_one, mul_one]
  exact ⟨hlt, hlt⟩

/-- Operator-valued spectral integral `B ↦ ∫_B g(λ) dP_A(λ)` for bounded Borel `g`. -/
def spectralSetIntegral (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (g : BoundedBorelFunction ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (BoundedBorelFunction.indicator B hB 1 * g)

theorem spectralSetIntegral_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    spectralSetIntegral A hA g B hB =
      (A.spectralPVM hA).integral (BoundedBorelFunction.indicator B hB 1 * g) := by rfl

@[simp] theorem spectralSetIntegral_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) (ψ : H) :
    spectralSetIntegral A hA g B hB ψ =
      (A.spectralPVM hA).integral (BoundedBorelFunction.indicator B hB 1 * g) ψ := by rfl

theorem norm_spectralSetIntegral_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ r : ℝ, ‖g r‖ ≤ M) : ‖spectralSetIntegral A hA g B hB‖ ≤ M := by
  rw [spectralSetIntegral_def]
  refine (A.spectralPVM hA).norm_integral_le hM fun r ↦ ?_
  rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply]
  by_cases hr : r ∈ B <;> simp [hr, hgM r, hM]

theorem norm_spectralSetIntegral_le_norm (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    ‖spectralSetIntegral A hA g B hB‖ ≤ ‖g‖ :=
  norm_spectralSetIntegral_le A hA g B hB (norm_nonneg g) g.norm_coe_le_norm

theorem inner_spectralSetIntegral_self (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) (ψ : H) :
    ⟪ψ, spectralSetIntegral A hA g B hB ψ⟫_ℂ = ∫ r in B, g r ∂((A.spectralPVM hA).diag ψ) := by
  rw [spectralSetIntegral_apply, ← ProjValMeasure.integral_diag_eq_inner_integral,
    ← integral_indicator hB]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply]
  by_cases hr : r ∈ B <;> simp [hr]

theorem norm_inner_spectralSetIntegral_self_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) (ψ : H) :
    ‖⟪ψ, spectralSetIntegral A hA g B hB ψ⟫_ℂ‖ ≤
      ∫ r : ℝ, ‖g r‖ ∂((A.spectralPVM hA).diag ψ) := by
  rw [inner_spectralSetIntegral_self, ← integral_indicator hB]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((g.integrable _).indicator hB).norm (g.integrable _).norm fun r ↦ ?_)
  by_cases hr : r ∈ B <;> simp [hr, norm_nonneg]

/-- Quadratic-form approximation error of `∫ g dP_A` by `spectralSetIntegral A hA g B hB`. -/
theorem norm_inner_integral_sub_spectralSetIntegral_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (g : BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) (ψ : H) :
    ‖⟪ψ, (A.spectralPVM hA).integral g ψ⟫_ℂ - ⟪ψ, spectralSetIntegral A hA g B hB ψ⟫_ℂ‖ ≤
      ∫ r in Bᶜ, ‖g r‖ ∂((A.spectralPVM hA).diag ψ) := by
  rw [← ProjValMeasure.integral_diag_eq_inner_integral, inner_spectralSetIntegral_self,
    ← integral_indicator hB, ← integral_sub (g.integrable _) ((g.integrable _).indicator hB),
    ← integral_indicator hB.compl]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun r ↦ ?_))
  by_cases hr : r ∈ B <;> simp [hr]

omit [CompleteSpace H] in
/-- Operator-valued spectral function `λ ↦ g(λ) • id_H` taking values in `H →L[ℂ] H`. -/
def spectralOpValued (g : BoundedBorelFunction ℝ) : ℝ → (H →L[ℂ] H) :=
  fun r ↦ g r • ContinuousLinearMap.id ℂ H

omit [CompleteSpace H] in
@[simp] theorem spectralOpValued_apply (g : BoundedBorelFunction ℝ) (r : ℝ) :
    spectralOpValued (H := H) g r = g r • ContinuousLinearMap.id ℂ H := by rfl

omit [CompleteSpace H] in
theorem norm_spectralOpValued_le (g : BoundedBorelFunction ℝ) (r : ℝ) :
    ‖spectralOpValued (H := H) g r‖ ≤ ‖g r‖ := by
  rw [spectralOpValued_apply, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

theorem aestronglyMeasurable_spectralOpValued {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    (g : BoundedBorelFunction ℝ) :
    AEStronglyMeasurable (spectralOpValued (H := H) g) ((A.spectralPVM hA).diag ψ) :=
  ((continuous_id.smul continuous_const).comp_stronglyMeasurable
    g.measurable.stronglyMeasurable).aestronglyMeasurable

theorem decreasingRearrangement_boundedBorel_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    (g : BoundedBorelFunction ℝ) {M : ℝ} (hgM : ∀ r : ℝ, ‖g r‖ ≤ M) (t : ℝ) :
    ((A.spectralPVM hA).diag ψ).decreasingRearrangement (‖g ·‖ₑ) t ≤ ENNReal.ofReal M :=
  ((A.spectralPVM hA).diag ψ).decreasingRearrangement_le_essSup _ t |>.trans
    (essSup_le_of_ae_le _ (ae_of_all _ fun r ↦ by
      dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgM r)))

theorem decreasingRearrangement_spectralOpValued_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (ψ : H) (g : BoundedBorelFunction ℝ) {M : ℝ} (hgM : ∀ r : ℝ, ‖g r‖ ≤ M) (t : ℝ) :
    ((A.spectralPVM hA).diag ψ).decreasingRearrangement (‖spectralOpValued (H := H) g ·‖ₑ) t ≤
      ENNReal.ofReal M :=
  ((A.spectralPVM hA).diag ψ).decreasingRearrangement_le_essSup _ t |>.trans
    (essSup_le_of_ae_le _ (ae_of_all _ fun r ↦ by
      dsimp only; rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_spectralOpValued_le g r).trans (hgM r))))

theorem chebyshev_spectralOpValued_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H)
    (g : BoundedBorelFunction ℝ) (t : ℝ) :
    ENNReal.ofReal t * ((A.spectralPVM hA).diag ψ).decreasingRearrangement
          (‖spectralOpValued (H := H) g ·‖ₑ) t ≤
      ∫⁻ r : ℝ, ‖g r‖ₑ ∂((A.spectralPVM hA).diag ψ) := by
  refine (chebyshev_spectralDiag_one hA ψ
    (aestronglyMeasurable_spectralOpValued hA ψ g) t).trans (lintegral_mono fun r ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_spectralOpValued_le g r)

theorem decreasingRearrangement_spectralOpValued_le_inv_mul_integral {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (ψ : H) (g : BoundedBorelFunction ℝ) {t : ℝ} (ht : 0 < t) :
    (((A.spectralPVM hA).diag ψ).decreasingRearrangement
        (‖spectralOpValued (H := H) g ·‖ₑ) t).toReal ≤
      t⁻¹ * ∫ r : ℝ, ‖g r‖ ∂((A.spectralPVM hA).diag ψ) := by
  have h1 : ((A.spectralPVM hA).diag ψ).decreasingRearrangement
        (‖spectralOpValued (H := H) g ·‖ₑ) t ≤
      ENNReal.ofReal (t⁻¹ * ∫ r : ℝ, ‖g r‖ ∂((A.spectralPVM hA).diag ψ)) := by
    rw [ENNReal.ofReal_mul (inv_pos.mpr ht).le, ENNReal.ofReal_inv_of_pos ht,
      ofReal_integral_norm_eq_lintegral_eNorm (g.integrable _)]
    refine (decreasingRearrangement_le_inv_mul_eLpNorm_one
      (aestronglyMeasurable_spectralOpValued hA ψ g) ht).trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_spectralOpValued hA ψ g)]
    exact lintegral_mono fun r ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_spectralOpValued_le g r)
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (inv_pos.mpr ht).le (integral_nonneg fun _ ↦ norm_nonneg _)) h1

end SpectralApproximation

/-! ### 2. Two-parameter inverse Gaussian distribution under Gaussian measure -/

section InverseGaussian

/-- Two-parameter inverse Gaussian density on `(0, ∞)` scaled by `C`, extended by `0` on
`(-∞, 0]`: `C √(l / (2 π t³)) exp(-l (t - m)² / (2 m² t))`. -/
def inverseGaussianDensity (C m l t : ℝ) : ℝ :=
  if 0 < t then
    C * Real.sqrt (l / (2 * Real.pi * t ^ 3)) * Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t))
  else 0

theorem inverseGaussianDensity_def (C m l : ℝ) :
    inverseGaussianDensity C m l = fun t : ℝ ↦ if 0 < t then
      C * Real.sqrt (l / (2 * Real.pi * t ^ 3)) * Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t))
    else 0 := by rfl

@[simp] theorem inverseGaussianDensity_apply (C m l t : ℝ) :
    inverseGaussianDensity C m l t = if 0 < t then
      C * Real.sqrt (l / (2 * Real.pi * t ^ 3)) * Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t))
    else 0 := by rfl

theorem inverseGaussianDensity_of_pos {C m l t : ℝ} (ht : 0 < t) :
    inverseGaussianDensity C m l t = C * Real.sqrt (l / (2 * Real.pi * t ^ 3)) *
      Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem inverseGaussianDensity_eq_zero_of_nonpos {C m l t : ℝ} (ht : t ≤ 0) :
    inverseGaussianDensity C m l t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le_of_gt h)

theorem inverseGaussianDensity_pos_of_pos {C m l t : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l)
    (ht : 0 < t) :
    0 < inverseGaussianDensity C m l t := by
  rw [inverseGaussianDensity_of_pos ht,
    show -l * (t - m) ^ 2 / (2 * m ^ 2 * t) = -l * (t / m - 1) ^ 2 / (2 * t) by
      field_simp [hm.ne']]
  exact mul_pos (mul_pos hC (Real.sqrt_pos.mpr
    (div_pos hl (mul_pos (mul_pos two_pos Real.pi_pos) (pow_pos ht 3))))) (Real.exp_pos _)

theorem inverseGaussianDensity_nonneg {C m l : ℝ} (hC : 0 ≤ C) (hm : 0 < m) (hl : 0 < l)
    (t : ℝ) :
    0 ≤ inverseGaussianDensity C m l t := by
  by_cases hC0 : C = 0
  · rw [inverseGaussianDensity_apply]; subst hC0; simp
  · by_cases ht : 0 < t
    · exact (inverseGaussianDensity_pos_of_pos (lt_of_le_of_ne hC (Ne.symm hC0)) hm hl ht).le
    · rw [inverseGaussianDensity_eq_zero_of_nonpos (not_lt.mp ht)]

@[fun_prop] theorem measurable_inverseGaussianDensity (C m l : ℝ) :
    Measurable (inverseGaussianDensity C m l) := by
  rw [inverseGaussianDensity_def]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_const.mul
    ((measurable_const.div (measurable_const.mul (measurable_id.pow_const 3))).sqrt)).mul
    (((measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)).div
      (measurable_const.mul measurable_id)).exp)

/-- Uniform boundedness of `inverseGaussianDensity C m l` on `ℝ` for `C, m, l > 0`. -/
theorem exists_bound_inverseGaussianDensity {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, inverseGaussianDensity C m l t ≤ M := by
  let M₁ : ℝ := C * Real.sqrt (l / (2 * Real.pi * (m / 2) ^ 3))
  let M₂ : ℝ := C * Real.sqrt (l * m / (4 * Real.pi)) * (256 / l ^ 2)
  have hM₁ : 0 ≤ M₁ := mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun t ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · rw [inverseGaussianDensity_eq_zero_of_nonpos ht0]; exact le_trans hM₁ (le_max_left _ _)
  have ht : 0 < t := lt_of_not_ge ht0; rw [inverseGaussianDensity_of_pos ht]
  by_cases htm : m / 2 ≤ t
  · refine le_trans ?_ (le_max_left M₁ M₂)
    have hrad : l / (2 * Real.pi * t ^ 3) ≤ l / (2 * Real.pi * (m / 2) ^ 3) := by gcongr
    have hexp : Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hC.le)
      hexp (Real.exp_pos _).le hM₁).trans_eq (mul_one _)
  · refine le_trans ?_ (le_max_right M₁ M₂)
    have htm_lt : t ≤ m / 2 := (lt_of_not_ge htm).le
    have hsq_ge : (m / 2) ^ 2 ≤ (t - m) ^ 2 := by
      rw [show (t - m) ^ 2 = (m - t) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    set u : ℝ := l / (8 * t)
    have hu_pos : 0 < u := div_pos hl (by positivity)
    have hu_le : u ≤ l * (t - m) ^ 2 / (2 * m ^ 2 * t) := by
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ge hl.le)
        (by positivity : 0 ≤ 2 * m ^ 2 * t)
      rwa [show u = l * (m / 2) ^ 2 / (2 * m ^ 2 * t) by
        dsimp [u]; field_simp [hm.ne', ht.ne']; ring]
    have hexp_inv : Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by
        rw [show -l * (t - m) ^ 2 / (2 * m ^ 2 * t) =
          -(l * (t - m) ^ 2 / (2 * m ^ 2 * t)) by ring]; linarith)
    have hu_sq : u ^ 2 / 4 ≤ Real.exp u := by
      have h3 : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
        pow_le_pow_left₀ (half_pos hu_pos).le (by linarith [Real.add_one_le_exp (u / 2)]) 2
      rw [sq (Real.exp (u / 2)), ← Real.exp_add, add_halves] at h3
      linarith [show (u / 2) ^ 2 = u ^ 2 / 4 by ring]
    have hexp_bound : Real.exp (-u) ≤ 256 * t ^ 2 / l ^ 2 := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (div_pos (sq_pos_of_pos hu_pos) (by norm_num)) hu_sq).trans_eq ?_
      dsimp [u]; field_simp [hl.ne', ht.ne']; ring
    have hsqrt_le : Real.sqrt (l / (2 * Real.pi * t ^ 3)) ≤
        Real.sqrt (l * m / (4 * Real.pi)) / t ^ 2 := by
      have hrad_eq : l / (2 * Real.pi * t ^ 3) = (l * t / (2 * Real.pi)) / (t ^ 2) ^ 2 := by
        field_simp [Real.pi_ne_zero, ht.ne']
      have hrad_le : l * t / (2 * Real.pi) ≤ l * m / (4 * Real.pi) :=
        (show l * t / (2 * Real.pi) ≤ l * (m / 2) / (2 * Real.pi) by gcongr).trans_eq (by ring)
      rw [hrad_eq, Real.sqrt_div (by positivity), Real.sqrt_sq (sq_nonneg t)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hrad_le) (sq_nonneg t)
    calc C * Real.sqrt (l / (2 * Real.pi * t ^ 3)) *
          Real.exp (-l * (t - m) ^ 2 / (2 * m ^ 2 * t))
        ≤ C * (Real.sqrt (l * m / (4 * Real.pi)) / t ^ 2) * (256 * t ^ 2 / l ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hC.le)
            (hexp_inv.trans hexp_bound) (Real.exp_pos _).le (by positivity)
      _ = M₂ := by dsimp [M₂]; field_simp [ht.ne', hl.ne']

/-- Symmetry of `gaussianReal 0 1` gives `μ (0, ∞) = 1 / 2`. -/
theorem gaussianReal_zero_one_Ioi : ProbabilityTheory.gaussianReal 0 1 (Set.Ioi 0) = 2⁻¹ := by
  set μ := ProbabilityTheory.gaussianReal 0 1
  have hIio : μ (Set.Iio 0) = μ (Set.Ioi 0) := by
    rw [← show (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 by ext x; simp,
      ← Measure.map_apply measurable_neg measurableSet_Ioi, show μ.map (fun x : ℝ ↦ -x) = μ by
        simpa [μ] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)]
  have hnull : NullSingletonClass μ :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hsum : 2 * μ (Set.Ioi 0) = 1 := by
    calc 2 * μ (Set.Ioi 0) = μ (Set.Iio 0) + μ (Set.Ioi 0) := by rw [two_mul, hIio]
      _ = μ (Set.Iio 0 ∪ Set.Ioi 0) := (measure_union
          (Set.disjoint_iff_forall_ne.mpr fun _ hx _ hy hxy ↦
            by subst hxy; linarith [mem_Iio.mp hx, mem_Ioi.mp hy]) measurableSet_Ioi).symm
      _ = 1 := by
          rw [measure_congr (ae_eq_univ.mpr (by
            rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi 0)ᶜ = ({0} : Set ℝ) by ext x; simp,
              measure_singleton])), measure_univ]
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp
    (hsum.trans (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm)

theorem eLpZeroFun_inverseGaussianDensity {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    eLpZeroFun (ProbabilityTheory.gaussianReal 0 1) (inverseGaussianDensity C m l) = 2⁻¹ := by
  rw [eLpZeroFun_def, show {t : ℝ | inverseGaussianDensity C m l t ≠ 0} = Set.Ioi 0 by
    ext t; by_cases ht : 0 < t
    · exact iff_of_true (inverseGaussianDensity_pos_of_pos hC hm hl ht).ne' ht
    · exact iff_of_false
        (not_not.mpr (inverseGaussianDensity_eq_zero_of_nonpos (not_lt.mp ht))) ht,
    gaussianReal_zero_one_Ioi]

theorem eLpInfFun_inverseGaussianDensity_lt_top {C m l : ℝ} (hC : 0 < C) (hm : 0 < m)
    (hl : 0 < l) :
    eLpInfFun (ProbabilityTheory.gaussianReal 0 1) (inverseGaussianDensity C m l) < ∞ := by
  obtain ⟨M, _, hM⟩ := exists_bound_inverseGaussianDensity hC hm hl
  rw [eLpInfFun_def]
  refine (essSup_le_of_ae_le (ENNReal.ofReal M) (ae_of_all _ fun t ↦
    ENNReal.ofReal_le_ofReal ?_)).trans_lt ENNReal.ofReal_lt_top
  rw [Real.norm_eq_abs, abs_of_nonneg (inverseGaussianDensity_nonneg hC.le hm hl t)]; exact hM t

theorem memLp_inverseGaussianDensity {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l)
    (p : ℝ≥0∞) :
    MemLp (inverseGaussianDensity C m l) p (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨M, _, hM⟩ := exists_bound_inverseGaussianDensity hC hm hl
  exact MemLp.of_bound (measurable_inverseGaussianDensity C m l).aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (inverseGaussianDensity_nonneg hC.le hm hl t)]
      exact hM t)

theorem integrable_inverseGaussianDensity {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    Integrable (inverseGaussianDensity C m l) (ProbabilityTheory.gaussianReal 0 1) :=
  memLp_one_iff_integrable.mp (memLp_inverseGaussianDensity hC hm hl 1)

/-- Canonical `L^∞_μ` element for `inverseGaussianDensity C m l` under `gaussianReal 0 1`. -/
def inverseGaussianLInf {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    LInfSpace ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ) :=
  LInfSpace.ofMeasFun (measurable_inverseGaussianDensity C m l)
    (eLpInfFun_inverseGaussianDensity_lt_top hC hm hl)

/-- Canonical `L^0_μ ∩ L^∞_μ` element for `inverseGaussianDensity C m l` under
`gaussianReal 0 1`. -/
def inverseGaussianInter {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    (lebesgueZeroInfCouple ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).InterType :=
  lebesgueZeroInfInter (ProbabilityTheory.gaussianReal 0 1)
    (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    (measurable_inverseGaussianDensity C m l)
    (by
      rw [eLpZeroFun_inverseGaussianDensity hC hm hl]; exact ENNReal.inv_lt_top.mpr (by norm_num))
    (eLpInfFun_inverseGaussianDensity_lt_top hC hm hl)

theorem interSnd_inverseGaussianInter {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    (lebesgueZeroInfCouple ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
        (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).interSnd
          (inverseGaussianInter hC hm hl) = inverseGaussianLInf hC hm hl := by
  rw [inverseGaussianInter, inverseGaussianLInf, lebesgueZeroInfInter_snd]

theorem norm_interFst_inverseGaussianInter {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l) :
    ‖(lebesgueZeroInfCouple ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
        (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).interFst
          (inverseGaussianInter hC hm hl)‖ = 2⁻¹ := by
  rw [inverseGaussianInter, lebesgueZeroInfInter_fst, L0Space.norm_def,
    L0Space.toAEMeasFun_ofMeasFun, eLpZero_mk, eLpZeroFun_inverseGaussianDensity hC hm hl]
  norm_num

private lemma rearrangement_inverseGaussian_eq {C m l : ℝ} (hC : 0 < C) (hm : 0 < m)
    (hl : 0 < l) (u : ℝ) :
    rearrangement (ProbabilityTheory.gaussianReal 0 1)
        ((lebesgueZeroInfCouple ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).interSnd
            (inverseGaussianInter hC hm hl)).toAEMeasFun u =
      (ProbabilityTheory.gaussianReal 0 1).decreasingRearrangement
        (‖inverseGaussianDensity C m l ·‖ₑ) u := by
  rw [interSnd_inverseGaussianInter, inverseGaussianLInf, LInfSpace.toAEMeasFun_ofMeasFun,
    rearrangement_mk]
  congr 1; ext t; exact _root_.ofReal_norm _

theorem eFunctional_inverseGaussianLInf_eq {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l)
    {u : ℝ} (hu : 0 ≤ u) :
    (lebesgueZeroInfCouple ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
        (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).eFunctional u
          ((lebesgueZeroInfCouple ℝ ℝ (ProbabilityTheory.gaussianReal 0 1)
            (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).sndToSum
              (inverseGaussianLInf hC hm hl)) =
      (ProbabilityTheory.gaussianReal 0 1).decreasingRearrangement
        (‖inverseGaussianDensity C m l ·‖ₑ) u := by
  rw [inverseGaussianLInf, eFunctional_ofMeasFun_eq_decreasingRearrangement _
    continuous_norm.measurable (measurable_inverseGaussianDensity C m l) _ hu]
  congr 1; ext t; exact _root_.ofReal_norm _

theorem decreasingRearrangement_inverseGaussianDensity_eq_zero_of_half_le {C m l : ℝ}
    {u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) :
    (ProbabilityTheory.gaussianReal 0 1).decreasingRearrangement
      (‖inverseGaussianDensity C m l ·‖ₑ) u = 0 := by
  rw [← nonpos_iff_eq_zero, Measure.decreasingRearrangement_le_iff]
  have hsub : {t : ℝ | 0 < ‖inverseGaussianDensity C m l t‖ₑ} ⊆ Set.Ioi 0 := fun t ht ↦ by
    by_contra hnot
    have h0 := inverseGaussianDensity_eq_zero_of_nonpos (C := C) (m := m) (l := l)
      (not_lt.mp hnot)
    simp only [Set.mem_ofPred_eq, h0, eNorm_zero, lt_self_iff_false] at ht
  calc ProbabilityTheory.gaussianReal 0 1 {t : ℝ | 0 < ‖inverseGaussianDensity C m l t‖ₑ}
      ≤ ProbabilityTheory.gaussianReal 0 1 (Set.Ioi 0) := measure_mono hsub
    _ = 2⁻¹ := gaussianReal_zero_one_Ioi
    _ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal u := ENNReal.ofReal_le_ofReal hu

theorem memLorentz_inverseGaussianDensity {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l)
    {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    MemLorentz (inverseGaussianDensity C m l) (ENNReal.ofReal s⁻¹) τ
      (ProbabilityTheory.gaussianReal 0 1) := by
  set μ := ProbabilityTheory.gaussianReal 0 1
  set hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
  set K := lebesgueZeroInfCouple ℝ ℝ μ hA; set x := inverseGaussianInter hC hm hl
  have hB := (bilateral_lebesgueZeroInf hA continuous_norm.measurable hs hτ one_pos x).2.1
  rw [memLorentz_iff]
  refine ⟨(measurable_inverseGaussianDensity C m l).aestronglyMeasurable, ?_⟩
  rw [show eLorentzNorm (inverseGaussianDensity C m l) (ENNReal.ofReal s⁻¹) τ μ =
      K.approxScaleENorm s τ (K.interToSum x) by
    rw [K.interToSum_eq_sndToSum x, interSnd_inverseGaussianInter, inverseGaussianLInf,
      approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA continuous_norm.measurable hs τ,
      eLorentzNorm_ofReal_norm]]
  exact hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Bilateral Bernstein–Jackson inequality for `inverseGaussianDensity C m l` under
`ProbabilityTheory.gaussianReal 0 1`. -/
theorem bilateral_inverseGaussian {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l)
    {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {u : ℝ} (hu : 0 < u) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let K := lebesgueZeroInfCouple ℝ ℝ μ
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    let x := inverseGaussianInter hC hm hl
    ENNReal.ofReal (u ^ s) * μ.decreasingRearrangement (‖inverseGaussianDensity C m l ·‖ₑ) u ≤
      ENNReal.ofReal (sharpJacksonConst s τ) * K.approxScaleENorm s τ (K.interToSum x) ∧
    K.approxScaleENorm s τ (K.interToSum x) ≤ ENNReal.ofReal (sharpBernsteinConst s τ) *
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ s * ‖K.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst s τ) * K.approxScaleENorm s τ (K.interToSum x) ≤
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ s * ‖K.interSnd x‖) := by
  intro μ K x
  have h := bilateral_lebesgueZeroInf (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    continuous_norm.measurable hs hτ hu x
  dsimp only [μ, K, x] at h ⊢
  rwa [norm_interFst_inverseGaussianInter hC hm hl,
    rearrangement_inverseGaussian_eq hC hm hl u] at h

/-- Rescaled bilateral Bernstein–Jackson inequality in `(θ, q)` parameters for
`inverseGaussianDensity C m l` under `ProbabilityTheory.gaussianReal 0 1`. -/
theorem bilateral_inverseGaussian_rescaled {C m l : ℝ} (hC : 0 < C) (hm : 0 < m) (hl : 0 < l)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) {u : ℝ} (hu : 0 < u) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let K := lebesgueZeroInfCouple ℝ ℝ μ
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    let x := inverseGaussianInter hC hm hl
    ENNReal.ofReal (2 ^ (-((sOfTheta θ + 1) / 2)) * u ^ sOfTheta θ) *
        μ.decreasingRearrangement (‖inverseGaussianDensity C m l ·‖ₑ) u ≤
      ENNReal.ofReal (sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q)) *
        K.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (K.interToSum x) ∧
    ENNReal.ofReal (u ^ sOfTheta θ) *
        μ.decreasingRearrangement (‖inverseGaussianDensity C m l ·‖ₑ) u ≤
      ENNReal.ofReal (sharpBigCConst θ q) *
        K.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (K.interToSum x) ∧
    ENNReal.ofReal (sharpBigCConst θ q) *
        K.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (K.interToSum x) ≤
      ENNReal.ofReal (2 ^ (1 / (2 * θ)) * (2⁻¹ : ℝ) ^ sOfTheta θ * ‖K.interSnd x‖) := by
  intro μ K x
  have h := bilateral_lebesgueZeroInf_rescaled
    (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    continuous_norm.measurable hθ0 hθ1 hq0 hu x
  dsimp only [μ, K, x] at h ⊢
  rwa [norm_interFst_inverseGaussianInter hC hm hl,
    rearrangement_inverseGaussian_eq hC hm hl u] at h

/-- Lorentz Jackson inequality for `inverseGaussianDensity C m l` under `gaussianReal 0 1`. -/
theorem decreasingRearrangement_inverseGaussian_le_eLorentzNorm (C m l : ℝ) {s : ℝ} (hs : 0 < s)
    {τ : ℝ≥0∞} (hτ : τ ≠ 0) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (u ^ s) *
        (ProbabilityTheory.gaussianReal 0 1).decreasingRearrangement
          (‖inverseGaussianDensity C m l ·‖ₑ) u ≤
      ENNReal.ofReal (sharpJacksonConst s τ) *
        eLorentzNorm (inverseGaussianDensity C m l) (ENNReal.ofReal s⁻¹) τ
          (ProbabilityTheory.gaussianReal 0 1) :=
  decreasingRearrangement_le_eLorentzNorm (μ := ProbabilityTheory.gaussianReal 0 1)
    (inverseGaussianDensity C m l) hs hτ hu

/-- Inverse Gaussian specialization at `C = 10`, `m = 2`, `l = 4`. -/
theorem inverseGaussianDensity_ten_two_four {t : ℝ} (ht : 0 < t) :
    inverseGaussianDensity 10 2 4 t =
      10 * Real.sqrt (2 / (Real.pi * t ^ 3)) * Real.exp (-(t - 2) ^ 2 / (2 * t)) := by
  rw [inverseGaussianDensity_of_pos ht,
    show (4 : ℝ) / (2 * Real.pi * t ^ 3) = 2 / (Real.pi * t ^ 3) by
      field_simp [Real.pi_ne_zero, ht.ne']; norm_num,
    show (-4 * (t - 2) ^ 2) / (2 * 2 ^ 2 * t) = -(t - 2) ^ 2 / (2 * t) by ring]

/-- Exact vs. printed constants at `s = 2`, `τ = 2`: `sharpJacksonConst 2 2 = 2` whereas
`printedCConst 2 2 = 1 / 3`. -/
theorem fig2_3_constants :
    sharpJacksonConst 2 (2 : ℝ≥0∞) = 2 ∧ printedCConst 2 (2 : ℝ≥0∞) = 1 / 3 ∧
    sharpBernsteinConst 2 (2 : ℝ≥0∞) = 1 / 2 ∧
    printedCConst 2 (2 : ℝ≥0∞) < sharpJacksonConst 2 (2 : ℝ≥0∞) := by
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hJ : sharpJacksonConst 2 (2 : ℝ≥0∞) = 2 := by
    rw [sharpJacksonConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h2top, h2real]
    norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast]
  have hP : printedCConst 2 (2 : ℝ≥0∞) = 1 / 3 := by
    rw [printedCConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h2top, h2real]
    norm_num [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast]
  have hB : sharpBernsteinConst 2 (2 : ℝ≥0∞) = 1 / 2 := by
    rw [sharpBernsteinConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h2top, h2real]
    norm_num [Real.rpow_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast]
  exact ⟨hJ, hP, hB, by linarith⟩

/-- Exponent correspondence at `s = 2`, `τ = 2`: `(θ, q) = (1/3, 6)`, and the approximation
space `ℬ_2^2(L^0_μ, L^∞_μ)` is `L^{1/2, 2}_μ` (`s⁻¹ = 1/2`), vs `L¹_μ` (`τ/s = 1`). -/
theorem fig2_3_exponents :
    thetaOfS 2 = 1 / 3 ∧ qOfSTau 2 (2 : ℝ≥0∞) = 6 ∧
    (2 : ℝ)⁻¹ = 1 / 2 ∧ (2 : ℝ≥0∞).toReal / (2 : ℝ) = 1 := by
  refine ⟨by norm_num [thetaOfS_apply], ?_, by norm_num, by norm_num⟩
  rw [qOfSTau_apply, ite_eq_right_iff.mpr (fun h ↦ by simp at h)]
  norm_num [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]

/-- Density `inverseGaussianDensity 10 2 4` lies in `L^{1/2, 2}` under `gaussianReal 0 1`. -/
theorem fig2_3_memLorentz_half_two :
    MemLorentz (inverseGaussianDensity 10 2 4) (ENNReal.ofReal (1 / 2)) 2
      (ProbabilityTheory.gaussianReal 0 1) := by
  simpa only [one_div] using memLorentz_inverseGaussianDensity
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
    zero_lt_two (by norm_num)

/-- Sharp bilateral Jackson and Bernstein inequalities at `C = 10`, `m = 2`, `l = 4`, `s = 2`,
`τ = 2` under `ProbabilityTheory.gaussianReal 0 1`. -/
theorem fig2_3_bilateral_ineq {u : ℝ} (hu : 0 < u) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let f := inverseGaussianDensity 10 2 4
    let fInf := inverseGaussianLInf (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 4)
    ENNReal.ofReal (u ^ 2) * μ.decreasingRearrangement (‖f ·‖ₑ) u ≤
      ENNReal.ofReal 2 * eLorentzNorm f (ENNReal.ofReal (1 / 2)) 2 μ ∧
    ENNReal.ofReal 2 * eLorentzNorm f (ENNReal.ofReal (1 / 2)) 2 μ ≤
      ENNReal.ofReal (1 / 4 * ‖fInf‖) := by
  intro μ f fInf
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hbi := bilateral_inverseGaussian h10 h2 h4 zero_lt_two (by norm_num : (2 : ℝ≥0∞) ≠ 0) hu
  have hJ : sharpJacksonConst 2 (2 : ℝ≥0∞) = 2 := fig2_3_constants.1
  have hsnd := interSnd_inverseGaussianInter h10 h2 h4
  have hnorm_eq : (lebesgueZeroInfCouple ℝ ℝ μ
        (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).approxScaleENorm 2 2
      ((lebesgueZeroInfCouple ℝ ℝ μ
        (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)).interToSum
          (inverseGaussianInter h10 h2 h4)) =
      eLorentzNorm f (ENNReal.ofReal (1 / 2)) 2 μ := by
    rw [Interpolation.GroupCouple.interToSum_eq_sndToSum, hsnd, inverseGaussianLInf,
      approxScaleENorm_ofMeasFun_eq_eLorentzNorm _ continuous_norm.measurable zero_lt_two 2,
      eLorentzNorm_ofReal_norm]
    norm_num; rfl
  have hpow : (u : ℝ) ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_natCast u 2
  have hhalf : ((2⁻¹ : ℝ) ^ (2 : ℝ)) = 1 / 4 := by norm_num
  rcases hbi with ⟨hleft, _, hright⟩
  dsimp only [fInf] at hleft hright ⊢
  rw [hJ, hnorm_eq, hpow] at hleft; rw [hJ, hsnd, hnorm_eq, hhalf] at hright
  exact ⟨hleft, hright⟩

end InverseGaussian

end Papers.arxiv_2405_09775
