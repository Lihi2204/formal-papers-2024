module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457, https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.ThetaSchemeGeneral

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Pointwise $L^2$ Error Bounds for the General $\theta$-Scheme (`arXiv:2410.10457`)

This module formalizes the pointwise $L^2$ error analysis (\eqref{main_3_0}, lines 1468–1809) of
Section 3 of Do, Ngo, and Taguchi, *Strong solution and approximation of time-dependent radial
Dunkl processes with multiplicative noise* (`arXiv:2410.10457`). The uniform $L^2$-supremum BDG
bounds and Theorem `main_3` are completed in `Papers.«arxiv-2410.10457».ThetaSchemeTheorem`.
-/

namespace Papers.arxiv_2410_10457

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability

public section

variable {d r : ℕ}

/-! ### Section 1: Explicit Uniform Constants (Independent of `D, g, h₀, ξ, V, n, θ`) -/

/-- Auxiliary factor `1 + θ₀^2 / (1 - 2 θ₀)` appearing in the one-step Young inequality. -/
@[expose] noncomputable def thetaYoungFactor (θ₀ : ℝ) : ℝ :=
  1 + θ₀ ^ 2 / (1 - 2 * θ₀)

/-- `1 ≤ thetaYoungFactor θ₀` whenever `θ₀ < 1 / 2`. -/
lemma one_le_thetaYoungFactor {θ₀ : ℝ} (hθ₀_1 : θ₀ < 1 / 2) :
    1 ≤ thetaYoungFactor θ₀ := by
  unfold thetaYoungFactor
  have hden : 0 < 1 - 2 * θ₀ := by linarith
  linarith [div_nonneg (sq_nonneg θ₀) hden.le]

/-- Monotonicity: `1 + θ^2 / (1 - 2 θ) ≤ thetaYoungFactor θ₀` for `0 ≤ θ ≤ θ₀ < 1 / 2`. -/
lemma one_add_sq_div_le_thetaYoungFactor {θ θ₀ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) :
    1 + θ ^ 2 / (1 - 2 * θ) ≤ thetaYoungFactor θ₀ := by
  unfold thetaYoungFactor
  have h1 : 0 < 1 - 2 * θ₀ := by linarith
  have h2 : 1 - 2 * θ₀ ≤ 1 - 2 * θ := by linarith
  have hdiv := div_le_div₀ (sq_nonneg θ₀) (pow_le_pow_left₀ hθ0 hθ 2) h1 h2
  linarith

/-- Gronwall exponent rate `α(T, Lbs, θ₀)` in the pointwise $L^2$ error recursion. -/
@[expose] noncomputable def gronwallRate (T : ℝ≥0) (Lbs θ₀ : ℝ) : ℝ :=
  (2 * Lbs + 2) + 5 * thetaYoungFactor θ₀ * Lbs ^ 2 * (1 + (T : ℝ))

/-- Definitional unfolding of `gronwallRate`. -/
lemma gronwallRate_def (T : ℝ≥0) (Lbs θ₀ : ℝ) :
    gronwallRate T Lbs θ₀ =
      (2 * Lbs + 2) + 5 * thetaYoungFactor θ₀ * Lbs ^ 2 * (1 + (T : ℝ)) := rfl

/-- Stepwise forcing factor `β(T, Lbs, C, θ₀)` in the pointwise $L^2$ error recursion. -/
@[expose] noncomputable def stepForcingFactor (T : ℝ≥0) (Lbs C θ₀ : ℝ) : ℝ :=
  (1 + 5 * thetaYoungFactor θ₀ * (T : ℝ)) * (2 * Lbs ^ 2 * (1 + C) + C) +
    10 * thetaYoungFactor θ₀ * Lbs ^ 2 * (1 + C)

/-- Definitional unfolding of `stepForcingFactor`. -/
lemma stepForcingFactor_def (T : ℝ≥0) (Lbs C θ₀ : ℝ) :
    stepForcingFactor T Lbs C θ₀ =
      (1 + 5 * thetaYoungFactor θ₀ * (T : ℝ)) * (2 * Lbs ^ 2 * (1 + C) + C) +
        10 * thetaYoungFactor θ₀ * Lbs ^ 2 * (1 + C) := rfl

/-- Explicit factor `K_pt(T, Lbs, C, θ₀)` such that
`∫ ω, ‖approxErr ... ℓ ω‖ ^ 2 ∂P ≤ K_pt * gridStep T n`. -/
@[expose] noncomputable def thetaSchemePointwiseSqFactor (T : ℝ≥0) (Lbs C θ₀ : ℝ) : ℝ :=
  (T : ℝ) * stepForcingFactor T Lbs C θ₀ * Real.exp (gronwallRate T Lbs θ₀ * (T : ℝ))

/-- Definitional unfolding of `thetaSchemePointwiseSqFactor`. -/
lemma thetaSchemePointwiseSqFactor_def (T : ℝ≥0) (Lbs C θ₀ : ℝ) :
    thetaSchemePointwiseSqFactor T Lbs C θ₀ =
      (T : ℝ) * stepForcingFactor T Lbs C θ₀ * Real.exp (gronwallRate T Lbs θ₀ * (T : ℝ)) := rfl

/-- Explicit strictly positive constant `C_pt(T, Lbs, C, θ₀)` for the pointwise $L^2$ error bound
`Real.sqrt (∫ ω, ‖approxErr ... ℓ ω‖ ^ 2 ∂P) ≤ C_pt / Real.sqrt n`. -/
@[expose] noncomputable def thetaSchemePointwiseConst (T : ℝ≥0) (Lbs C θ₀ : ℝ) : ℝ :=
  Real.sqrt (thetaSchemePointwiseSqFactor T Lbs C θ₀ * (T : ℝ)) + 1

/-- Explicit factor `K_sup(T, Lbs, C, θ₀)` such that
`∫ ω, sup_{ℓ ≤ n} ‖approxErr ... ℓ ω‖ ^ 2 ∂P ≤ K_sup * gridStep T n`. -/
@[expose] noncomputable def thetaSchemeSupSqFactor (T : ℝ≥0) (Lbs C θ₀ : ℝ) : ℝ :=
  2 * (gronwallRate T Lbs θ₀ * (T : ℝ) * thetaSchemePointwiseSqFactor T Lbs C θ₀ +
      (T : ℝ) * stepForcingFactor T Lbs C θ₀) +
    972 * Lbs ^ 2 * (1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * (T : ℝ)

/-- Definitional unfolding of `thetaSchemeSupSqFactor`. -/
lemma thetaSchemeSupSqFactor_def (T : ℝ≥0) (Lbs C θ₀ : ℝ) :
    thetaSchemeSupSqFactor T Lbs C θ₀ =
      2 * (gronwallRate T Lbs θ₀ * (T : ℝ) * thetaSchemePointwiseSqFactor T Lbs C θ₀ +
          (T : ℝ) * stepForcingFactor T Lbs C θ₀) +
        972 * Lbs ^ 2 * (1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * (T : ℝ) := rfl

/-- Explicit strictly positive constant `C_sup(T, Lbs, C, θ₀)` for the uniform $L^2$-supremum
error bound `Real.sqrt (∫ ω, sup_{ℓ} ‖approxErr ... ℓ ω‖ ^ 2 ∂P) ≤ C_sup / Real.sqrt n`. -/
@[expose] noncomputable def thetaSchemeSupConst (T : ℝ≥0) (Lbs C θ₀ : ℝ) : ℝ :=
  Real.sqrt (thetaSchemeSupSqFactor T Lbs C θ₀ * (T : ℝ)) + 1

/-- Definitional unfolding of `thetaSchemeSupConst`. -/
lemma thetaSchemeSupConst_def (T : ℝ≥0) (Lbs C θ₀ : ℝ) :
    thetaSchemeSupConst T Lbs C θ₀ =
      Real.sqrt (thetaSchemeSupSqFactor T Lbs C θ₀ * (T : ℝ)) + 1 := rfl

/-- Strict positivity of `thetaSchemePointwiseConst`. -/
lemma thetaSchemePointwiseConst_pos (T : ℝ≥0) (Lbs C θ₀ : ℝ) :
    0 < thetaSchemePointwiseConst T Lbs C θ₀ := by
  unfold thetaSchemePointwiseConst
  linarith [Real.sqrt_nonneg (thetaSchemePointwiseSqFactor T Lbs C θ₀ * (T : ℝ))]

/-- Strict positivity of `thetaSchemeSupConst`. -/
lemma thetaSchemeSupConst_pos (T : ℝ≥0) (Lbs C θ₀ : ℝ) :
    0 < thetaSchemeSupConst T Lbs C θ₀ := by
  unfold thetaSchemeSupConst
  linarith [Real.sqrt_nonneg (thetaSchemeSupSqFactor T Lbs C θ₀ * (T : ℝ))]

/-! ### Section 2: Discrete Gronwall, Martingale Orthogonality, and Cauchy–Schwarz Helpers -/

/-- Discrete Gronwall inequality in summation form:
if `u m ≤ A + B * ∑ i ∈ range m, u i` for `m ≤ n`, then `u m ≤ A * exp (B * m)`. -/
private lemma discrete_gronwall_sum_exp {n : ℕ} {u : ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : ∀ m ≤ n, u m ≤ A + B * ∑ i ∈ Finset.range m, u i) :
    ∀ m ≤ n, u m ≤ A * Real.exp (B * (m : ℝ)) := by
  have hpow : ∀ m ≤ n, u m ≤ A * (1 + B) ^ m ∧
      A + B * ∑ i ∈ Finset.range m, u i ≤ A * (1 + B) ^ m := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero,
        mul_one]
      exact ⟨by simpa using hrec 0 (Nat.zero_le n), le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨huk, hsk⟩ := ih (Nat.le_of_succ_le hk)
      have hsum : A + B * ∑ i ∈ Finset.range (k + 1), u i ≤ A * (1 + B) ^ (k + 1) := by
        rw [Finset.sum_range_succ, mul_add, ← add_assoc, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left huk hB]
      exact ⟨(hrec (k + 1) hk).trans hsum, hsum⟩
  intro m hm
  have h1 : (1 + B) ^ m ≤ (Real.exp B) ^ m :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp B]) m
  rw [← Real.exp_nat_mul, mul_comm (m : ℝ) B] at h1
  exact (hpow m hm).1.trans (mul_le_mul_of_nonneg_left h1 hA)

/-- An Itô integral whose integrand vanishes on `[0, s]` is `0` a.e. at time `s`. -/
lemma itoIntegral_eq_zero_of_vanish_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {s : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hzero : ∀ u ω, u ≤ s → H u ω = 0) :
    hW.itoIntegral H s =ᵐ[P] 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0 := (eLpNorm_two_eq_iff_integral_sq_eq
    (hW.memLp_itoIntegral hc hH s) (hH.memLp_timeMeasure s)).mp
    (hW.eLpNorm_itoIntegral_eq hc hH s)
  have h1 : ∀ᵐ u ∂timeMeasure s, u ≤ s := by
    rw [timeMeasure_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  have hH0 : Function.uncurry H =ᵐ[(timeMeasure s).prod P] 0 :=
    (Measure.quasiMeasurePreserving_fst.ae h1).mono fun p hp ↦ hzero p.1 p.2 hp
  have hsq0 : ∫ ω, (hW.itoIntegral H s ω) ^ 2 ∂P = 0 := by
    have hcongr : ∫ y, Function.uncurry H y ^ 2 ∂((timeMeasure s).prod P) =
        ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure s).prod P) :=
      integral_congr_ae (hH0.mono fun p hp ↦ by simp [hp])
    rw [h0, hcongr, integral_zero]
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hW.memLp_itoIntegral hc hH s).integrable_sq).mp hsq0).mono fun ω hω ↦
      sq_eq_zero_iff.mp hω

/-- Martingale orthogonality: if `Z` is `ℱ s`-strongly measurable in `L²(P)` and `H` vanishes on
`[0, s]`, then `E[Z * itoIntegral H t] = 0` for `s ≤ t`. -/
private lemma integral_mul_itoIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hZ_sm : StronglyMeasurable[ℱ s] Z) (hZ_lp : MemLp Z 2 P)
    (hH_bi : BrownianIntegrable ℱ P H) (hH_zero : ∀ u ω, u ≤ s → H u ω = 0) :
    ∫ ω, Z ω * hW.itoIntegral H t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hMt_lp := hW.memLp_itoIntegral hc hH_bi t
  have hZM := hZ_lp.integrable_mul hMt_lp
  have hce : P[Z * hW.itoIntegral H t | ℱ s] =ᵐ[P] 0 := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hZ_sm hZM (hMt_lp.integrable one_le_two)
    have h2 := (hW.martingale_itoIntegral hc hH_bi).condExp_ae_eq hst
    have h3 := itoIntegral_eq_zero_of_vanish_le hW hc hH_bi hH_zero
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    simp only [Pi.mul_apply, Pi.zero_apply] at hω1 hω2 hω3 ⊢
    rw [hω1, hω2, hω3, mul_zero]
  have h0 : ∫ ω, P[Z * hW.itoIntegral H t | ℱ s] ω ∂P = 0 := by
    rw [integral_congr_ae hce]; simp
  simpa [Pi.mul_apply] using (integral_condExp (ℱ.le s)).symm.trans h0

/-- Elementary Cauchy–Schwarz bound on `Set.Ioc a b` for `nnvolume`. -/
private lemma norm_setIntegral_Ioc_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ≥0} (hab : a ≤ b) {F : ℝ≥0 → E} (hF : IntegrableOn F (Set.Ioc a b) nnvolume)
    (hF2 : IntegrableOn (fun s ↦ ‖F s‖ ^ 2) (Set.Ioc a b) nnvolume) :
    ‖∫ s in Set.Ioc a b, F s ∂nnvolume‖ ^ 2 ≤
      ((b : ℝ) - (a : ℝ)) * ∫ s in Set.Ioc a b, ‖F s‖ ^ 2 ∂nnvolume := by
  have hlen : nnvolume.real (Set.Ioc a b) = (b : ℝ) - (a : ℝ) := by
    rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]
  set I1 : ℝ := ∫ s in Set.Ioc a b, ‖F s‖ ∂nnvolume
  set I2 : ℝ := ∫ s in Set.Ioc a b, ‖F s‖ ^ 2 ∂nnvolume
  set L : ℝ := (b : ℝ) - (a : ℝ)
  have hL_nn : 0 ≤ L := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
  · have hlen0 : nnvolume (Set.Ioc a b) = 0 := by
      rw [nnvolume_Ioc, show b - a =
        0 from NNReal.coe_injective (by rw [NNReal.coe_sub hab]; exact hL0.symm)]
      simp
    rw [setIntegral_measure_zero (fun s ↦ ‖F s‖) hlen0, ← hL0]; norm_num
  · set c : ℝ := I1 / L
    have h0 : 0 ≤ ∫ s in Set.Ioc a b, (‖F s‖ - c) ^ 2 ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have hexp : ∫ s in Set.Ioc a b, (‖F s‖ - c) ^ 2 ∂nnvolume = I2 - 2 * c * I1 + c ^ 2 * L := by
      have heq : (fun s ↦ (‖F s‖ - c) ^ 2) = fun s ↦ (‖F s‖ ^ 2 - 2 * c * ‖F s‖) + c ^ 2 := by
        ext s; ring
      have hsub : IntegrableOn (fun s ↦ ‖F s‖ ^ 2 - 2 * c * ‖F s‖) (Set.Ioc a b) nnvolume :=
        hF2.sub (hF.norm.const_mul (2 * c))
      rw [heq, integral_add hsub
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
        integral_sub hF2 (hF.norm.const_mul (2 * c)), integral_const_mul,
        setIntegral_const, smul_eq_mul, hlen, mul_comm L (c ^ 2)]
    have hid : 2 * c * I1 - c ^ 2 * L = I1 ^ 2 / L := by
      dsimp only [c]; field_simp [hLpos.ne']; ring
    have hquad : 0 ≤ I2 - I1 ^ 2 / L := by linarith
    rwa [sub_nonneg, div_le_iff₀ hLpos, mul_comm] at hquad

/-- Inner product of two `L²(P)` processes is `P`-integrable. -/
lemma MemLp.integrable_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
  (hX.norm.integrable_mul hY.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable))
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (X ω) (Y ω))

/-- A `EuclideanSpace ℝ (Fin d)`-valued random variable with `L²(P)` coordinates lies in `L²(P)`. -/
private lemma memLp_two_toLp_of_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin d → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) 2 P := by
  have hasm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hf i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hasm,
    show (fun ω ↦ ‖WithLp.toLp 2 (fun i : Fin d ↦ f i ω)‖ ^ 2) =
      fun ω ↦ ∑ i : Fin d, f i ω ^ 2 from funext fun ω ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_sq

/-! ### Section 3: $L^2(P)$ Integrability of Approximation and Truncation Errors -/

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {T : ℝ≥0} {D : Set (EuclideanSpace ℝ (Fin d))}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ξ : EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Lbs h₀ : ℝ}

/-- The approximation error `approxErr ... ℓ` lies in `L²(P)` for every `ℓ ≤ n`. -/
theorem approxErr_memLp_two (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    MemLp (approxErr B T D b σ g ξ V n θ ℓ) 2 P :=
  (hA.memLp_two_V hc (gridTime_le_T hℓ)).sub (thetaScheme_memLp_two hc hA hn hh hθ0 hθ1 hℓ)

/-- The squared norm `‖approxErr ... ℓ ω‖ ^ 2` is `P`-integrable for every `ℓ ≤ n`. -/
theorem integrable_sq_approxErr (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    Integrable (fun ω ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) P :=
  (approxErr_memLp_two hc hA hn hh hθ0 hθ1 hℓ).norm.integrable_sq

/-- Adaptedness of `approxErr ... ℓ` to `ℱ (gridTime T n ℓ)` for every `ℓ ≤ n`. -/
lemma approxErr_stronglyMeasurable (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    StronglyMeasurable[ℱ (gridTime T n ℓ)] (approxErr B T D b σ g ξ V n θ ℓ) :=
  (hA.isSol.isStronglyPredictable.stronglyAdapted (gridTime T n ℓ)).sub
    (thetaScheme_stronglyMeasurable hA hn hh hθ0 hθ1 ℓ hℓ)

section
variable (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (D : Set (EuclideanSpace ℝ (Fin d)))
  (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
  (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (ξ : EuclideanSpace ℝ (Fin d)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))

/-- Step-wise diffusion difference integrand on `(t_m, t_{m+1}]` for coordinate `(i, j)`. -/
@[expose] noncomputable def stepDiffIntegrand (n : ℕ) (θ : ℝ) (m : ℕ) (i : Fin d) (j : Fin r)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
    σ s (V s ω) i j - σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j
  else 0

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `stepDiffIntegrand`. -/
lemma stepDiffIntegrand_def (n : ℕ) (θ : ℝ) (m : ℕ) (i : Fin d) (j : Fin r)
    (s : ℝ≥0) (ω : Ω) :
    stepDiffIntegrand B T D b σ g ξ V n θ m i j s ω =
      if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
        σ s (V s ω) i j - σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j
      else 0 := rfl

omit [MeasurableSpace Ω] in
/-- `stepDiffIntegrand` vanishes on `[0, gridTime T n m]`. -/
lemma stepDiffIntegrand_vanish_le (n : ℕ) (θ : ℝ) (m : ℕ) (i : Fin d) (j : Fin r)
    {u : ℝ≥0} (hu : u ≤ gridTime T n m) (ω : Ω) :
    stepDiffIntegrand B T D b σ g ξ V n θ m i j u ω = 0 := by
  simp [stepDiffIntegrand, not_lt_of_ge hu]

omit [MeasurableSpace Ω] in
/-- `stepDiffIntegrand` vanishes strictly past `gridTime T n (m + 1)`. -/
lemma stepDiffIntegrand_vanish_gt (n : ℕ) (θ : ℝ) (m : ℕ) (i : Fin d) (j : Fin r)
    {u : ℝ≥0} (hu : gridTime T n (m + 1) < u) (ω : Ω) :
    stepDiffIntegrand B T D b σ g ξ V n θ m i j u ω = 0 := by
  simp [stepDiffIntegrand, not_le_of_gt hu]

end

/-- Uniform bound `|stepDiffIntegrand ... u ω| ≤ 2 * Lbs`. -/
lemma abs_stepDiffIntegrand_le (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n m : ℕ} (hm : m < n) (θ : ℝ) (i : Fin d) (j : Fin r) (u : ℝ≥0) (ω : Ω) :
    |stepDiffIntegrand B T D b σ g ξ V n θ m i j u ω| ≤ 2 * Lbs := by
  dsimp only [stepDiffIntegrand]; split_ifs with hu
  · have huT : u ≤ T := hu.2.trans (gridTime_le_T hm)
    have hmT : gridTime T n m ≤ T := (gridTime_mono T n (Nat.le_succ m)).trans (gridTime_le_T hm)
    have h1 := (abs_entry_le_frobNorm (σ u (V u ω)) i j).trans
      (hA.coeff_reg u huT u huT (V u ω) 0).2.2.2.2
    have h2 := (abs_entry_le_frobNorm (σ (gridTime T n m)
      (thetaScheme B T D b σ g ξ n θ m ω)) i j).trans (hA.coeff_reg _ hmT _ hmT _ 0).2.2.2.2
    exact (abs_sub _ _).trans (by linarith)
  · rw [abs_zero]; positivity [hA.hLbs_pos.le]

/-- `BrownianIntegrable` for the `rSigma` integrand on `(t_m, t_{m+1}]`. -/
private lemma brownianIntegrable_rSigma_integrand (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n m : ℕ} (hm : m < n) (i : Fin d) (j : Fin r) :
    BrownianIntegrable ℱ P (fun s ω ↦ if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
      σ s (V s ω) i j - σ (gridTime T n m) (V (gridTime T n m) ω) i j else 0) := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
  have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ m)
  have htm1_T : tm1 ≤ T := gridTime_le_T hm
  have htm_T : tm ≤ T := htm_le.trans htm1_T
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then tm else tm1
  have ha_sm : StronglyMeasurable[ℱ tm] (fun ω ↦ σ tm (V tm ω) i j) :=
    (@Measurable.comp Ω _ _ (ℱ tm) _ _ _ _ ((hA.sigma_meas i j).comp
      (measurable_const.prodMk measurable_id))
      (hA.isSol.isStronglyPredictable.stronglyAdapted tm).measurable).stronglyMeasurable
  have ha_lp : MemLp (fun ω ↦ σ tm (V tm ω) i j) 2 P :=
    MemLp.of_bound (ha_sm.mono (ℱ.le _)).aestronglyMeasurable Lbs (.of_forall fun ω ↦
      (abs_entry_le_frobNorm (σ tm (V tm ω)) i j).trans
        (hA.coeff_reg tm htm_T tm htm_T (V tm ω) 0).2.2.2.2)
  have hsimp_bi := brownianIntegrable_simpleHolding (P := P) (τ := τ) (n := 1)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; simpa [τ] using ha_sm) (fun _ _ ↦ ha_lp)
  have hdecomp :
      (fun s ω' ↦ if tm < s ∧ s ≤ tm1 then σ s (V s ω') i j - σ tm (V tm ω') i j else 0) =
      ((fun s ω' ↦ if s ≤ tm1 then clipTime T σ s (V s ω') i j else 0) -
        (fun s ω' ↦ if s ≤ tm then clipTime T σ s (V s ω') i j else 0)) -
        simpleHolding τ 1 (fun _ ω' ↦ σ tm (V tm ω') i j) := by
    ext s ω'
    simp only [Pi.sub_apply, simpleHolding_def, Finset.range_one, Finset.sum_singleton, τ,
      ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    by_cases hs1 : s ≤ tm1 <;> by_cases hs0 : tm < s
    · simp [hs0, hs1, not_le.mpr hs0, clipTime_of_le (hs1.trans htm1_T)]
    · simp [hs0, hs1, le_of_not_gt hs0]
    · simp [hs0, hs1]
    · simp [hs0, hs1, show ¬ s ≤ tm from fun h ↦ hs1 (h.trans htm_le)]
  rw [hdecomp]
  exact (((hA.brownianIntegrable_clipSigma i j).ite_le_const tm1).sub
    ((hA.brownianIntegrable_clipSigma i j).ite_le_const tm)).sub hsimp_bi

private lemma stepDiff_coeff_sm_lp (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {m : ℕ} (hm : m < n) (i : Fin d) (j : Fin r) :
    let tm := gridTime T n m
    let Z : Ω → ℝ := fun ω ↦ σ tm (V tm ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j
    StronglyMeasurable[ℱ tm] Z ∧ MemLp Z 2 P := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n m
  have htm_T : tm ≤ T := (gridTime_mono T n (Nat.le_succ m)).trans (gridTime_le_T hm)
  have h1 : Measurable[ℱ tm] (fun ω ↦ σ tm (V tm ω) i j) :=
    @Measurable.comp Ω _ _ (ℱ tm) _ _ _ _ ((hA.sigma_meas i j).comp
      (measurable_const.prodMk measurable_id))
      (hA.isSol.isStronglyPredictable.stronglyAdapted tm).measurable
  have h2 : Measurable[ℱ tm] (fun ω ↦ σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j) :=
    @Measurable.comp Ω _ _ (ℱ tm) _ _ _ _ ((hA.sigma_meas i j).comp
      (measurable_const.prodMk measurable_id))
      (thetaScheme_stronglyMeasurable hA hn hh hθ0 hθ1 m hm.le).measurable
  have hsm := (h1.sub h2).stronglyMeasurable
  refine ⟨hsm, MemLp.of_bound (hsm.mono (ℱ.le _)).aestronglyMeasurable (2 * Lbs)
    (.of_forall fun ω ↦ ?_)⟩
  change |σ tm (V tm ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j| ≤ 2 * Lbs
  have ha := (abs_entry_le_frobNorm (σ tm (V tm ω)) i j).trans
    (hA.coeff_reg tm htm_T tm htm_T (V tm ω) 0).2.2.2.2
  have hb := (abs_entry_le_frobNorm (σ tm (thetaScheme B T D b σ g ξ n θ m ω)) i j).trans
    (hA.coeff_reg tm htm_T tm htm_T _ 0).2.2.2.2
  exact (abs_sub _ _).trans (by linarith)

/-- `BrownianIntegrable` for `stepDiffIntegrand`. -/
lemma brownianIntegrable_stepDiffIntegrand (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {m : ℕ} (hm : m < n) (i : Fin d) (j : Fin r) :
    BrownianIntegrable ℱ P (stepDiffIntegrand B T D b σ g ξ V n θ m i j) := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then tm else tm1
  obtain ⟨hZ_sm, hZ_lp⟩ := stepDiff_coeff_sm_lp hA hn hh hθ0 hθ1 hm i j
  have hsimp_bi := brownianIntegrable_simpleHolding (P := P) (τ := τ) (n := 1)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hZ_sm) (fun _ _ ↦ hZ_lp)
  have heq : stepDiffIntegrand B T D b σ g ξ V n θ m i j =
      (fun s ω ↦ if tm < s ∧ s ≤ tm1 then σ s (V s ω) i j - σ tm (V tm ω) i j else 0) +
        simpleHolding τ 1 (fun _ ω ↦
          σ tm (V tm ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j) := by
    ext s ω
    simp only [stepDiffIntegrand, Pi.add_apply, simpleHolding_def, Finset.range_one,
      Finset.sum_singleton, τ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    by_cases hs : tm < s ∧ s ≤ tm1
    · rw [ite_eq_left hs, ite_eq_left hs, Set.indicator_of_mem hs]; ring
    · rw [ite_eq_right hs, ite_eq_right hs, Set.indicator_of_notMem hs, add_zero]
  rw [heq]; exact (brownianIntegrable_rSigma_integrand hA hm i j).add hsimp_bi

/-- The multi-channel Itô integral of `stepDiffIntegrand` at `t_{m+1}` equals
`(Rsigma ... m + rSigma ... m).ofLp i` almost surely. -/
lemma indepMultiIto_stepDiffIntegrand_ae (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {m : ℕ} (hm : m < n) (i : Fin d) :
    indepMultiIto hB (stepDiffIntegrand B T D b σ g ξ V n θ m i) (gridTime T n (m + 1)) =ᵐ[P]
      fun ω ↦ (Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω).ofLp i := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
  have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ m)
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then tm else tm1
  let Z : Fin r → Ω → ℝ := fun j ω ↦
    σ tm (V tm ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j
  have hcoord (j : Fin r) :
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (stepDiffIntegrand B T D b σ g ξ V n θ m i j) tm1 =ᵐ[P]
        fun ω ↦ Z j ω * (B j tm1 ω - B j tm ω) +
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ if tm < s ∧ s ≤ tm1 then
              σ s (V s ω') i j - σ tm (V tm ω') i j else 0) tm1 ω := by
    let hW := hB.coord_isFilteredPreBrownianReal j
    obtain ⟨hZ_sm, hZ_lp⟩ := stepDiff_coeff_sm_lp hA hn hh hθ0 hθ1 hm i j
    have hsimp_bi := brownianIntegrable_simpleHolding (P := P) (τ := τ) (n := 1)
      (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hZ_sm) (fun _ _ ↦ hZ_lp)
    have heq : stepDiffIntegrand B T D b σ g ξ V n θ m i j = simpleHolding τ 1 (fun _ ↦ Z j) +
        fun s ω' ↦ if tm < s ∧ s ≤ tm1 then σ s (V s ω') i j - σ tm (V tm ω') i j else 0 := by
      ext s ω
      simp only [stepDiffIntegrand, Pi.add_apply, simpleHolding_def, Finset.range_one,
        Finset.sum_singleton, τ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Z]
      by_cases hs : tm < s ∧ s ≤ tm1
      · rw [ite_eq_left hs, ite_eq_left hs, Set.indicator_of_mem hs]; ring
      · rw [ite_eq_right hs, ite_eq_right hs, Set.indicator_of_notMem hs, zero_add]
    rw [heq]
    filter_upwards [(hW.itoIntegral_add_indist (hc j) hsimp_bi
        (brownianIntegrable_rSigma_integrand hA hm i j)).ae_eq_eval tm1,
      (hW.itoIntegral_simpleHolding_indist (hc j) (τ := τ) (n := 1) (a := fun _ ↦ Z j)
        (fun _ _ _ _ hab ↦ by
          dsimp only [τ]; split_ifs <;> first | exact le_rfl | exact htm_le | (exfalso; omega))
        (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hZ_sm)
        (fun _ _ ↦ hZ_lp)).ae_eq_eval tm1] with ω hadd hsg
    simp only [Pi.add_apply] at hadd
    rw [hadd, hsg]
    simp only [simpleGains_def, Finset.range_one, Finset.sum_singleton, τ, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, min_self, min_eq_left htm_le]
    dsimp only [hW, tm, tm1]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  simp only [indepMultiIto_apply, PiLp.add_apply, Rsigma_def, rSigma_def, Matrix.mulVec, dotProduct,
    brownianIncr_ofLp, Matrix.sub_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hω j

private lemma measurable_uncurry_sol (hA : Assump2 hB T D b σ g ξ V Lbs h₀) :
    Measurable (Function.uncurry V) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact hA.isSol.isStronglyPredictable.measurable.mono ℱ.predictable_le_prod le_rfl

private lemma measurable_sol_at (hA : Assump2 hB T D b σ g ξ V Lbs h₀) (t : ℝ≥0) :
    Measurable (V t) :=
  ((hA.isSol.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable

private lemma integrableOn_Ioc_bound {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {a b : ℝ≥0} {f : ℝ≥0 → E} (hf : Measurable f) {M : ℝ}
    (hbdd : ∀ s ∈ Set.Ioc a b, ‖f s‖ ≤ M) :
    IntegrableOn f (Set.Ioc a b) nnvolume :=
  IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioc).mono hbdd)

private lemma exists_bound_Icc_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} (hf : Continuous f) (T : ℝ≥0) : ∃ M ≥ 0, ∀ s ≤ T, ‖f s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun s hs ↦ (hM s ⟨zero_le, hs⟩).trans (le_max_left M 0)⟩

private lemma ae_prod_Ioc_of_forall {a b : ℝ≥0}
    (Q : ℝ≥0 → Ω → Prop) (hQ : ∀ s ∈ Set.Ioc a b, ∀ ω, Q s ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Set.Ioc a b)).prod P), Q p.1 p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
    fun p hp ↦ hQ p.1 hp p.2

private lemma setIntegral_Ioc_indicator_sq (a b t : ℝ≥0) (hbt : b ≤ t) (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (if a < s ∧ s ≤ b then f s else 0) ^ 2 ∂nnvolume =
      ∫ s in Set.Ioc a b, (f s) ^ 2 ∂nnvolume := by
  have hEq : Set.EqOn (fun s ↦ (if a < s ∧ s ≤ b then f s else 0) ^ 2)
      ((Set.Ioc a b).indicator fun s ↦ (f s) ^ 2) (Set.Ioc (0 : ℝ≥0) t) := fun s _ ↦ by
    dsimp only; split_ifs with h
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, sq, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc zero_le hbt)]

private lemma memLp_rSigma (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n ℓ : ℕ} (hℓ : ℓ < n) :
    MemLp (rSigma hB T σ V n ℓ) 2 P :=
  memLp_two_toLp_of_coord fun i ↦
    hB.memLp_indepMultiIto hc (fun j ↦ brownianIntegrable_rSigma_integrand hA hℓ i j)
      (gridTime T n (ℓ + 1))

private lemma sq_reg_sub_le (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖b s x - b t y‖ ^ 2 ≤ 2 * Lbs ^ 2 * (‖x - y‖ ^ 2 + |(s : ℝ) - (t : ℝ)|) ∧
    frobNorm (σ s x - σ t y) ^ 2 ≤ 2 * Lbs ^ 2 * (‖x - y‖ ^ 2 + |(s : ℝ) - (t : ℝ)|) := by
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  have hb_tri : ‖b s x - b t y‖ ≤ Lbs * ‖x - y‖ + Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)| := by
    calc ‖b s x - b t y‖ = ‖(b s x - b s y) + (b s y - b t y)‖ := by abel_nf
      _ ≤ ‖b s x - b s y‖ + ‖b s y - b t y‖ := norm_add_le _ _
      _ ≤ Lbs * ‖x - y‖ + Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)| :=
          add_le_add (hA.coeff_reg s hs s hs x y).2.1 (hA.coeff_reg t ht s hs y y).1
  have hσ_tri :
      frobNorm (σ s x - σ t y) ≤ Lbs * ‖x - y‖ + Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)| := by
    calc frobNorm (σ s x - σ t y) = frobNorm ((σ s x - σ s y) + (σ s y - σ t y)) := by
          congr 1; ext i j; simp [sub_eq_add_neg, add_assoc]
      _ ≤ frobNorm (σ s x - σ s y) + frobNorm (σ s y - σ t y) := frobNorm_add_le _ _
      _ ≤ Lbs * ‖x - y‖ + Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)| :=
          add_le_add (hA.coeff_reg s hs s hs x y).2.2.2.1 (hA.coeff_reg t ht s hs y y).2.2.1
  have hquad (u : ℝ) (hu0 : 0 ≤ u)
      (hu : u ≤ Lbs * ‖x - y‖ + Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)|) :
      u ^ 2 ≤ 2 * Lbs ^ 2 * (‖x - y‖ ^ 2 + |(s : ℝ) - (t : ℝ)|) := by
    have h2 : (Lbs * ‖x - y‖ + Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)|) ^ 2 ≤
        2 * Lbs ^ 2 * (‖x - y‖ ^ 2 + Real.sqrt |(s : ℝ) - (t : ℝ)| ^ 2) := by
      nlinarith [sq_nonneg (Lbs * ‖x - y‖ - Lbs * Real.sqrt |(s : ℝ) - (t : ℝ)|)]
    rw [Real.sq_sqrt (abs_nonneg _)] at h2
    exact (pow_le_pow_left₀ hu0 hu 2).trans h2
  exact ⟨hquad _ (norm_nonneg _) hb_tri, hquad _ (frobNorm_nonneg _) hσ_tri⟩

private lemma integral_Ioc_V_sub_sq_le (hA : Assump2 hB T D b σ g ξ V Lbs h₀) (n ℓ : ℕ) {B_V : ℝ}
    (hVdiff : ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      Integrable (fun ω ↦ ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2) P ∧
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ B_V) :
    Integrable (fun p : ℝ≥0 × Ω ↦
        ‖V p.1 p.2 - V (gridTime T n ℓ) p.2‖ ^ 2 + |(p.1 : ℝ) - (gridTime T n ℓ : ℝ)|)
      ((nnvolume.restrict (Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)))).prod P) ∧
    ∫ p : ℝ≥0 × Ω,
        (‖V p.1 p.2 - V (gridTime T n ℓ) p.2‖ ^ 2 + |(p.1 : ℝ) - (gridTime T n ℓ : ℝ)|)
      ∂((nnvolume.restrict (Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)))).prod P) ≤
      (B_V + gridStep T n) * gridStep T n := by
  have := hB.isProbabilityMeasure
  set tℓ := gridTime T n ℓ; set tℓ1 := gridTime T n (ℓ + 1)
  set μ := nnvolume.restrict (Set.Ioc tℓ tℓ1)
  have htℓ_le : tℓ ≤ tℓ1 := gridTime_mono T n (Nat.le_succ ℓ)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hμ_real : μ.real Set.univ = gridStep T n := by
    rw [Measure.real, Measure.restrict_apply_univ, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub htℓ_le, gridTime_succ_sub]
  let F : ℝ≥0 × Ω → ℝ := fun p ↦ ‖V p.1 p.2 - V tℓ p.2‖ ^ 2 + |(p.1 : ℝ) - (tℓ : ℝ)|
  have hm : Measurable F :=
    ((((measurable_uncurry_sol hA).comp (measurable_fst.prodMk measurable_snd)).sub
      ((measurable_sol_at hA tℓ).comp measurable_snd)).norm.pow_const 2).add
      (continuous_abs.measurable.comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).sub measurable_const))
  have hF_nn : ∀ p : ℝ≥0 × Ω, 0 ≤ F p := fun p ↦ by positivity
  have hslice_int (s : ℝ≥0) (hs : s ∈ Set.Ioc tℓ tℓ1) :
      Integrable (fun ω ↦ F (s, ω)) P ∧ ∫ ω, F (s, ω) ∂P ≤ B_V + gridStep T n := by
    obtain ⟨hs_int, hs_le⟩ := hVdiff s ⟨hs.1.le, hs.2⟩
    have hc_int : Integrable (fun _ : Ω ↦ |(s : ℝ) - (tℓ : ℝ)|) P := integrable_const _
    have hdt : |(s : ℝ) - (tℓ : ℝ)| ≤ gridStep T n := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
      linarith [(NNReal.coe_le_coe.mpr hs.2), gridTime_succ_sub T n ℓ]
    refine ⟨hs_int.add hc_int, ?_⟩
    rw [integral_add hs_int hc_int, integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have hF_int : Integrable F (μ.prod P) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
    have hle : ∀ s ∈ Set.Ioc tℓ tℓ1, ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P ≤
        ENNReal.ofReal (B_V + gridStep T n) := fun s hs ↦ by
      have hae : (fun ω ↦ ‖F (s, ω)‖ₑ) = fun ω ↦ ENNReal.ofReal (F (s, ω)) :=
        funext fun ω ↦ Real.eNorm_eq_ofReal (hF_nn (s, ω))
      rw [hae, ← ofReal_integral_eq_lintegral_ofReal (hslice_int s hs).1
        (.of_forall fun ω ↦ hF_nn (s, ω))]
      exact ENNReal.ofReal_le_ofReal (hslice_int s hs).2
    calc ∫⁻ s, ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P ∂μ
        ≤ ∫⁻ _s, ENNReal.ofReal (B_V + gridStep T n) ∂μ := setLIntegral_mono' measurableSet_Ioc hle
      _ = ENNReal.ofReal (B_V + gridStep T n) * μ Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨hF_int, ?_⟩
  rw [integral_prod F hF_int]
  have hae_le : (fun s ↦ ∫ ω, F (s, ω) ∂P) ≤ᵐ[μ] fun _ ↦ B_V + gridStep T n :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hslice_int s hs).2
  exact (integral_mono_ae hF_int.integral_prod_left (integrable_const _) hae_le).trans_eq
    (by rw [integral_const, smul_eq_mul, hμ_real, mul_comm])

private lemma rb_memLp_and_sq_le (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n ℓ : ℕ} (hℓ : ℓ < n)
    {B_V : ℝ} (hVdiff : ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      Integrable (fun ω ↦ ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2) P ∧
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ B_V) :
    MemLp (rb T b V n ℓ) 2 P ∧
    ∫ ω, ‖rb T b V n ℓ ω‖ ^ 2 ∂P ≤ 2 * Lbs ^ 2 * (B_V + gridStep T n) * (gridStep T n) ^ 2 := by
  have := hB.isProbabilityMeasure
  set tℓ := gridTime T n ℓ; set tℓ1 := gridTime T n (ℓ + 1)
  have htℓ_le : tℓ ≤ tℓ1 := gridTime_mono T n (Nat.le_succ ℓ)
  have htℓ1_T : tℓ1 ≤ T := gridTime_le_T hℓ
  have htℓ_T : tℓ ≤ T := htℓ_le.trans htℓ1_T
  have hV_m := measurable_uncurry_sol hA
  have hF_m : Measurable (fun p : ℝ≥0 × Ω ↦ b p.1 (V p.1 p.2) - b tℓ (V tℓ p.2)) :=
    (hA.b_meas.comp (measurable_fst.prodMk hV_m)).sub
      (hA.b_meas.comp ((measurable_const (a := tℓ)).prodMk
        ((measurable_sol_at hA tℓ).comp measurable_snd)))
  have hrb_eq : rb T b V n ℓ = fun ω ↦
      ∫ s, (fun p : ℝ≥0 × Ω ↦ b p.1 (V p.1 p.2) - b tℓ (V tℓ p.2)) (s, ω)
        ∂(nnvolume.restrict (Set.Ioc tℓ tℓ1)) := rfl
  have hasm : AEStronglyMeasurable (rb T b V n ℓ) P := by
    rw [hrb_eq]
    exact (StronglyMeasurable.integral_prod_left' hF_m.stronglyMeasurable).aestronglyMeasurable
  obtain ⟨hF_int, hF_le⟩ := integral_Ioc_V_sub_sq_le hA n ℓ hVdiff
  have hint_rhs : Integrable (fun ω ↦ gridStep T n * (2 * Lbs ^ 2 *
      ∫ s in Set.Ioc tℓ tℓ1, (‖V s ω - V tℓ ω‖ ^ 2 + |(s : ℝ) - (tℓ : ℝ)|) ∂nnvolume)) P :=
    (hF_int.integral_prod_right.const_mul (2 * Lbs ^ 2)).const_mul (gridStep T n)
  have hpt_ae : (fun ω ↦ ‖rb T b V n ℓ ω‖ ^ 2) ≤ᵐ[P] fun ω ↦ gridStep T n * (2 * Lbs ^ 2 *
      ∫ s in Set.Ioc tℓ tℓ1, (‖V s ω - V tℓ ω‖ ^ 2 + |(s : ℝ) - (tℓ : ℝ)|) ∂nnvolume) := by
    filter_upwards [hA.isSol.ae_continuous] with ω hcont
    obtain ⟨Mω, hMω_nn, hMω⟩ := exists_bound_Icc_of_continuous hcont T
    set Bω : ℝ := 2 * (‖b 0 0‖ + Lbs * Real.sqrt (T : ℝ) + Lbs * Mω)
    have hbdd : ∀ s ∈ Set.Ioc tℓ tℓ1, ‖b s (V s ω) - b tℓ (V tℓ ω)‖ ≤ Bω := fun s hs ↦ by
      have hsT := hs.2.trans htℓ1_T
      have h1 := hA.b_linear_growth hsT (V s ω); have h2 := hA.b_linear_growth htℓ_T (V tℓ ω)
      have h3 := hMω s hsT; have h4 := hMω tℓ htℓ_T; have hLbs := hA.hLbs_pos.le
      dsimp only [Bω]; nlinarith [norm_sub_le (b s (V s ω)) (b tℓ (V tℓ ω))]
    have hF_mω : Measurable (fun s : ℝ≥0 ↦ b s (V s ω) - b tℓ (V tℓ ω)) :=
      hF_m.comp (measurable_id.prodMk measurable_const)
    have hF_on := integrableOn_Ioc_bound hF_mω hbdd
    have hF2_on := integrableOn_Ioc_bound (hF_mω.norm.pow_const 2) fun s hs ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbdd s hs) 2
    have hV_s_m : Measurable (fun s : ℝ≥0 ↦
        2 * Lbs ^ 2 * (‖V s ω - V tℓ ω‖ ^ 2 + |(s : ℝ) - (tℓ : ℝ)|)) :=
      (((hV_m.comp (measurable_id.prodMk measurable_const)).sub
        measurable_const).norm.pow_const 2 |>.add
        (continuous_abs.measurable.comp
          (NNReal.continuous_coe.measurable.sub measurable_const))).const_mul _
    have hV2_on := integrableOn_Ioc_bound hV_s_m
        (M := 2 * Lbs ^ 2 * ((2 * Mω) ^ 2 + (T : ℝ))) fun s hs ↦ by
      have hsT := hs.2.trans htℓ1_T
      have h1 : ‖V s ω - V tℓ ω‖ ≤ 2 * Mω :=
        (norm_sub_le _ _).trans (by linarith [hMω s hsT, hMω tℓ htℓ_T])
      have hdt : |(s : ℝ) - (tℓ : ℝ)| ≤ (T : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
        linarith [(show (s : ℝ) ≤ (T : ℝ) from hsT), (show (0 : ℝ) ≤ (tℓ : ℝ) from tℓ.coe_nonneg)]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) hdt)
        (by positivity)
    have hcs := norm_setIntegral_Ioc_sq_le htℓ_le hF_on hF2_on
    rw [gridTime_succ_sub] at hcs
    have hint_mono : ∫ s in Set.Ioc tℓ tℓ1, ‖b s (V s ω) - b tℓ (V tℓ ω)‖ ^ 2 ∂nnvolume ≤
        2 * Lbs ^ 2 * ∫ s in Set.Ioc tℓ tℓ1,
          (‖V s ω - V tℓ ω‖ ^ 2 + |(s : ℝ) - (tℓ : ℝ)|) ∂nnvolume := by
      rw [← integral_const_mul]
      exact integral_mono_ae hF2_on hV2_on ((ae_restrict_mem measurableSet_Ioc).mono
        fun s hs ↦ (sq_reg_sub_le hA (hs.2.trans htℓ1_T) htℓ_T (V s ω) (V tℓ ω)).1)
    exact hcs.trans (mul_le_mul_of_nonneg_left hint_mono (gridStep_nonneg T n))
  have hrb_int_sq : Integrable (fun ω ↦ ‖rb T b V n ℓ ω‖ ^ 2) P :=
    hint_rhs.mono' (hasm.norm.pow 2)
      (hpt_ae.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq_norm hasm).mpr hrb_int_sq, ?_⟩
  refine (integral_mono_ae hrb_int_sq hint_rhs hpt_ae).trans ?_
  rw [integral_const_mul, integral_const_mul, ← integral_prod_symm _ hF_int]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_le (by positivity))
    (gridStep_nonneg T n)).trans_eq (by ring)

private lemma memLp_rb (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n ℓ : ℕ} (hℓ : ℓ < n) :
    MemLp (rb T b V n ℓ) 2 P := by
  obtain ⟨M, _, hM⟩ := hA.exists_sq_norm_bound_V hc
  set tℓ := gridTime T n ℓ
  have htℓ_T : tℓ ≤ T := (gridTime_mono T n (Nat.le_succ ℓ)).trans (gridTime_le_T hℓ)
  refine (rb_memLp_and_sq_le hA hℓ (B_V := 4 * M) fun s hs ↦ ?_).1
  have hsT : s ≤ T := hs.2.trans (gridTime_le_T hℓ)
  have hint : Integrable (fun ω ↦ ‖V s ω - V tℓ ω‖ ^ 2) P :=
    ((hM s hsT).1.sub (hM tℓ htℓ_T).1).norm.integrable_sq
  refine ⟨hint, (integral_mono hint (((hM s hsT).1.norm.integrable_sq.add
    (hM tℓ htℓ_T).1.norm.integrable_sq).const_mul 2) fun ω ↦ ?_).trans ?_⟩
  · change ‖V s ω - V tℓ ω‖ ^ 2 ≤ 2 * (‖V s ω‖ ^ 2 + ‖V tℓ ω‖ ^ 2)
    have h1 := pow_le_pow_left₀ (norm_nonneg (V s ω - V tℓ ω)) (norm_sub_le (V s ω) (V tℓ ω)) 2
    nlinarith [sq_nonneg (‖V s ω‖ - ‖V tℓ ω‖)]
  · rw [integral_const_mul,
      show (fun a ↦ ((fun x ↦ ‖V s x‖ ^ 2) + fun x ↦ ‖V tℓ x‖ ^ 2) a) =
        fun a ↦ ‖V s a‖ ^ 2 + ‖V tℓ a‖ ^ 2 from rfl,
      integral_add (hM s hsT).1.norm.integrable_sq (hM tℓ htℓ_T).1.norm.integrable_sq]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hM s hsT).2 (hM tℓ htℓ_T).2)
      zero_le_two).trans_eq (by ring)

private lemma memLp_rg_of_integrable_sq (hA : Assump2 hB T D b σ g ξ V Lbs h₀) (n : ℕ) (θ : ℝ)
    (ℓ : ℕ) (hint : Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P) :
    MemLp (rg T g V n θ ℓ) 2 P := by
  have := hB.isProbabilityMeasure
  set tℓ := gridTime T n ℓ; set tℓ1 := gridTime T n (ℓ + 1)
  have hF_m : Measurable (fun p : ℝ≥0 × Ω ↦
      g p.1 (V p.1 p.2) - θ • g tℓ (V tℓ p.2) - (1 - θ) • g tℓ1 (V tℓ1 p.2)) :=
    ((hA.g_meas.comp (measurable_fst.prodMk (measurable_uncurry_sol hA))).sub
      ((hA.g_meas.comp ((measurable_const (a := tℓ)).prodMk
        ((measurable_sol_at hA tℓ).comp measurable_snd))).const_smul θ)).sub
      ((hA.g_meas.comp ((measurable_const (a := tℓ1)).prodMk
        ((measurable_sol_at hA tℓ1).comp measurable_snd))).const_smul (1 - θ))
  have hrg_eq : rg T g V n θ ℓ = fun ω ↦ ∫ s, (fun p : ℝ≥0 × Ω ↦
      g p.1 (V p.1 p.2) - θ • g tℓ (V tℓ p.2) - (1 - θ) • g tℓ1 (V tℓ1 p.2)) (s, ω)
      ∂(nnvolume.restrict (Set.Ioc tℓ tℓ1)) := by ext ω; rw [rg_def]
  have hasm : AEStronglyMeasurable (rg T g V n θ ℓ) P := by
    rw [hrg_eq]
    exact (StronglyMeasurable.integral_prod_left' (μ := nnvolume.restrict (Set.Ioc tℓ tℓ1))
      hF_m.stronglyMeasurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hasm).mpr hint

private lemma Rg_zero_ae (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) (n : ℕ) (θ : ℝ) :
    Rg B T D b σ g ξ V n θ 0 =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  filter_upwards [hA.isSol.zero_ae_eq hc] with ω h0
  simp [Rg_def, gridTime_zero, thetaScheme_zero, h0]

/-! ### Section 4: $L^2(P)$ Moment Bounds, Martingale Orthogonality, and Pointwise Error Bound -/

private lemma Rsigma_memLp_and_sq_le (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ < n) :
    MemLp (Rsigma B T D b σ g ξ V n θ ℓ) 2 P ∧
    ∫ ω, ‖Rsigma B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P ≤
      Lbs ^ 2 * gridStep T n * ∫ ω, ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n ℓ; set tm1 := gridTime T n (ℓ + 1)
  have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ ℓ)
  have htm_T : tm ≤ T := htm_le.trans (gridTime_le_T hℓ)
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then tm else tm1
  let Z : Fin d → Fin r → Ω → ℝ := fun i j ω ↦
    σ tm (V tm ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ ℓ ω) i j
  let K : Fin d → Fin r → ℝ≥0 → Ω → ℝ := fun i j ↦ simpleHolding τ 1 (fun _ ↦ Z i j)
  have hK_bi (i : Fin d) (j : Fin r) : BrownianIntegrable ℱ P (K i j) := by
    obtain ⟨hsm, hlp⟩ := stepDiff_coeff_sm_lp hA hn hh hθ0 hθ1 hℓ i j
    exact brownianIntegrable_simpleHolding
      (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hsm) (fun _ _ ↦ hlp)
  have hR_eq (i : Fin d) :
      (fun ω ↦ (Rsigma B T D b σ g ξ V n θ ℓ ω).ofLp i) =ᵐ[P] indepMultiIto hB (K i) tm1 := by
    have hch (j : Fin r) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (K i j) tm1 =ᵐ[P]
          fun ω ↦ Z i j ω * (B j tm1 ω - B j tm ω) := by
      let hW := hB.coord_isFilteredPreBrownianReal j
      obtain ⟨hsm, hlp⟩ := stepDiff_coeff_sm_lp hA hn hh hθ0 hθ1 hℓ i j
      filter_upwards [(hW.itoIntegral_simpleHolding_indist (hc j) (τ := τ) (n := 1)
        (a := fun _ ↦ Z i j) (fun _ _ _ _ hab ↦ by
          dsimp only [τ]; split_ifs <;> first | exact le_rfl | exact htm_le | (exfalso; omega))
        (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hsm)
        (fun _ _ ↦ hlp)).ae_eq_eval tm1] with ω hsg
      rw [hsg]; simp [simpleGains_def, τ, min_eq_left htm_le, tm, tm1]
    filter_upwards [ae_all_iff.mpr hch] with ω hω
    simp only [indepMultiIto_apply, Rsigma_def, Matrix.mulVec, dotProduct, brownianIncr_ofLp,
      Matrix.sub_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (hω j).symm
  have hR_lp : MemLp (Rsigma B T D b σ g ξ V n θ ℓ) 2 P :=
    memLp_two_toLp_of_coord fun i ↦
      (hB.memLp_indepMultiIto hc (hK_bi i) tm1).ae_eq (hR_eq i).symm
  refine ⟨hR_lp, ?_⟩
  have hito_eq (i : Fin d) (j : Fin r) (ω : Ω) :
      itoQuadVar (K i j) tm1 ω = gridStep T n * (Z i j ω) ^ 2 := by
    rw [itoQuadVar_apply]
    have hK_if : (fun s ↦ (K i j s ω) ^ 2) =
        fun s ↦ (if tm < s ∧ s ≤ tm1 then Z i j ω else 0) ^ 2 := by
      ext s; simp only [K, simpleHolding_def, Finset.range_one, Finset.sum_singleton, τ, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Set.indicator_apply, Set.mem_Ioc]
    rw [hK_if, setIntegral_Ioc_indicator_sq tm tm1 tm1 le_rfl, setIntegral_const, Measure.real,
      nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub htm_le, gridTime_succ_sub, smul_eq_mul]
  have hint_z (i : Fin d) (j : Fin r) :=
    (stepDiff_coeff_sm_lp hA hn hh hθ0 hθ1 hℓ i j).2.integrable_sq.const_mul (gridStep T n)
  have hnorm_eq : ∫ ω, ‖Rsigma B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P =
      ∫ ω, ∑ i : Fin d, ∑ j : Fin r, gridStep T n * (Z i j ω) ^ 2 ∂P := by
    have h1 : (fun ω ↦ ‖Rsigma B T D b σ g ξ V n θ ℓ ω‖ ^ 2) =
        fun ω ↦ ∑ i : Fin d, (Rsigma B T D b σ g ξ V n θ ℓ ω).ofLp i ^ 2 :=
      funext fun ω ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [h1, integral_finsetSum _ fun i _ ↦
      ((hB.memLp_indepMultiIto hc (hK_bi i) tm1).ae_eq (hR_eq i).symm).integrable_sq,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_z i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq_eq : (fun ω ↦ (Rsigma B T D b σ g ξ V n θ ℓ ω).ofLp i ^ 2) =ᵐ[P]
        fun ω ↦ indepMultiIto hB (K i) tm1 ω ^ 2 :=
      (hR_eq i).mono fun ω hω ↦ by simp only; dsimp only at hω; rw [hω]
    rw [integral_congr_ae hsq_eq, hB.integral_sq_indepMultiIto hc (hK_bi i) tm1]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp only [multiItoQuadVar_apply, hito_eq]; rfl)
  rw [hnorm_eq]
  refine (integral_mono
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_z i j)
    ((integrable_sq_approxErr hc hA hn hh hθ0 hθ1 hℓ.le).const_mul (Lbs ^ 2 * gridStep T n))
    fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
  have hsum_eq : ∑ i : Fin d, ∑ j : Fin r, gridStep T n * (Z i j ω) ^ 2 =
      gridStep T n * frobNorm (σ tm (V tm ω) - σ tm (thetaScheme B T D b σ g ξ n θ ℓ ω)) ^ 2 := by
    rw [frobNorm_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; rfl
  have hfrob : frobNorm (σ tm (V tm ω) - σ tm (thetaScheme B T D b σ g ξ n θ ℓ ω)) ^ 2 ≤
      Lbs ^ 2 * ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 :=
    (pow_le_pow_left₀ (frobNorm_nonneg _) ((hA.coeff_reg tm htm_T tm htm_T
      (V tm ω) (thetaScheme B T D b σ g ξ n θ ℓ ω)).2.2.2.1) 2).trans_eq (mul_pow _ _ _)
  rw [hsum_eq]; exact (mul_le_mul_of_nonneg_left hfrob (gridStep_nonneg T n)).trans_eq (by ring)

private lemma Rb_memLp_and_sq_le (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ < n) :
    MemLp (Rb B T D b σ g ξ V n θ ℓ) 2 P ∧
    ∫ ω, ‖Rb B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P ≤
      Lbs ^ 2 * (T : ℝ) * gridStep T n * ∫ ω, ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P := by
  set tℓ := gridTime T n ℓ
  have htℓ_T : tℓ ≤ T := (gridTime_mono T n (Nat.le_succ ℓ)).trans (gridTime_le_T hℓ)
  have hS_m := ((thetaScheme_stronglyMeasurable hA hn hh hθ0 hθ1 ℓ hℓ.le).mono (ℱ.le tℓ)).measurable
  have hasm : AEStronglyMeasurable (Rb B T D b σ g ξ V n θ ℓ) P :=
    ((((hA.b_meas.comp ((measurable_const (a := tℓ)).prodMk measurable_id)).comp
        (measurable_sol_at hA tℓ)).sub
      ((hA.b_meas.comp ((measurable_const (a := tℓ)).prodMk measurable_id)).comp hS_m)).const_smul
        (gridStep T n)).stronglyMeasurable.aestronglyMeasurable
  have hpt (ω : Ω) : ‖Rb B T D b σ g ξ V n θ ℓ ω‖ ≤
      Lbs * gridStep T n * ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ := by
    rw [Rb_def, norm_smul, Real.norm_of_nonneg (gridStep_nonneg T n), approxErr_def]
    have hlip := (hA.coeff_reg tℓ htℓ_T tℓ htℓ_T (V tℓ ω) (thetaScheme B T D b σ g ξ n θ ℓ ω)).2.1
    exact (mul_le_mul_of_nonneg_left hlip (gridStep_nonneg T n)).trans_eq (by ring)
  have hRb_lp : MemLp (Rb B T D b σ g ξ V n θ ℓ) 2 P :=
    ((approxErr_memLp_two hc hA hn hh hθ0 hθ1 hℓ.le).norm.const_mul
      (Lbs * gridStep T n)).mono hasm (.of_forall fun ω ↦ by
        have hnn : 0 ≤ Lbs * gridStep T n := mul_nonneg hA.hLbs_pos.le (gridStep_nonneg T n)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (norm_nonneg _))]; exact hpt ω)
  refine ⟨hRb_lp, (integral_mono hRb_lp.norm.integrable_sq
    ((integrable_sq_approxErr hc hA hn hh hθ0 hθ1 hℓ.le).const_mul
      (Lbs ^ 2 * (T : ℝ) * gridStep T n)) fun ω ↦ ?_).trans_eq (integral_const_mul _ _)⟩
  have hsq : ‖Rb B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ≤
      Lbs ^ 2 * (gridStep T n) ^ 2 * ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hpt ω) 2).trans_eq (by ring)
  have hdt_le : (gridStep T n) ^ 2 ≤ (T : ℝ) * gridStep T n := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (gridStep_le hn) (gridStep_nonneg T n)
  calc ‖Rb B T D b σ g ξ V n θ ℓ ω‖ ^ 2
      ≤ Lbs ^ 2 * (gridStep T n) ^ 2 * ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 := hsq
    _ ≤ Lbs ^ 2 * ((T : ℝ) * gridStep T n) * ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 := by gcongr
    _ = Lbs ^ 2 * (T : ℝ) * gridStep T n * ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 := by ring

private lemma memLp_Rg_of_hrg (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P) :
    ∀ ℓ ≤ n, MemLp (Rg B T D b σ g ξ V n θ ℓ) 2 P := by
  have := hB.isProbabilityMeasure
  intro ℓ hℓ
  induction ℓ with
  | zero => exact (memLp_const (0 : EuclideanSpace ℝ (Fin d))).ae_eq (Rg_zero_ae hc hA n θ).symm
  | succ m ih =>
    have hm : m < n := hℓ
    have h1θ_ne : (1 - θ) ≠ 0 := by linarith
    have heq : Rg B T D b σ g ξ V n θ (m + 1) =ᵐ[P]
        (1 - θ)⁻¹ • (approxErr B T D b σ g ξ V n θ (m + 1) -
          approxErr B T D b σ g ξ V n θ m - Rsigma B T D b σ g ξ V n θ m -
          Rb B T D b σ g ξ V n θ m - θ • Rg B T D b σ g ξ V n θ m -
          rSigma hB T σ V n m - rb T b V n m - rg T g V n θ m) := by
      filter_upwards [approxErr_succ_ae hc hA hn hh hθ0 hθ1 hm] with ω hω
      simp only [Pi.smul_apply, Pi.sub_apply]
      have hsub : (1 - θ) • Rg B T D b σ g ξ V n θ (m + 1) ω =
          approxErr B T D b σ g ξ V n θ (m + 1) ω - approxErr B T D b σ g ξ V n θ m ω -
            Rsigma B T D b σ g ξ V n θ m ω - Rb B T D b σ g ξ V n θ m ω -
            θ • Rg B T D b σ g ξ V n θ m ω - rSigma hB T σ V n m ω -
            rb T b V n m ω - rg T g V n θ m ω := by rw [hω]; abel
      rw [← hsub, inv_smul_smul₀ h1θ_ne]
    exact MemLp.ae_eq heq.symm (((((((((approxErr_memLp_two hc hA hn hh hθ0 hθ1 hℓ).sub
      (approxErr_memLp_two hc hA hn hh hθ0 hθ1 hm.le)).sub
      (Rsigma_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).1).sub
      (Rb_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).1).sub
      ((ih hm.le).const_smul θ)).sub (memLp_rSigma hc hA hm)).sub (memLp_rb hc hA hm)).sub
      (memLp_rg_of_integrable_sq hA n θ m (hrg m hm))).const_smul _)

private lemma integral_norm_rSigma_sq_le (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n ℓ : ℕ} (hℓ : ℓ < n) {C : ℝ}
    (hVdiff : ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    ∫ ω, ‖rSigma hB T σ V n ℓ ω‖ ^ 2 ∂P ≤ 2 * Lbs ^ 2 * (1 + C) * (gridStep T n) ^ 2 := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n ℓ; set tm1 := gridTime T n (ℓ + 1)
  have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ ℓ)
  have htm1_T : tm1 ≤ T := gridTime_le_T hℓ
  have htm_T : tm ≤ T := htm_le.trans htm1_T
  let Kr : Fin d → Fin r → ℝ≥0 → Ω → ℝ := fun i j s ω ↦
    if tm < s ∧ s ≤ tm1 then σ s (V s ω) i j - σ tm (V tm ω) i j else 0
  obtain ⟨hF_int, hF_le⟩ := integral_Ioc_V_sub_sq_le hA n ℓ fun s hs ↦
    ⟨((hA.memLp_two_V hc (hs.2.trans htm1_T)).sub (hA.memLp_two_V hc htm_T)).norm.integrable_sq,
      hVdiff s hs⟩
  have hV_m := measurable_uncurry_sol hA
  have hfrob_sm : StronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ frobNorm (σ p.1 (V p.1 p.2) - σ tm (V tm p.2)) ^ 2) := by
    simp_rw [frobNorm_sq]
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (((hA.sigma_meas i j).comp (measurable_fst.prodMk hV_m)).sub
          ((hA.sigma_meas i j).comp ((measurable_const (a := tm)).prodMk
            ((measurable_sol_at hA tm).comp measurable_snd)))).pow_const 2 |>.stronglyMeasurable
  have hae_le : (fun p : ℝ≥0 × Ω ↦ frobNorm (σ p.1 (V p.1 p.2) - σ tm (V tm p.2)) ^ 2)
      ≤ᵐ[(nnvolume.restrict (Set.Ioc tm tm1)).prod P]
      fun p : ℝ≥0 × Ω ↦ 2 * Lbs ^ 2 * (‖V p.1 p.2 - V tm p.2‖ ^ 2 + |(p.1 : ℝ) - (tm : ℝ)|) :=
    ae_prod_Ioc_of_forall _ fun s hs ω ↦
      (sq_reg_sub_le hA (hs.2.trans htm1_T) htm_T (V s ω) (V tm ω)).2
  have hfrob_prod_int := (hF_int.const_mul (2 * Lbs ^ 2)).mono' hfrob_sm.aestronglyMeasurable
    (hae_le.mono fun p hp ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp)
  have hint_slice (i : Fin d) (j : Fin r) (ω : Ω) :
      IntegrableOn (fun s ↦ (σ s (V s ω) i j -
        σ tm (V tm ω) i j) ^ 2) (Set.Ioc tm tm1) nnvolume := by
    refine integrableOn_Ioc_bound ((((hA.sigma_meas i j).comp (measurable_id.prodMk
      (hV_m.comp (measurable_id.prodMk measurable_const)))).sub measurable_const).pow_const 2)
      (M := (2 * Lbs) ^ 2) fun s hs ↦ ?_
    have hsT := hs.2.trans htm1_T
    have h1 := (abs_entry_le_frobNorm (σ s (V s ω)) i j).trans
      (hA.coeff_reg s hsT s hsT (V s ω) 0).2.2.2.2
    have h2 := (abs_entry_le_frobNorm (σ tm (V tm ω)) i j).trans
      (hA.coeff_reg tm htm_T tm htm_T (V tm ω) 0).2.2.2.2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hnorm_eq : ∫ ω, ‖rSigma hB T σ V n ℓ ω‖ ^ 2 ∂P =
      ∫ p : ℝ≥0 × Ω, frobNorm (σ p.1 (V p.1 p.2) - σ tm (V tm p.2)) ^ 2
        ∂((nnvolume.restrict (Set.Ioc tm tm1)).prod P) := by
    have h1 : (fun ω ↦ ‖rSigma hB T σ V n ℓ ω‖ ^ 2) =
        fun ω ↦ ∑ i : Fin d, indepMultiIto hB (Kr i) tm1 ω ^ 2 := by
      ext ω; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs, rSigma_def]; rfl
    have hqv_int (i : Fin d) (j : Fin r) : Integrable (itoQuadVar (Kr i j) tm1) P :=
      (hB.integrable_multiItoQuadVar hc
        (fun j' ↦ brownianIntegrable_rSigma_integrand hA hℓ i j') tm1).mono'
        ((isStronglyPredictable_itoQuadVar
          (brownianIntegrable_rSigma_integrand hA hℓ i j).isStronglyPredictable).stronglyAdapted
            tm1 |>.mono (ℱ.le tm1)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (itoQuadVar_nonneg _ _ _), multiItoQuadVar_apply]
          exact Finset.single_le_sum (f := fun j' ↦ itoQuadVar (Kr i j') tm1 ω)
            (fun j' _ ↦ itoQuadVar_nonneg _ _ _) (Finset.mem_univ j))
    rw [h1, integral_finsetSum _ fun i _ ↦
      (hB.memLp_indepMultiIto hc
        (fun j ↦ brownianIntegrable_rSigma_integrand hA hℓ i j) tm1).integrable_sq,
      Finset.sum_congr rfl fun i _ ↦
        hB.integral_sq_indepMultiIto hc (fun j ↦ brownianIntegrable_rSigma_integrand hA hℓ i j) tm1]
    simp_rw [multiItoQuadVar_apply]
    change ∑ i : Fin d, ∫ ω, ∑ j : Fin r, itoQuadVar (Kr i j) tm1 ω ∂P = _
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hqv_int i j]
    have hsum_ω : (fun ω ↦ ∑ i : Fin d, ∑ j : Fin r, itoQuadVar (Kr i j) tm1 ω) =
        fun ω ↦ ∫ s in Set.Ioc tm tm1, frobNorm (σ s (V s ω) - σ tm (V tm ω)) ^ 2 ∂nnvolume := by
      ext ω
      have h1 : ∀ i : Fin d, ∑ j : Fin r, itoQuadVar (Kr i j) tm1 ω =
          ∫ s in Set.Ioc tm tm1, ∑ j : Fin r, (σ s (V s ω) i j - σ tm (V tm ω) i j) ^ 2
            ∂nnvolume := fun i ↦ by
        simp_rw [itoQuadVar_apply, Kr, setIntegral_Ioc_indicator_sq tm tm1 tm1 le_rfl]
        exact (integral_finsetSum Finset.univ fun j _ ↦ hint_slice i j ω).symm
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_slice i j ω]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [frobNorm_sq]
      rfl
    rw [hsum_ω]; exact (integral_prod_symm _ hfrob_prod_int).symm
  rw [hnorm_eq]
  refine (integral_mono_ae hfrob_prod_int (hF_int.const_mul _) hae_le).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hF_le (by positivity)).trans_eq (by ring)

private lemma integral_norm_rb_sq_le (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n ℓ : ℕ} (hℓ : ℓ < n) {C : ℝ}
    (hVdiff : ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    ∫ ω, ‖rb T b V n ℓ ω‖ ^ 2 ∂P ≤ 2 * Lbs ^ 2 * (1 + C) * (gridStep T n) ^ 3 := by
  have htℓ1_T : gridTime T n (ℓ + 1) ≤ T := gridTime_le_T hℓ
  have htℓ_T : gridTime T n ℓ ≤ T := (gridTime_mono T n (Nat.le_succ ℓ)).trans htℓ1_T
  refine (rb_memLp_and_sq_le hA hℓ (B_V := C * gridStep T n) fun s hs ↦
    ⟨((hA.memLp_two_V hc (hs.2.trans htℓ1_T)).sub (hA.memLp_two_V hc htℓ_T)).norm.integrable_sq,
      hVdiff s hs⟩).2.trans_eq (by ring)

private lemma integral_inner_approxErr_Rsigma_add_rSigma_eq_zero
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {m : ℕ} (hm : m < n) :
    ∫ ω, ⟪approxErr B T D b σ g ξ V n θ m ω,
      Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ ∂P = 0 := by
  have := hB.isProbabilityMeasure
  set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
  have he_sm (i : Fin d) :
      StronglyMeasurable[ℱ tm] (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
      (approxErr_stronglyMeasurable hA hn hh hθ0 hθ1 hm.le)
  have he_lp (i : Fin d) : MemLp (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i) 2 P :=
    (approxErr_memLp_two hc hA hn hh hθ0 hθ1 hm.le).norm.mono
      ((he_sm i).mono (ℱ.le tm)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
        exact PiLp.norm_apply_le (approxErr B T D b σ g ξ V n θ m ω) i)
  have hterm (i : Fin d) (j : Fin r) :
      ∫ ω, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (stepDiffIntegrand B T D b σ g ξ V n θ m i j) tm1 ω ∂P = 0 :=
    integral_mul_itoIntegral_eq_zero (hB.coord_isFilteredPreBrownianReal j) (hc j)
      (gridTime_mono T n (Nat.le_succ m)) (he_sm i) (he_lp i)
      (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hm i j)
      fun u ω hu ↦ stepDiffIntegrand_vanish_le _ _ _ _ _ _ _ _ _ _ _ _ _ hu ω
  have hint_coord (i : Fin d) : Integrable (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
      (Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω).ofLp i) P :=
    (he_lp i).integrable_mul
      ((hB.memLp_indepMultiIto hc
        (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hm i) tm1).ae_eq
        (indepMultiIto_stepDiffIntegrand_ae hc hA hn hh hθ0 hθ1 hm i))
  have hinner_eq : (fun ω ↦ ⟪approxErr B T D b σ g ξ V n θ m ω,
      Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
        (Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω).ofLp i := by
    ext ω; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner_eq, integral_finsetSum _ fun i _ ↦ hint_coord i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hint_j (j : Fin r) : Integrable (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (stepDiffIntegrand B T D b σ g ξ V n θ m i j) tm1 ω) P :=
    (he_lp i).integrable_mul ((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j)
      (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hm i j) tm1)
  have hae_i : (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
      (Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω).ofLp i) =ᵐ[P]
      fun ω ↦ ∑ j : Fin r, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (stepDiffIntegrand B T D b σ g ξ V n θ m i j) tm1 ω := by
    filter_upwards [indepMultiIto_stepDiffIntegrand_ae hc hA hn hh hθ0 hθ1 hm i] with ω hω
    rw [← hω, indepMultiIto_apply, Finset.mul_sum]
  rw [integral_congr_ae hae_i, integral_finsetSum _ fun j _ ↦ hint_j j]
  exact Finset.sum_eq_zero fun j _ ↦ hterm i j

private lemma norm_sum5_sq_le {E : Type*} [NormedAddCommGroup E] (v₁ v₂ v₃ v₄ v₅ : E) :
    ‖v₁ + v₂ + v₃ + v₄ + v₅‖ ^ 2 ≤ 5 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2 + ‖v₄‖ ^ 2 + ‖v₅‖ ^ 2) := by
  have htri : ‖v₁ + v₂ + v₃ + v₄ + v₅‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ := by
    linarith [norm_add_le (v₁ + v₂ + v₃ + v₄) v₅, norm_add_le (v₁ + v₂ + v₃) v₄,
      norm_add_le (v₁ + v₂) v₃, norm_add_le v₁ v₂]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖), sq_nonneg (‖v₁‖ - ‖v₃‖), sq_nonneg (‖v₁‖ - ‖v₄‖),
    sq_nonneg (‖v₁‖ - ‖v₅‖), sq_nonneg (‖v₂‖ - ‖v₃‖), sq_nonneg (‖v₂‖ - ‖v₄‖),
    sq_nonneg (‖v₂‖ - ‖v₅‖), sq_nonneg (‖v₃‖ - ‖v₄‖), sq_nonneg (‖v₃‖ - ‖v₅‖),
    sq_nonneg (‖v₄‖ - ‖v₅‖)]

/-- Nonnegative step-wise deterministic remainder term in the energy recursion. -/
noncomputable def thetaStepNonnegRem (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Lbs θ₀ : ℝ) (n : ℕ) (θ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (2 * Lbs + 2) * gridStep T n * ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 +
    (5 * thetaYoungFactor θ₀ *
      (‖Rsigma B T D b σ g ξ V n θ m ω‖ ^ 2 + ‖Rb B T D b σ g ξ V n θ m ω‖ ^ 2 +
       ‖rSigma hB T σ V n m ω‖ ^ 2 + ‖rb T b V n m ω‖ ^ 2 + ‖rg T g V n θ m ω‖ ^ 2) +
     (gridStep T n)⁻¹ * (‖rb T b V n m ω‖ ^ 2 + ‖rg T g V n θ m ω‖ ^ 2))

lemma thetaStepNonnegRem_nonneg (hLbs : 0 ≤ Lbs) (θ₀ : ℝ) (hθ₀ : θ₀ < 1 / 2)
    (n : ℕ) (θ : ℝ) (m : ℕ) (ω : Ω) :
    0 ≤ thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω := by
  have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀)
  have hdt : 0 ≤ gridStep T n := gridStep_nonneg T n
  have hinv : 0 ≤ (gridStep T n)⁻¹ := inv_nonneg.mpr hdt
  unfold thetaStepNonnegRem; positivity

lemma integrable_thetaStepNonnegRem (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) (θ₀ : ℝ) {m : ℕ} (hm : m < n)
    (hrg : Integrable (fun ω ↦ ‖rg T g V n θ m ω‖ ^ 2) P) :
    Integrable (thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m) P := by
  have heq : thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m =
      (fun ω ↦ (2 * Lbs + 2) * gridStep T n * ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2) +
      ((fun ω ↦ 5 * thetaYoungFactor θ₀ *
        (‖Rsigma B T D b σ g ξ V n θ m ω‖ ^ 2 + (‖Rb B T D b σ g ξ V n θ m ω‖ ^ 2 +
         (‖rSigma hB T σ V n m ω‖ ^ 2 + (‖rb T b V n m ω‖ ^ 2 + ‖rg T g V n θ m ω‖ ^ 2))))) +
       fun ω ↦ (gridStep T n)⁻¹ * (‖rb T b V n m ω‖ ^ 2 + ‖rg T g V n θ m ω‖ ^ 2)) := by
    ext ω; simp only [thetaStepNonnegRem, Pi.add_apply]; ring
  rw [heq]
  have h1 := (integrable_sq_approxErr hc hA hn hh hθ0 hθ1 hm.le).const_mul ((2 * Lbs +
    2) * gridStep T n)
  have hrb := (memLp_rb hc hA hm).norm.integrable_sq
  have h2 := ((Rsigma_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).1.norm.integrable_sq.add
    ((Rb_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).1.norm.integrable_sq.add
      ((memLp_rSigma hc hA hm).norm.integrable_sq.add (hrb.add hrg)))).const_mul
    (5 * thetaYoungFactor θ₀)
  exact h1.add (h2.add ((hrb.add hrg).const_mul (gridStep T n)⁻¹))

private lemma thetaScheme_pathwise_step_ae (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {m : ℕ} (hm : m < n) :
    ∀ᵐ ω ∂P,
      ‖approxErr B T D b σ g ξ V n θ (m + 1) ω‖ ^ 2 +
        (1 - θ) ^ 2 * ‖Rg B T D b σ g ξ V n θ (m + 1) ω‖ ^ 2 ≤
      ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 +
        (1 - θ) ^ 2 * ‖Rg B T D b σ g ξ V n θ m ω‖ ^ 2 +
        2 * ⟪approxErr B T D b σ g ξ V n θ m ω,
          Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ +
        thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω := by
  have hθ1 : θ < 1 / 2 := hθ.trans_lt hθ₀_1
  set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
  have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ m)
  have htm_T : tm ≤ T := htm_le.trans (gridTime_le_T hm)
  filter_upwards [approxErr_succ_ae hc hA hn hh hθ0 hθ1 hm, hA.ae_mem_D] with ω hsucc hD
  set e0 := approxErr B T D b σ g ξ V n θ m ω; set e1 := approxErr B T D b σ g ξ V n θ (m + 1) ω
  set Rσ := Rsigma B T D b σ g ξ V n θ m ω; set Rb0 := Rb B T D b σ g ξ V n θ m ω
  set Rg0 := Rg B T D b σ g ξ V n θ m ω; set Rg1 := Rg B T D b σ g ξ V n θ (m + 1) ω
  set rσ := rSigma hB T σ V n m ω; set rb0 := rb T b V n m ω; set rg0 := rg T g V n θ m ω
  set S_err := Rσ + rσ + Rb0 + rb0 + rg0
  have he1_sub : e1 - (1 - θ) • Rg1 = e0 + (θ • Rg0 + S_err) := by
    change e1 - (1 - θ) • Rg1 = e0 + (θ • Rg0 + (Rσ + rσ + Rb0 + rb0 + rg0)); rw [hsucc]; abel
  have hRg_sign : ∀ k ≤ n, ⟪approxErr B T D b σ g ξ V n θ k ω, Rg B T D b σ g ξ V n θ k ω⟫_ℝ ≤ 0 :=
    fun k hk ↦ by
      rw [approxErr_def, Rg_def, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (gridStep_nonneg T n)
        (hA.g_dissipative _ (gridTime_le_T hk) _ (hD _ (gridTime_le_T hk)) _
          (thetaScheme_mem_D hA hn hh hθ0 hθ1 k hk ω))
  have hL : ‖e1‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg1‖ ^ 2 ≤ ‖e1 - (1 - θ) • Rg1‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by linarith), real_inner_smul_right]
    nlinarith [hRg_sign (m + 1) hm, show 0 ≤ 1 - θ by linarith]
  have hY_Rg : 2 * θ * ⟪Rg0, S_err⟫_ℝ ≤
      (1 - 2 * θ) * ‖Rg0‖ ^ 2 + (θ ^ 2 / (1 - 2 * θ)) * ‖S_err‖ ^ 2 := by
    have h12θ : 0 < 1 - 2 * θ := by linarith
    have h1 : 2 * θ * ⟪Rg0, S_err⟫_ℝ ≤ 2 * θ * (‖Rg0‖ * ‖S_err‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm Rg0 S_err))
        (by linarith)
    have h2 : 0 ≤ ((1 - 2 * θ) * ‖Rg0‖ - θ * ‖S_err‖) ^ 2 / (1 - 2 * θ) :=
      div_nonneg (sq_nonneg _) h12θ.le
    have h3 : ((1 - 2 * θ) * ‖Rg0‖ - θ * ‖S_err‖) ^ 2 / (1 - 2 * θ) =
        (1 - 2 * θ) * ‖Rg0‖ ^ 2 + (θ ^ 2 / (1 - 2 * θ)) * ‖S_err‖ ^ 2 -
          2 * θ * (‖Rg0‖ * ‖S_err‖) := by field_simp [h12θ.ne']; ring
    linarith
  have hR : ‖e0 + (θ • Rg0 + S_err)‖ ^ 2 ≤
      ‖e0‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg0‖ ^ 2 + 2 * ⟪e0, S_err⟫_ℝ +
        thetaYoungFactor θ₀ * ‖S_err‖ ^ 2 := by
    rw [norm_add_sq_real, inner_add_right, real_inner_smul_right,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hθ0, real_inner_smul_left]
    have hY_mul := mul_le_mul_of_nonneg_right
      (one_add_sq_div_le_thetaYoungFactor hθ0 hθ hθ₀_1) (sq_nonneg ‖S_err‖)
    have hθ_sq : θ ^ 2 + (1 - 2 * θ) = (1 - θ) ^ 2 := by ring
    nlinarith [hRg_sign m hm.le]
  have hRb_in : 2 * ⟪e0, Rb0⟫_ℝ ≤ 2 * Lbs * gridStep T n * ‖e0‖ ^ 2 := by
    have h1 : ‖Rb0‖ ≤ Lbs * gridStep T n * ‖e0‖ := by
      dsimp only [Rb0, e0]
      rw [Rb_def, approxErr_def, norm_smul, Real.norm_of_nonneg (gridStep_nonneg T n)]
      have hlip := (hA.coeff_reg tm htm_T tm htm_T (V tm ω) (thetaScheme B T D b σ g ξ n θ m ω)).2.1
      nlinarith [gridStep_nonneg T n]
    nlinarith [(le_abs_self _).trans (abs_real_inner_le_norm e0 Rb0), norm_nonneg e0]
  have hr_in : 2 * ⟪e0, rb0 + rg0⟫_ℝ ≤
      2 * gridStep T n * ‖e0‖ ^ 2 + (gridStep T n)⁻¹ * (‖rb0‖ ^ 2 + ‖rg0‖ ^ 2) := by
    rcases eq_or_lt_of_le (gridStep_nonneg T n) with hdt0 | hdt_pos
    · have htm_eq : tm = tm1 := NNReal.coe_injective (by
        have h1 : (tm : ℝ) ≤ (tm1 : ℝ) := htm_le
        have h2 : (tm1 : ℝ) - (tm : ℝ) = gridStep T n := gridTime_succ_sub T n m
        linarith)
      have hIoc_empty : Set.Ioc tm tm1 = ∅ := by rw [htm_eq, Set.Ioc_self]
      have hrb0 : rb0 = 0 := by dsimp only [rb0]; rw [rb_def, hIoc_empty, setIntegral_empty]
      have hrg0 : rg0 = 0 := by dsimp only [rg0]; rw [rg_def, hIoc_empty, setIntegral_empty]
      simp [hrb0, hrg0, ← hdt0]
    · have hy (v : EuclideanSpace ℝ (Fin d)) :
          2 * ⟪e0, v⟫_ℝ ≤ gridStep T n * ‖e0‖ ^ 2 + (gridStep T n)⁻¹ * ‖v‖ ^ 2 := by
        have hsq : 0 ≤ (gridStep T n * ‖e0‖ - ‖v‖) ^ 2 * (gridStep T n)⁻¹ :=
          mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hdt_pos.le)
        have hid : (gridStep T n * ‖e0‖ - ‖v‖) ^ 2 * (gridStep T n)⁻¹ =
            gridStep T n * ‖e0‖ ^ 2 + (gridStep T n)⁻¹ * ‖v‖ ^ 2 - 2 * (‖e0‖ * ‖v‖) := by
          field_simp [hdt_pos.ne']; ring
        linarith [(le_abs_self _).trans (abs_real_inner_le_norm e0 v)]
      rw [inner_add_right]; linarith [hy rb0, hy rg0]
  have hinner_split : 2 * ⟪e0, S_err⟫_ℝ =
      2 * ⟪e0, Rσ + rσ⟫_ℝ + 2 * ⟪e0, Rb0⟫_ℝ + 2 * ⟪e0, rb0 + rg0⟫_ℝ := by
    rw [show S_err = (Rσ + rσ) + Rb0 + (rb0 + rg0) by dsimp only [S_err]; abel,
      inner_add_right, inner_add_right]; ring
  have hY_S : thetaYoungFactor θ₀ * ‖S_err‖ ^ 2 ≤
      5 * thetaYoungFactor θ₀ * (‖Rσ‖ ^ 2 + ‖Rb0‖ ^ 2 + ‖rσ‖ ^ 2 + ‖rb0‖ ^ 2 + ‖rg0‖ ^ 2) := by
    have hY0 : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
    nlinarith [norm_sum5_sq_le Rσ rσ Rb0 rb0 rg0]
  have hmain := hL.trans ((congrArg (‖·‖ ^ 2) he1_sub).trans_le hR)
  have hrem_eq : thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω =
      (2 * Lbs * gridStep T n * ‖e0‖ ^ 2 +
        (2 * gridStep T n * ‖e0‖ ^ 2 + (gridStep T n)⁻¹ * (‖rb0‖ ^ 2 + ‖rg0‖ ^ 2))) +
      5 * thetaYoungFactor θ₀ * (‖Rσ‖ ^ 2 + ‖Rb0‖ ^ 2 + ‖rσ‖ ^ 2 + ‖rb0‖ ^ 2 + ‖rg0‖ ^ 2) := by
    dsimp only [thetaStepNonnegRem, e0, Rσ, Rb0, rσ, rb0, rg0]; ring
  linarith

/-- Telescoped pathwise energy inequality for every `ℓ ≤ n`. -/
lemma thetaScheme_pathwise_telescope_ae (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∀ᵐ ω ∂P,
      ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 +
        (1 - θ) ^ 2 * ‖Rg B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ≤
      2 * ∑ m ∈ Finset.range ℓ, ⟪approxErr B T D b σ g ξ V n θ m ω,
          Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ +
        ∑ m ∈ Finset.range ℓ, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω := by
  induction ℓ with
  | zero =>
    filter_upwards [approxErr_zero_ae hc hA n θ, Rg_zero_ae hc hA n θ] with ω he0 hR0
    simp only [Pi.zero_apply] at he0 hR0; simp [he0, hR0]
  | succ m ih =>
    filter_upwards [ih (Nat.le_of_succ_le hℓ),
      thetaScheme_pathwise_step_ae hc hA hn hh hθ0 hθ hθ₀_1 hℓ] with ω hih hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith

/-- Expectation bound on `thetaStepNonnegRem ... m` for `m < n`. -/
lemma integral_thetaStepNonnegRem_le (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    {m : ℕ} (hm : m < n)
    (hrg : Integrable (fun ω ↦ ‖rg T g V n θ m ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ m ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ s ∈ Set.Icc (gridTime T n m) (gridTime T n (m + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n m) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    ∫ ω, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω ∂P ≤
      gronwallRate T Lbs θ₀ * gridStep T n * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
      stepForcingFactor T Lbs C θ₀ * (gridStep T n) ^ 2 := by
  have hθ1 : θ < 1 / 2 := hθ.trans_lt hθ₀_1
  set Δt := gridStep T n
  have hΔt : 0 ≤ Δt := gridStep_nonneg T n
  have hΔt_T : Δt ≤ (T : ℝ) := gridStep_le hn
  have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
  have he_int := integrable_sq_approxErr hc hA hn hh hθ0 hθ1 hm.le
  have hRσ_int := (Rsigma_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).1.norm.integrable_sq
  have hRb_int := (Rb_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).1.norm.integrable_sq
  have hrσ_int := (memLp_rSigma hc hA hm).norm.integrable_sq
  have hrb_int := (memLp_rb hc hA hm).norm.integrable_sq
  have hint_eq : ∫ ω, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω ∂P =
      (2 * Lbs + 2) * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
        (5 * thetaYoungFactor θ₀ *
          ((∫ ω, ‖Rsigma B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
            (∫ ω, ‖Rb B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
           (∫ ω, ‖rSigma hB T σ V n m ω‖ ^ 2 ∂P) + (∫ ω, ‖rb T b V n m ω‖ ^ 2 ∂P) +
           (∫ ω, ‖rg T g V n θ m ω‖ ^ 2 ∂P)) +
         Δt⁻¹ * ((∫ ω, ‖rb T b V n m ω‖ ^ 2 ∂P) + (∫ ω, ‖rg T g V n θ m ω‖ ^ 2 ∂P))) := by
    have h4 := hrb_int.add hrg.1; have h3 := hrσ_int.add h4
    have h2 := hRb_int.add h3; have h1 := hRσ_int.add h2
    have hadd1 := integral_add (he_int.const_mul ((2 * Lbs + 2) * Δt))
      ((h1.const_mul (5 * thetaYoungFactor θ₀)).add (h4.const_mul Δt⁻¹))
    have hadd2 := integral_add (h1.const_mul (5 * thetaYoungFactor θ₀)) (h4.const_mul Δt⁻¹)
    have hadd_1 := integral_add hRσ_int h2; have hadd_2 := integral_add hRb_int h3
    have hadd_3 := integral_add hrσ_int h4; have hadd_4 := integral_add hrb_int hrg.1
    simp only [Pi.add_apply] at hadd1 hadd2 hadd_1 hadd_2 hadd_3 hadd_4
    have hfun : (fun ω ↦ thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω) =
        fun ω ↦ (2 * Lbs + 2) * Δt * ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 +
          (5 * thetaYoungFactor θ₀ * (‖Rsigma B T D b σ g ξ V n θ m ω‖ ^ 2 +
            (‖Rb B T D b σ g ξ V n θ m ω‖ ^ 2 + (‖rSigma hB T σ V n m ω‖ ^ 2 +
              (‖rb T b V n m ω‖ ^ 2 + ‖rg T g V n θ m ω‖ ^ 2)))) +
           Δt⁻¹ * (‖rb T b V n m ω‖ ^ 2 + ‖rg T g V n θ m ω‖ ^ 2)) :=
      funext fun ω ↦ by simp only [thetaStepNonnegRem]; ring
    rw [hfun, hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
      hadd_1, hadd_2, hadd_3, hadd_4]; ring
  have bRσ : ∫ ω, ‖Rsigma B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P ≤
      Lbs ^ 2 * Δt * ∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P :=
    (Rsigma_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).2
  have bRb : ∫ ω, ‖Rb B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P ≤
      Lbs ^ 2 * (T : ℝ) * Δt * ∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P :=
    (Rb_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hm).2
  have brσ : ∫ ω, ‖rSigma hB T σ V n m ω‖ ^ 2 ∂P ≤ 2 * Lbs ^ 2 * (1 + C) * Δt ^ 2 :=
    integral_norm_rSigma_sq_le hc hA hm hVdiff
  have brb : ∫ ω, ‖rb T b V n m ω‖ ^ 2 ∂P ≤ 2 * Lbs ^ 2 * (1 + C) * Δt ^ 3 :=
    integral_norm_rb_sq_le hc hA hm hVdiff
  have h5_mul := mul_le_mul_of_nonneg_left (show
      (∫ ω, ‖Rsigma B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) + (∫ ω, ‖Rb B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
       (∫ ω, ‖rSigma hB T σ V n m ω‖ ^ 2 ∂P) + (∫ ω, ‖rb T b V n m ω‖ ^ 2 ∂P) +
       (∫ ω, ‖rg T g V n θ m ω‖ ^ 2 ∂P) ≤
      Lbs ^ 2 * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
        Lbs ^ 2 * (T : ℝ) * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
        2 * Lbs ^ 2 * (1 + C) * Δt ^ 2 + (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 3 by linarith [hrg.2])
    (show 0 ≤ 5 * thetaYoungFactor θ₀ by positivity)
  have hdt3_le : (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 3 ≤
      (T : ℝ) * (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 2 := by
    have hK_nn : 0 ≤ 2 * Lbs ^ 2 * (1 + C) + C := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hΔt_T (sq_nonneg Δt)]
  have hinv_le : Δt⁻¹ * ((∫ ω, ‖rb T b V n m ω‖ ^ 2 ∂P) + (∫ ω, ‖rg T g V n θ m ω‖ ^ 2 ∂P)) ≤
      (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 2 := by
    have hsum2 : (∫ ω, ‖rb T b V n m ω‖ ^ 2 ∂P) + (∫ ω, ‖rg T g V n θ m ω‖ ^ 2 ∂P) ≤
        (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 3 := by linarith [brb, hrg.2]
    refine (mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.mpr hΔt)).trans ?_
    rcases eq_or_ne Δt 0 with h0 | hne
    · simp [h0]
    · exact le_of_eq (by field_simp [hne])
  have h5_sub : 5 * thetaYoungFactor θ₀ * ((2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 3 -
      (T : ℝ) * (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdt3_le)
  have halg : (2 * Lbs + 2) * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
      (5 * thetaYoungFactor θ₀ * (Lbs ^ 2 * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
        Lbs ^ 2 * (T : ℝ) * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
        2 * Lbs ^ 2 * (1 + C) * Δt ^ 2 + (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 3) +
       (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 2) =
      gronwallRate T Lbs θ₀ * Δt * (∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P) +
      stepForcingFactor T Lbs C θ₀ * Δt ^ 2 +
      5 * thetaYoungFactor θ₀ * ((2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 3 -
        (T : ℝ) * (2 * Lbs ^ 2 * (1 + C) + C) * Δt ^ 2) := by
    dsimp only [gronwallRate, stepForcingFactor]; ring
  linarith [hint_eq, h5_mul, hinv_le, h5_sub, halg]

/-- Uniform pointwise $L^2(P)$ squared error bound for the general $\theta$-scheme \eqref{main_3_0}:
`E[‖V(t_ℓ) - V^{(n,θ)}(t_ℓ)‖²] ≤ thetaSchemePointwiseSqFactor T Lbs C θ₀ * gridStep T n`
for all `ℓ ≤ n` and `θ ∈ [0, θ₀]`. -/
theorem thetaScheme_pointwise_sq_error_uniform (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∫ ω, ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P ≤
      thetaSchemePointwiseSqFactor T Lbs C θ₀ * gridStep T n := by
  have hθ1 : θ < 1 / 2 := hθ.trans_lt hθ₀_1
  let u : ℕ → ℝ := fun m ↦ ∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P
  let A_gron : ℝ := (T : ℝ) * stepForcingFactor T Lbs C θ₀ * gridStep T n
  let B_gron : ℝ := gronwallRate T Lbs θ₀ * gridStep T n
  have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  have hdt : 0 ≤ gridStep T n := gridStep_nonneg T n
  have hA_nn : 0 ≤ A_gron := by dsimp only [A_gron, stepForcingFactor]; positivity
  have hB_nn : 0 ≤ B_gron := by dsimp only [B_gron, gronwallRate]; positivity
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn_dt : (n : ℝ) * gridStep T n = (T : ℝ) := by rw [gridStep_def, mul_div_cancel₀ _ hn_ne]
  have hrec : ∀ m ≤ n, u m ≤ A_gron + B_gron * ∑ i ∈ Finset.range m, u i := by
    intro m hm
    have he_int := integrable_sq_approxErr hc hA hn hh hθ0 hθ1 hm
    have hRg_int := ((memLp_Rg_of_hrg hc hA hn hh hθ0 hθ1 (fun k hk ↦ (hrg k hk).1)
      m hm).norm.integrable_sq).const_mul ((1 - θ) ^ 2)
    have hint_mart (k : ℕ) (hk : k < n) :
        Integrable (fun ω ↦ ⟪approxErr B T D b σ g ξ V n θ k ω,
          Rsigma B T D b σ g ξ V n θ k ω + rSigma hB T σ V n k ω⟫_ℝ) P :=
      @MemLp.integrable_inner d Ω _ P _ _ (approxErr_memLp_two hc hA hn hh hθ0 hθ1 hk.le)
        ((Rsigma_memLp_and_sq_le hc hA hn hh hθ0 hθ1 hk).1.add (memLp_rSigma hc hA hk))
    have hint_rem (k : ℕ) (hk : k < n) :=
      integrable_thetaStepNonnegRem hc hA hn hh hθ0 hθ1 θ₀ hk (hrg k hk).1
    have hmart_sum := integrable_finsetSum (Finset.range m) fun k hk ↦
      hint_mart k ((Finset.mem_range.mp hk).trans_le hm)
    have hrem_sum := integrable_finsetSum (Finset.range m) fun k hk ↦
      hint_rem k ((Finset.mem_range.mp hk).trans_le hm)
    have hE := integral_mono_ae (he_int.add hRg_int) ((hmart_sum.const_mul 2).add hrem_sum)
      (thetaScheme_pathwise_telescope_ae hc hA hn hh hθ0 hθ hθ₀_1 hm)
    have hadd_lhs := integral_add he_int hRg_int
    have hadd_rhs := integral_add (hmart_sum.const_mul 2) hrem_sum
    simp only [Pi.add_apply] at hE hadd_lhs hadd_rhs
    have hRg_nn : 0 ≤ (1 - θ) ^ 2 * ∫ ω, ‖Rg B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h0 : ∑ k ∈ Finset.range m, ∫ ω, ⟪approxErr B T D b σ g ξ V n θ k ω,
        Rsigma B T D b σ g ξ V n θ k ω + rSigma hB T σ V n k ω⟫_ℝ ∂P = 0 :=
      Finset.sum_eq_zero fun k hk ↦ integral_inner_approxErr_Rsigma_add_rSigma_eq_zero hc hA hn hh
        hθ0 hθ1 ((Finset.mem_range.mp hk).trans_le hm)
    have hE_rhs_eq : ∫ ω, (2 * ∑ k ∈ Finset.range m, ⟪approxErr B T D b σ g ξ V n θ k ω,
          Rsigma B T D b σ g ξ V n θ k ω + rSigma hB T σ V n k ω⟫_ℝ +
        ∑ k ∈ Finset.range m, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ k ω) ∂P =
        ∑ k ∈ Finset.range m, ∫ ω, thetaStepNonnegRem (hB :=
          hB) B T D b σ g ξ V Lbs θ₀ n θ k ω ∂P := by
      rw [hadd_rhs, integral_const_mul,
        integral_finsetSum _ fun k hk ↦ hint_mart k ((Finset.mem_range.mp hk).trans_le hm),
        integral_finsetSum _ fun k hk ↦ hint_rem k ((Finset.mem_range.mp hk).trans_le hm),
        h0, mul_zero, zero_add]
    have hsum_rem : ∑ k ∈ Finset.range m,
        ∫ ω, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ k ω ∂P ≤
        ∑ k ∈ Finset.range m, (B_gron * u k + stepForcingFactor T Lbs C θ₀ * (gridStep T n) ^ 2) :=
      Finset.sum_le_sum fun k hk ↦ integral_thetaStepNonnegRem_le hc hA hn hh hθ0 hθ hθ₀_1 hC
        ((Finset.mem_range.mp hk).trans_le hm) (hrg k ((Finset.mem_range.mp hk).trans_le hm))
        (hVdiff k ((Finset.mem_range.mp hk).trans_le hm))
    have hconst_sum : ∑ _k ∈ Finset.range m, stepForcingFactor T Lbs C θ₀ * (gridStep T n) ^ 2 ≤
        A_gron := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      have hsf_nn : 0 ≤ stepForcingFactor T Lbs C θ₀ := by
        dsimp only [stepForcingFactor]; positivity
      dsimp only [A_gron]; rw [← hn_dt]
      nlinarith [mul_le_mul_of_nonneg_right hm_le (by positivity :
        0 ≤ stepForcingFactor T Lbs C θ₀ * (gridStep T n) ^ 2)]
    rw [hadd_lhs, integral_const_mul, hE_rhs_eq] at hE
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_rem; linarith
  have hgron := discrete_gronwall_sum_exp hA_nn hB_nn hrec ℓ hℓ
  have hexp_le : Real.exp (B_gron * (ℓ : ℝ)) ≤ Real.exp (gronwallRate T Lbs θ₀ * (T : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hℓ_le : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ
    have hgr_nn : 0 ≤ gronwallRate T Lbs θ₀ := by dsimp only [gronwallRate]; positivity
    dsimp only [B_gron]; rw [← hn_dt]; nlinarith [mul_le_mul_of_nonneg_right hℓ_le hdt]
  exact hgron.trans ((mul_le_mul_of_nonneg_left hexp_le hA_nn).trans_eq
    (by dsimp only [A_gron, thetaSchemePointwiseSqFactor]; ring))

/-- Uniform pointwise $L^2(P)$ error bound (square-root form). -/
theorem thetaScheme_pointwise_L2_error_uniform (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    Real.sqrt (∫ ω, ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P) ≤
      Real.sqrt (thetaSchemePointwiseSqFactor T Lbs C θ₀ * gridStep T n) :=
  Real.sqrt_le_sqrt
    (thetaScheme_pointwise_sq_error_uniform hc hA hn hh hθ0 hθ hθ₀_1 hC hrg hVdiff hℓ)

/-- Uniform pointwise $L^2(P)$ error bound in `1 / √n` form \eqref{main_3_0}. -/
theorem thetaScheme_pointwise_L2_error_uniform_div
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    Real.sqrt (∫ ω, ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ∂P) ≤
      thetaSchemePointwiseConst T Lbs C θ₀ / Real.sqrt n := by
  have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  have hK_nn : 0 ≤ thetaSchemePointwiseSqFactor T Lbs C θ₀ := by
    unfold thetaSchemePointwiseSqFactor stepForcingFactor; positivity
  have hdiv_eq : Real.sqrt (thetaSchemePointwiseSqFactor T Lbs C θ₀ * gridStep T n) =
      Real.sqrt (thetaSchemePointwiseSqFactor T Lbs C θ₀ * (T : ℝ)) / Real.sqrt n := by
    rw [gridStep_def, ← mul_div_assoc, Real.sqrt_div (mul_nonneg hK_nn T.coe_nonneg)]
  refine (thetaScheme_pointwise_L2_error_uniform hc hA hn hh hθ0 hθ hθ₀_1 hC hrg hVdiff hℓ).trans
    (hdiv_eq.le.trans (div_le_div_of_nonneg_right (by unfold thetaSchemePointwiseConst; linarith)
      (Real.sqrt_nonneg _)))

end

end

end Papers.arxiv_2410_10457
