module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.StochasticModel
public import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Channel Estimation and Bayesian MMSE Optimality

Bayesian $L^2$ MMSE optimality and second-moment / cross-correlation identities for Section II-A
of `arXiv:2410.03506v1` (`Globecom.tex`, Equations (1)–(3)): orthogonality and independence of
MMSE estimation residuals from pilot observations, conditional-expectation characterization,
unicast and multicast estimation error variances, and the shared-pilot group cross-correlation.
-/

public section
namespace Papers.arxiv_2410_03506
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section GaussianMMSEEngine
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} {Z : ι → Ω → Fin L → ℂ}
private lemma Z_memLp_two (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P)
    (i : ι) (l : Fin L) : MemLp (fun ω ↦ Z i ω l) 2 P := by
  have hm := memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 l 2 (by simp)
  rwa [← (hlZ i).map_eq, memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable
    (hlZ i).aemeasurable] at hm
private lemma Z_integral_zero (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P)
    (i : ι) (l : Fin L) : ∫ ω, Z i ω l ∂P = 0 := by
  change ∫ ω, ContinuousLinearMap.proj (R := ℝ) l (Z i ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ (hlZ i).hasGaussianLaw.integrable,
    ← integral_map (f := fun z : Fin L → ℂ ↦ z) (hlZ i).aemeasurable (by fun_prop),
    (hlZ i).map_eq, integral_id_properComplexGaussianMeasure, map_zero]
private lemma Z_integral_mul_conj [DecidableEq ι] (hmZ : ∀ i, Measurable (Z i))
    (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) (hiZ : iIndepFun Z P)
    (i j : ι) (l : Fin L) : ∫ ω, Z i ω l * star (Z j ω l) ∂P = if i = j then 1 else 0 := by
  have : IsProbabilityMeasure P := hiZ.isProbabilityMeasure
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [← integral_map (f := fun z : Fin L → ℂ ↦ z l * star (z l)) (hlZ i).aemeasurable
      ((measurable_pi_apply l).mul (continuous_star.measurable.comp
        (measurable_pi_apply l))).aestronglyMeasurable, (hlZ i).map_eq]
    simpa using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ) Matrix.PosSemidef.one l l
  · simp only [hij, ↓reduceIte]
    simpa only [Function.comp_def, Z_integral_zero hlZ i l, zero_mul] using
      ((hiZ.indepFun hij).comp (measurable_pi_apply l) (continuous_star.measurable.comp
        (measurable_pi_apply l))).integral_fun_mul_eq_mul_integral
        ((measurable_pi_apply l).comp (hmZ i)).aestronglyMeasurable
        (continuous_star.measurable.comp ((measurable_pi_apply l).comp (hmZ j))
          ).aestronglyMeasurable
private lemma linearComb_memLp_two [Fintype ι]
    (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) (α : ι → ℝ) (l : Fin L) :
    MemLp (fun ω ↦ ∑ i : ι, (α i : ℂ) * Z i ω l) 2 P :=
  memLp_finsetSum Finset.univ fun i _ ↦ (Z_memLp_two hlZ i l).const_mul _
private lemma linearComb_integral_mul_conj [Fintype ι] (hmZ : ∀ i, Measurable (Z i))
    (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) (hiZ : iIndepFun Z P)
    (α δ : ι → ℝ) (l : Fin L) :
    ∫ ω, (∑ i : ι, (α i : ℂ) * Z i ω l) * star (∑ j : ι, (δ j : ℂ) * Z j ω l) ∂P =
      ((∑ i : ι, α i * δ i : ℝ) : ℂ) := by
  classical
  have hint (i j : ι) : Integrable (fun ω ↦ Z i ω l * star (Z j ω l)) P :=
    (Z_memLp_two hlZ i l).integrable_mul (Z_memLp_two hlZ j l).star
  have hpt (i j : ι) (ω : Ω) : (α i : ℂ) * Z i ω l * star ((δ j : ℂ) * Z j ω l) =
      ((α i * δ j : ℝ) : ℂ) * (Z i ω l * star (Z j ω l)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _, integral_const_mul,
    Z_integral_mul_conj hmZ hlZ hiZ]; simp [Complex.ofReal_sum]
private lemma linearComb_integral_norm_sq [Fintype ι] (hmZ : ∀ i, Measurable (Z i))
    (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) (hiZ : iIndepFun Z P)
    (α : ι → ℝ) (l : Fin L) : ∫ ω, ‖∑ i : ι, (α i : ℂ) * Z i ω l‖ ^ 2 ∂P = ∑ i : ι, α i ^ 2 := by
  have hint : Integrable (fun ω ↦ (∑ i : ι, (α i : ℂ) * Z i ω l) *
      star (∑ j : ι, (α j : ℂ) * Z j ω l)) P :=
    (linearComb_memLp_two hlZ α l).integrable_mul (linearComb_memLp_two hlZ α l).star
  rw [show (fun ω ↦ ‖∑ i : ι, (α i : ℂ) * Z i ω l‖ ^ 2) = fun ω ↦ RCLike.re
      ((∑ i : ι, (α i : ℂ) * Z i ω l) * star (∑ j : ι, (α j : ℂ) * Z j ω l)) by ext ω; rw
        [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq], integral_re hint,
    linearComb_integral_mul_conj hmZ hlZ hiZ α α l, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma linearComb_indepFun_of_orth [Fintype ι]
    (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) (hiZ : iIndepFun Z P)
    (α δ : ι → ℝ) (horth : ∑ i : ι, α i * δ i = 0) : (fun ω l ↦ ∑ i : ι, (α i : ℂ) * Z i ω l)
      ⟂ᵢ[P] (fun ω l ↦ ∑ i : ι, (δ i : ℂ) * Z i ω l) := by
  classical
  have : IsProbabilityMeasure P := hiZ.isProbabilityMeasure
  let T : (ι → Fin L → ℂ) →L[ℝ] (Fin L → ℂ) × (Fin L → ℂ) :=
    .prod (∑ i, α i • .proj i) (∑ i, δ i • .proj i)
  have hT (ω : Ω) : T (fun i ↦ Z i ω) =
      (fun l ↦ ∑ i, (α i : ℂ) * Z i ω l, fun l ↦ ∑ i, (δ i : ℂ) * Z i ω l) := by
    ext <;> simp [T, Complex.real_smul]
  refine (by simpa only [hT] using (hiZ.hasGaussianLaw fun i ↦
    (hlZ i).hasGaussianLaw).map_fun T : HasGaussianLaw (fun ω ↦ (fun l ↦ ∑ i, (α i : ℂ) *
    Z i ω l, fun l ↦ ∑ i, (δ i : ℂ) * Z i ω l)) P).indepFun_of_covariance_strongDual
      fun L₁ L₂ ↦ ?_
  have hL (L₀ : StrongDual ℝ (Fin L → ℂ)) (c : ι → ℝ) :
      L₀ ∘ (fun ω l ↦ ∑ i, (c i : ℂ) * Z i ω l) = fun ω ↦ ∑ i, c i * L₀ (Z i ω) :=
    funext fun ω ↦ by simp [show (fun l ↦ ∑ i, (c i : ℂ) * Z i ω l) = ∑ i, c i • Z i ω from
      funext fun l ↦ by simp [Complex.real_smul], map_sum]
  have hcov (i j : ι) : cov[fun ω ↦ L₁ (Z i ω), fun ω ↦ L₂ (Z j ω); P] =
      if i = j then cov[L₁, L₂; properComplexGaussianMeasure 0 1] else 0 := by
    split_ifs with h
    · subst h; rw [← (hlZ i).map_eq]; exact (covariance_map L₁.continuous.aestronglyMeasurable
        L₂.continuous.aestronglyMeasurable (hlZ i).aemeasurable).symm
    · exact ((hiZ.indepFun h).comp L₁.continuous.measurable L₂.continuous.measurable
        ).covariance_eq_zero ((hlZ i).hasGaussianLaw.map_fun L₁).memLp_two
        ((hlZ j).hasGaussianLaw.map_fun L₂).memLp_two
  rw [hL L₁ α, hL L₂ δ, covariance_fun_sum_fun_sum
    (fun i ↦ ((hlZ i).hasGaussianLaw.map_fun L₁).memLp_two.const_mul _)
    (fun j ↦ ((hlZ j).hasGaussianLaw.map_fun L₂).memLp_two.const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcov, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul]
  simp_rw [mul_comm (δ _) (α _)]; rw [horth, zero_mul]

private noncomputable def pilotY {κ : Type*} (τ : ℕ) (p_ul : ℝ) (w : κ → ℝ) : Option κ → ℝ
  | none => 1 | some k => Real.sqrt ((τ : ℝ) * p_ul) * Real.sqrt (w k)
private noncomputable def pilotC {κ : Type*} [DecidableEq κ] (w : κ → ℝ) (k : κ) : Option κ → ℝ
  | none => 0 | some k' => if k' = k then Real.sqrt (w k) else 0
private noncomputable def pilotMMSECoeff {κ : Type*} [Fintype κ] (τ : ℕ) (p_ul : ℝ) (w : κ → ℝ)
    (k : κ) : ℝ := Real.sqrt ((τ : ℝ) * p_ul) * w k / ((τ : ℝ) * p_ul * (∑ t : κ, w t) + 1)
private lemma optionMMSE_algebra {κ : Type*} [Fintype κ] [DecidableEq κ] (τ : ℕ) (p_ul : ℝ)
    (w : κ → ℝ) (k : κ) (hp : 0 ≤ p_ul) (hw : ∀ t, 0 ≤ w t) :
    let d := (τ : ℝ) * p_ul * (∑ t : κ, w t) + 1; let μ := pilotMMSECoeff τ p_ul w k
    (∑ i : Option κ, (pilotC w k i - μ * pilotY τ p_ul w i) * pilotY τ p_ul w i = 0) ∧
    (∑ i : Option κ, (pilotY τ p_ul w i) ^ 2 = d) ∧
    (∑ i : Option κ, pilotC w k i * pilotY τ p_ul w i = Real.sqrt ((τ : ℝ) * p_ul) * w k) ∧
    (∑ i : Option κ, (pilotC w k i) ^ 2 = w k) ∧
    (∑ i : Option κ, (μ * pilotY τ p_ul w i) ^ 2 = (τ : ℝ) * p_ul * w k ^ 2 / d) ∧
    (∑ i : Option κ, (pilotC w k i - μ * pilotY τ p_ul w i) ^ 2 =
      w k - (τ : ℝ) * p_ul * w k ^ 2 / d) := by
  intro d μ
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp
  have hsum_nn : 0 ≤ ∑ t : κ, w t := Finset.sum_nonneg fun t _ ↦ hw t
  have hy_sq : ∑ i : Option κ, (pilotY τ p_ul w i) ^ 2 = d := by
    rw [Fintype.sum_option]; simp only [pilotY, one_pow, mul_pow, Real.sq_sqrt htp]
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [Real.sq_sqrt (hw t)], ← Finset.mul_sum, add_comm]
  have hcy : ∑ i : Option κ, pilotC w k i * pilotY τ p_ul w i =
      Real.sqrt ((τ : ℝ) * p_ul) * w k := by
    rw [Fintype.sum_option]
    simp only [pilotC, pilotY, zero_mul, zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [mul_left_comm, Real.mul_self_sqrt (hw k)]
  have horth :
      ∑ i : Option κ, (pilotC w k i - μ * pilotY τ p_ul w i) * pilotY τ p_ul w i = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← sq]
    dsimp only [μ, d]
    rw [hcy, hy_sq, pilotMMSECoeff, div_mul_cancel₀ _ (ne_of_gt (by positivity)), sub_self]
  have hc_sq : ∑ i : Option κ, (pilotC w k i) ^ 2 = w k := by
    rw [Fintype.sum_option]; simp [pilotC, Real.sq_sqrt (hw k)]
  have hs2 : ∑ i : Option κ, (μ * pilotY τ p_ul w i) ^ 2 = (τ : ℝ) * p_ul * w k ^ 2 / d := by
    simp_rw [mul_pow, ← Finset.mul_sum, hy_sq]; dsimp only [μ, d]
    rw [pilotMMSECoeff, div_pow, mul_pow, Real.sq_sqrt htp]
    field_simp [ne_of_gt (by positivity : 0 < (τ : ℝ) * p_ul * ∑ t, w t + 1)]
  refine ⟨horth, hy_sq, hcy, hc_sq, hs2, ?_⟩
  have hsq : ∑ i : Option κ, (pilotC w k i - μ * pilotY τ p_ul w i) ^ 2 =
      ∑ i, (pilotC w k i ^ 2 - (μ * pilotY τ p_ul w i) ^ 2) -
        2 * μ * ∑ i, (pilotC w k i - μ * pilotY τ p_ul w i) * pilotY τ p_ul w i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, horth, mul_zero, sub_zero, Finset.sum_sub_distrib, hc_sq, hs2]

private lemma optionChannelEst_package {κ : Type*} [Fintype κ] [DecidableEq κ] {τ : ℕ} {p_ul : ℝ}
    (hp : 0 ≤ p_ul) (w : κ → ℝ) (hw : ∀ t, 0 ≤ w t) (k : κ) {Z : Option κ → Ω → Fin L → ℂ}
    (hm : ∀ i, Measurable (Z i)) (hl : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P)
    (hi : iIndepFun Z P) {X Y X_hat : Ω → Fin L → ℂ}
    (hX : ∀ ω l', X ω l' = ∑ i : Option κ, (pilotC w k i : ℂ) * Z i ω l')
    (hY : ∀ ω l', Y ω l' = ∑ i : Option κ, (pilotY τ p_ul w i : ℂ) * Z i ω l')
    (hXhat : ∀ ω l', X_hat ω l' = (pilotMMSECoeff τ p_ul w k : ℂ) * Y ω l') (l : Fin L) :
    let mY := MeasurableSpace.comap Y inferInstance
    let v := (τ : ℝ) * p_ul * w k ^ 2 / ((τ : ℝ) * p_ul * (∑ t : κ, w t) + 1)
    ((fun ω l' ↦ X ω l' - X_hat ω l') ⟂ᵢ[P] Y) ∧ ((fun ω ↦ X_hat ω l) =ᵐ[P] P[(fun ω ↦ X ω l) |
      mY]) ∧ (∀ W : Ω → ℂ, StronglyMeasurable[mY] W → MemLp W 2 P →
      ∫ ω, ‖X ω l - X_hat ω l‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω l - W ω‖ ^ 2 ∂P) ∧
    (∫ ω, ‖X ω l‖ ^ 2 ∂P = w k) ∧ (∫ ω, ‖X_hat ω l‖ ^ 2 ∂P = v) ∧
    (∫ ω, ‖X ω l - X_hat ω l‖ ^ 2 ∂P = w k - v) := by
  let μ_est := pilotMMSECoeff τ p_ul w k; let r_c i := pilotC w k i - μ_est * pilotY τ p_ul w i
  let R ω := X ω l - X_hat ω l; have : IsProbabilityMeasure P := hi.isProbabilityMeasure
  obtain ⟨horth, _, _, hc_sq, hs2, hsub⟩ := optionMMSE_algebra τ p_ul w k hp hw
  have hres : (fun ω l' ↦ X ω l' - X_hat ω l') = fun ω l' ↦ ∑ i, (r_c i : ℂ) * Z i ω l' := by
    ext ω l'; rw [hX, hXhat, hY, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [r_c, μ_est]; push_cast; ring
  have hR : R = fun ω ↦ ∑ i, (r_c i : ℂ) * Z i ω l := funext fun ω ↦ congrFun (congrFun hres ω) l
  have hYe : Y = fun ω l' ↦ ∑ i, (pilotY τ p_ul w i : ℂ) * Z i ω l' :=
    funext fun ω ↦ funext (hY ω)
  have hXhe : (fun ω ↦ X_hat ω l) = fun ω ↦ ∑ i, ((μ_est * pilotY τ p_ul w i : ℝ) : ℂ) *
      Z i ω l := funext fun ω ↦ by
    rw [hXhat, hY, Finset.mul_sum]; simp_rw [← mul_assoc, ← Complex.ofReal_mul]; rfl
  have hRi := linearComb_indepFun_of_orth hl hi r_c (pilotY τ p_ul w) horth
  rw [← hres, ← hYe] at hRi
  have hmY : MeasurableSpace.comap Y inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hYe ▸ Measurable.of_eval fun l' ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply l').comp (hm i))).comap_le
  have hXhmL : MemLp (fun ω ↦ X_hat ω l) 2 P := hXhe ▸ linearComb_memLp_two hl _ l
  have hRc : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    have hRint : ∫ ω, R ω ∂P = 0 := by
      rw [hR, integral_finsetSum _ fun i _ ↦
        ((Z_memLp_two hl i l).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_const_mul, Z_integral_zero hl i l, mul_zero]
    have hc := condExp_indep_eq (hR ▸ Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply l).comp (hm i))).comap_le hmY
      ((stronglyMeasurable_iff_measurable (mα := MeasurableSpace.comap R inferInstance)).mpr
        (Measurable.of_comap_le le_rfl))
      ((IndepFun_iff_Indep R Y P).mp (hRi.comp (measurable_pi_apply l) measurable_id))
    rwa [hRint] at hc
  have hXhs : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun ω ↦ X_hat ω l) :=
    (show (fun ω ↦ X_hat ω l) = fun ω ↦ (μ_est : ℂ) * Y ω l from funext fun ω ↦ hXhat ω l) ▸
      (measurable_const.mul ((measurable_pi_apply l).comp (Measurable.of_comap_le
        le_rfl : Measurable[MeasurableSpace.comap Y inferInstance] Y))).stronglyMeasurable
  have hae : (fun ω ↦ X_hat ω l) =ᵐ[P]
      P[(fun ω ↦ X ω l) | MeasurableSpace.comap Y inferInstance] := by
    rw [show (fun ω ↦ X ω l) = R + fun ω ↦ X_hat ω l by ext ω; simp [R]]
    filter_upwards [condExp_add ((hR ▸ linearComb_memLp_two hl r_c l).integrable one_le_two)
      (hXhmL.integrable one_le_two) (MeasurableSpace.comap Y inferInstance), hRc] with ω h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
    rw [h1, h2, condExp_of_stronglyMeasurable hmY hXhs (hXhmL.integrable one_le_two), zero_add]
  refine ⟨hRi, hae, (forall_integral_norm_sub_sq_le_iff_ae_eq_condExp hmY ((funext fun ω ↦
      hX ω l) ▸ linearComb_memLp_two hl _ l) hXhs hXhmL).mpr hae,
    by simp_rw [hX]; rw [linearComb_integral_norm_sq hm hl hi _ l, hc_sq],
    by rw [show (fun ω ↦ ‖X_hat ω l‖ ^ 2) = fun ω ↦ ‖(fun ω ↦ X_hat ω l) ω‖ ^ 2 from rfl, hXhe,
      linearComb_integral_norm_sq hm hl hi _ l, hs2],
    by rw [show (fun ω ↦ ‖X ω l - X_hat ω l‖ ^ 2) = fun ω ↦ ‖R ω‖ ^ 2 from rfl, hR,
      linearComb_integral_norm_sq hm hl hi r_c l, hsub]⟩
end GaussianMMSEEngine

section UnicastAndMulticastMMSE
private lemma measurable_projectPilot_matrix {L τ : ℕ} (v : Fin τ → ℂ) :
    Measurable (fun W : Matrix (Fin L) (Fin τ) ℂ ↦ projectPilot (fun l s ↦ W l s) v) := by
  rw [show (fun W : Matrix (Fin L) (Fin τ) ℂ ↦ projectPilot (fun l s ↦ W l s) v) =
    fun W l ↦ ∑ s : Fin τ, W l s * v s by ext W l; exact projectPilot_apply _ _ l]
  exact Measurable.of_eval fun l ↦ Finset.measurable_sum Finset.univ fun s _ ↦
    Matrix.measurable_apply.mul_const _
private def optionPilotFading {N U M : Type*} {K : M → Type*} {L τ : ℕ} (n : N) (v : Fin τ → ℂ)
    {κ : Type*} (fading : κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ) :
    Option κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ
  | none, ω => projectPilot (fun l s ↦ outcomePilotNoise ω n l s) v | some k, ω => fading k ω
private lemma sum_pilotC_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ℝ) (k : κ)
    (f : Option κ → ℂ) : (∑ i : Option κ, (pilotC w k i : ℂ) * f i) =
      (Real.sqrt (w k) : ℂ) * f (some k) := by
  rw [Fintype.sum_option]; simp [pilotC, apply_ite ((↑) : ℝ → ℂ), ite_mul]
private lemma sum_pilotY_optionPilotFading {N U M κ : Type*} {K : M → Type*} {L τ : ℕ}
    [Fintype κ] (p_ul : ℝ) (w : κ → ℝ) (n : N) (v : Fin τ → ℂ)
    (fading : κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ) (ω : CFMIMOOutcome N U M K L τ)
    (l : Fin L) : (∑ i : Option κ, (pilotY τ p_ul w i : ℂ) * optionPilotFading n v fading i ω l) =
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * (∑ k : κ, (Real.sqrt (w k) : ℂ) * fading k ω l) +
        projectPilot (fun l s ↦ outcomePilotNoise ω n l s) v l := by
  rw [Fintype.sum_option, add_comm]
  simp [pilotY, optionPilotFading, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

private lemma indepFun_of_subsingleton_target {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Subsingleton α] [Subsingleton β]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → α) (g : Ω → β) : f ⟂ᵢ[P] g := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨y, hy⟩
  · simp
  have hs : s = Set.univ := Set.eq_univ_of_forall fun a ↦ by rwa [Subsingleton.elim a x]
  have ht : t = Set.univ := Set.eq_univ_of_forall fun b ↦ by rwa [Subsingleton.elim b y]
  subst hs; subst ht; simp

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ}

section PilotPackage
variable {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ} {μ_w : U → Measure ℂ}
  {μ_wmc : (Σ m : M, K m) → Measure ℂ} [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
private lemma optionPilotFading_package (n : N) (v : Fin τ → ℂ) (hv : pilotInner v v = 1)
    {κ : Type*} {idx : κ → CFMIMOPrimIndex N U M K} (hidx_inj : Function.Injective idx)
    (hidx_ne : ∀ k, idx k ≠ .inl (.inr (.inr n)))
    {fading : κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ} (hmf : ∀ k, Measurable (fading k))
    (hlf : ∀ k, HasLaw (fading k) (properComplexGaussianMeasure 0 1)
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hef : ∀ k ω, fading k ω = Sum.elim id (fun _ ↦ 0) (cfMIMOPrimRV (idx k) ω)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∀ i, Measurable (optionPilotFading n v fading i)) ∧
    (∀ i, HasLaw (optionPilotFading n v fading i) (properComplexGaussianMeasure 0 1) P) ∧
    iIndepFun (optionPilotFading n v fading) P :=
  have hproj := measurable_projectPilot_matrix (L := L) v
  ⟨Option.rec (hproj.comp (measurable_outcomePilotNoise n)) hmf, Option.rec
    (hasLaw_projectPilot_outcomePilotNoise_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc n v hv)
    hlf, by
    let g : Option κ → CFMIMOPrimIndex N U M K | none => .inl (.inr (.inr n)) | some k => idx k
    have hg : Function.Injective g := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact (hidx_ne _ h.symm).elim
      · exact (hidx_ne _ h).elim
      · exact congrArg some (hidx_inj h)
    let hmap : Option κ → CFMIMOPrimVal L τ → (Fin L → ℂ)
      | none => Sum.elim (fun _ ↦ 0) (Sum.elim (fun W ↦ projectPilot (fun l s ↦ W l s) v)
          (fun _ ↦ 0)) | some _ => Sum.elim id (fun _ ↦ 0)
    have hh : ∀ i, Measurable (hmap i) := Option.rec (measurable_const.sumElim (hproj.sumElim
      measurable_const)) fun _ ↦ measurable_id.sumElim measurable_const
    convert ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).precomp hg).comp
      hmap hh using 1
    funext i ω; cases i with
    | none => simp [optionPilotFading, hmap, g]
    | some k => exact hef k ω⟩
end PilotPackage

variable (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)] (p_ul : ℝ) (β : N → U → ℝ)
  (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)

private lemma unicast_lin_rep [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) (u : U) :
    let Z := optionPilotFading n (φ u) fun (_ : Unit) ω ↦ outcomeUnicastFading ω n u
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∀ i, Measurable (Z i)) ∧ (∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) ∧
    iIndepFun Z P ∧ (∀ ω l', outcomeUnicastChannel β ω n u l' = ∑ i, (pilotC (fun _ ↦ β n u) ()
      i : ℂ) * Z i ω l') ∧ (∀ ω l', outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u l' =
      ∑ i, (pilotY τ p_ul (fun _ ↦ β n u) i : ℂ) * Z i ω l') ∧
    (∀ (ω : CFMIMOOutcome N U M K L τ) (l' : Fin L),
      outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l' =
      (pilotMMSECoeff τ p_ul (fun _ ↦ β n u) () : ℂ) *
        outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u l') := by
  obtain ⟨hm, hl, hi⟩ := optionPilotFading_package n (φ u)
    (by simpa using h_orth.unicast_orth u u) (idx := fun _ : Unit ↦ .inl (.inl (n, u)))
    (fun _ _ _ ↦ rfl) (fun _ h ↦ by cases h) (fun _ ↦ measurable_outcomeUnicastFading n u)
    (fun _ ↦ hasLaw_outcomeUnicastFading_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc n u)
    (fun _ _ ↦ by simp)
  refine ⟨hm, hl, hi, ?_, ?_, ?_⟩
  · intro ω l'; rw [outcomeUnicastChannel_def, unicastChannelVec_apply, sum_pilotC_mul]; rfl
  · intro ω l'; rw [outcomeUnicastPilotProj_def, outcomeReceivedPilot_def,
      projectPilot_unicast_eq p_ul _ _ φ φ_mc _ h_orth u l', sum_pilotY_optionPilotFading]
    simp [outcomeUnicastChannel_def]
  · intro ω l'; rw [outcomeUnicastChannelEst_def, unicastChannelEst_apply, unicastMMSECoeff_def,
      pilotMMSECoeff]; simp

/-- Conditional expectation and $L^2$ MMSE optimality for unicast channel estimates. -/
theorem unicastChannelEst_mmse_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hβ : ∀ n u, 0 ≤ β n u)
    (n : N) (u : U) (l : Fin L) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    let mY := MeasurableSpace.comap (fun ω ↦ outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u)
      inferInstance
    ((fun ω l' ↦ outcomeUnicastChannel β ω n u l' - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc
      ω n u l') ⟂ᵢ[P] (fun ω ↦ outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u)) ∧
    ((fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l) =ᵐ[P]
      P[(fun ω ↦ outcomeUnicastChannel β ω n u l) | mY]) ∧
    ∀ W : CFMIMOOutcome N U M K L τ → ℂ, StronglyMeasurable[mY] W → MemLp W 2 P →
      ∫ ω, ‖outcomeUnicastChannel β ω n u l -
          outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l‖ ^ 2 ∂P ≤
        ∫ ω, ‖outcomeUnicastChannel β ω n u l - W ω‖ ^ 2 ∂P := by
  obtain ⟨hm, hl, hi, hX, hY, hXh⟩ := unicast_lin_rep μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc
    h_orth n u
  have h := optionChannelEst_package hp (fun _ : Unit ↦ β n u) (fun _ ↦ hβ n u) () hm hl hi hX hY
    hXh l
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Under `cfMIMOProbMeasure`, the unicast residual is independent of the pilot observation. -/
theorem indepFun_unicastEstResidual_pilotProj_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hβ : ∀ n u, 0 ≤ β n u)
    (n : N) (u : U) :
    (fun ω l' ↦ outcomeUnicastChannel β ω n u l' - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω
      n u l') ⟂ᵢ[cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact indepFun_of_subsingleton_target _ _
  · exact (unicastChannelEst_mmse_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc
      h_orth hp hβ n u ⟨0, hL⟩).1

/-- Unicast estimate agrees a.e. with conditional expectation given the pilot proj. -/
theorem outcomeUnicastChannelEst_ae_eq_condExp_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hβ : ∀ n u, 0 ≤ β n u)
    (n : N) (u : U) (l : Fin L) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l) =ᵐ[P] P[(fun ω ↦
      outcomeUnicastChannel β ω n u l) | MeasurableSpace.comap (fun ω ↦ outcomeUnicastPilotProj
        p_ul β lam_mc φ φ_mc ω n u) inferInstance] :=
  (unicastChannelEst_mmse_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp hβ
    n u l).2.1

/-- Unicast MMSE optimality and conditional expectation under `cfMIMOStandardMeasure`. -/
theorem unicastChannelEst_mmse_optimality [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hβ : ∀ n u, 0 ≤ β n u)
    (n : N) (u : U) (l : Fin L) :
    let P := cfMIMOStandardMeasure (N := N) (U := U) (M := M) (K := K) L τ
    let mY := MeasurableSpace.comap (fun ω ↦ outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u)
      inferInstance
    ((fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l) =ᵐ[P]
        P[(fun ω ↦ outcomeUnicastChannel β ω n u l) | mY]) ∧
      ∀ W : CFMIMOOutcome N U M K L τ → ℂ, StronglyMeasurable[mY] W → MemLp W 2 P →
        ∫ ω, ‖outcomeUnicastChannel β ω n u l - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n
          u l‖ ^ 2 ∂P ≤ ∫ ω, ‖outcomeUnicastChannel β ω n u l - W ω‖ ^ 2 ∂P := by
  intro P mY; dsimp only [P, mY]; rw [cfMIMOStandardMeasure_def]
  exact (unicastChannelEst_mmse_cfMIMOProbMeasure (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) p_ul β lam_mc φ φ_mc h_orth hp hβ n u l).2

/-- Unicast channel variance $\beta_{n,u}$, estimate $\gamma_{n,u}$, and error variance. -/
theorem unicastChannelEst_variances_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hβ : ∀ n u, 0 ≤ β n u)
    (n : N) (u : U) (l : Fin L) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∫ ω, ‖outcomeUnicastChannel β ω n u l‖ ^ 2 ∂P = β n u) ∧ (∫ ω, ‖outcomeUnicastChannelEst
      p_ul β lam_mc φ φ_mc ω n u l‖ ^ 2 ∂P = unicastEstVar (τ : ℝ) p_ul (β n u)) ∧ (∫ ω,
        ‖outcomeUnicastChannel β ω n u l - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l‖
          ^ 2 ∂P = β n u - unicastEstVar (τ : ℝ) p_ul (β n u)) := by
  obtain ⟨hm, hl, hi, hX, hY, hXh⟩ := unicast_lin_rep μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc
    h_orth n u
  simpa [unicastEstVar_def] using (optionChannelEst_package hp (fun _ : Unit ↦ β n u)
    (fun _ ↦ hβ n u) () hm hl hi hX hY hXh l).2.2.2

private lemma multicast_lin_rep [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) (m : M) [DecidableEq (K m)] (k : K m) :
    let Z := optionPilotFading n (φ_mc m) fun k' ω ↦ outcomeMulticastFading ω m n k'
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∀ i, Measurable (Z i)) ∧ (∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) ∧
    iIndepFun Z P ∧ (∀ ω l', outcomeMulticastChannel lam_mc ω n m k l' = ∑ i, (pilotC (lam_mc n m)
      k i : ℂ) * Z i ω l') ∧ (∀ ω l', outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m l' =
      ∑ i, (pilotY τ p_ul (lam_mc n m) i : ℂ) * Z i ω l') ∧ (∀ (ω : CFMIMOOutcome N U M K L τ)
      (l' : Fin L), outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l' =
      (pilotMMSECoeff τ p_ul (lam_mc n m) k : ℂ) *
        outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m l') ∧
    (∀ ω l', outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l' = ∑ i,
      ((multicastGroupMMSECoeff (τ : ℝ) p_ul (lam_mc n m) * pilotY τ p_ul (lam_mc n m) i : ℝ) : ℂ)
        * Z i ω l') := by
  obtain ⟨hm, hl, hi⟩ := optionPilotFading_package n (φ_mc m)
    (by simpa using h_orth.multicast_orth m m)
    (idx := fun k' : K m ↦ .inl (.inr (.inl ⟨m, (n, k')⟩))) (fun a b h ↦ by cases h; rfl)
    (fun _ h ↦ by cases h) (fun k' ↦ measurable_outcomeMulticastFading m n k')
    (fun k' ↦ hasLaw_outcomeMulticastFading_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc m n k')
    (fun _ _ ↦ by simp)
  have hY (ω : CFMIMOOutcome N U M K L τ) (l' : Fin L) :
      outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m l' = ∑ i : Option (K m), (pilotY τ p_ul
        (lam_mc n m) i : ℂ) * optionPilotFading n (φ_mc m) (fun k' ω ↦ outcomeMulticastFading ω m
          n k') i ω l' := by
    rw [outcomeMulticastPilotProj_def, outcomeReceivedPilot_def,
      projectPilot_multicast_eq p_ul _ _ φ φ_mc _ h_orth m l', sum_pilotY_optionPilotFading]
    simp_rw [outcomeMulticastChannel_def, multicastChannelVec_apply]
  refine ⟨hm, hl, hi, ?_, hY, ?_, ?_⟩
  · intro ω l'; rw [outcomeMulticastChannel_def, multicastChannelVec_apply, sum_pilotC_mul]; rfl
  · intro ω l'; rw [outcomeMulticastUserChannelEst_def, multicastUserChannelEst_apply,
      multicastUserMMSECoeff_def, pilotMMSECoeff]
  · intro ω l'; rw [outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply, hY,
      Finset.mul_sum]; simp_rw [← mul_assoc, ← Complex.ofReal_mul]

/-- Conditional expectation and $L^2$ MMSE optimality for multicast user estimates. -/
theorem multicastUserChannelEst_mmse_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (n : N) (m : M) (k : K m) (l : Fin L) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    let mY := MeasurableSpace.comap (fun ω ↦ outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m)
      inferInstance
    ((fun ω l' ↦ outcomeMulticastChannel lam_mc ω n m k l' - outcomeMulticastUserChannelEst p_ul β
      lam_mc φ φ_mc ω n m k l') ⟂ᵢ[P] (fun ω ↦ outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω
        n m)) ∧ ((fun ω ↦ outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l) =ᵐ[P]
      P[(fun ω ↦ outcomeMulticastChannel lam_mc ω n m k l) | mY]) ∧
    ∀ W : CFMIMOOutcome N U M K L τ → ℂ, StronglyMeasurable[mY] W → MemLp W 2 P →
      ∫ ω, ‖outcomeMulticastChannel lam_mc ω n m k l -
          outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l‖ ^ 2 ∂P ≤
        ∫ ω, ‖outcomeMulticastChannel lam_mc ω n m k l - W ω‖ ^ 2 ∂P :=
  by classical
     obtain ⟨hm, hl, hi, hX, hY, hXh, _⟩ := multicast_lin_rep μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ
       φ_mc h_orth n m k
     have h := optionChannelEst_package hp (lam_mc n m) (hlam n m) k hm hl hi hX hY hXh
       (X_hat := fun ω ↦ outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k) l
     exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Multicast user MMSE residual is independent of the shared pilot observation. -/
theorem indepFun_multicastEstResidual_pilotProj_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (n : N) (m : M) (k : K m) :
    (fun ω l' ↦ outcomeMulticastChannel lam_mc ω n m k l' - outcomeMulticastUserChannelEst p_ul β
      lam_mc φ φ_mc ω n m k l') ⟂ᵢ[cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact indepFun_of_subsingleton_target _ _
  · exact (multicastUserChannelEst_mmse_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc
      h_orth hp hlam n m k ⟨0, hL⟩).1

/-- Multicast user MMSE optimality and cond. expectation under `cfMIMOStandardMeasure`. -/
theorem multicastUserChannelEst_mmse_optimality [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (n : N) (m : M) (k : K m) (l : Fin L) :
    let P := cfMIMOStandardMeasure (N := N) (U := U) (M := M) (K := K) L τ
    let mY := MeasurableSpace.comap (fun ω ↦ outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m)
      inferInstance
    ((fun ω ↦ outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l) =ᵐ[P]
        P[(fun ω ↦ outcomeMulticastChannel lam_mc ω n m k l) | mY]) ∧
      ∀ W : CFMIMOOutcome N U M K L τ → ℂ, StronglyMeasurable[mY] W → MemLp W 2 P →
        ∫ ω, ‖outcomeMulticastChannel lam_mc ω n m k l -
            outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l‖ ^ 2 ∂P ≤
          ∫ ω, ‖outcomeMulticastChannel lam_mc ω n m k l - W ω‖ ^ 2 ∂P := by
  intro P mY; dsimp only [P, mY]; rw [cfMIMOStandardMeasure_def]
  exact (multicastUserChannelEst_mmse_cfMIMOProbMeasure (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) p_ul β lam_mc φ φ_mc h_orth hp hlam n m k l).2

/-- Multicast moments ($\xi_{n,m,k}$, $\zeta_{n,m}$) and cross-correlation $\sqrt{\xi\zeta}$. -/
theorem multicastChannelEst_moments_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (n : N) (m : M) (k : K m) (l : Fin L) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∫ ω, ‖outcomeMulticastChannel lam_mc ω n m k l‖ ^ 2 ∂P = lam_mc n m k) ∧ (∫ ω,
      ‖outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l‖ ^ 2 ∂P = multicastUserEstVar
        (τ : ℝ) p_ul (lam_mc n m) k) ∧ (∫ ω, ‖outcomeMulticastChannel lam_mc ω n m k l -
      outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l‖ ^ 2 ∂P = lam_mc n m k -
        multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k) ∧ (∫ ω, ‖outcomeMulticastGroupChannelEst
      p_ul β lam_mc φ φ_mc ω n m l‖ ^ 2 ∂P = multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) ∧
    (∫ ω, outcomeMulticastChannel lam_mc ω n m k l * star (outcomeMulticastGroupChannelEst p_ul β
      lam_mc φ φ_mc ω n m l) ∂P = (Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
        multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) : ℂ)) := by
  classical
  obtain ⟨hm, hl, hi, hX, hY, hXh, hG⟩ := multicast_lin_rep μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ
    φ_mc h_orth n m k
  have hpkg := optionChannelEst_package hp (lam_mc n m) (hlam n m) k hm hl hi hX hY hXh
    (X_hat := fun ω ↦ outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k) l
  obtain ⟨_, hy_sq, h_cy, _⟩ := optionMMSE_algebra τ p_ul (lam_mc n m) k hp (hlam n m)
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp
  have hsum_nn : 0 ≤ ∑ t : K m, lam_mc n m t := Finset.sum_nonneg fun t _ ↦ hlam n m t
  refine ⟨hpkg.2.2.2.1, by simpa [multicastUserEstVar_def] using hpkg.2.2.2.2.1,
    by simpa [multicastUserEstVar_def] using hpkg.2.2.2.2.2, ?_, ?_⟩
  · rw [show (fun ω ↦ ‖outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l‖ ^ 2) = _ by
        ext ω; rw [hG], linearComb_integral_norm_sq hm hl hi _ l]
    simp_rw [mul_pow, ← Finset.mul_sum, hy_sq]; rw [multicastGroupMMSECoeff_def,
      multicastGroupEstVar_def]
    field_simp [ne_of_gt (by positivity : 0 < ↑τ * p_ul * ∑ t, lam_mc n m t + 1)]
  · rw [show (fun ω ↦ outcomeMulticastChannel lam_mc ω n m k l *
          star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) = _ by
        ext ω; rw [hX, hG], linearComb_integral_mul_conj hm hl hi _ _ l]
    congr 1; simp_rw [mul_left_comm (pilotC (lam_mc n m) k _), ← Finset.mul_sum, h_cy,
      multicastGroupMMSECoeff_def, multicastGroupEstVar_eq _ _ _ htp, multicastUserEstVar_def]
    let c := (τ : ℝ) * p_ul; let S := ∑ t : K m, lam_mc n m t
    have h_nn : 0 ≤ c * lam_mc n m k * S / (c * S + 1) := div_nonneg (mul_nonneg (mul_nonneg htp
      (hlam n m k)) hsum_nn) (add_nonneg (mul_nonneg htp hsum_nn) zero_le_one)
    rw [show (c * lam_mc n m k ^ 2 / (c * S + 1)) * (c * S ^ 2 / (c * S + 1)) =
        (c * lam_mc n m k * S / (c * S + 1)) ^ 2 by ring, Real.sqrt_sq h_nn,
      show (Real.sqrt c * S) / (c * S + 1) * (Real.sqrt c * lam_mc n m k) =
        ((Real.sqrt c * Real.sqrt c) * lam_mc n m k * S) / (c * S + 1) by ring,
      Real.mul_self_sqrt htp]

/-- Vector cross-correlation of multicast channel and shared group MMSE estimate. -/
theorem integral_vecTransposeMul_multicast_groupEst [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (n : N) (m : M) (k : K m) :
    ∫ ω, vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
        (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l))
      ∂(cfMIMOStandardMeasure (N := N) (U := U) (M := M) (K := K) L τ) =
      ((L : ℝ) * Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
        multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) : ℂ) := by
  classical
  let P₀ := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
  obtain ⟨_, hl, _, hX, _, _, hG⟩ := multicast_lin_rep (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) p_ul β lam_mc φ φ_mc h_orth n m k
  have hint (l : Fin L) : Integrable (fun ω ↦ outcomeMulticastChannel lam_mc ω n m k l *
      star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) P₀ :=
    ((funext fun ω ↦ hX ω l) ▸ linearComb_memLp_two hl _ l).integrable_mul
      ((funext fun ω ↦ hG ω l) ▸ linearComb_memLp_two hl _ l).star
  have hpt (l : Fin L) := (multicastChannelEst_moments_cfMIMOProbMeasure
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1) p_ul β lam_mc φ φ_mc
    h_orth hp hlam n m k l).2.2.2.2
  rw [cfMIMOStandardMeasure_def]; simp_rw [vecTransposeMul_def]
  rw [integral_finsetSum _ fun l _ ↦ hint l, Finset.sum_congr rfl fun l _ ↦ hpt l]; simp
end UnicastAndMulticastMMSE
end Papers.arxiv_2410_03506
end
