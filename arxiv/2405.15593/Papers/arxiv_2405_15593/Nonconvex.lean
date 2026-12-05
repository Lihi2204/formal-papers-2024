module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.VirtualIterates
public import Papers.arxiv_2405_15593.RandomizedQuantization
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Smooth Non-Convex Convergence of Analytical MicroAdam

Smooth non-convex convergence of Analytical MicroAdam (Section 4.2 & Appendix E.2 of
`arXiv:2405.15593v1`): bounds for Terms `I` and `IV`, telescoped
virtual-iterate descent, fixed-step and tuned-step rates, Comp-AMS ($\omega = 0$)
specialization, and a 4D smooth
non-convex witness with Top-$2$, 4-bit `randQuant`, and Bernoulli noise under standard Lean axioms.

## Main declarations
- `integral_neg_inner_theta_grad_precond_le`, `integral_inner_theta_sub_xVirt_grad_precond_le`,
  `integral_f_xVirt_telescoped_le`, `microAdam_nonconvex_convergence_on`,
  `microAdam_nonconvex_convergence`, `microAdam_nonconvex_convergence_tuned_max`,
  `microAdam_nonconvex_convergence_tuned`, `microAdam_nonconvex_compAMS`,
  `exists_microAdam_nonconvex_instance`.

## Source correspondence
- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`):
  - `\label{TheoremNonconvex}` (Appendix E.2, lines 1047–1201) and `\label{eq:I}`, `\label{eq:IV}`:
    `integral_neg_inner_theta_grad_precond_le`, `integral_inner_theta_sub_xVirt_grad_precond_le`,
    `integral_f_xVirt_telescoped_le`, `microAdam_nonconvex_convergence_on`,
    `microAdam_nonconvex_convergence`.
  - `\label{TheoremNonconvexShort}` (Section 4.2, lines 508–522; Appendix E.2, lines 1202–1218):
    `microAdam_nonconvex_convergence_tuned_max`, `microAdam_nonconvex_convergence_tuned`,
    `microAdam_nonconvex_compAMS`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2405_15593
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient
/-! ### Appendix E.2 Term `I`, Term `IV`, and Descent -/
private lemma young_mul_le_div {a b ρ : ℝ} (hρ : 0 < ρ) :
    a * b ≤ a ^ 2 / (2 * ρ) + ρ / 2 * b ^ 2 := by
  rw [show a ^ 2 / (2 * ρ) + ρ / 2 * b ^ 2 = (a ^ 2 + ρ ^ 2 * b ^ 2) / (2 * ρ) by
    field_simp [hρ.ne'], le_div_iff₀ (by positivity : 0 < 2 * ρ)]; nlinarith [sq_nonneg (a - ρ * b)]
private lemma sum_Icc_sub_succ_of_le (g : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (g (t + 1) - g t) = g (T + 1) - g 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT; induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih (by omega)]; ring
private lemma norm_prefix_le_of_restrict_eq {d k : ℕ} {Ξ_g Ξ_q : Type*}
    [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q] (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q)
    [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    (VPre : (Finset.range k → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d))
    (V : MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (h_eq : ∀ ω, VPre ((Finset.range k).restrict ω) = V ω) (h_bdd : ∀ ω, ‖V ω‖ ≤ B)
    (h : Finset.range k → Ξ_g × Ξ_q) : ‖VPre h‖ ≤ B := by
  let ω₀ := microAdamExtendPrefix k (Classical.choice (Measure.nonempty_of_neZero μ_g),
    Classical.choice (Measure.nonempty_of_neZero μ_q)) h
  have hrest : (Finset.range k).restrict ω₀ = h := by
    funext ⟨j, hj⟩; simp [ω₀, microAdamExtendPrefix_def, Finset.mem_range.mp hj]
  rw [← hrest, h_eq]; exact h_bdd ω₀
private abbrev maRes {Ξ_g Ξ_q : Type*} (s : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :=
  Finset.restrict (Finset.range s) ω
section NonconvexDescent
variable {d N T : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]
  {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
  {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {θ₁ : EuclideanSpace ℝ (Fin d)} {β₁ β₂ ε η q ω_q G L σ fStar : ℝ}
local notation "maTheta" => microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁
local notation "maVHat" => microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁
local notation "maGrad" => microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁
local notation "maDiag" => microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁
local notation "maXVirt" => microAdamXVirt C Q gradOracle β₁ β₂ ε η θ₁
local notation "maP" => microAdamMeasure μ_g μ_q
local notation "maC0" => constC0 q ω_q G ε
local notation "maC1" => constC1 β₁ q ω_q
local notation "maC2" => constC2 q ω_q
omit [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q] [IsProbabilityMeasure μ_g]
  [IsProbabilityMeasure μ_q] in
private lemma v_and_vHat_eq_zero_of_beta2_one (ω : MicroAdamSample Ξ_g Ξ_q) (t : ℕ) :
    microAdamV C Q gradOracle β₁ 1 ε η θ₁ t ω = 0 ∧
      microAdamVHat C Q gradOracle β₁ 1 ε η θ₁ t ω = 0 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hv' : microAdamV C Q gradOracle β₁ 1 ε η θ₁ (t + 1) ω = 0 := by
      rw [microAdamV_of_pos (Nat.succ_pos t), Nat.succ_sub_one, ih.1]; simp
    exact ⟨hv', by
      rw [microAdamVHat_of_pos (Nat.succ_pos t), Nat.succ_sub_one, hv', ih.2]; ext i; simp⟩
omit [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q] in
private lemma sqrt_vHat_add_le_constC0 (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ ≤ 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q)
    (i : Fin d) : √(maVHat t ω i + ε) ≤ maC0 := by
  rcases hβ₂1.eq_or_lt with rfl | hβ₂_lt
  · rw [(v_and_vHat_eq_zero_of_beta2_one (C := C) (Q := Q) (gradOracle := gradOracle)
      (β₁ := β₁) (ε := ε) (η := η) (θ₁ := θ₁) ω t).2, PiLp.zero_apply, zero_add]
    exact sqrt_eps_le_constC0
  · exact sqrt_microAdamVHat_add_le_constC0 hC hQ hGrad hβ₂0 hβ₂_lt hqω htN ω i
private lemma integral_inner_prefix_precond_le (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q) (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N)
    (VPre : (Finset.range (t - 1) → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d))
    (hV_meas : StronglyMeasurable VPre) {BV : ℝ} (hBV0 : 0 ≤ BV) (hV_bdd : ∀ h, ‖VPre h‖ ≤ BV) :
    Integrable (fun ω ↦
      ⟪VPre (maRes (t - 1) ω), adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ) maP ∧
    ∫ ω, ⟪VPre (maRes (t - 1) ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP ≤
      ∫ ω, ⟪VPre (maRes (t - 1) ω), adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ ∂maP +
        (BV * G) * ∫ ω, l1Norm (maDiag t ω) ∂maP := by
  let U := fun h ↦ adamPrecond (VPre h) (microAdamVHatPre C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h) ε
  have hU_meas : StronglyMeasurable U := ((measurable_adamPrecond (ε := ε)).comp
    (hV_meas.measurable.prodMk (stronglyMeasurable_microAdamVHatPre
      hC.1 hQ.2.1.measurable hGrad.2.1 (t - 1)).measurable)).stronglyMeasurable
  have hU_bdd : ∀ h, ‖U h‖ ≤ BV / √ε := fun h ↦ (norm_adamPrecond_le
    (microAdamVHatPre_nonneg hβ₂0 hβ₂1 (t - 1) h) hε).trans
      (div_le_div_of_nonneg_right (hV_bdd h) (Real.sqrt_nonneg ε))
  have hVω_sm : StronglyMeasurable (fun ω : MicroAdamSample Ξ_g Ξ_q ↦ VPre (maRes (t - 1) ω)) :=
    hV_meas.comp_measurable (Finset.range (t - 1)).measurable_restrict
  have hint_mk : ∀ (W : MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d)) (s : ℕ),
      Measurable W → (∀ ω, ‖W ω‖ ≤ G) → Integrable (fun ω ↦
        ⟪VPre (maRes (t - 1) ω), adamPrecond (W ω) (maVHat s ω) ε⟫_ℝ) maP := fun W s hW_m hW_b ↦ by
    have hv_m := measurable_microAdamVHat (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁)
      hC.1 hQ.2.1.measurable hGrad.2.1 s
    have hpre := ((measurable_adamPrecond (ε := ε)).comp (hW_m.prodMk hv_m)).stronglyMeasurable
    refine Integrable.of_bound (hVω_sm.inner hpre).aestronglyMeasurable (BV * (G / √ε))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hV_bdd _)
      ((norm_adamPrecond_le (microAdamVHat_nonneg hβ₂0 hβ₂1 s ω) hε).trans
        (div_le_div_of_nonneg_right (hW_b ω) (Real.sqrt_nonneg ε))) (norm_nonneg _) hBV0)
  have hg_m := measurable_microAdamGrad (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁)
    hC.1 hQ.2.1.measurable hGrad.2.1 t
  have hg_b := hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩)
  have hint_cur := hint_mk (maGrad t) t hg_m hg_b
  have hint_prev_g := hint_mk (maGrad t) (t - 1) hg_m hg_b
  have hint_prev_gf := hint_mk (fun ω ↦ ∇ f (maTheta t ω)) (t - 1)
    (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamTheta hC.1 hQ.2.1.measurable hGrad.2.1 t))
    (norm_gradient_theta_le hGrad ht1 htN)
  have hint_D1 := integrable_l1Norm_microAdamDiagDiff (μ_g := μ_g) (μ_q := μ_q)
    (β₁ := β₁) (η := η) (θ₁ := θ₁) hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t
  have hsym : ∀ (W : EuclideanSpace ℝ (Fin d)) (ω : MicroAdamSample Ξ_g Ξ_q),
      ⟪VPre (maRes (t - 1) ω), adamPrecond W (maVHat (t - 1) ω) ε⟫_ℝ = ⟪U (maRes (t - 1) ω), W⟫_ℝ :=
    fun W ω ↦ by rw [inner_adamPrecond_symm]; dsimp only [U]; rw [← microAdamVHat_eq_prefix]
  have hcond : ∫ ω, ⟪VPre (maRes (t - 1) ω), adamPrecond (maGrad t ω) (maVHat (t - 1) ω) ε⟫_ℝ ∂maP =
      ∫ ω, ⟪VPre (maRes (t - 1) ω),
        adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ ∂maP := by
    simp_rw [hsym]; exact integral_inner_prefix_grad_eq hC.1 hQ.2.1.measurable hf.2.2.2 hGrad
      ht1 htN U hU_meas hU_bdd
  refine ⟨hint_prev_gf, (integral_mono hint_cur (hint_prev_g.add (hint_D1.const_mul (BV * G)))
      fun ω ↦ ?_).trans_eq ?_⟩
  · have hsub := adamPrecond_sub_adamPrecond_eq_vecMul_diagDiff (C := C) (Q := Q)
      (gradOracle := gradOracle) (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁) ht1
      (maGrad t ω) ω
    rw [show adamPrecond (maGrad t ω) (maVHat t ω) ε =
      adamPrecond (maGrad t ω) (maVHat (t - 1) ω) ε - vecMul (maDiag t ω) (maGrad t ω) by
        rw [← hsub]; abel, inner_sub_right]
    have hvec := (norm_vecMul_le_norm_mul_l1Norm (maDiag t ω) (maGrad t ω)).trans
      (mul_le_mul_of_nonneg_right (hg_b ω) (l1Norm_nonneg _))
    have hcs := real_inner_le_norm (VPre (maRes (t - 1) ω)) (-vecMul (maDiag t ω) (maGrad t ω))
    rw [inner_neg_right, norm_neg] at hcs
    have hmul : ‖VPre (maRes (t - 1) ω)‖ * ‖vecMul (maDiag t ω) (maGrad t ω)‖ ≤
        (BV * G) * l1Norm (maDiag t ω) :=
      (mul_le_mul (hV_bdd _) hvec (norm_nonneg _) hBV0).trans_eq (by ring)
    dsimp only [Pi.add_apply]; linarith
  · change ∫ ω, ⟪VPre (maRes (t - 1) ω), adamPrecond (maGrad t ω) (maVHat (t - 1) ω) ε⟫_ℝ +
        (BV * G) * l1Norm (maDiag t ω) ∂maP = _
    rw [integral_add hint_prev_g (hint_D1.const_mul (BV * G)), integral_const_mul, hcond]
/-- Expected inner-product descent bound for $-\eta \mathbb{E}\langle \nabla f(\theta_t),
(\hat{v}_t + \epsilon)^{-1/2} g_t \rangle$ over $1 \le t \le N$. -/
theorem integral_neg_inner_theta_grad_precond_le (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q) (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t)
    (htN : t ≤ N) : -η * ∫ ω, ⟪∇ f (maTheta t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP ≤
      -(η / maC0) * ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP +
        η * G ^ 2 * ∫ ω, l1Norm (maDiag t ω) ∂maP := by
  let VPre := fun h : Finset.range (t - 1) → Ξ_g × Ξ_q ↦
    -∇ f ((microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h).1)
  have hV_eq : ∀ ω, VPre (maRes (t - 1) ω) = -∇ f (maTheta t ω) :=
    fun _ ↦ by dsimp only [VPre]; rw [← microAdamCore_eq_prefix, ← microAdamTheta_def]
  have hV_meas : StronglyMeasurable VPre := (hf.hasLipschitzGrad.continuous_grad.measurable.comp
    (measurable_microAdamCorePrefix hC.1 hQ.2.1.measurable hGrad.2.1
      (t - 1)).fst).neg.stronglyMeasurable
  have hV_bdd := norm_prefix_le_of_restrict_eq μ_g μ_q VPre (fun ω ↦ -∇ f (maTheta t ω)) hV_eq
    (fun ω ↦ by rw [norm_neg]; exact norm_gradient_theta_le hGrad ht1 htN ω)
  obtain ⟨hint_prev_gf, hStep1⟩ := integral_inner_prefix_precond_le hC hQ hf hGrad hβ₂0 hβ₂1 hε
    ht1 htN VPre hV_meas hGrad.1 hV_bdd
  simp_rw [hV_eq, inner_neg_left] at hint_prev_gf hStep1; rw [integral_neg, integral_neg] at hStep1
  have hint_gf_sq := integrable_norm_gradient_theta_sq (μ_q := μ_q) hC.1 hQ.2.1.measurable
    hf.2.2.2 hGrad ht1 htN
  have hpt_c0 : ∀ ω, ‖∇ f (maTheta t ω)‖ ^ 2 / maC0 ≤ ⟪∇ f (maTheta t ω),
      adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ := fun ω ↦ by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv0 := microAdamVHat_nonneg (C := C) (Q := Q) (gradOracle := gradOracle)
      (β₁ := β₁) (ε := ε) (η := η) (θ₁ := θ₁) hβ₂0 hβ₂1 (t - 1) ω i
    simp only [RCLike.inner_apply, conj_trivial, adamPrecond_apply, Real.norm_eq_abs, sq_abs]
    rw [mul_comm _ (∇ f (maTheta t ω) i), ← mul_div_assoc, ← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (by linarith))
      (sqrt_vHat_add_le_constC0 hC hQ hGrad hβ₂0 hβ₂1 hqω (by omega) ω i)
  have hint_c0 : (∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP) / maC0 ≤ ∫ ω, ⟪∇ f (maTheta t ω),
      adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ ∂maP := by
    rw [← integral_div]
    exact integral_mono (hint_gf_sq.div_const _) (by simpa using hint_prev_gf.neg) hpt_c0
  have hcomb : -∫ ω, ⟪∇ f (maTheta t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP ≤
      -((∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP) / maC0) + (G * G) * ∫ ω, l1Norm (maDiag t ω) ∂maP := by
    linarith
  exact ((by ring : -η * ∫ ω, ⟪∇ f (maTheta t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP =
      η * (-∫ ω, ⟪∇ f (maTheta t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP)).trans_le
    (mul_le_mul_of_nonneg_left hcomb hη)).trans_eq (by ring)
/-- Expected gradient-drift inner-product bound for $\eta \mathbb{E}\langle \nabla f(\theta_t) -
\nabla f(x_t), (\hat{v}_t + \epsilon)^{-1/2} g_t \rangle$ over $1 \le t \le N$. -/
theorem integral_inner_theta_sub_xVirt_grad_precond_le (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q) (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hη : 0 ≤ η)
    (hqω : qOmega q ω_q < 1) {ρ : ℝ} (hρ : 0 < ρ) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    η * ∫ ω, ⟪∇ f (maTheta t ω) - ∇ f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ
        ∂maP ≤ η * ρ / (2 * ε) * ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP +
        η ^ 3 * L ^ 2 * maC1 ^ 2 * G ^ 2 / (2 * ρ * ε) +
        η ^ 2 * L * maC1 * G ^ 2 / √ε * ∫ ω, l1Norm (maDiag t ω) ∂maP := by
  have hC1_nn := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have hL_nn : 0 ≤ L := hf.1.le
  have hG_nn : 0 ≤ G := hGrad.1; let B_dr := L * (η * maC1 * G / √ε)
  have hBdr_nn : 0 ≤ B_dr := by positivity
  let VPre := fun h : Finset.range (t - 1) → Ξ_g × Ξ_q ↦
    ∇ f ((microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h).1) -
      ∇ f (microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t h)
  have hV_eq : ∀ ω, VPre (maRes (t - 1) ω) = ∇ f (maTheta t ω) - ∇ f (maXVirt t ω) := fun _ ↦ by
    dsimp only [VPre]
    rw [← microAdamCore_eq_prefix, ← microAdamTheta_def, ← microAdamXVirt_eq_prefix]
  have hV_meas : StronglyMeasurable VPre := ((hf.hasLipschitzGrad.continuous_grad.measurable.comp
    (measurable_microAdamCorePrefix hC.1 hQ.2.1.measurable hGrad.2.1 (t - 1)).fst).sub
      (hf.hasLipschitzGrad.continuous_grad.measurable.comp (stronglyMeasurable_microAdamXVirtPre
        hC.1 hQ.2.1.measurable hGrad.2.1 t).measurable)).stronglyMeasurable
  have hdr_le : ∀ ω, ‖∇ f (maTheta t ω) - ∇ f (maXVirt t ω)‖ ≤ B_dr := fun ω ↦ by
    rw [norm_sub_rev]; exact norm_gradient_xVirt_sub_theta_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hη hqω (htN.trans (Nat.le_succ N)) ω
  have hV_bdd := norm_prefix_le_of_restrict_eq μ_g μ_q VPre
    (fun ω ↦ ∇ f (maTheta t ω) - ∇ f (maXVirt t ω)) hV_eq hdr_le
  obtain ⟨hint_prev_gf, hStep1⟩ := integral_inner_prefix_precond_le hC hQ hf hGrad hβ₂0 hβ₂1 hε
    ht1 htN VPre hV_meas hBdr_nn hV_bdd
  simp_rw [hV_eq] at hint_prev_gf hStep1; let c0_term := B_dr ^ 2 / (2 * ρ)
  have hint_gf_sq := integrable_norm_gradient_theta_sq (μ_q := μ_q) hC.1 hQ.2.1.measurable
    hf.2.2.2 hGrad ht1 htN
  have hpt_young : ∀ ω, ⟪∇ f (maTheta t ω) - ∇ f (maXVirt t ω),
      adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ ≤
        (ρ / (2 * ε)) * ‖∇ f (maTheta t ω)‖ ^ 2 + c0_term := fun ω ↦ by
    have h1 : ‖∇ f (maTheta t ω) - ∇ f (maXVirt t ω)‖ ^ 2 / (2 * ρ) ≤ c0_term :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hdr_le ω) 2) (by positivity)
    have h2 : ρ / 2 * ‖adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε‖ ^ 2 ≤
        (ρ / (2 * ε)) * ‖∇ f (maTheta t ω)‖ ^ 2 := (mul_le_mul_of_nonneg_left
      (norm_adamPrecond_sq_le (microAdamVHat_nonneg hβ₂0 hβ₂1 (t - 1) ω) hε)
        (by positivity)).trans_eq (by ring)
    have hcs := real_inner_le_norm (∇ f (maTheta t ω) - ∇ f (maXVirt t ω))
      (adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε)
    linarith [hcs.trans (young_mul_le_div hρ)]
  have hStep2 : ∫ ω, ⟪∇ f (maTheta t ω) - ∇ f (maXVirt t ω),
      adamPrecond (∇ f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ ∂maP ≤
        (ρ / (2 * ε)) * ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP + c0_term := by
    refine (integral_mono hint_prev_gf ((hint_gf_sq.const_mul _).add (integrable_const c0_term))
      hpt_young).trans_eq ?_
    change ∫ ω, (ρ / (2 * ε)) * ‖∇ f (maTheta t ω)‖ ^ 2 + c0_term ∂maP = _
    rw [integral_add (hint_gf_sq.const_mul _) (integrable_const c0_term), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hcomb : ∫ ω, ⟪∇ f (maTheta t ω) - ∇ f (maXVirt t ω),
      adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP ≤
        (ρ / (2 * ε)) * ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP + c0_term +
          (B_dr * G) * ∫ ω, l1Norm (maDiag t ω) ∂maP := by linarith
  have hc0_eq : η * c0_term = η ^ 3 * L ^ 2 * maC1 ^ 2 * G ^ 2 / (2 * ρ * ε) := by
    dsimp only [c0_term, B_dr]; rw [mul_pow, div_pow, Real.sq_sqrt hε.le]; ring
  have hbd_eq : η * ((B_dr * G) * ∫ ω, l1Norm (maDiag t ω) ∂maP) =
      η ^ 2 * L * maC1 * G ^ 2 / √ε * ∫ ω, l1Norm (maDiag t ω) ∂maP := by dsimp only [B_dr]; ring
  exact (mul_le_mul_of_nonneg_left hcomb hη).trans_eq
    (by rw [mul_add, mul_add, hc0_eq, hbd_eq]; ring)
/-- Telescoped expected virtual-iterate descent bound over $t = 1, \dots, T$. -/
theorem integral_f_xVirt_telescoped_le (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q) (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ T G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ T σ) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hqω : qOmega q ω_q < 1)
    (hη0 : 0 < η) (hη : η ≤ ε / (4 * L * maC0)) :
    ∫ ω, f (maXVirt (T + 1) ω) ∂maP - f θ₁ ≤
      -(η / (2 * maC0)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP +
        (T : ℝ) * η ^ 2 * L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / ε +
        (T : ℝ) * η ^ 3 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        η * (1 + maC1) * G ^ 2 * (d : ℝ) / √ε +
        η ^ 2 * (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ε := by
  have hC0_pos : 0 < maC0 := constC0_pos hε; have hL_pos : 0 < L := hf.1
  have hC1_nn := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω
  have hG_nn : 0 ≤ G := hGrad.1; let ρ := ε / (2 * maC0)
  have hη_quad : η ^ 2 * L / ε ≤ η / (4 * maC0) := by
    have hmul : η * (L / ε) ≤ 1 / (4 * maC0) := (mul_le_mul_of_nonneg_right hη
      (by positivity)).trans_eq (by field_simp [hε.ne', hL_pos.ne', hC0_pos.ne'])
    exact (by ring : η ^ 2 * L / ε = η * (η * (L / ε))).trans_le
      ((mul_le_mul_of_nonneg_left hmul hη0.le).trans_eq (by ring))
  have hstep : ∀ t ∈ Finset.Icc 1 T, ∫ ω, f (maXVirt (t + 1) ω) ∂maP - ∫ ω, f (maXVirt t ω) ∂maP ≤
      -(η / (2 * maC0)) * ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP +
        η ^ 2 * L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / ε +
        η ^ 3 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        (η * (1 + maC1) * G ^ 2 + η ^ 2 * (1 + maC1) * maC1 * L * G ^ 2 / √ε) *
          ∫ ω, l1Norm (maDiag t ω) ∂maP +
        η ^ 2 * maC1 ^ 2 * L * G ^ 2 * ∫ ω, ‖maDiag t ω‖ ^ 2 ∂maP := fun t ht ↦ by
    have ht1 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
    have hbase := integral_f_xVirt_succ_sub_le hC hQ hf hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη0.le
      hqω ht1 htT
    have hI := integral_neg_inner_theta_grad_precond_le hC hQ hf hGrad hβ₂0 hβ₂1 hε hη0.le hqω
      ht1 htT
    have hIV := integral_inner_theta_sub_xVirt_grad_precond_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hη0.le hqω (div_pos hε (by positivity) : 0 < ρ) ht1 htT
    have hsplit : -η * ∫ ω, ⟪∇ f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP =
        (-η * ∫ ω, ⟪∇ f (maTheta t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP) +
          η * ∫ ω, ⟪∇ f (maTheta t ω) - ∇ f (maXVirt t ω),
            adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP := by
      simp_rw [inner_sub_left]; rw [integral_sub
        (integrable_inner_theta_grad_precond hC hQ hf hGrad hβ₂0 hβ₂1 hε ht1 htT)
        (integrable_inner_xVirt_grad_precond hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη0.le hqω
          ht1 htT)]; ring
    rw [show η * ρ / (2 * ε) = η / (4 * maC0) by
        dsimp only [ρ]; field_simp [hε.ne', hC0_pos.ne']; ring,
      show η ^ 3 * L ^ 2 * maC1 ^ 2 * G ^ 2 / (2 * ρ * ε) =
        η ^ 3 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 by
        dsimp only [ρ]; field_simp [hε.ne', hC0_pos.ne']] at hIV
    set gSq := ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP; set d1 := ∫ ω, l1Norm (maDiag t ω) ∂maP
    have hgf_nn : 0 ≤ gSq := integral_nonneg fun ω ↦ sq_nonneg ‖∇ f (maTheta t ω)‖
    have hcoef_le : -(η / maC0) + η ^ 2 * L / ε + η / (4 * maC0) ≤ -(η / (2 * maC0)) := by
      linarith [show -(η / maC0) + η / (4 * maC0) + η / (4 * maC0) = -(η / (2 * maC0)) by ring]
    have hcoef_gf := mul_le_mul_of_nonneg_right hcoef_le hgf_nn; rw [add_mul, add_mul] at hcoef_gf
    have hD1_alg : η * G ^ 2 * d1 + (η * maC1 * G ^ 2 + η ^ 2 * maC1 ^ 2 * L * G ^ 2 / √ε) * d1 +
        η ^ 2 * L * maC1 * G ^ 2 / √ε * d1 =
        (η * (1 + maC1) * G ^ 2 + η ^ 2 * (1 + maC1) * maC1 * L * G ^ 2 / √ε) * d1 := by ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [sum_Icc_sub_succ_of_le (fun s ↦ ∫ ω, f (maXVirt s ω) ∂maP) hT,
    show ∫ ω, f (maXVirt 1 ω) ∂maP = f θ₁ by simp [microAdamXVirt_one, integral_const]] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hD1 : ∑ x ∈ Finset.Icc 1 T, ∫ ω, l1Norm (maDiag x ω) ∂maP ≤ (d : ℝ) / √ε := by
    rw [← integral_finsetSum _ fun t _ ↦ integrable_l1Norm_microAdamDiagDiff (μ_g := μ_g)
      (μ_q := μ_q) hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t]
    exact integral_l1Norm_microAdamDiagDiff_sum_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε
  have hD2 : ∑ x ∈ Finset.Icc 1 T, ∫ ω, ‖maDiag x ω‖ ^ 2 ∂maP ≤ (d : ℝ) / ε := by
    rw [← integral_finsetSum _ fun t _ ↦ integrable_norm_microAdamDiagDiff_sq (μ_g := μ_g)
      (μ_q := μ_q) hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t]
    exact integral_norm_microAdamDiagDiff_sq_sum_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε
  have hD1_mul := mul_le_mul_of_nonneg_left hD1
    (by positivity : 0 ≤ η * (1 + maC1) * G ^ 2 + η ^ 2 * (1 + maC1) * maC1 * L * G ^ 2 / √ε)
  have hD2_mul := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ η ^ 2 * maC1 ^ 2 * L * G ^ 2)
  have hD_comb : (η * (1 + maC1) * G ^ 2 + η ^ 2 * (1 + maC1) * maC1 * L * G ^ 2 / √ε) *
        ((d : ℝ) / √ε) + η ^ 2 * maC1 ^ 2 * L * G ^ 2 * ((d : ℝ) / ε) =
      η * (1 + maC1) * G ^ 2 * (d : ℝ) / √ε +
        η ^ 2 * (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ε :=
    (by ring : _ = η * (1 + maC1) * G ^ 2 * (d : ℝ) / √ε +
      η ^ 2 * (1 + maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (√ε * √ε) +
      η ^ 2 * maC1 ^ 2 * L * G ^ 2 * (d : ℝ) / ε).trans (by rw [Real.mul_self_sqrt hε.le]; ring)
  have hc1 : (T : ℝ) * (η ^ 2 * L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / ε) =
      (T : ℝ) * η ^ 2 * L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / ε := by ring
  have hc2 : (T : ℝ) * (η ^ 3 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2) =
      (T : ℝ) * η ^ 3 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 := by ring
  linarith
/-! ### Fixed-Step and Tuned-Step Non-Convex Convergence Theorems -/
/-- Horizon-localized fixed-step non-convex stationarity bound over $t = 1, \dots, T$. -/
theorem microAdam_nonconvex_convergence_on (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q) (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ T G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ T σ) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hqω : qOmega q ω_q < 1)
    (hη0 : 0 < η) (hη : η ≤ ε / (4 * L * maC0)) :
    1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP ≤
      2 * maC0 * ((f θ₁ - fStar) / ((T : ℝ) * η) + η * L * σ ^ 2 / ε +
        η * L * maC2 ^ 2 * G ^ 2 / ε + η ^ 2 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        (1 + maC1) * G ^ 2 * (d : ℝ) / ((T : ℝ) * √ε) +
        η * (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ((T : ℝ) * ε)) := by
  have htel := integral_f_xVirt_telescoped_le hT hC hQ hf hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω
    hη0 hη
  have hfStar_le : fStar ≤ ∫ ω, f (maXVirt (T + 1) ω) ∂maP :=
    (by simp [integral_const] : fStar = ∫ _ω, fStar ∂maP).trans_le
      (integral_mono (integrable_const fStar) (integrable_f_microAdamXVirt hC hQ hf hGrad
        hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη0.le hqω le_rfl) fun _ ↦ hf.2.2.1 _)
  have hC0_pos : 0 < maC0 := constC0_pos hε; have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hscaled := mul_le_mul_of_nonneg_left (by linarith : η / (2 * maC0) *
      ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP ≤
      (f θ₁ - fStar) + (T : ℝ) * η ^ 2 * L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / ε +
        (T : ℝ) * η ^ 3 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        η * (1 + maC1) * G ^ 2 * (d : ℝ) / √ε +
        η ^ 2 * (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ε)
    (by positivity : 0 ≤ 2 * maC0 / ((T : ℝ) * η))
  refine (le_of_eq (by field_simp [hT_pos.ne', hη0.ne', hC0_pos.ne'])).trans (hscaled.trans_eq ?_)
  set rtε := √ε; have hrt_ne : rtε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp [hT_pos.ne', hη0.ne', hε.ne', hrt_ne]; ring
/-- Fixed-step non-convex stationarity bound over $t = 1, \dots, T$ under global oracle bounds. -/
theorem microAdam_nonconvex_convergence (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q)
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q) (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G)
    (hVar : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hqω : qOmega q ω_q < 1)
    (hη0 : 0 < η) (hη : η ≤ ε / (4 * L * maC0)) :
    1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP ≤
      2 * maC0 * ((f θ₁ - fStar) / ((T : ℝ) * η) + η * L * σ ^ 2 / ε +
        η * L * maC2 ^ 2 * G ^ 2 / ε + η ^ 2 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        (1 + maC1) * G ^ 2 * (d : ℝ) / ((T : ℝ) * √ε) +
        η * (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ((T : ℝ) * ε)) :=
  microAdam_nonconvex_convergence_on hT hC hQ hf (hGrad.on_horizon T) (hVar.on_horizon T)
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω hη0 hη
/-- Sharp tuned step-size non-convex stationarity bound retaining the exact $\max$ prefactor. -/
theorem microAdam_nonconvex_convergence_tuned_max (hT : 1 ≤ T)
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G)
    (hVar : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hqω : qOmega q ω_q < 1)
    (hη : η = min (ε / (4 * L * maC0)) (1 / √(T : ℝ))) :
    1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP ≤
      2 * maC0 * (max 1 (4 * L * maC0 / (ε * √(T : ℝ))) * ((f θ₁ - fStar) / √(T : ℝ)) +
        L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / (ε * √(T : ℝ)) +
        L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / (ε ^ 2 * (T : ℝ))) +
      2 * maC0 * ((1 + maC1) * G ^ 2 * (d : ℝ) / ((T : ℝ) * √ε) +
        (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (ε * ((T : ℝ) * √(T : ℝ)))) := by
  have hC0_pos : 0 < maC0 := constC0_pos hε; have hL_pos : 0 < L := hf.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT; have hrtT_pos := Real.sqrt_pos.mpr hT_pos
  have hsq_rtT := Real.sq_sqrt hT_pos.le; have hgap_nn := sub_nonneg.mpr (hf.2.2.1 θ₁)
  have hC1_nn := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hη_le1 := hη.trans_le (min_le_left _ _); have hη_le2 := hη.trans_le (min_le_right _ _)
  have hbase := microAdam_nonconvex_convergence hT hC hQ hf hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω
    hη0 hη_le1
  have hterm1 : (f θ₁ - fStar) / ((T : ℝ) * η) ≤
      max 1 (4 * L * maC0 / (ε * √(T : ℝ))) * ((f θ₁ - fStar) / √(T : ℝ)) := by
    rw [hη]; set rtT := √(T : ℝ)
    have hT_eq : (T : ℝ) = rtT ^ 2 := hsq_rtT.symm; have hrtT_ne : rtT ≠ 0 := hrtT_pos.ne'
    rcases le_total (ε / (4 * L * maC0)) (1 / rtT) with hle | hle
    · rw [min_eq_left hle, hT_eq, show (f θ₁ - fStar) / (rtT ^ 2 * (ε / (4 * L * maC0))) =
        (4 * L * maC0 / (ε * rtT)) * ((f θ₁ - fStar) / rtT) by
          field_simp [hε.ne', hL_pos.ne', hC0_pos.ne', hrtT_ne]]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hgap_nn hrtT_pos.le)
    · rw [min_eq_right hle, hT_eq, show (f θ₁ - fStar) / (rtT ^ 2 * (1 / rtT)) =
        1 * ((f θ₁ - fStar) / rtT) by field_simp [hrtT_ne]]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hgap_nn hrtT_pos.le)
  have hterm2 : η * L * σ ^ 2 / ε + η * L * maC2 ^ 2 * G ^ 2 / ε ≤
      L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / (ε * √(T : ℝ)) :=
    (by ring : _ = η * (L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / ε)).trans_le
      ((mul_le_mul_of_nonneg_right hη_le2 (by positivity)).trans_eq (by ring))
  have hterm3 : η ^ 2 * L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 ≤
      L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / (ε ^ 2 * (T : ℝ)) := by
    have hη2 : η ^ 2 ≤ 1 / (T : ℝ) :=
      (pow_le_pow_left₀ hη0.le hη_le2 2).trans_eq (by rw [div_pow, one_pow, hsq_rtT])
    exact (by ring : _ = η ^ 2 * (L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_right hη2 (by positivity)).trans_eq (by ring))
  have hterm5 : η * (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ((T : ℝ) * ε) ≤
      (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (ε * ((T : ℝ) * √(T : ℝ))) :=
    (by ring : _ = η * ((1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ((T : ℝ) * ε))).trans_le
      ((mul_le_mul_of_nonneg_right hη_le2 (by positivity)).trans_eq (by ring))
  refine hbase.trans ?_; rw [← mul_add (2 * maC0)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
/-- Tuned step-size non-convex stationarity bound giving both the explicit $T^{3/2}$ remainder
and the aggregated $1/T$-tail form. -/
theorem microAdam_nonconvex_convergence_tuned (hT : 1 ≤ T)
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G)
    (hVar : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hqω : qOmega q ω_q < 1)
    (hη : η = min (ε / (4 * L * maC0)) (1 / √(T : ℝ))) :
    (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP ≤
      2 * maC0 * ((f θ₁ - fStar) / √(T : ℝ) + L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / (ε * √(T : ℝ))) +
      2 * maC0 * (4 * L * maC0 / ε * ((f θ₁ - fStar) / (T : ℝ)) +
        L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / (ε ^ 2 * (T : ℝ)) +
        (1 + maC1) * G ^ 2 * (d : ℝ) / ((T : ℝ) * √ε) +
        (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (ε * ((T : ℝ) * √(T : ℝ))))) ∧
    (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖∇ f (maTheta t ω)‖ ^ 2 ∂maP ≤
      2 * maC0 * ((f θ₁ - fStar) / √(T : ℝ) + L * (σ ^ 2 + maC2 ^ 2 * G ^ 2) / (ε * √(T : ℝ))) +
      2 * maC0 * (4 * L * maC0 * (f θ₁ - fStar) / ε + L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        (1 + maC1) * G ^ 2 * (d : ℝ) / √ε +
        (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ε) / (T : ℝ)) := by
  have hmax := microAdam_nonconvex_convergence_tuned_max hT hC hQ hf hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hqω hη
  have hC0_pos : 0 < maC0 := constC0_pos hε; have hL_pos : 0 < L := hf.1
  have h1T : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT; have h1_le_rtT := Real.one_le_sqrt.mpr h1T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hrtT_pos := Real.sqrt_pos.mpr hT_pos
  have hgap_nn := sub_nonneg.mpr (hf.2.2.1 θ₁)
  have hC1_nn := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω
  have hgap_split : max 1 (4 * L * maC0 / (ε * √(T : ℝ))) * ((f θ₁ - fStar) / √(T : ℝ)) ≤
      (f θ₁ - fStar) / √(T : ℝ) + 4 * L * maC0 / ε * ((f θ₁ - fStar) / (T : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left zero_le_one)) (div_nonneg hgap_nn hrtT_pos.le)).trans_eq ?_
    rw [add_mul, one_mul, show 4 * L * maC0 / (ε * √(T : ℝ)) * ((f θ₁ - fStar) / √(T : ℝ)) =
      4 * L * maC0 / ε * ((f θ₁ - fStar) / (√(T : ℝ) * √(T : ℝ))) by ring,
      Real.mul_self_sqrt hT_pos.le]
  have hmul_gap := mul_le_mul_of_nonneg_left hgap_split (by positivity : 0 ≤ 2 * maC0)
  refine ⟨by linarith, ?_⟩
  have htail_le : (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (ε * ((T : ℝ) * √(T : ℝ))) ≤
      (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (ε * (T : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [mul_pos hε hT_pos])
  have hmul_tail := mul_le_mul_of_nonneg_left htail_le (by positivity : 0 ≤ 2 * maC0)
  have hfact : 2 * maC0 * (4 * L * maC0 / ε * ((f θ₁ - fStar) / (T : ℝ)) +
        L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / (ε ^ 2 * (T : ℝ)) +
        (1 + maC1) * G ^ 2 * (d : ℝ) / ((T : ℝ) * √ε) +
        (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / (ε * (T : ℝ))) =
      2 * maC0 * (4 * L * maC0 * (f θ₁ - fStar) / ε + L ^ 2 * maC0 * maC1 ^ 2 * G ^ 2 / ε ^ 2 +
        (1 + maC1) * G ^ 2 * (d : ℝ) / √ε +
        (1 + 2 * maC1) * maC1 * L * G ^ 2 * (d : ℝ) / ε) / (T : ℝ) := by ring
  linarith
end NonconvexDescent
/-! ### Single-Node Comp-AMS Specialization ($\omega = 0$) -/
/-- At $\omega = 0$ (exact error storage without $\mathcal{Q}$ quantization), $C_2(q, 0) = 0$. -/
@[simp] theorem constC2_of_omega_zero (q : ℝ) : constC2 q 0 = 0 := by simp [constC2_def]
/-- At $\omega = 0$, the combined contraction factor reduces to $q_\omega(q, 0) = q$. -/
theorem qOmega_of_omega_zero (q : ℝ) : qOmega q 0 = q := by simp
/-- Identity error compressor $\mathcal{Q}(\xi, x) = x$ is unbiased with $\omega = 0$. -/
theorem isUnbiasedErrorCompressor_id {d : ℕ} {Ξ_q : Type*} [MeasurableSpace Ξ_q]
    (μ_q : Measure Ξ_q) [IsProbabilityMeasure μ_q] :
    IsUnbiasedErrorCompressor (fun (_ : Ξ_q) (x : EuclideanSpace ℝ (Fin d)) ↦ x) μ_q 0 :=
  ⟨le_rfl, measurable_snd.stronglyMeasurable, fun _ ↦ by simp [integral_const], fun _ _ ↦ by simp⟩
/-- Single-node Comp-AMS specialization at $\omega = 0$, eliminating the $C_2^2 G^2$ error
quantization noise term. -/
theorem microAdam_nonconvex_compAMS {d T : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g]
    [MeasurableSpace Ξ_q] {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g]
    [IsProbabilityMeasure μ_q] {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {β₁ β₂ ε η q G L σ fStar : ℝ}
    (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q 0)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G)
    (hVar : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (4 * L * constC0 q 0 G ε)) :
    1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖∇ f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤
      2 * constC0 q 0 G ε * ((f θ₁ - fStar) / ((T : ℝ) * η) + η * L * σ ^ 2 / ε +
        η ^ 2 * L ^ 2 * constC0 q 0 G ε * constC1 β₁ q 0 ^ 2 * G ^ 2 / ε ^ 2 +
        (1 + constC1 β₁ q 0) * G ^ 2 * (d : ℝ) / ((T : ℝ) * √ε) +
        η * (1 + 2 * constC1 β₁ q 0) * constC1 β₁ q 0 * L * G ^ 2 * (d : ℝ) / ((T : ℝ) * ε)) := by
  have hq0 : qOmega q 0 < 1 := by simpa only [qOmega_of_omega_zero] using hC.2.2.1
  simpa only [constC2_of_omega_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, add_zero]
    using microAdam_nonconvex_convergence hT hC hQ hf hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hq0 hη0 hη
/-! ### Multidimensional Smooth Non-Convex Intended-Domain Non-Vacuity Witness (`d = 4`) -/
section NonVacuityWitness
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private noncomputable def nonconvexTrigObj (θ : E4) : ℝ := ∑ i : Fin 4, (1 - Real.cos (θ i))
private noncomputable def nonconvexTrigGrad (θ : E4) : E4 :=
  WithLp.toLp 2 fun i : Fin 4 ↦ Real.sin (θ i)
private lemma hasGradientAt_nonconvexTrigObj (θ : E4) :
    HasGradientAt nonconvexTrigObj (nonconvexTrigGrad θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : Fin 4, HasFDerivAt (fun y : E4 ↦ 1 - Real.cos (y i))
      (Real.sin (θ i) • EuclideanSpace.proj (𝕜 := ℝ) i) θ := fun i ↦ by
    refine ((hasFDerivAt_const (1 : ℝ) θ).sub ((Real.hasDerivAt_cos (θ i)).comp_hasFDerivAt θ
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)).congr_fderiv ?_
    ext u; simp only [sub_apply, zero_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have heq : nonconvexTrigObj = fun y : E4 ↦ (1 - Real.cos (y 0)) + (1 - Real.cos (y 1)) +
      (1 - Real.cos (y 2)) + (1 - Real.cos (y 3)) := by
    funext y; dsimp only [nonconvexTrigObj]; rw [Fin.sum_univ_four]
  rw [heq]; refine ((((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)).congr_fderiv ?_
  ext u; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, nonconvexTrigGrad,
    RCLike.inner_apply, conj_trivial]; ring
private lemma norm_gradient_nonconvexTrigObj_le (θ : E4) : ‖∇ nonconvexTrigObj θ‖ ≤ 2 := by
  rw [(hasGradientAt_nonconvexTrigObj θ).gradient]
  have hsq : ‖nonconvexTrigGrad θ‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum (g := fun _ : Fin 4 ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by norm_num)
    simp only [nonconvexTrigGrad, Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one (θ i)
  nlinarith [norm_nonneg (nonconvexTrigGrad θ)]
private lemma isSmoothLowerBounded_nonconvexTrigObj :
    IsSmoothLowerBounded nonconvexTrigObj 0 1 := by
  refine ⟨zero_lt_one, fun θ ↦ (hasGradientAt_nonconvexTrigObj θ).differentiableAt,
    fun θ ↦ Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Real.cos_le_one (θ i)), fun x y ↦ ?_⟩
  rw [one_mul, (hasGradientAt_nonconvexTrigObj x).gradient,
    (hasGradientAt_nonconvexTrigObj y).gradient, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [nonconvexTrigGrad, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x i) (y i)) 2
private lemma not_convexOn_nonconvexTrigObj : ¬ ConvexOn ℝ Set.univ nonconvexTrigObj :=
    fun hconv ↦ by
  let x : E4 := 0; let y := WithLp.toLp 2 ![2 * Real.pi, 0, 0, 0]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hfx : nonconvexTrigObj x = 0 := by simp [nonconvexTrigObj, x]
  have hfy : nonconvexTrigObj y = 0 := by
    dsimp only [nonconvexTrigObj]; rw [Fin.sum_univ_four]; simp [y, Real.cos_two_pi]
  have hfm : nonconvexTrigObj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 2 := by
    dsimp only [nonconvexTrigObj]; rw [Fin.sum_univ_four]; simp [x, y]; norm_num
  rw [hfx, hfy, hfm] at hmid; norm_num at hmid
/-- 4D non-vacuity witness instantiating `microAdam_nonconvex_convergence_tuned` with Top-$2$,
4-bit `randQuant`, non-convex $f(\theta)=\sum(1-\cos\theta_i)$, Bernoulli noise ($\sigma=1/2$),
and non-stationary start $\theta_1=(1,2,3,4)$. -/
theorem exists_microAdam_nonconvex_instance (T : ℕ) (hT : 1 ≤ T) :
    ∃ (C : E4 → E4) (Q : Uniform01 → E4 → E4) (gradOracle : ℕ → Bool → E4 → E4) (f : E4 → ℝ)
      (θ₁ : E4) (q ω_q G L σ fStar β₁ β₂ ε η : ℝ),
      ¬ ConvexOn ℝ Set.univ f ∧ ∇ f θ₁ ≠ 0 ∧ 0 < σ ∧
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q uniform01Measure ω_q ∧
      IsSmoothLowerBounded f fStar L ∧
      IsUnbiasedBoundedGrad C Q gradOracle Optimization.fairCoinMeasure f β₁ β₂ ε η θ₁ G ∧
      HasBoundedGradVariance C Q gradOracle Optimization.fairCoinMeasure uniform01Measure f
        β₁ β₂ ε η θ₁ σ ∧
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ qOmega q ω_q < 1 ∧
      η = min (ε / (4 * L * constC0 q ω_q G ε)) (1 / √(T : ℝ)) ∧
      (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖∇ f (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2
            ∂(microAdamMeasure Optimization.fairCoinMeasure uniform01Measure) ≤
        2 * constC0 q ω_q G ε * ((f θ₁ - fStar) / √(T : ℝ) +
          L * (σ ^ 2 + constC2 q ω_q ^ 2 * G ^ 2) / (ε * √(T : ℝ))) +
        2 * constC0 q ω_q G ε * (4 * L * constC0 q ω_q G ε * (f θ₁ - fStar) / ε +
          L ^ 2 * constC0 q ω_q G ε * constC1 β₁ q ω_q ^ 2 * G ^ 2 / ε ^ 2 +
          (1 + constC1 β₁ q ω_q) * G ^ 2 * (4 : ℝ) / √ε +
          (1 + 2 * constC1 β₁ q ω_q) * constC1 β₁ q ω_q * L * G ^ 2 * (4 : ℝ) / ε) / (T : ℝ)) := by
  let C := Optimization.topKApply (Fin 4) 2; let Q := randQuant (d := 4) 4
  let e₀ : E4 := EuclideanSpace.single 0 1
  let gradOracle : ℕ → Bool → E4 → E4 :=
    fun _ ξ θ ↦ ∇ nonconvexTrigObj θ + (if ξ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀
  let θ₁ : E4 := WithLp.toLp 2 ![1, 2, 3, 4]
  let q : ℝ := 1 / √2; let ω_q : ℝ := 2 / 15; let G : ℝ := 5 / 2; let L : ℝ := 1
  let σ : ℝ := 1 / 2; let β₁ : ℝ := 9 / 10; let β₂ : ℝ := 99 / 100; let ε : ℝ := 1 / 100
  let η : ℝ := min (ε / (4 * L * constC0 q ω_q G ε)) (1 / √(T : ℝ))
  have hC : IsContractiveGradCompressor C q := by
    have htop := isContractiveGradCompressor_topK (d := 4) (k := 2) (by decide) (by decide)
    push_cast at htop; rwa [show √(1 - (2 : ℝ) / (4 : ℝ)) = q by
      dsimp only [q]; rw [show (1 : ℝ) - 2 / 4 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
        Real.sqrt_one]] at htop
  have hQ : IsUnbiasedErrorCompressor Q uniform01Measure ω_q := by
    have hrq := isUnbiasedErrorCompressor_randQuant (d := 4) (b := 4) (by decide) (by decide)
    push_cast at hrq; rwa [show √(2 * ((4 : ℝ) - 2)) / ((2 : ℝ) ^ 4 - 1) = ω_q by
      dsimp only [ω_q]; rw [show (2 : ℝ) * (4 - 2) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hrq
  have hqω : qOmega q ω_q < 1 := by
    rw [qOmega_def]; dsimp only [q, ω_q]; have hrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (17 : ℝ) ^ 2 < (15 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [show (1 + (2 : ℝ) / 15) * (1 / √2) = 17 / (15 * √2) by ring,
      div_lt_one (by positivity)]; nlinarith
  have hf : IsSmoothLowerBounded nonconvexTrigObj 0 L := isSmoothLowerBounded_nonconvexTrigObj
  have hgrad_ne : ∇ nonconvexTrigObj θ₁ ≠ 0 := fun h0 ↦ by
    have hc0 : ∇ nonconvexTrigObj θ₁ 0 = 0 := by rw [h0]; simp
    rw [(hasGradientAt_nonconvexTrigObj θ₁).gradient] at hc0; change Real.sin 1 = 0 at hc0
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' hc0
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hGrad : IsUnbiasedBoundedGrad C Q gradOracle Optimization.fairCoinMeasure
      nonconvexTrigObj β₁ β₂ ε η θ₁ G := by
    refine ⟨by norm_num, fun _ ↦ ?_, fun t _ θ ↦ ?_, fun t ht ω ↦ ?_⟩
    · exact (hf.hasLipschitzGrad.continuous_grad.measurable.comp measurable_snd).add
        (((Measurable.of_discrete : Measurable fun b : Bool ↦
          if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)).comp measurable_fst).smul_const e₀)
    · refine ⟨Integrable.of_bound Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
          (max ‖gradOracle t true θ‖ ‖gradOracle t false θ‖) (ae_of_all _ fun b ↦ by
            cases b <;> simp),
        (Optimization.integral_fairCoinMeasure (fun ξ ↦ gradOracle t ξ θ)).trans ?_⟩
      dsimp only [gradOracle]
      simp only [↓reduceIte, Bool.false_eq_true, smul_add, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rw [microAdamGrad_of_pos ht]; dsimp only [gradOracle, G]
      have hns : ‖(if (ω (t - 1)).1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀‖ = 1 / 2 := by
        rw [norm_smul, he0_norm, mul_one]; cases (ω (t - 1)).1 <;> norm_num
      linarith [norm_add_le (∇ nonconvexTrigObj (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω))
          ((if (ω (t - 1)).1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀),
        norm_gradient_nonconvexTrigObj_le (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)]
  have hVar : HasBoundedGradVariance C Q gradOracle Optimization.fairCoinMeasure uniform01Measure
      nonconvexTrigObj β₁ β₂ ε η θ₁ σ := by
    refine ⟨by norm_num, fun t ht ↦ ?_⟩
    have hconst : ∀ ω : MicroAdamSample Bool Uniform01,
        ‖microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁ t ω -
          ∇ nonconvexTrigObj (microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁ t ω)‖ ^ 2 = σ ^ 2 :=
      fun ω ↦ by
        rw [microAdamGrad_of_pos ht]; dsimp only [gradOracle, σ]
        rw [add_sub_cancel_left, norm_smul, he0_norm, mul_one]; cases (ω (t - 1)).1 <;> norm_num
    simp_rw [hconst, integral_const, probReal_univ, one_smul, le_rfl]
  have htuned := (microAdam_nonconvex_convergence_tuned (d := 4) (T := T) hT hC hQ hf hGrad hVar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hqω rfl).2
  exact ⟨C, Q, gradOracle, nonconvexTrigObj, θ₁, q, ω_q, G, L, σ, 0, β₁, β₂, ε, η,
    not_convexOn_nonconvexTrigObj, hgrad_ne, by norm_num, hC, hQ, hf, hGrad, hVar, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hqω, rfl, htuned⟩
end NonVacuityWitness
end Papers.arxiv_2405_15593
