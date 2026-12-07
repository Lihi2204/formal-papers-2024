module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v2), https://arxiv.org/abs/2405.15593v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Defs

/-!
# Moving-Average Identities and Intermediate Bounds for Analytical MicroAdam

Moving-average decompositions, AMSGrad diagonal preconditioner telescoping bounds, error-feedback
contraction bounds, and Pythagorean variance identities for Analytical MicroAdam
(`arXiv:2405.15593v2`, Appendix E.1), formalized under standard Lean axioms.

## Main declarations

- **Moving-average recurrences & decomposition**: `microAdamM_eq_sum`, `microAdamMPrime_succ`,
  `microAdamBigE_succ`, `microAdamBigZ_succ`, `microAdamCompGrad_add_error_succ`,
  `microAdamM_eq_mPrime_add_bigZ_add_sub_bigE`, `adamPrecond_sub_adamPrecond_eq_vecMul_diagDiff`.
- **Telescoping & pointwise moment bounds**: `sum_l1Norm_microAdamDiagDiff_le`,
  `sum_norm_microAdamDiagDiff_sq_le`, `norm_microAdamMPrime_le`, `norm_gradient_theta_le`,
  `norm_microAdamError_succ_sq_le_step`, `norm_microAdamError_sq_le`, `norm_microAdamError_le`,
  `norm_microAdamBigE_le`, `norm_microAdamZeta_le`, `norm_microAdamBigZ_le`,
  `norm_microAdamCompGrad_sq_le`, `microAdamVHat_apply_le`, `sqrt_microAdamVHat_add_le_constC0`.
- **Expected & cumulative moment bounds**: `integral_l1Norm_microAdamDiagDiff_sum_le`,
  `integral_norm_microAdamDiagDiff_sq_sum_le`, `integral_norm_grad_sq_eq`,
  `integral_norm_grad_sq_le`, `sum_integral_norm_microAdamMPrime_sq_le`,
  `integral_norm_microAdamError_succ_sq_le`, `sum_integral_norm_microAdamBigE_sq_le`.

## Source correspondence

- Variance decomposition (`MicroAdam_CameraReady.tex`, lines 889–893):
  `integral_norm_grad_sq_eq` and `integral_norm_grad_sq_le`.
- Lemma 2 (`MicroAdam_CameraReady.tex`, lines 876–908):
  `norm_microAdamMPrime_le` and `sum_integral_norm_microAdamMPrime_sq_le`.
- Lemma 3 (`MicroAdam_CameraReady.tex`, lines 911–935, including
  `\label{eq:e_t 0}`): `norm_microAdamError_succ_sq_le_step`, `norm_microAdamError_sq_le`,
  `norm_microAdamError_le`, and `integral_norm_microAdamError_succ_sq_le`.
- Lemma 4 (`MicroAdam_CameraReady.tex`, lines 938–960):
  `norm_microAdamZeta_le` and `norm_microAdamBigZ_le`.
- Lemma 5 (`MicroAdam_CameraReady.tex`, lines 963–990):
  `norm_microAdamBigE_le` and `sum_integral_norm_microAdamBigE_sq_le`.
- Lemma 6 (`MicroAdam_CameraReady.tex`, lines 992–1011):
  `norm_microAdamCompGrad_sq_le`, `microAdamVHat_apply_le`, and
  `sqrt_microAdamVHat_add_le_constC0`.
- Lemma 7 (`MicroAdam_CameraReady.tex`, lines 1014–1041):
  `sum_l1Norm_microAdamDiagDiff_le`, `sum_norm_microAdamDiagDiff_sq_le`,
  `integral_l1Norm_microAdamDiagDiff_sum_le`, and `integral_norm_microAdamDiagDiff_sq_sum_le`.

## Formalization Notes

None in Appendix E.1.
-/

@[expose] public section
namespace Papers.arxiv_2405_15593
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

private lemma movingAvg_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (a : ℕ → E) (t : ℕ) :
    (1 - β) • ∑ τ ∈ Finset.Icc 1 (t + 1), (β ^ (t + 1 - τ)) • a τ =
      β • ((1 - β) • ∑ τ ∈ Finset.Icc 1 t, (β ^ (t - τ)) • a τ) + (1 - β) • a (t + 1) := by
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero, one_smul, smul_add]
  congr 1; rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [show t + 1 - τ = t - τ + 1 by have := (Finset.mem_Icc.mp hτ).2; omega, pow_succ',
    mul_smul, smul_comm (1 - β) β]
private lemma one_sub_mul_sum_Icc_pow_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ t : ℕ, (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) ≤ 1
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero]
    have hsum : ∑ τ ∈ Finset.Icc 1 t, r ^ (t + 1 - τ) = r * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [show t + 1 - τ = t - τ + 1 by have := (Finset.mem_Icc.mp hτ).2; omega, pow_succ']
    rw [hsum]; nlinarith [one_sub_mul_sum_Icc_pow_le_one hr0 hr1 t]
private lemma one_sub_mul_sum_Icc_pow_add_eq (r : ℝ) (τ : ℕ) :
    ∀ k : ℕ, (1 - r) * ∑ t ∈ Finset.Icc τ (τ + k), r ^ (t - τ) = 1 - r ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), Nat.add_assoc τ k 1,
      Nat.add_sub_cancel_left, mul_add, one_sub_mul_sum_Icc_pow_add_eq r τ k]; ring
private lemma sum_Icc_sum_Icc_swap {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T, ∑ τ ∈ Finset.Icc 1 t, f t τ =
      ∑ τ ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Icc τ T, f t τ
  | 0 => by simp
  | T + 1 => by
    have h1 : 1 ≤ T + 1 := Nat.succ_pos T
    rw [Finset.sum_Icc_succ_top h1, sum_Icc_sum_Icc_swap f T, Finset.sum_Icc_succ_top h1,
      Finset.sum_Icc_succ_top h1, Finset.Icc_self, Finset.sum_singleton, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Finset.sum_Icc_succ_top (by have := (Finset.mem_Icc.mp hτ).2; omega)]
private lemma one_sub_mul_double_sum_pow_le {r : ℝ} (hr0 : 0 ≤ r)
    {a : ℕ → ℝ} {T : ℕ} (ha : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ a τ) :
    (1 - r) * ∑ t ∈ Finset.Icc 1 T, ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * a τ ≤
      ∑ τ ∈ Finset.Icc 1 T, a τ := by
  rw [sum_Icc_sum_Icc_swap, Finset.mul_sum]; refine Finset.sum_le_sum fun τ hτ ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hτ).2
  rw [← Finset.sum_mul, ← mul_assoc, hk, one_sub_mul_sum_Icc_pow_add_eq]
  nlinarith [pow_nonneg hr0 (k + 1), ha τ (hk ▸ hτ)]
private lemma norm_movingAvg_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B) {a : ℕ → E} {t : ℕ}
    (ha : ∀ τ ∈ Finset.Icc 1 t, ‖a τ‖ ≤ B) :
    ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • a τ‖ ≤ B := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le; rw [norm_smul, Real.norm_of_nonneg h1r]
  have hsum : (1 - r) * ‖∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • a τ‖ ≤
      ((1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ)) * B := by
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ ↦ ?_)) h1r
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact mul_le_mul_of_nonneg_left (ha τ hτ) (pow_nonneg hr0 _)
  nlinarith [one_sub_mul_sum_Icc_pow_le_one hr0 hr1 t]
private lemma norm_movingAvg_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℕ → E) (t : ℕ) :
    ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • a τ‖ ^ 2 ≤
      (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * ‖a τ‖ ^ 2 := by
  let w : ℕ → ℝ := fun τ ↦ (1 - r) * r ^ (t - τ)
  have hw : ∀ τ, 0 ≤ w τ := fun _ ↦ mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0 _)
  have htri : ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • a τ‖ ≤
      ∑ τ ∈ Finset.Icc 1 t, Real.sqrt (w τ) * (Real.sqrt (w τ) * ‖a τ‖) := by
    rw [Finset.smul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (hw τ), ← mul_assoc, Real.mul_self_sqrt (hw τ)]
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.Icc 1 t) (fun τ ↦ Real.sqrt (w τ)) (fun τ ↦ Real.sqrt (w τ) * ‖a τ‖))
  rw [show ∑ τ ∈ Finset.Icc 1 t, Real.sqrt (w τ) ^ 2 = (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ)
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ Real.sq_sqrt (hw τ),
    show ∑ τ ∈ Finset.Icc 1 t, (Real.sqrt (w τ) * ‖a τ‖) ^ 2 =
        (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * ‖a τ‖ ^ 2 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [mul_pow, Real.sq_sqrt (hw τ), mul_assoc]] at hcs
  have hrhs : 0 ≤ (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * ‖a τ‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hr1.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _))
  nlinarith [one_sub_mul_sum_Icc_pow_le_one hr0 hr1 t]
private lemma integrable_norm_sq_of_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable Y) (B : ℝ)
    (hB : ∀ ω, ‖Y ω‖ ^ 2 ≤ B) : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
  Integrable.of_bound
    ((continuous_norm.measurable.comp hY).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    B (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB ω)
private lemma sum_integral_movingAvg_sq_le_of_step {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {r c₀ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc₀ : 0 ≤ c₀)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → ℝ} {T : ℕ} (hB : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ B τ)
    (hint_avg : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • X τ ω‖ ^ 2) P)
    (hint_X : ∀ τ ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖X τ ω‖ ^ 2) P)
    (hX : ∀ τ ∈ Finset.Icc 1 T, ∫ ω, ‖X τ ω‖ ^ 2 ∂P ≤ c₀ + B τ) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • X τ ω‖ ^ 2 ∂P ≤
      (T : ℝ) * c₀ + ∑ τ ∈ Finset.Icc 1 T, B τ := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • X τ ω‖ ^ 2 ∂P ≤
        c₀ + (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * B τ := fun t ht ↦ by
    have htT := (Finset.mem_Icc.mp ht).2
    have hi : ∀ τ ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖X τ ω‖ ^ 2) P := fun τ hτ ↦
      hint_X τ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1, (Finset.mem_Icc.mp hτ).2.trans htT⟩)
    have hrhs : Integrable (fun ω ↦ (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * ‖X τ ω‖ ^ 2) P :=
      (integrable_finsetSum _ fun τ hτ ↦ (hi τ hτ).const_mul _).const_mul _
    have havg : ∫ ω, ‖(1 - r) • ∑ τ ∈ Finset.Icc 1 t, (r ^ (t - τ)) • X τ ω‖ ^ 2 ∂P ≤
        (1 - r) * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) * ∫ ω, ‖X τ ω‖ ^ 2 ∂P := by
      refine (integral_mono (hint_avg t ht) hrhs fun _ ↦ norm_movingAvg_sq_le hr0 hr1 _ t).trans_eq
        ?_
      rw [integral_const_mul, integral_finsetSum _ fun τ hτ ↦ (hi τ hτ).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    refine (havg.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ hτ ↦
      mul_le_mul_of_nonneg_left (hX τ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
        (Finset.mem_Icc.mp hτ).2.trans htT⟩)) (pow_nonneg hr0 _)) h1r)).trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, ← mul_assoc]
    nlinarith [one_sub_mul_sum_Icc_pow_le_one hr0 hr1 t]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← Finset.mul_sum]; linarith [one_sub_mul_double_sum_pow_le hr0 hB]
private lemma sum_r_pow_le {q ω_q : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω_q) (hqω : qOmega q ω_q < 1)
    (t : ℕ) : ∑ τ ∈ Finset.Icc 1 t, ((1 + qOmega q ω_q ^ 2) / 2) ^ (t - τ) ≤
      2 / (1 - qOmega q ω_q ^ 2) := by
  have hden := one_sub_qOmega_sq_pos hq hω hqω
  have hgeom := one_sub_mul_sum_Icc_pow_le_one (by positivity)
    (by linarith : (1 + qOmega q ω_q ^ 2) / 2 < 1) t
  rw [show 1 - (1 + qOmega q ω_q ^ 2) / 2 = (1 - qOmega q ω_q ^ 2) / 2 by ring,
    div_mul_eq_mul_div, div_le_iff₀ zero_lt_two] at hgeom
  rw [le_div_iff₀ hden, mul_comm]; linarith
private lemma sum_Icc_sub_succ (g : ℕ → ℝ) :
    ∀ m : ℕ, ∑ t ∈ Finset.Icc 1 (m + 1), (g (t - 1) - g t) = g 0 - g (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_sub_succ g m, Nat.add_sub_cancel]; ring
private lemma continuous_gradient_of_lipschitz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖) : Continuous (gradient f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  have hM : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨δ / max M 1, div_pos hδ hM, fun {y} hxy ↦ ?_⟩; rw [dist_eq_norm] at hxy ⊢
  exact ((hLip y x).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hxy hM).trans_eq (mul_div_cancel₀ δ hM.ne'))

/-- Linearity of `adamPrecond` in the numerator (addition). -/
theorem adamPrecond_add {d : ℕ} (u v vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    adamPrecond (u + v) vHat ε = adamPrecond u vHat ε + adamPrecond v vHat ε := by
  ext i; simp only [PiLp.add_apply, adamPrecond_apply, add_div]
/-- Linearity of `adamPrecond` in the numerator (subtraction). -/
theorem adamPrecond_sub {d : ℕ} (u v vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    adamPrecond (u - v) vHat ε = adamPrecond u vHat ε - adamPrecond v vHat ε := by
  ext i; simp only [PiLp.sub_apply, adamPrecond_apply, sub_div]
/-- Linearity of `adamPrecond` in the numerator (scalar multiplication). -/
theorem adamPrecond_smul {d : ℕ} (c : ℝ) (u vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    adamPrecond (c • u) vHat ε = c • adamPrecond u vHat ε := by
  ext i; simp only [PiLp.smul_apply, smul_eq_mul, adamPrecond_apply, mul_div_assoc]

section SharedVariables

variable {d : ℕ} {Ξ_g Ξ_q : Type*} {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η q ω_q G M σ : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {N T : ℕ}

local notation "maCore" => microAdamCore C Q gradOracle β₁ β₂ ε η θ₁
local notation "maTheta" => microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁
local notation "maErr" => microAdamError C Q gradOracle β₁ β₂ ε η θ₁
local notation "maM" => microAdamM C Q gradOracle β₁ β₂ ε η θ₁
local notation "maV" => microAdamV C Q gradOracle β₁ β₂ ε η θ₁
local notation "maVHat" => microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁
local notation "maGrad" => microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁
local notation "maCompG" => microAdamCompGrad C Q gradOracle β₁ β₂ ε η θ₁
local notation "maZeta" => microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁
local notation "maMPrime" => microAdamMPrime C Q gradOracle β₁ β₂ ε η θ₁
local notation "maBigE" => microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁
local notation "maBigZ" => microAdamBigZ C Q gradOracle β₁ β₂ ε η θ₁
local notation "maDiag" => microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁

/-- Locality of `microAdamCore`: step $m \le n$ depends only on noise draws at indices $< n$. -/
theorem microAdamCore_eq_of_eq_lt (n : ℕ) {ω₁ ω₂ : MicroAdamSample Ξ_g Ξ_q}
    (hω : ∀ k < n, ω₁ k = ω₂ k) {m : ℕ} (hm : m ≤ n) : maCore m ω₁ = maCore m ω₂ := by
  rw [microAdamCore_eq_prefix, microAdamCore_eq_prefix]
  congr 1; funext ⟨k, hk⟩; exact hω k ((Finset.mem_range.mp hk).trans_le hm)
/-- Unrolled geometric moving-average representation of $m_t$. -/
theorem microAdamM_eq_sum (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maM t ω = (1 - β₁) • ∑ τ ∈ Finset.Icc 1 t, (β₁ ^ (t - τ)) • maCompG τ ω := by
  induction t with
  | zero => simp
  | succ t ih => rw [microAdamM_of_pos (by omega), Nat.add_sub_cancel, ih, ← movingAvg_succ]
/-- Step recurrence $m'_{t+1} = \beta_1 m'_t + (1 - \beta_1) g_{t+1}$. -/
theorem microAdamMPrime_succ (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maMPrime (t + 1) ω = β₁ • maMPrime t ω + (1 - β₁) • maGrad (t + 1) ω := movingAvg_succ β₁ _ t
/-- Step recurrence $\mathcal{E}_{t+1} = \beta_1 \mathcal{E}_t + (1 - \beta_1) e_{t+1}$. -/
theorem microAdamBigE_succ (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maBigE (t + 1) ω = β₁ • maBigE t ω + (1 - β₁) • maErr (t + 1) ω := movingAvg_succ β₁ _ t
/-- Step recurrence $\mathcal{Z}_{t+1} = \beta_1 \mathcal{Z}_t + (1 - \beta_1) \zeta_{t+1}$. -/
theorem microAdamBigZ_succ (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maBigZ (t + 1) ω = β₁ • maBigZ t ω + (1 - β₁) • maZeta (t + 1) ω := movingAvg_succ β₁ _ t
/-- Error-feedback conservation $\tilde{g}_t + e_{t+1} = g_t + e_t + \zeta_t$ ($t \ge 1$). -/
theorem microAdamCompGrad_add_error_succ {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maCompG t ω + maErr (t + 1) ω = maGrad t ω + maErr t ω + maZeta t ω := by
  rw [microAdamZeta_of_pos ht]; abel
/-- Exact decomposition $m_t = m'_t + \mathcal{Z}_t + \mathcal{E}_t - \mathcal{E}_{t+1}$. -/
theorem microAdamM_eq_mPrime_add_bigZ_add_sub_bigE (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maM t ω = maMPrime t ω + maBigZ t ω + maBigE t ω - maBigE (t + 1) ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [microAdamM_of_pos (by omega), Nat.add_sub_cancel, ih, microAdamMPrime_succ,
      microAdamBigZ_succ, microAdamBigE_succ (t + 1)]
    have hE := microAdamBigE_succ (C := C) (Q := Q) (gradOracle := gradOracle)
      (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁) t ω
    have hcons := microAdamCompGrad_add_error_succ (C := C) (Q := Q) (gradOracle := gradOracle)
      (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁) (by omega : 1 ≤ t + 1) ω
    rw [show (1 - β₁) • maCompG (t + 1) ω = (1 - β₁) • (maGrad (t + 1) ω + maErr (t + 1) ω +
        maZeta (t + 1) ω) - (1 - β₁) • maErr (t + 2) ω by
      rw [← smul_sub, ← hcons, add_sub_cancel_right]]; nth_rw 2 [hE]; module
/-- Preconditioner difference identity `w / √(vHat_{t-1} + ε) - w / √(vHat_t + ε) = D_t ⊗ w`. -/
theorem adamPrecond_sub_adamPrecond_eq_vecMul_diagDiff {t : ℕ} (ht : 1 ≤ t)
    (w : EuclideanSpace ℝ (Fin d)) (ω : MicroAdamSample Ξ_g Ξ_q) :
    adamPrecond w (maVHat (t - 1) ω) ε - adamPrecond w (maVHat t ω) ε = vecMul (maDiag t ω) w := by
  ext i; rw [PiLp.sub_apply, adamPrecond_apply, adamPrecond_apply, vecMul_apply,
    microAdamDiagDiff_of_pos ht, WithLp.ofLp_toLp]; ring
/-- Cumulative $\ell^1$ telescoping bound $\sum_{t=1}^T \|D_t\|_1 \le d / \sqrt{\epsilon}$. -/
theorem sum_l1Norm_microAdamDiagDiff_le (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (T : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ∑ t ∈ Finset.Icc 1 T, l1Norm (maDiag t ω) ≤ (d : ℝ) / Real.sqrt ε := by
  let vHat := fun s ↦ maVHat s ω
  rcases T with _ | m
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hcoord : ∀ t ∈ Finset.Icc 1 (m + 1), l1Norm (maDiag t ω) =
        ∑ i : Fin d, (1 / Real.sqrt (vHat (t - 1) i + ε) - 1 / Real.sqrt (vHat t i + ε)) := by
      intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp ht).1
      rw [l1Norm_eq_sum_abs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv0 : 0 ≤ vHat k i := microAdamVHat_nonneg hβ₂0 hβ₂1 k ω i
      rw [microAdamDiagDiff_of_pos (by omega), WithLp.ofLp_toLp, Nat.add_sub_cancel, abs_of_nonneg]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt (add_le_add (microAdamVHat_mono k ω i) le_rfl)))
    rw [Finset.sum_congr rfl hcoord, Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ 1 / Real.sqrt ε) fun i _ ↦ ?_).trans_eq
      (by simp [div_eq_mul_inv])
    rw [sum_Icc_sub_succ (fun s ↦ 1 / Real.sqrt (vHat s i + ε)) m]
    change 1 / Real.sqrt (0 + ε) - 1 / Real.sqrt (vHat (m + 1) i + ε) ≤ 1 / Real.sqrt ε
    rw [zero_add]; exact sub_le_self _ (by positivity)
/-- Cumulative squared norm telescoping bound $\sum_{t=1}^T \|D_t\|^2 \le d / \epsilon$. -/
theorem sum_norm_microAdamDiagDiff_sq_le (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (T : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ∑ t ∈ Finset.Icc 1 T, ‖maDiag t ω‖ ^ 2 ≤ (d : ℝ) / ε := by
  let vHat := fun s ↦ maVHat s ω
  rcases T with _ | m
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hcoord : ∀ t ∈ Finset.Icc 1 (m + 1),
        ‖maDiag t ω‖ ^ 2 ≤ ∑ i : Fin d, (1 / (vHat (t - 1) i + ε) - 1 / (vHat t i + ε)) := by
      intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp ht).1
      rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [microAdamDiagDiff_of_pos (by omega), WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
        Nat.add_sub_cancel]
      have hv0 : 0 ≤ vHat k i := microAdamVHat_nonneg hβ₂0 hβ₂1 k ω i
      have h0 : 0 < vHat k i + ε := by linarith
      have hmono : vHat k i + ε ≤ vHat (k + 1) i + ε := add_le_add (microAdamVHat_mono k ω i) le_rfl
      set a := 1 / Real.sqrt (vHat k i + ε); set b := 1 / Real.sqrt (vHat (k + 1) i + ε)
      have hab : b ≤ a := one_div_le_one_div_of_le (Real.sqrt_pos.mpr h0) (Real.sqrt_le_sqrt hmono)
      have ha2 : a ^ 2 = 1 / (vHat k i + ε) := by
        dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt h0.le]
      have hb2 : b ^ 2 = 1 / (vHat (k + 1) i + ε) := by
        dsimp [b]; rw [div_pow, one_pow, Real.sq_sqrt (h0.le.trans hmono)]
      linarith [sq_nonneg (a - b), mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ b)]
    refine (Finset.sum_le_sum hcoord).trans ?_; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ 1 / ε) fun i _ ↦ ?_).trans_eq
      (by simp [div_eq_mul_inv])
    rw [sum_Icc_sub_succ (fun s ↦ 1 / (vHat s i + ε)) m]
    have hv_nn : 0 ≤ vHat (m + 1) i := microAdamVHat_nonneg hβ₂0 hβ₂1 (m + 1) ω i
    change 1 / (0 + ε) - 1 / (vHat (m + 1) i + ε) ≤ 1 / ε
    rw [zero_add]; exact sub_le_self _ (one_div_nonneg.mpr (by linarith))
/-- Pointwise norm bound $\|m'_t\| \le G$ on the uncompressed gradient moving average for $t \le
N$. -/
theorem norm_microAdamMPrime_le [MeasurableSpace Ξ_g] {μ_g : Measure Ξ_g}
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) {t : ℕ} (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maMPrime t ω‖ ≤ G :=
  norm_movingAvg_le hβ₁0 hβ₁1 hGrad.1 fun τ hτ ↦ hGrad.2.2.2 τ
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1, (Finset.mem_Icc.mp hτ).2.trans htN⟩) ω
/-- True gradient norm bound $\|\nabla f(\theta_t)\| \le G$ along $1 \le t \le N$. -/
theorem norm_gradient_theta_le [MeasurableSpace Ξ_g] {μ_g : Measure Ξ_g} [IsProbabilityMeasure μ_g]
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖gradient f (maTheta t ω)‖ ≤ G := by
  let θ := maTheta t ω
  have hg_bdd : ∀ ξ : Ξ_g, ‖gradOracle t ξ θ‖ ≤ G := fun ξ ↦ by
    let ω' : MicroAdamSample Ξ_g Ξ_q := fun k ↦ if k = t - 1 then (ξ, (ω k).2) else ω k
    have hθ : maTheta t ω' = θ := congrArg Prod.fst (microAdamCore_eq_of_eq_lt (t - 1)
      (ω₁ := ω') (ω₂ := ω) (fun k hk ↦ by simp [ω', Nat.ne_of_lt hk]) le_rfl)
    have hg : maGrad t ω' = gradOracle t ξ θ := by rw [microAdamGrad_of_pos ht1, hθ]; simp [ω']
    rw [← hg]; exact hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω'
  rw [← (hGrad.2.2.1 t ht1 htN θ).2]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const G) (ae_of_all _ hg_bdd)).trans_eq
    (by simp [integral_const]))
/-- One-step squared norm contraction for the quantized error-feedback buffer $e_{t+1}$. -/
theorem norm_microAdamError_succ_sq_le_step [MeasurableSpace Ξ_q] {μ_q : Measure Ξ_q}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maErr (t + 1) ω‖ ^ 2 ≤ ((1 + qOmega q ω_q ^ 2) / 2) * ‖maErr t ω‖ ^ 2 +
      (2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2)) * ‖maGrad t ω‖ ^ 2 := by
  have hden := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω; have h1ω : 0 ≤ 1 + ω_q := by linarith [hQ.1]
  let g := maGrad t ω; let e := maErr t ω
  have hpt : ‖maErr (t + 1) ω‖ ≤ qOmega q ω_q * (‖e‖ + ‖g‖) := by
    rw [microAdamError_succ ht, microAdamCompGrad_of_pos ht]
    have h1 : ‖Q (ω (t - 1)).2 (e + g - C (g + e))‖ ≤ (1 + ω_q) * ‖C (g + e) - (g + e)‖ := by
      simpa only [show e + g - C (g + e) = -(C (g + e) - (g + e)) by abel, norm_neg] using
        hQ.norm_apply_le (ω (t - 1)).2 (e + g - C (g + e))
    exact (h1.trans (mul_le_mul_of_nonneg_left ((hC.2.2.2 _).trans (mul_le_mul_of_nonneg_left
      (show ‖g + e‖ ≤ ‖e‖ + ‖g‖ by rw [add_comm]; exact norm_add_le e g) hC.2.1)) h1ω)).trans_eq
      (by rw [qOmega_def]; ring)
  have hsq : ‖maErr (t + 1) ω‖ ^ 2 ≤ qOmega q ω_q ^ 2 * (‖e‖ + ‖g‖) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hpt 2
  set θ := qOmega q ω_q ^ 2
  have hdiff : 0 ≤ 2 * (1 - θ) * (((1 + θ) / 2) * ‖e‖ ^ 2 + (2 * θ / (1 - θ)) * ‖g‖ ^ 2 -
      θ * (‖e‖ + ‖g‖) ^ 2) := by
    rw [show 2 * (1 - θ) * (((1 + θ) / 2) * ‖e‖ ^ 2 + (2 * θ / (1 - θ)) * ‖g‖ ^ 2 -
        θ * (‖e‖ + ‖g‖) ^ 2) = ((1 - θ) * ‖e‖ - 2 * θ * ‖g‖) ^ 2 + 2 * θ * (1 - θ) * ‖g‖ ^ 2 by
      have hne : 1 - θ ≠ 0 := hden.ne'; field_simp [hne]; ring]; positivity
  linarith [nonneg_of_mul_nonneg_right hdiff (by linarith : 0 < 2 * (1 - θ))]
private lemma norm_microAdamError_succ_sq_le_sum [MeasurableSpace Ξ_q] {μ_q : Measure Ξ_q}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hqω : qOmega q ω_q < 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ∀ t : ℕ, ‖maErr (t + 1) ω‖ ^ 2 ≤ (2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2)) *
      ∑ τ ∈ Finset.Icc 1 t, ((1 + qOmega q ω_q ^ 2) / 2) ^ (t - τ) * ‖maGrad τ ω‖ ^ 2
  | 0 => by simp
  | t + 1 => by
    let r := (1 + qOmega q ω_q ^ 2) / 2; let c := 2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2)
    have hstep := norm_microAdamError_succ_sq_le_step (C := C) (Q := Q) (gradOracle := gradOracle)
      (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁) hC hQ hqω (by omega : 1 ≤ t + 1) ω
    refine (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left
      (norm_microAdamError_succ_sq_le_sum hC hQ hqω ω t) (by positivity)) le_rfl)).trans_eq ?_
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, mul_add,
      ← mul_assoc r c, mul_comm r c, mul_assoc c r, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [show t + 1 - τ = t - τ + 1 by have := (Finset.mem_Icc.mp hτ).2; omega, pow_succ']; ring

section MeasurableBounds
variable [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q] {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
/-- Borel measurability of $m'_t$. -/
theorem measurable_microAdamMPrime (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) : Measurable (maMPrime t) :=
  (Finset.measurable_sum _ fun τ _ ↦
    (measurable_microAdamGrad hC hQ hg τ).const_smul (β₁ ^ (t - τ))).const_smul (1 - β₁)
/-- Borel measurability of $\mathcal{E}_t$. -/
theorem measurable_microAdamBigE (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) : Measurable (maBigE t) :=
  (Finset.measurable_sum _ fun τ _ ↦
    (measurable_microAdamError hC hQ hg τ).const_smul (β₁ ^ (t - τ))).const_smul (1 - β₁)
/-- Borel measurability of $\mathcal{Z}_t$. -/
theorem measurable_microAdamBigZ (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) : Measurable (maBigZ t) :=
  (Finset.measurable_sum _ fun τ _ ↦
    (measurable_microAdamZeta hC hQ hg τ).const_smul (β₁ ^ (t - τ))).const_smul (1 - β₁)
/-- Pointwise squared norm bound on the error-feedback buffer $e_t$ for $t \le N + 1$. -/
theorem norm_microAdamError_sq_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht : t ≤ N + 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maErr t ω‖ ^ 2 ≤ 4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2 := by
  have hden := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω
  rcases t with _ | s
  · rw [microAdamError_zero, norm_zero, zero_pow two_ne_zero]; positivity
  · have hsN : s ≤ N := Nat.le_of_succ_le_succ ht; set r := (1 + qOmega q ω_q ^ 2) / 2
    have hc : 0 ≤ 2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) := by positivity
    have h1 : ‖maErr (s + 1) ω‖ ^ 2 ≤ (2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2)) *
        (∑ τ ∈ Finset.Icc 1 s, r ^ (s - τ)) * G ^ 2 := by
      rw [mul_assoc, Finset.sum_mul]
      exact (norm_microAdamError_succ_sq_le_sum hC hQ hqω ω s).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (hGrad.2.2.2 τ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
            (Finset.mem_Icc.mp hτ).2.trans hsN⟩) ω) 2) (by positivity)) hc)
    refine (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_r_pow_le hC.2.1 hQ.1 hqω s) hc) (sq_nonneg G))).trans_eq ?_
    have hne := hden.ne'; field_simp [hne]; ring
/-- Pointwise unsquared error norm bound $\|e_t\| \le 2 q_\omega G / (1 - q_\omega^2)$. -/
theorem norm_microAdamError_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht : t ≤ N + 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maErr t ω‖ ≤ 2 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G := by
  have := qOmega_nonneg hC.2.1 hQ.1; have hden := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω
  have := hGrad.1; have hrhs_nn : 0 ≤ 2 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G := by positivity
  have hsq := (norm_microAdamError_sq_le hC hQ hGrad hqω ht ω).trans_eq
    (show 4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2 =
      (2 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G) ^ 2 by
        have hne := hden.ne'; field_simp [hne]; ring)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hsq
/-- Moving-average error bound $\|\mathcal{E}_t\| \le 2 q_\omega G / (1 - q_\omega^2)$. -/
theorem norm_microAdamBigE_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht : t ≤ N + 1)
    (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maBigE t ω‖ ≤ 2 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G := by
  have := qOmega_nonneg hC.2.1 hQ.1; have := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω; have := hGrad.1
  exact norm_movingAvg_le hβ₁0 hβ₁1 (by positivity) fun _ hτ ↦
    norm_microAdamError_le hC hQ hGrad hqω ((Finset.mem_Icc.mp hτ).2.trans ht) ω
/-- Pointwise norm bound $\|\zeta_t\| \le C_2 G$ on the error quantization noise for $t \le N$. -/
theorem norm_microAdamZeta_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maZeta t ω‖ ≤ constC2 q ω_q * G := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using mul_nonneg (constC2_nonneg hC.2.1 hQ.1 hqω) hGrad.1
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0; let g := maGrad t ω; let e := maErr t ω
    have hg := hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω
    have he := norm_microAdamError_le hC hQ hGrad hqω (htN.trans (Nat.le_succ N)) ω
    rw [microAdamZeta_of_pos ht1, microAdamError_succ ht1, microAdamCompGrad_of_pos ht1]
    refine (hQ.2.2.2 _ _).trans ?_; rw [show e + g - C (g + e) = -(C (g + e) - (g + e)) by abel,
      norm_neg, constC2_def]
    exact (mul_le_mul_of_nonneg_left ((hC.2.2.2 _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le g e).trans (add_le_add hg he)) hC.2.1)) hQ.1).trans_eq (by ring)
/-- Pointwise norm bound $\|\mathcal{Z}_t\| \le C_2 G$ on the moving-average quantization noise
for $t \le N$. -/
theorem norm_microAdamBigZ_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N)
    (ω : MicroAdamSample Ξ_g Ξ_q) : ‖maBigZ t ω‖ ≤ constC2 q ω_q * G :=
  norm_movingAvg_le hβ₁0 hβ₁1 (mul_nonneg (constC2_nonneg hC.2.1 hQ.1 hqω) hGrad.1)
    fun _ hτ ↦ norm_microAdamZeta_le hC hQ hGrad hqω ((Finset.mem_Icc.mp hτ).2.trans htN) ω
/-- Pointwise squared norm bound on the compressed error-corrected gradient $\tilde{g}_t$. -/
theorem norm_microAdamCompGrad_sq_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maCompG t ω‖ ^ 2 ≤
      4 * (1 + q ^ 2) * (1 + qOmega q ω_q ^ 2) ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2 := by
  have hden := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω
  let g := maGrad t ω; let e := maErr t ω; rw [microAdamCompGrad_of_pos ht1]
  have h1 : ‖C (g + e)‖ ^ 2 ≤ 2 * (1 + q ^ 2) * ‖g + e‖ ^ 2 := by
    have htri : ‖C (g + e)‖ ≤ ‖C (g + e) - (g + e)‖ + ‖g + e‖ := by
      simpa only [sub_add_cancel] using norm_add_le (C (g + e) - (g + e)) (g + e)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      pow_le_pow_left₀ (norm_nonneg _) (hC.2.2.2 (g + e)) 2,
      sq_nonneg (‖C (g + e) - (g + e)‖ - ‖g + e‖)]
  have h2 : ‖g + e‖ ^ 2 ≤
      2 * (G ^ 2 + 4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2) := by
    nlinarith [norm_microAdamError_sq_le hC hQ hGrad hqω (htN.trans (Nat.le_succ N)) ω,
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le g e) 2, sq_nonneg (‖g‖ - ‖e‖),
      pow_le_pow_left₀ (norm_nonneg _) (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω) 2]
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
  have hne := hden.ne'; field_simp [hne]; ring
private lemma microAdamV_and_vHat_apply_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hqω : qOmega q ω_q < 1) (ω : MicroAdamSample Ξ_g Ξ_q)
    (i : Fin d) : ∀ t ≤ N,
      maV t ω i ≤ 4 * (1 + qOmega q ω_q ^ 2) ^ 3 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2 ∧
      maVHat t ω i ≤ 4 * (1 + qOmega q ω_q ^ 2) ^ 3 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2
  | 0, _ => ⟨by rw [microAdamV_zero, PiLp.zero_apply]; positivity,
      by rw [microAdamVHat_zero, PiLp.zero_apply]; positivity⟩
  | t + 1, htN => by
    obtain ⟨_, hvHat_prev⟩ := microAdamV_and_vHat_apply_le hC hQ hGrad hβ₂0 hβ₂1 hqω ω i
      t (Nat.le_of_succ_le htN)
    set B := 4 * (1 + qOmega q ω_q ^ 2) ^ 3 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2
    have hq_le : q ^ 2 ≤ qOmega q ω_q ^ 2 := by
      rw [qOmega_def]; exact pow_le_pow_left₀ hC.2.1 (by nlinarith [hC.2.1, hQ.1]) 2
    have hg_sq : (maCompG (t + 1) ω i) ^ 2 ≤ B := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm (maCompG (t + 1) ω) i) 2
      rw [sq_abs] at h1
      exact (h1.trans (norm_microAdamCompGrad_sq_le hC hQ hGrad hqω (by omega) htN ω)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (qOmega q ω_q)]) (sq_nonneg _)) (sq_nonneg G))
    have hv : maV (t + 1) ω i ≤ B := by
      rw [microAdamV_of_pos (by omega)]
      simp only [Nat.add_sub_cancel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply]
      nlinarith
    refine ⟨hv, ?_⟩; rw [microAdamVHat_of_pos (by omega), vecMaxEntry_apply, Nat.add_sub_cancel]
    exact max_le hv hvHat_prev
/-- Coordinatewise upper bound on the AMSGrad second-moment maximum $\hat{v}_{t,i}$ for
$t \le N$. -/
theorem microAdamVHat_apply_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N)
    (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d) :
    maVHat t ω i ≤ 4 * (1 + qOmega q ω_q ^ 2) ^ 3 / (1 - qOmega q ω_q ^ 2) ^ 2 * G ^ 2 :=
  (microAdamV_and_vHat_apply_le hC hQ hGrad hβ₂0 hβ₂1 hqω ω i t htN).2
/-- Preconditioner denominator bound $\sqrt{\hat{v}_{t,i} + \epsilon} \le C_0$. -/
theorem sqrt_microAdamVHat_add_le_constC0
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N)
    (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d) :
    Real.sqrt (maVHat t ω i + ε) ≤ constC0 q ω_q G ε := by
  rw [constC0_def]
  exact Real.sqrt_le_sqrt (by linarith [microAdamVHat_apply_le hC hQ hGrad hβ₂0 hβ₂1 hqω htN ω i])

section ProbabilityBounds
variable [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
local notation "maP" => microAdamMeasure μ_g μ_q
/-- Integrability of $\|g_t\|^2$ on `microAdamMeasure` for $t \le N$. -/
theorem integrable_norm_microAdamGrad_sq (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G) {t : ℕ} (htN : t ≤ N) :
    Integrable (fun ω ↦ ‖maGrad t ω‖ ^ 2) maP := by
  refine integrable_norm_sq_of_le (measurable_microAdamGrad hC hQ hGrad.2.1 t) (G ^ 2) fun ω ↦ ?_
  by_cases ht0 : t = 0
  · subst ht0; simp [sq_nonneg G]
  · exact pow_le_pow_left₀ (norm_nonneg _)
      (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht0, htN⟩) ω) 2
/-- Integrability of $\|\nabla f(\theta_t)\|^2$ on `microAdamMeasure` for $1 \le t \le N$. -/
theorem integrable_norm_gradient_theta_sq (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) : Integrable (fun ω ↦ ‖gradient f (maTheta t ω)‖ ^ 2) maP :=
  integrable_norm_sq_of_le ((continuous_gradient_of_lipschitz hLip).measurable.comp
    (measurable_microAdamTheta hC hQ hGrad.2.1 t)) (G ^ 2) fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_theta_le hGrad ht1 htN ω) 2
/-- Integrability of $\|g_t - \nabla f(\theta_t)\|^2$ on `microAdamMeasure` for $1 \le t \le N$. -/
theorem integrable_norm_grad_sub_gradient_sq
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    Integrable (fun ω ↦ ‖maGrad t ω - gradient f (maTheta t ω)‖ ^ 2) maP :=
  integrable_norm_sq_of_le ((measurable_microAdamGrad hC hQ hGrad.2.1 t).sub
    ((continuous_gradient_of_lipschitz hLip).measurable.comp
      (measurable_microAdamTheta hC hQ hGrad.2.1 t))) ((2 * G) ^ 2) fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
      linarith [hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω,
        norm_gradient_theta_le hGrad ht1 htN ω])) 2
/-- Integrability of $\|m'_t\|^2$ on `microAdamMeasure` for $0 \le \beta_1 < 1$ and $t \le N$. -/
theorem integrable_norm_microAdamMPrime_sq
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) {t : ℕ} (htN : t ≤ N) :
    Integrable (fun ω ↦ ‖maMPrime t ω‖ ^ 2) maP :=
  integrable_norm_sq_of_le (measurable_microAdamMPrime hC hQ hGrad.2.1 t) (G ^ 2) fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_microAdamMPrime_le hGrad hβ₁0 hβ₁1 htN ω) 2
/-- Integrability of $\|e_t\|^2$ on `microAdamMeasure` for $t \le N + 1$. -/
theorem integrable_norm_microAdamError_sq
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht : t ≤ N + 1) : Integrable (fun ω ↦ ‖maErr t ω‖ ^ 2) maP :=
  integrable_norm_sq_of_le (measurable_microAdamError hC.1 hQ.2.1.measurable hGrad.2.1 t) _
    (norm_microAdamError_sq_le hC hQ hGrad hqω ht)
/-- Integrability of $\|\mathcal{E}_t\|^2$ on `microAdamMeasure` for $t \le N + 1$. -/
theorem integrable_norm_microAdamBigE_sq
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht : t ≤ N + 1) :
    Integrable (fun ω ↦ ‖maBigE t ω‖ ^ 2) maP :=
  integrable_norm_sq_of_le (measurable_microAdamBigE hC.1 hQ.2.1.measurable hGrad.2.1 t) _ fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_microAdamBigE_le hC hQ hGrad hβ₁0 hβ₁1 hqω ht ω) 2
/-- Integrability of $\|D_t\|_1$ on `microAdamMeasure`. -/
theorem integrable_l1Norm_microAdamDiagDiff
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t)))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (t : ℕ) :
    Integrable (fun ω ↦ l1Norm (maDiag t ω)) maP := by
  refine Integrable.of_bound (continuous_l1Norm.measurable.comp
    (measurable_microAdamDiagDiff hC hQ hg t)).stronglyMeasurable.aestronglyMeasurable
    ((d : ℝ) / Real.sqrt ε) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (l1Norm_nonneg _)]
  by_cases ht0 : t = 0
  · subst ht0; rw [microAdamDiagDiff_zero, l1Norm_def, WithLp.ofLp_zero, WithLp.toLp_zero,
      norm_zero]; positivity
  · exact (Finset.single_le_sum (f := fun s ↦ l1Norm (maDiag s ω)) (fun _ _ ↦ l1Norm_nonneg _)
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht0, le_rfl⟩)).trans
      (sum_l1Norm_microAdamDiagDiff_le hβ₂0 hβ₂1 hε t ω)
/-- Integrability of $\|D_t\|^2$ on `microAdamMeasure`. -/
theorem integrable_norm_microAdamDiagDiff_sq
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t)))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (t : ℕ) :
    Integrable (fun ω ↦ ‖maDiag t ω‖ ^ 2) maP := by
  refine integrable_norm_sq_of_le (measurable_microAdamDiagDiff hC hQ hg t) ((d : ℝ) / ε) fun ω ↦ ?_
  by_cases ht0 : t = 0
  · subst ht0; rw [microAdamDiagDiff_zero, norm_zero, zero_pow two_ne_zero]; positivity
  · exact (Finset.single_le_sum (f := fun s ↦ ‖maDiag s ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht0, le_rfl⟩)).trans
      (sum_norm_microAdamDiagDiff_sq_le hβ₂0 hβ₂1 hε t ω)
/-- Expected cumulative $\ell^1$ preconditioner-difference bound $\mathbb{E}[\sum_{t=1}^T
\|D_t\|_1] \le d / \sqrt{\epsilon}$. -/
theorem integral_l1Norm_microAdamDiagDiff_sum_le
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t)))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T, l1Norm (maDiag t ω)) ∂maP ≤ (d : ℝ) / Real.sqrt ε :=
  (integral_mono (integrable_finsetSum _ fun t _ ↦
      integrable_l1Norm_microAdamDiagDiff hC hQ hg hβ₂0 hβ₂1 hε t) (integrable_const _)
    (sum_l1Norm_microAdamDiagDiff_le hβ₂0 hβ₂1 hε T)).trans_eq (by simp [integral_const])
/-- Expected cumulative squared norm preconditioner-difference bound $\mathbb{E}[\sum_{t=1}^T
\|D_t\|^2] \le d / \epsilon$. -/
theorem integral_norm_microAdamDiagDiff_sq_sum_le
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t)))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T, ‖maDiag t ω‖ ^ 2) ∂maP ≤ (d : ℝ) / ε :=
  (integral_mono (integrable_finsetSum _ fun t _ ↦
      integrable_norm_microAdamDiagDiff_sq hC hQ hg hβ₂0 hβ₂1 hε t) (integrable_const _)
    (sum_norm_microAdamDiagDiff_sq_le hβ₂0 hβ₂1 hε T)).trans_eq (by simp [integral_const])
/-- Pythagorean variance identity $\mathbb{E}\|g_t\|^2 = \mathbb{E}\|g_t - \nabla f(\theta_t)\|^2
+ \mathbb{E}\|\nabla f(\theta_t)\|^2$. -/
theorem integral_norm_grad_sq_eq (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, ‖maGrad t ω‖ ^ 2 ∂maP = ∫ ω, ‖maGrad t ω - gradient f (maTheta t ω)‖ ^ 2 ∂maP +
      ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP := by
  let U : (Finset.range (t - 1) → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d) :=
    fun h ↦ gradient f ((microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h).1)
  have hU_eq : ∀ ω, U ((Finset.range (t - 1)).restrict ω) = gradient f (maTheta t ω) := fun _ ↦ by
    dsimp [U]; rw [← microAdamCore_eq_prefix, ← microAdamTheta_def]
  have hU_meas : StronglyMeasurable U := ((continuous_gradient_of_lipschitz hLip).measurable.comp
    (measurable_microAdamCorePrefix hC hQ hGrad.2.1 (t - 1)).fst).stronglyMeasurable
  have hU_bdd : ∀ h, ‖U h‖ ≤ G := fun h ↦ by
    let ω₀ : MicroAdamSample Ξ_g Ξ_q := fun k ↦ if hk : k < t - 1 then
      h ⟨k, Finset.mem_range.mpr hk⟩ else (Classical.choice (Measure.nonempty_of_neZero μ_g),
        Classical.choice (Measure.nonempty_of_neZero μ_q))
    have hrest : (Finset.range (t - 1)).restrict ω₀ = h := by
      funext ⟨k, hk⟩; simp [ω₀, Finset.mem_range.mp hk]
    rw [← hrest, hU_eq]; exact norm_gradient_theta_le hGrad ht1 htN ω₀
  have horth := integral_inner_prefix_grad_eq (μ_g := μ_g) (μ_q := μ_q) hC hQ hLip hGrad
    ht1 htN U hU_meas hU_bdd; simp_rw [hU_eq, real_inner_self_eq_norm_sq] at horth
  let gSub := fun ω ↦ ‖maGrad t ω - gradient f (maTheta t ω)‖ ^ 2
  let gTh := fun ω ↦ ‖gradient f (maTheta t ω)‖ ^ 2
  let gIn := fun ω ↦ ⟪gradient f (maTheta t ω), maGrad t ω⟫_ℝ
  have hexp : ∀ ω, ‖maGrad t ω‖ ^ 2 = (gSub ω + gTh ω) + 2 * (gIn ω - gTh ω) := fun ω ↦ by
    have h1 := norm_add_sq_real (maGrad t ω - gradient f (maTheta t ω)) (gradient f (maTheta t ω))
    rw [sub_add_cancel, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at h1
    dsimp [gSub, gTh, gIn]; linarith
  have hint_sub : Integrable gSub maP :=
    integrable_norm_grad_sub_gradient_sq (μ_q := μ_q) hC hQ hLip hGrad ht1 htN
  have hint_gf : Integrable gTh maP :=
    integrable_norm_gradient_theta_sq (μ_q := μ_q) hC hQ hLip hGrad ht1 htN
  have hint_in : Integrable gIn maP :=
    Integrable.of_bound ((((continuous_gradient_of_lipschitz hLip).measurable.comp
      (measurable_microAdamTheta hC hQ hGrad.2.1 t)).stronglyMeasurable.inner
      (measurable_microAdamGrad hC hQ hGrad.2.1 t).stronglyMeasurable)).aestronglyMeasurable
      (G * G) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_gradient_theta_le hGrad ht1 htN ω)
            (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω) (norm_nonneg _) hGrad.1))
  have h12 : Integrable (fun ω ↦ gSub ω + gTh ω) maP := hint_sub.add hint_gf
  have h34 : Integrable (fun ω ↦ 2 * (gIn ω - gTh ω)) maP := (hint_in.sub hint_gf).const_mul 2
  simp_rw [hexp]; rw [integral_add h12 h34, integral_add hint_sub hint_gf, integral_const_mul,
    integral_sub hint_in hint_gf]; dsimp [gIn, gTh]; rw [horth, sub_self, mul_zero, add_zero]
/-- Second-moment upper bound $\mathbb{E}\|g_t\|^2 \le \sigma^2 + \mathbb{E}\|\nabla
f(\theta_t)\|^2$. -/
theorem integral_norm_grad_sq_le (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, ‖maGrad t ω‖ ^ 2 ∂maP ≤ σ ^ 2 + ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP := by
  rw [integral_norm_grad_sq_eq hC hQ hLip hGrad ht1 htN]
  linarith [hVar.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩)]
/-- Cumulative expected squared norm bound on the uncompressed gradient moving average $m'_t$. -/
theorem sum_integral_norm_microAdamMPrime_sq_le
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hTN : T ≤ N) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖maMPrime t ω‖ ^ 2 ∂maP ≤
      (T : ℝ) * σ ^ 2 + ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP := by
  simp_rw [microAdamMPrime_def]
  exact sum_integral_movingAvg_sq_le_of_step hβ₁0 hβ₁1 (sq_nonneg σ)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun t ht ↦ by
      simpa only [← microAdamMPrime_def] using integrable_norm_microAdamMPrime_sq hC hQ hGrad
        hβ₁0 hβ₁1 ((Finset.mem_Icc.mp ht).2.trans hTN))
    (fun τ hτ ↦ integrable_norm_microAdamGrad_sq hC hQ hGrad ((Finset.mem_Icc.mp hτ).2.trans hTN))
    (fun τ hτ ↦ integral_norm_grad_sq_le hC hQ hLip hGrad hVar (Finset.mem_Icc.mp hτ).1
      ((Finset.mem_Icc.mp hτ).2.trans hTN))
/-- Expected squared norm bound on the error-feedback buffer $e_{t+1}$ in terms of $\sigma^2$ and
past gradients. -/
theorem integral_norm_microAdamError_succ_sq_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N) :
    ∫ ω, ‖maErr (t + 1) ω‖ ^ 2 ∂maP ≤ 4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * σ ^ 2 +
      2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) *
        ∑ τ ∈ Finset.Icc 1 t, ((1 + qOmega q ω_q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖gradient f (maTheta τ ω)‖ ^ 2 ∂maP := by
  set r := (1 + qOmega q ω_q ^ 2) / 2; set c := 2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2)
  have hden := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω; have hc : 0 ≤ c := by positivity
  have hint_lhs := integrable_norm_microAdamError_sq hC hQ hGrad hqω (Nat.succ_le_succ htN)
  have hint_rhs : Integrable (fun ω ↦ c * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) *
      ‖maGrad τ ω‖ ^ 2) maP := (integrable_finsetSum _ fun τ hτ ↦
    (integrable_norm_microAdamGrad_sq hC.1 hQ.2.1.measurable hGrad
      ((Finset.mem_Icc.mp hτ).2.trans htN)).const_mul _).const_mul _
  have h1 : ∫ ω, ‖maErr (t + 1) ω‖ ^ 2 ∂maP ≤ c * ∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ) *
      (σ ^ 2 + ∫ ω, ‖gradient f (maTheta τ ω)‖ ^ 2 ∂maP) := by
    refine ((integral_mono hint_lhs hint_rhs fun ω ↦
      norm_microAdamError_succ_sq_le_sum hC hQ hqω ω t).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left
        (integral_norm_grad_sq_le hC.1 hQ.2.1.measurable hLip hGrad hVar
          (Finset.mem_Icc.mp hτ).1 ((Finset.mem_Icc.mp hτ).2.trans htN)) (by positivity)) hc)
    rw [integral_const_mul, integral_finsetSum _ fun τ hτ ↦
      (integrable_norm_microAdamGrad_sq hC.1 hQ.2.1.measurable hGrad
        ((Finset.mem_Icc.mp hτ).2.trans htN)).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add] at h1
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_r_pow_le hC.2.1 hQ.1 hqω t) hc) (sq_nonneg σ)
  have h3 : c * (2 / (1 - qOmega q ω_q ^ 2)) * σ ^ 2 =
      4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * σ ^ 2 := by
    dsimp [c]; have hne := hden.ne'; field_simp [hne]; ring
  linarith [show c * ((∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ)) * σ ^ 2) =
    c * (∑ τ ∈ Finset.Icc 1 t, r ^ (t - τ)) * σ ^ 2 by ring]
private lemma sum_Icc_pred_eq {M₀ : Type*} [AddCommMonoid M₀] (K : ℕ → M₀) (h0 : K 0 = 0) :
    ∀ m : ℕ, ∑ τ ∈ Finset.Icc 1 (m + 1), K (τ - 1) = ∑ s ∈ Finset.Icc 1 m, K s
  | 0 => by simp [h0]
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_pred_eq K h0 m,
      Finset.sum_Icc_succ_top (Nat.succ_pos m)]; rfl
/-- Cumulative expected squared norm bound on the moving-average error buffer $\mathcal{E}_t$. -/
theorem sum_integral_norm_microAdamBigE_sq_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hqω : qOmega q ω_q < 1) (hTN : T ≤ N) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖maBigE t ω‖ ^ 2 ∂maP ≤
      4 * (T : ℝ) * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * σ ^ 2 +
        4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP := by
  set r := (1 + qOmega q ω_q ^ 2) / 2; set c := 2 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2)
  set cσ := 4 * qOmega q ω_q ^ 2 / (1 - qOmega q ω_q ^ 2) ^ 2 * σ ^ 2
  let A : ℕ → ℝ := fun u ↦ ∫ ω, ‖gradient f (maTheta u ω)‖ ^ 2 ∂maP
  let K : ℕ → ℝ := fun s ↦ ∑ u ∈ Finset.Icc 1 s, r ^ (s - u) * A u
  have hden := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω; have hr0 : 0 ≤ r := by positivity
  have hc : 0 ≤ c := by positivity
  have hA_nn : ∀ u, 0 ≤ A u := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hK_nn : ∀ s, 0 ≤ K s := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr0 _) (hA_nn _)
  have h1 := sum_integral_movingAvg_sq_le_of_step hβ₁0 hβ₁1 (c₀ := cσ) (by positivity)
    (X := fun τ ↦ maErr τ) (B := fun τ ↦ c * K (τ - 1)) (fun _ _ ↦ mul_nonneg hc (hK_nn _))
    (fun t ht ↦ by
      simpa only [← microAdamBigE_def] using integrable_norm_microAdamBigE_sq hC hQ hGrad hβ₁0
        hβ₁1 hqω (((Finset.mem_Icc.mp ht).2.trans hTN).trans (Nat.le_succ N)))
    (fun τ hτ ↦ integrable_norm_microAdamError_sq hC hQ hGrad hqω
      (((Finset.mem_Icc.mp hτ).2.trans hTN).trans (Nat.le_succ N)))
    (fun τ hτ ↦ by
      rcases τ with _ | s
      · exact absurd (Finset.mem_Icc.mp hτ).1 (by omega)
      · simpa only [Nat.add_sub_cancel] using integral_norm_microAdamError_succ_sq_le hC hQ hLip
          hGrad hVar hqω (by linarith [(Finset.mem_Icc.mp hτ).2, hTN] : s ≤ N))
  simp_rw [← microAdamBigE_def, ← Finset.mul_sum] at h1
  have hK_shift : ∑ τ ∈ Finset.Icc 1 T, K (τ - 1) ≤ ∑ s ∈ Finset.Icc 1 T, K s := by
    rcases T with _ | m; · simp
    rw [sum_Icc_pred_eq K (by simp [K]) m, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    linarith [hK_nn (m + 1)]
  have hK_sum : ∑ s ∈ Finset.Icc 1 T, K s ≤
      (2 / (1 - qOmega q ω_q ^ 2)) * ∑ t ∈ Finset.Icc 1 T, A t := by
    have hdbl := one_sub_mul_double_sum_pow_le hr0 (T := T) (a := A) fun u _ ↦ hA_nn u
    rw [show 1 - r = (1 - qOmega q ω_q ^ 2) / 2 by change 1 - (1 + qOmega q ω_q ^ 2) / 2 = _; ring,
      div_mul_eq_mul_div, div_le_iff₀ zero_lt_two] at hdbl
    change ∑ s ∈ Finset.Icc 1 T, K s ≤ _; rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
  refine (h1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hK_shift.trans hK_sum) hc))).trans_eq ?_
  dsimp only [cσ, c]; have hne := hden.ne'; field_simp [hne]; ring
end ProbabilityBounds
end MeasurableBounds
end SharedVariables
end Papers.arxiv_2405_15593
