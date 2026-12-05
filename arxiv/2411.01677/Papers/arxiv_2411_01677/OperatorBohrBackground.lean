module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Operator valued analogues of multidimensional refined Bohr's inequalities",
   arXiv:2411.01677, https://arxiv.org/abs/2411.01677. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Operator-Valued and Scalar Background for Refined Bohr Inequalities

This module formalizes the one-variable scalar and operator-valued background results cited in
Sections 2 and 4 of Allu, Biswas, and Mandal ("Operator valued analogues of multidimensional
refined Bohr's inequalities", `arXiv:2411.01677v1`), under standard Lean axioms only:

- Operator-valued Taylor coefficients at the origin (`taylorCoeffZeroOp`) and the operator disk
  Schur class `IsOpDiskSchur` on `Metric.ball (0 : ℂ) 1 → (H →L[ℂ] H)`.
- Ponnusamy et al. refined Bohr inequality (`ponnusamy_theoremB`) and sharpness of both
  constants `1 / (2 + |a₀|)` and `1 / (1 + |a₀|)`.
- Ponnusamy et al. `Theorem C(a)` and `Theorem C(b)`: sound versions under `f 0 = 0` together with
  formal disproofs of the literal printed statements (where `f 0 = 0` was omitted in `(a)` and the
  quadratic index starts at `k = 0` in `(b)`).
- Carlson coefficient bounds (`carlson_odd_le`, `carlson_even_le`, Lemma 4.3).
- Allu–Halder Schwarz–Pick operator bound (`operator_schwarz_pick_norm_le`, Lemma 4.2).
- Popescu operator coefficient bound `(4.5)` (`popescu_coeff_bound`) and operator Bohr theorem
  (`popescu_theoremA_of_norm_le`, Theorem A), including strict inequality for non-constant
  functions and sharpness of `1 / 3`.
-/

public section

namespace Papers.arxiv_2411_01677

open Complex Metric
open scoped InnerProductSpace ENNReal Topology

/-! ### Operator-valued Taylor coefficients and disk Schur functions -/

section OperatorTaylorAndSchur

/-- The `n`-th Taylor coefficient at the origin of a map `f : ℂ → E` into a complex normed space,
given by `(n! : ℂ)⁻¹ • iteratedDeriv n f 0`. -/
noncomputable def taylorCoeffZeroOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (n : ℕ) : E :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0

/-- Explicit formula for `taylorCoeffZeroOp`. -/
theorem taylorCoeffZeroOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (n : ℕ) :
    taylorCoeffZeroOp f n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0 := by rfl

/-- The zeroth Taylor coefficient at the origin equals `f 0`. -/
@[simp] theorem taylorCoeffZeroOp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) : taylorCoeffZeroOp f 0 = f 0 := by simp [taylorCoeffZeroOp]

/-- The first Taylor coefficient at the origin equals `deriv f 0`. -/
@[simp] theorem taylorCoeffZeroOp_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) : taylorCoeffZeroOp f 1 = deriv f 0 := by simp [taylorCoeffZeroOp]

/-- For a complex-differentiable map `f : ℂ → E` on `Metric.ball 0 1` into a complete complex
normed space, its Taylor series at `0` sums to `f z` for all `z ∈ Metric.ball 0 1`. -/
theorem hasSum_taylorCoeffZeroOp_mul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • taylorCoeffZeroOp f n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun _ ↦ by
    rw [sub_zero, taylorCoeffZeroOp_def, smul_comm]

/-- Coefficient uniqueness on `Metric.ball (0 : ℂ) 1`: if `∑' n, z ^ n • A n = f z` on the unit
disk, then `taylorCoeffZeroOp f n = A n` for all `n`. -/
theorem taylorCoeffZeroOp_eq_of_hasSum_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {A : ℕ → E}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • A n) (f z)) (n : ℕ) :
    taylorCoeffZeroOp f n = A n := by
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun k ↦ (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).smulRight (A k)
  have hp_norm : ∀ k : ℕ, ‖p k‖ ≤ ‖A k‖ := fun k ↦
    ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ by
      simp only [p, ContinuousMultilinearMap.smulRight_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, norm_smul, List.prod_ofFn]
      exact (mul_le_mul_of_nonneg_right (norm_prod Finset.univ m).le (norm_nonneg _)).trans_eq
        (mul_comm _ _)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg r.coe_nonneg]; exact hr1
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖((r : ℝ) : ℂ) ^ k • A k‖) Filter.atTop (𝓝 0) :=
      (hsum _ hmem).summable.tendsto_atTop_zero.norm.trans_eq (by simp)
    refine p.le_radius_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      htend (fun _ ↦ by positivity) fun k ↦ ?_)
    calc ‖p k‖ * (r : ℝ) ^ k ≤ ‖A k‖ * (r : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hp_norm k) (pow_nonneg r.coe_nonneg k)
      _ = ‖((r : ℝ) : ℂ) ^ k • A k‖ := by
          rw [norm_smul, norm_pow, norm_real, Real.norm_of_nonneg r.coe_nonneg, mul_comm]
  have hfps : HasFPowerSeriesOnBall f p 0 1 := ⟨hrad, zero_lt_one, fun {z} hz ↦ by
    have hlt : ‖z‖ < 1 := by
      rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_one, ofReal_norm]
      simpa [sub_zero] using hz
    rw [zero_add]
    exact (hsum z (mem_ball_zero_iff.mpr hlt)).congr_fun fun k ↦ by
      simp [p, ContinuousMultilinearMap.smulRight_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply]⟩
  have heval : iteratedDeriv n f 0 = n.factorial • A n := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hfps.factorial_smul (1 : ℂ) n]
    simp [p, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [taylorCoeffZeroOp_def, heval, ← Nat.cast_smul_eq_nsmul ℂ n.factorial (A n),
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Scalar inner-product compatibility: for `DifferentiableOn ℂ f (Metric.ball 0 1)`, the scalar
Taylor coefficients of `z ↦ ⟪x, f z y⟫_ℂ` are `⟪x, taylorCoeffZeroOp f n y⟫_ℂ`. -/
theorem taylorCoeffZero_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (x y : H) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ ⟪x, f z y⟫_ℂ) n = ⟪x, taylorCoeffZeroOp f n y⟫_ℂ := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun k ↦ ⟪x, taylorCoeffZeroOp f k y⟫_ℂ) (fun z hz ↦ ?_) n
  exact (L.hasSum (hasSum_taylorCoeffZeroOp_mul_pow hf hz)).congr_fun fun k ↦ by
    simp [L, mul_comm]

/-- The operator-valued disk Schur class $\mathcal{B}(\mathbb{D}, \mathcal{B}(\mathcal{H}))$:
maps `f : ℂ → (H →L[ℂ] H)` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1`. -/
def IsOpDiskSchur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1

/-- Explicit characterization of `IsOpDiskSchur`. -/
theorem isOpDiskSchur_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) :
    IsOpDiskSchur f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := Iff.rfl

/-- Simp characterization of `IsOpDiskSchur`. -/
@[simp, grind =] theorem isOpDiskSchur_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℂ → (H →L[ℂ] H)} :
    IsOpDiskSchur f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := Iff.rfl

/-- Every map in `IsOpDiskSchur` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOpDiskSchur.differentiableOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every map in `IsOpDiskSchur` is bounded in operator norm by `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOpDiskSchur.norm_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 1 := hf.2 z hz

/-- Pairing an operator disk Schur function with vectors `x, y` of norm at most `1` yields a
scalar disk Schur function `z ↦ ⟪x, f z y⟫_ℂ`. -/
theorem IsOpDiskSchur.inner_isDiskSchur {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f) {x y : H}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Complex.IsDiskSchur (fun z ↦ ⟪x, f z y⟫_ℂ) := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  refine Complex.isDiskSchur_iff.mpr
    ⟨L.differentiable.comp_differentiableOn hf.differentiableOn, fun z hz ↦ ?_⟩
  calc ‖⟪x, f z y⟫_ℂ‖ ≤ ‖x‖ * ‖f z y‖ := norm_inner_le_norm x (f z y)
    _ ≤ 1 * (‖f z‖ * ‖y‖) := mul_le_mul hx ((f z).le_opNorm y) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.norm_le_one hz) hy (norm_nonneg _) zero_le_one) zero_le_one
    _ = 1 := by ring

private lemma opNorm_le_of_unit_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪x, T y⟫_ℂ‖ ≤ C) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  by_cases hy : y = 0; · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let y₁ : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have hy₁ : ‖y₁‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  have hy_eq : y = (‖y‖ : ℂ) • y₁ := by simp [y₁, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  by_cases hTy : T y₁ = 0
  · have : T y = 0 := by nth_rw 1 [hy_eq]; rw [map_smul, hTy, smul_zero]
    rw [this, norm_zero]; positivity
  have hTy_pos : 0 < ‖T y₁‖ := norm_pos_iff.mpr hTy
  let x₁ : H := ((‖T y₁‖⁻¹ : ℝ) : ℂ) • T y₁
  have hx₁ : ‖x₁‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTy_pos.le),
      inv_mul_cancel₀ hTy_pos.ne']
  have hcalc : ⟪x₁, T y₁⟫_ℂ = (‖T y₁‖ : ℂ) := by
    simp only [x₁, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
      Complex.coe_algebraMap]
    norm_cast; rw [sq, ← mul_assoc, inv_mul_cancel₀ hTy_pos.ne', one_mul]
  have hinner : ‖⟪x₁, T y₁⟫_ℂ‖ = ‖T y₁‖ := by
    rw [hcalc, norm_real, Real.norm_of_nonneg hTy_pos.le]
  calc ‖T y‖ = ‖y‖ * ‖T y₁‖ := by
        nth_rw 1 [hy_eq]; rw [map_smul, norm_smul, norm_real, Real.norm_of_nonneg hy_pos.le]
    _ ≤ ‖y‖ * C := mul_le_mul_of_nonneg_left (hinner ▸ h x₁ y₁ hx₁ hy₁) hy_pos.le
    _ = C * ‖y‖ := mul_comm _ _

end OperatorTaylorAndSchur

/-! ### Ponnusamy et al. refined Bohr inequalities (Theorem B and Theorem C) -/

section PonnusamyRefinedBohr

private lemma radius_le_of_le_one_div_two_add {a r : ℝ} (ha : 0 ≤ a)
    (hr : r ≤ 1 / (2 + a)) : r < 1 :=
  hr.trans_lt (by rw [div_lt_one (by positivity)]; linarith)

private lemma tsum_succ_mul_pow_eq (b : ℕ → ℝ) {r : ℝ} (hs : Summable fun k ↦ b k * r ^ k) :
    (∑' k : ℕ, b k * r ^ (k + 1)) = r * (b 0 + ∑' n : ℕ, b (n + 1) * r ^ (n + 1)) := by
  have h1 := hs.tsum_eq_zero_add; simp only [pow_zero, mul_one] at h1
  rw [← h1, ← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring

private lemma tsum_succ_sq_mul_pow_eq (b : ℕ → ℝ) {r : ℝ}
    (hs : Summable fun k ↦ b k ^ 2 * r ^ (2 * k)) :
    (∑' k : ℕ, b k ^ 2 * r ^ (2 * (k + 1))) =
      r ^ 2 * (b 0 ^ 2 + ∑' n : ℕ, b (n + 1) ^ 2 * r ^ (2 * (n + 1))) := by
  have h1 := hs.tsum_eq_zero_add; simp only [mul_zero, pow_zero, mul_one] at h1
  rw [← h1, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring

private lemma theoremC_a_eq (b : ℕ → ℝ) (r : ℝ) (hs1 : Summable fun k ↦ b k * r ^ k) :
    (∑' k : ℕ, b k * r ^ (k + 1)) +
      (1 / (1 + b 0) + r / (1 - r)) * (∑' k : ℕ, b (k + 1) ^ 2 * r ^ (2 * (k + 2) - 1)) =
      b 0 * r + r * ((∑' n : ℕ, b (n + 1) * r ^ (n + 1)) +
        (1 / (1 + b 0) + r / (1 - r)) * ∑' n : ℕ, b (n + 1) ^ 2 * r ^ (2 * (n + 1))) := by
  have hq : (∑' k : ℕ, b (k + 1) ^ 2 * r ^ (2 * (k + 2) - 1)) =
      r * ∑' n : ℕ, b (n + 1) ^ 2 * r ^ (2 * (n + 1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      rw [show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega, pow_succ']; ring
  rw [tsum_succ_mul_pow_eq b hs1, hq]; ring

private lemma theoremC_b_eq (b : ℕ → ℝ) {r : ℝ} (hr0 : r ≠ 0) (hr1 : 1 - r ≠ 0)
    (h1b : 1 + b 0 ≠ 0) (hs1 : Summable fun k ↦ b k * r ^ k)
    (hs2 : Summable fun k ↦ b k ^ 2 * r ^ (2 * k)) :
    (∑' k : ℕ, b k * r ^ (k + 1)) +
      (r⁻¹ / (1 + b 0) + 1 / (1 - r)) * (∑' k : ℕ, b k ^ 2 * r ^ (2 * (k + 1))) =
      b 0 * r + b 0 ^ 2 * r / (1 + b 0) + b 0 ^ 2 * r ^ 2 / (1 - r) +
        r * ((∑' n : ℕ, b (n + 1) * r ^ (n + 1)) +
          (1 / (1 + b 0) + r / (1 - r)) * ∑' n : ℕ, b (n + 1) ^ 2 * r ^ (2 * (n + 1))) := by
  rw [tsum_succ_mul_pow_eq b hs1, tsum_succ_sq_mul_pow_eq b hs2]
  field_simp [hr0, hr1, h1b]; ring

private lemma diskMoebiusAdd_tail_norm_eq {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + a) + r / (1 - r)) *
        ∑' n : ℕ, ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (n + 1)‖ ^ 2 *
          r ^ (2 * (n + 1)) = (1 - a ^ 2) * r / (1 - r) := by
  simpa [Complex.taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1] using
    Complex.refined_bohr_tail_one_diskMoebiusAdd_eq ha hr

private lemma diskMoebiusAdd_theoremB_sum {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) k‖ * r ^ k) +
      (1 / (1 + ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖) + r / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (k + 1)‖ ^ 2 *
          r ^ (2 * (k + 1))) = a + (1 - a ^ 2) * r / (1 - r) := by
  have hschur := Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  have h0 : ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖ = a := by
    rw [Complex.taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1]
  rw [(hschur.summable_norm_taylorCoeffZero_mul_pow hr).tsum_eq_zero_add, pow_zero, mul_one,
    h0, add_assoc]
  exact congrArg (a + ·) (diskMoebiusAdd_tail_norm_eq ha hr)

/-- **Ponnusamy et al. Theorem B**: for `f ∈ Complex.IsDiskSchur` and
`0 ≤ r ≤ 1 / (2 + ‖taylorCoeffZero f 0‖)`,
`∑' k, ‖a_k‖ r^k + (1 / (1 + ‖a₀‖) + r / (1 - r)) ∑' k ≥ 1, ‖a_k‖^2 r^{2k} ≤ 1`. -/
theorem ponnusamy_theoremB {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / (2 + ‖Complex.taylorCoeffZero f 0‖)) :
    (∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k) +
      (1 / (1 + ‖Complex.taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffZero f 0‖
  have hr1 : r < 1 := radius_le_of_le_one_div_two_add (norm_nonneg _) hr
  have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have ha1 : a ≤ 1 := by
    simpa [a, Complex.taylorCoeffZero_zero] using hf.norm_le_one (mem_ball_self one_pos)
  have hsplit : (∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k) =
      a + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) := by
    rw [(hf.summable_norm_taylorCoeffZero_mul_pow hmem).tsum_eq_zero_add]; simp [a]
  have htail := hf.refined_bohr_tail_one_le hmem
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (2 + a) * r ≤ 1 := (le_div_iff₀' (by positivity : 0 < 2 + a)).mp hr
  have hbound : a + (1 - a ^ 2) * r / (1 - r) ≤ 1 := by
    rw [← sub_nonneg, show 1 - (a + (1 - a ^ 2) * r / (1 - r)) =
      (1 - a) * (1 - (2 + a) * r) / (1 - r) by field_simp [h1r.ne']; ring]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hmul)) h1r.le
  linarith

/-- Sharpness of the radius `1 / (2 + |a₀|)` in Theorem B: for any `a ∈ [0, 1)` and
`r ∈ (1 / (2 + a), 1)`, `Complex.diskMoebiusAdd a` violates the Theorem B inequality. -/
theorem ponnusamy_theoremB_radius_sharp {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) {r : ℝ}
    (hr1 : 1 / (2 + a) < r) (hr2 : r < 1) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧ ‖Complex.taylorCoeffZero f 0‖ = a ∧
      1 < (∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k) +
        (1 / (1 + ‖Complex.taylorCoeffZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) := by
  have ha0 := ha.1
  have hr0 : 0 ≤ r := le_trans (by positivity) hr1.le
  have h0 : ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖ = a := by
    rw [Complex.taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha0]
  have h1r : 0 < 1 - r := sub_pos.mpr hr2
  have hmul : 1 < (2 + a) * r := (div_lt_iff₀' (by positivity : 0 < 2 + a)).mp hr1
  have hgt : 1 < a + (1 - a ^ 2) * r / (1 - r) := by
    rw [← sub_pos, show a + (1 - a ^ 2) * r / (1 - r) - 1 =
      (1 - a) * ((2 + a) * r - 1) / (1 - r) by field_simp [h1r.ne']; ring]
    exact div_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hmul)) h1r
  exact ⟨Complex.diskMoebiusAdd a, Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith, ha.2.le⟩,
    h0, (diskMoebiusAdd_theoremB_sum ha ⟨hr0, hr2⟩).symm ▸ hgt⟩

/-- Sharpness of the quadratic coefficient `1 / (1 + |a₀|)` in Theorem B: at `r = 1 / (2 + a)`,
replacing `1 / (1 + a)` by any `C > 1 / (1 + a)` violates the bound `≤ 1` on `diskMoebiusAdd a`. -/
theorem ponnusamy_theoremB_coeff_sharp {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) {C : ℝ}
    (hC : 1 / (1 + a) < C) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧ ‖Complex.taylorCoeffZero f 0‖ = a ∧
      let r : ℝ := 1 / (2 + a)
      1 < (∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k) +
        (C + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) := by
  have ha0 := ha.1
  let r : ℝ := 1 / (2 + a)
  have hr0 : 0 < r := by positivity
  have hr2 : r < 1 := radius_le_of_le_one_div_two_add ha0 le_rfl
  have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr2⟩
  have hschur := Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith, ha.2.le⟩
  have h0 : ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖ = a := by
    rw [Complex.taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha0]
  have hsum_eq := diskMoebiusAdd_theoremB_sum ha hmem
  have hcrit : a + (1 - a ^ 2) * r / (1 - r) = 1 := by
    have h1a : 1 + a ≠ 0 := by positivity
    have h2a : 2 + a ≠ 0 := by positivity
    have hid : 1 - r = (1 + a) / (2 + a) := by dsimp [r]; field_simp [h2a]; ring
    rw [hid]; dsimp [r]; field_simp [h2a, h1a]; ring
  have hq_summ : Summable fun k : ℕ ↦
      ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
    simpa [Nat.add_comm 1] using hschur.summable_norm_taylorCoeffZero_add_sq_mul_pow hmem 1
  have hq_pos : 0 < ∑' k : ℕ,
      ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
    have hterm0 : 0 < ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 1‖ ^ 2 * r ^ (2 * 1) := by
      rw [Complex.norm_taylorCoeffZero_diskMoebiusAdd_succ ⟨by linarith, ha.2⟩ le_rfl]
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (sq_pos_of_pos (by nlinarith [ha0, ha.2])) (pow_pos hr0 2)
    exact hterm0.trans_le (hq_summ.le_tsum 0 fun _ _ ↦ by positivity)
  refine ⟨Complex.diskMoebiusAdd a, hschur, h0, ?_⟩
  dsimp only; rw [h0] at hsum_eq; nlinarith [hsum_eq, hcrit, hC, hq_pos]

private lemma isDiskSchur_dslope_zero_local {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (hf0 : f 0 = 0) : Complex.IsDiskSchur (dslope f 0) :=
  Complex.isDiskSchur_iff.mpr
    ⟨(Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
        hf.differentiableOn,
      fun _ hz ↦ by
        simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn
          (fun _ h ↦ by rw [hf0, mem_closedBall_zero_iff]; exact hf.norm_le_one h) hz⟩

private lemma taylorCoeffZero_dslope_zero_local {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (j : ℕ) :
    Complex.taylorCoeffZero (dslope f 0) j = Complex.taylorCoeffZero f (j + 1) := by
  have hd := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else Complex.taylorCoeffZero (dslope f 0) (n - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := fun z hz ↦ by
    rw [← (by simpa [hf0] using sub_smul_dslope f 0 z : z * dslope f 0 z = f z)]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, sub_zero]
    refine ((Complex.hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun k ↦ ?_
    rw [ite_eq_right (fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)), Nat.add_sub_cancel, pow_succ]; ring
  exact (Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (j + 1)).symm

private lemma isDiskSchur_id_mul {g : ℂ → ℂ} (hg : Complex.IsDiskSchur g) :
    Complex.IsDiskSchur (fun z ↦ z * g z) :=
  Complex.isDiskSchur_iff.mpr ⟨differentiableOn_id.mul hg.differentiableOn, fun z hz ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans
      (hg.norm_le_one hz)⟩

private lemma taylorCoeffZero_id_mul {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (k : ℕ) : Complex.taylorCoeffZero (fun z ↦ z * g z) (k + 1) = Complex.taylorCoeffZero g k := by
  have hd : dslope (fun z : ℂ ↦ z * g z) 0 = g := by
    ext z; rcases eq_or_ne z 0 with rfl | hz
    · have hg0 : HasDerivAt (fun w : ℂ ↦ w * g w) (g 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_mul
          (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      simpa [dslope_same] using hg0.deriv
    · rw [dslope_of_ne _ hz, slope_def_field]; field_simp [hz]; ring
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z * g z) (Metric.ball 0 1) :=
    differentiableOn_id.fun_mul hg
  rw [← taylorCoeffZero_dslope_zero_local hdiff (by simp) k, hd]

/-- **Sound Ponnusamy et al. Theorem C(a)** (with `f 0 = 0`): if `f ∈ Complex.IsDiskSchur`
satisfies `f 0 = 0` and `r ∈ [0, 3 / 5]`, then
`∑' k, ‖a_{k+1}‖ r^{k+1} + (1 / (1 + ‖a₁‖) + r / (1 - r)) ∑' k, ‖a_{k+2}‖^2 r^{2(k+2)-1} ≤ 1`. -/
theorem ponnusamy_theoremC_a_of_zero {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) (hf0 : f 0 = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 5) :
    (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1)) ≤ 1 := by
  let g : ℂ → ℂ := dslope f 0
  have hg : Complex.IsDiskSchur g := isDiskSchur_dslope_zero_local hf hf0
  have htc : ∀ j, ‖Complex.taylorCoeffZero f (j + 1)‖ = ‖Complex.taylorCoeffZero g j‖ :=
    fun j ↦ congrArg norm (taylorCoeffZero_dslope_zero_local hf.differentiableOn hf0 j).symm
  have hr1 : r < 1 := by linarith
  have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0, hr1⟩
  let b : ℕ → ℝ := fun j ↦ ‖Complex.taylorCoeffZero g j‖
  have htail : (∑' n : ℕ, b (n + 1) * r ^ (n + 1)) +
      (1 / (1 + b 0) + r / (1 - r)) * ∑' n : ℕ, b (n + 1) ^ 2 * r ^ (2 * (n + 1)) ≤
      (1 - b 0 ^ 2) * r / (1 - r) := by
    simpa [b] using hg.refined_bohr_tail_one_le hmem
  have hlhs : (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1)) ≤
      b 0 * r + (1 - b 0 ^ 2) * r ^ 2 / (1 - r) := by
    simp_rw [htc]
    rw [theoremC_a_eq b r (hg.summable_norm_taylorCoeffZero_mul_pow hmem)]
    have hstep := mul_le_mul_of_nonneg_left htail hr0
    have hid : r * ((1 - b 0 ^ 2) * r / (1 - r)) = (1 - b 0 ^ 2) * r ^ 2 / (1 - r) := by ring
    linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hpoly : b 0 * r + (1 - b 0 ^ 2) * r ^ 2 / (1 - r) ≤ 1 := by
    rw [← sub_nonneg, show 1 - (b 0 * r + (1 - b 0 ^ 2) * r ^ 2 / (1 - r)) =
      ((2 * b 0 * r - (1 - r)) ^ 2 + (3 - 5 * r) * (1 + r)) / (4 * (1 - r)) by
      field_simp [h1r.ne']; ring]
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith)))
      (by positivity)
  exact hlhs.trans hpoly

/-- Sharpness of `3 / 5` in `Theorem C(a)`: for every `r ∈ (3 / 5, 1)`, there exists
`f ∈ Complex.IsDiskSchur` with `f 0 = 0` whose Theorem C(a) sum strictly exceeds `1`. -/
theorem ponnusamy_theoremC_a_sharp {r : ℝ} (hr1 : 3 / 5 < r) (hr2 : r < 1) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧ f 0 = 0 ∧
      1 < (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1)) := by
  let a : ℝ := (1 - r) / (2 * r)
  have hr0 : 0 < r := by linarith
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr2.le) (by positivity)
  have ha1 : a < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; linarith
  let g : ℂ → ℂ := Complex.diskMoebiusAdd a
  have hg := Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith, ha1.le⟩
  let f : ℂ → ℂ := fun z ↦ z * g z
  have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr2⟩
  have htc : ∀ k, ‖Complex.taylorCoeffZero f (k + 1)‖ = ‖Complex.taylorCoeffZero g k‖ :=
    fun k ↦ congrArg norm (taylorCoeffZero_id_mul hg.differentiableOn k)
  let b : ℕ → ℝ := fun k ↦ ‖Complex.taylorCoeffZero g k‖
  have hg0 : b 0 = a := by
    rw [show b 0 = ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖ from rfl,
      Complex.taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha0]
  have hlhs : (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1)) =
      a * r + (1 - a ^ 2) * r ^ 2 / (1 - r) := by
    simp_rw [htc]
    rw [theoremC_a_eq b r (hg.summable_norm_taylorCoeffZero_mul_pow hmem), hg0,
      diskMoebiusAdd_tail_norm_eq ⟨ha0, ha1⟩ hmem]
    ring
  have h1r : 0 < 1 - r := sub_pos.mpr hr2
  have hgt : 1 < a * r + (1 - a ^ 2) * r ^ 2 / (1 - r) := by
    rw [← sub_pos, show a * r + (1 - a ^ 2) * r ^ 2 / (1 - r) - 1 =
      (5 * r - 3) * (1 + r) / (4 * (1 - r)) by dsimp [a]; field_simp [hr0.ne', h1r.ne']; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  exact ⟨f, isDiskSchur_id_mul hg, by simp [f], hlhs.symm ▸ hgt⟩

/-- **Sound Ponnusamy et al. Theorem C(b)** (with `f 0 = 0` and quadratic sum over `k ≥ 1`):
for `f ∈ Complex.IsDiskSchur` with `f 0 = 0` and `0 < r ≤ (5 - √17) / 2`,
`∑' k, ‖a_{k+1}‖ r^{k+1} + (r⁻¹ / (1 + ‖a₁‖) + 1 / (1 - r)) ∑' k, ‖a_{k+1}‖^2 r^{2(k+1)} ≤ 1`. -/
theorem ponnusamy_theoremC_b_of_zero {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) (hf0 : f 0 = 0)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ (5 - Real.sqrt 17) / 2) :
    (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
      (r⁻¹ / (1 + ‖Complex.taylorCoeffZero f 1‖) + 1 / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  have hsq4 : (4 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hr1 : r < 1 := by linarith
  let g : ℂ → ℂ := dslope f 0
  have hg : Complex.IsDiskSchur g := isDiskSchur_dslope_zero_local hf hf0
  have htc : ∀ j, ‖Complex.taylorCoeffZero f (j + 1)‖ = ‖Complex.taylorCoeffZero g j‖ :=
    fun j ↦ congrArg norm (taylorCoeffZero_dslope_zero_local hf.differentiableOn hf0 j).symm
  have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr1⟩
  let b : ℕ → ℝ := fun j ↦ ‖Complex.taylorCoeffZero g j‖
  set a : ℝ := b 0
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := by
    simpa [a, b, Complex.taylorCoeffZero_zero] using hg.norm_le_one (mem_ball_self one_pos)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1a : 0 < 1 + a := by positivity
  have hlhs : (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
      (r⁻¹ / (1 + ‖Complex.taylorCoeffZero f 1‖) + 1 / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤
      a * r + r ^ 2 / (1 - r) + a ^ 2 * r / (1 + a) := by
    simp_rw [htc]
    rw [theoremC_b_eq b hr0.ne' h1r.ne' h1a.ne' (hg.summable_norm_taylorCoeffZero_mul_pow hmem)
      (hg.summable_norm_taylorCoeffZero_sq_mul_pow hmem)]
    have hstep := mul_le_mul_of_nonneg_left (hg.refined_bohr_tail_one_le hmem) hr0.le
    have hid : r * ((1 - a ^ 2) * r / (1 - r)) + a ^ 2 * r ^ 2 / (1 - r) = r ^ 2 / (1 - r) := by
      field_simp [h1r.ne']; ring
    change a * r + a ^ 2 * r / (1 + a) + a ^ 2 * r ^ 2 / (1 - r) + r * _ ≤ _; linarith
  have hphi0 : r ^ 2 + r - 1 ≤ 0 := by nlinarith [hr0, show r ≤ 1 / 2 by linarith]
  have hphi1 : -r ^ 2 + 5 * r - 2 ≤ 0 := by
    have hle : Real.sqrt 17 ≤ 5 - 2 * r := by linarith
    have hsq : 17 ≤ (5 - 2 * r) ^ 2 := by
      calc (17 : ℝ) = (Real.sqrt 17) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ (5 - 2 * r) ^ 2 := by nlinarith [Real.sqrt_nonneg 17, hle]
    linarith
  have hphi : 2 * r * (1 - r) * a ^ 2 + (2 * r - 1) * a + r ^ 2 + r - 1 ≤ 0 := by
    rw [show 2 * r * (1 - r) * a ^ 2 + (2 * r - 1) * a + r ^ 2 + r - 1 =
      (1 - a) * (r ^ 2 + r - 1) + a * (-r ^ 2 + 5 * r - 2) - 2 * r * (1 - r) * a * (1 - a) by
      ring]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) hphi0,
      mul_nonpos_of_nonneg_of_nonpos ha0 hphi1,
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h1r.le) ha0) (sub_nonneg.mpr ha1)]
  have hpoly : a * r + r ^ 2 / (1 - r) + a ^ 2 * r / (1 + a) ≤ 1 := by
    rw [← sub_nonneg, show 1 - (a * r + r ^ 2 / (1 - r) + a ^ 2 * r / (1 + a)) =
      -(2 * r * (1 - r) * a ^ 2 + (2 * r - 1) * a + r ^ 2 + r - 1) / ((1 - r) * (1 + a)) by
      field_simp [h1r.ne', h1a.ne']; ring]
    exact div_nonneg (neg_nonneg.mpr hphi) (mul_nonneg h1r.le h1a.le)
  exact hlhs.trans hpoly

/-- Sharpness of `(5 - √17) / 2` in `Theorem C(b)`: for any `r ∈ ((5 - √17) / 2, 1)`, there
exists `f ∈ Complex.IsDiskSchur` with `f 0 = 0` violating the Theorem C(b) bound `≤ 1`. -/
theorem ponnusamy_theoremC_b_sharp {r : ℝ} (hr1 : (5 - Real.sqrt 17) / 2 < r) (hr2 : r < 1) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧ f 0 = 0 ∧
      1 < (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
        (r⁻¹ / (1 + ‖Complex.taylorCoeffZero f 1‖) + 1 / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) := by
  have hsq5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hr0 : 0 < r := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr2
  have hphi1_pos : 0 < -r ^ 2 + 5 * r - 2 := by
    have hlt : 5 - 2 * r < Real.sqrt 17 := by linarith
    have hsq : (5 - 2 * r) ^ 2 < 17 := by
      calc (5 - 2 * r) ^ 2 < (Real.sqrt 17) ^ 2 := by
            nlinarith [Real.sqrt_nonneg 17, show 0 < 5 - 2 * r by linarith, hlt]
        _ = 17 := Real.sq_sqrt (by norm_num)
    linarith
  let Φ : ℝ → ℝ := fun a ↦ 2 * r * (1 - r) * a ^ 2 + (2 * r - 1) * a + r ^ 2 + r - 1
  have hΦ_cont : ContinuousAt Φ 1 := by fun_prop
  have hΦ1 : 0 < Φ 1 := by simpa [Φ] using by linarith
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < Φ a :=
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hΦ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hΦ1))
  obtain ⟨a, ha_ioo, hΦa⟩ := hev.exists
  have ha0 : 0 ≤ a := ha_ioo.1.le
  let g : ℂ → ℂ := Complex.diskMoebiusAdd a
  have hg := Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith, ha_ioo.2.le⟩
  let f : ℂ → ℂ := fun z ↦ z * g z
  have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr2⟩
  have htc : ∀ k, ‖Complex.taylorCoeffZero f (k + 1)‖ = ‖Complex.taylorCoeffZero g k‖ :=
    fun k ↦ congrArg norm (taylorCoeffZero_id_mul hg.differentiableOn k)
  let b : ℕ → ℝ := fun k ↦ ‖Complex.taylorCoeffZero g k‖
  have hg0 : b 0 = a := by
    rw [show b 0 = ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖ from rfl,
      Complex.taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha0]
  have h1a : 0 < 1 + a := by linarith
  have hlhs : (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
      (r⁻¹ / (1 + ‖Complex.taylorCoeffZero f 1‖) + 1 / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) =
      a * r + r ^ 2 / (1 - r) + a ^ 2 * r / (1 + a) := by
    simp_rw [htc]
    rw [theoremC_b_eq b hr0.ne' h1r.ne' (by rw [hg0]; exact h1a.ne')
      (hg.summable_norm_taylorCoeffZero_mul_pow hmem)
      (hg.summable_norm_taylorCoeffZero_sq_mul_pow hmem), hg0,
      diskMoebiusAdd_tail_norm_eq ⟨ha0, ha_ioo.2⟩ hmem]
    field_simp [h1r.ne', h1a.ne']; ring
  have hgt : 1 < a * r + r ^ 2 / (1 - r) + a ^ 2 * r / (1 + a) := by
    rw [← sub_pos, show a * r + r ^ 2 / (1 - r) + a ^ 2 * r / (1 + a) - 1 =
      Φ a / ((1 - r) * (1 + a)) by dsimp [Φ]; field_simp [h1r.ne', h1a.ne']; ring]
    exact div_pos hΦa (mul_pos h1r h1a)
  exact ⟨f, isDiskSchur_id_mul hg, by simp [f], hlhs.symm ▸ hgt⟩

/-- **Formal disproof of literal `Theorem C(b)`**: with the quadratic sum starting at `k = 0` as
printed in `Theorem C(b)` (without assuming `f 0 = 0`), the inequality fails even for the constant
Schur function `f ≡ 1` at `r = 1 / 4 ∈ (0, (5 - √17) / 2]`. -/
theorem ponnusamy_theoremC_b_literal_false :
    ¬ (∀ f : ℂ → ℂ, Complex.IsDiskSchur f → ∀ r : ℝ,
      0 < r → r ≤ (5 - Real.sqrt 17) / 2 →
      (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
        (r⁻¹ / (1 + ‖Complex.taylorCoeffZero f 1‖) + 1 / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ ^ 2 * r ^ (2 * k)) ≤ 1) := by
  intro h
  have hsq : Real.sqrt 17 < 9 / 2 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have h1 := h 1 Complex.isDiskSchur_one (1 / 4) (by norm_num) (by linarith)
  have hq := Complex.isDiskSchur_one.summable_norm_taylorCoeffZero_sq_mul_pow
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Ico 0 1)
  have hterm0 : (1 : ℝ) ≤
      ∑' k : ℕ, ‖Complex.taylorCoeffZero (1 : ℂ → ℂ) k‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * k) := by
    simpa [Complex.taylorCoeffZero_zero] using hq.le_tsum 0 fun _ _ ↦ by positivity
  have h1c : Complex.taylorCoeffZero (1 : ℂ → ℂ) 1 = 0 := by simp [Complex.taylorCoeffZero_one]
  have hlin0 : 0 ≤ ∑' k : ℕ,
      ‖Complex.taylorCoeffZero (1 : ℂ → ℂ) (k + 1)‖ * (1 / 4 : ℝ) ^ (k + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  rw [h1c, norm_zero, add_zero] at h1; nlinarith

private noncomputable def theoremCaCounterRec : ℕ → ℝ
  | 0 => 1 / 40
  | 1 => 533 / 1600
  | 2 => -57031 / 64000
  | n + 3 => (13 / 40) * theoremCaCounterRec (n + 2) + (1 / 40) * theoremCaCounterRec (n + 1)

private lemma abs_theoremCaCounterRec_le_one (n : ℕ) : |theoremCaCounterRec n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [theoremCaCounterRec]
    | k + 3 =>
      have h1 := ih (k + 2) (by omega)
      have h2 := ih (k + 1) (by omega)
      rw [theoremCaCounterRec]
      calc |(13 / 40 : ℝ) * theoremCaCounterRec (k + 2) +
            (1 / 40 : ℝ) * theoremCaCounterRec (k + 1)|
          ≤ (13 / 40) * |theoremCaCounterRec (k + 2)| + (1 / 40) * |theoremCaCounterRec (k + 1)| :=
            (abs_add_le _ _).trans_eq (by
              simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 40),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)])
        _ ≤ (13 / 40) * 1 + (1 / 40) * 1 := by gcongr
        _ ≤ 1 := by norm_num

/-- **Formal disproof of literal `Theorem C(a)` without `f 0 = 0`**: the printed inequality in
`Theorem C(a)` fails for `f(z) = diskMoebiusAdd (1 / 40) (z * diskMoebiusSub (1 / 3) z)` at
`r = 3 / 5`. -/
theorem ponnusamy_theoremC_a_literal_false :
    ¬ (∀ f : ℂ → ℂ, Complex.IsDiskSchur f → ∀ r : ℝ,
      0 ≤ r → r ≤ 3 / 5 →
      (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1)) ≤ 1) := by
  intro h
  have h13_icc : (1 / 3 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have h40_icc : (1 / 40 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  let w : ℂ → ℂ := fun z ↦ z * Complex.diskMoebiusSub (1 / 3 : ℝ) z
  have hw_schur := isDiskSchur_id_mul (Complex.isDiskSchur_diskMoebiusSub h13_icc)
  have hw_maps : Set.MapsTo w (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖w z‖ = ‖z‖ * ‖Complex.diskMoebiusSub (1 / 3 : ℝ) z‖ := norm_mul _ _
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left
          ((Complex.isDiskSchur_diskMoebiusSub h13_icc).norm_le_one (mem_ball_zero_iff.mpr hz))
          (norm_nonneg z)
      _ < 1 := by linarith
  let f : ℂ → ℂ := Complex.diskMoebiusAdd (1 / 40 : ℝ) ∘ w
  have hf := (Complex.isDiskSchur_diskMoebiusAdd h40_icc).comp_mapsTo hw_schur.differentiableOn
    hw_maps
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (theoremCaCounterRec n : ℂ) * z ^ n) (f z) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let c : ℕ → ℂ := fun n ↦ (theoremCaCounterRec n : ℂ)
    have hs : Summable fun n : ℕ ↦ c n * z ^ n := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖z‖ ^ n)
        (summable_geometric_of_lt_one (norm_nonneg z) hz1) fun n ↦ ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (abs_theoremCaCounterRec_le_one n)
    set S : ℂ := ∑' n : ℕ, c n * z ^ n
    have h3 : HasSum (fun n : ℕ ↦ c (n + 3) * z ^ (n + 3)) (S - (c 0 + c 1 * z + c 2 * z ^ 2)) := by
      simpa [Finset.sum_range_succ, add_assoc] using (hasSum_nat_add_iff' 3).mpr hs.hasSum
    have h2 : HasSum (fun n : ℕ ↦ (13 / 40 : ℂ) * c (n + 2) * z ^ (n + 3))
        ((13 / 40 : ℂ) * z * (S - (c 0 + c 1 * z))) := by
      have h' := ((hasSum_nat_add_iff' 2).mpr hs.hasSum).mul_left ((13 / 40 : ℂ) * z)
      simpa [Finset.sum_range_succ, add_assoc] using h'.congr_fun fun n ↦ by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ']; ring
    have h1 : HasSum (fun n : ℕ ↦ (1 / 40 : ℂ) * c (n + 1) * z ^ (n + 3))
        ((1 / 40 : ℂ) * z ^ 2 * (S - c 0)) := by
      have h' := ((hasSum_nat_add_iff' 1).mpr hs.hasSum).mul_left ((1 / 40 : ℂ) * z ^ 2)
      simpa [Finset.sum_range_one] using h'.congr_fun fun n ↦ by
        rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; ring
    have hzero : HasSum (fun n : ℕ ↦ c (n + 3) * z ^ (n + 3) -
        (13 / 40 : ℂ) * c (n + 2) * z ^ (n + 3) - (1 / 40 : ℂ) * c (n + 1) * z ^ (n + 3)) 0 := by
      convert hasSum_zero with n; simp only [c, theoremCaCounterRec]; push_cast; ring
    have hsum_eq := ((h3.sub h2).sub h1).unique hzero
    have hc0 : c 0 = 1 / 40 := by simp [c, theoremCaCounterRec]
    have hc1 : c 1 = 533 / 1600 := by simp [c, theoremCaCounterRec]
    have hc2 : c 2 = -57031 / 64000 := by simp [c, theoremCaCounterRec]
    have hpoly_S : S * (1 - (13 / 40 : ℂ) * z - (1 / 40 : ℂ) * z ^ 2) =
        (1 / 40 : ℂ) + (13 / 40 : ℂ) * z - z ^ 2 := by
      rw [hc0, hc1, hc2] at hsum_eq; linear_combination hsum_eq
    have hden1 : 1 - (1 / 3 : ℂ) * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]; linarith)).ne_zero
    have hden2 : 1 + (1 / 40 : ℂ) * w z ≠ 0 := by
      have hlt : ‖-((1 / 40 : ℂ) * w z)‖ < 1 := by
        rw [norm_neg, norm_mul, show ‖(1 / 40 : ℂ)‖ = 1 / 40 by norm_num]
        linarith [mem_ball_zero_iff.mp (hw_maps hz)]
      simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    have hden3 : 1 - (13 / 40 : ℂ) * z - (1 / 40 : ℂ) * z ^ 2 ≠ 0 := by
      have hlt : ‖(13 / 40 : ℂ) * z + (1 / 40 : ℂ) * z ^ 2‖ < 1 :=
        (norm_add_le _ _).trans_lt (by
          rw [norm_mul, norm_mul, norm_pow, show ‖(13 / 40 : ℂ)‖ = 13 / 40 by norm_num,
            show ‖(1 / 40 : ℂ)‖ = 1 / 40 by norm_num]
          nlinarith [norm_nonneg z, hz1])
      simpa [sub_add_eq_sub_sub] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    have hfz : f z * (1 + (1 / 40 : ℂ) * w z) = (1 / 40 : ℂ) + w z := by
      simp only [f, Function.comp_apply, Complex.diskMoebiusAdd_apply]; push_cast
      exact div_mul_cancel₀ _ hden2
    have hwz : w z * (1 - (1 / 3 : ℂ) * z) = z * ((1 / 3 : ℂ) - z) := by
      calc w z * (1 - (1 / 3 : ℂ) * z)
          = z * Complex.diskMoebiusSub (1 / 3 : ℝ) z * (1 - (1 / 3 : ℂ) * z) := rfl
        _ = z * (((1 / 3 : ℂ) - z) / (1 - (1 / 3 : ℂ) * z)) * (1 - (1 / 3 : ℂ) * z) := by
            rw [Complex.diskMoebiusSub_apply]; push_cast; rfl
        _ = z * ((1 / 3 : ℂ) - z) := by rw [mul_div_assoc', div_mul_cancel₀ _ hden1]
    have hpoly_f : f z * (1 - (13 / 40 : ℂ) * z - (1 / 40 : ℂ) * z ^ 2) =
        (1 / 40 : ℂ) + (13 / 40 : ℂ) * z - z ^ 2 := by
      linear_combination (1 - (1 / 3 : ℂ) * z) * hfz - ((1 / 40 : ℂ) * f z - 1) * hwz
    rw [← mul_right_cancel₀ hden3 (hpoly_S.trans hpoly_f.symm)]; exact hs.hasSum
  have htc : ∀ n : ℕ, Complex.taylorCoeffZero f n = (theoremCaCounterRec n : ℂ) :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have hbound := h f hf (3 / 5) (by norm_num) le_rfl
  have hmem : (3 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hsum_lin := hf.summable_norm_taylorCoeffZero_add_mul_pow hmem 1
  have hsum_quad : Summable fun k : ℕ ↦
      ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 2) - 1) :=
    ((hf.summable_norm_taylorCoeffZero_add_sq_mul_pow hmem 2).mul_left (5 / 3 : ℝ)).congr fun k ↦ by
      have hr_eq : (3 / 5 : ℝ) ^ (2 * (k + 2)) = (3 / 5 : ℝ) ^ (2 * (k + 2) - 1) * (3 / 5) := by
        rw [← pow_succ, show 2 * (k + 2) - 1 + 1 = 2 * (k + 2) by omega]
      rw [hr_eq]; ring
  have hlin_ge : (∑ k ∈ Finset.range 5,
      |theoremCaCounterRec (k + 1)| * (3 / 5 : ℝ) ^ (k + 1)) ≤
      ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * (3 / 5 : ℝ) ^ (k + 1) :=
    (hsum_lin.sum_le_tsum (Finset.range 5) fun _ _ ↦ by positivity).trans_eq'
      (Finset.sum_congr rfl fun k _ ↦ by rw [htc, norm_real, Real.norm_eq_abs])
  have hquad_ge : (∑ k ∈ Finset.range 4,
      |theoremCaCounterRec (k + 2)| ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 2) - 1)) ≤
      ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 2)‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 2) - 1) :=
    (hsum_quad.sum_le_tsum (Finset.range 4) fun _ _ ↦ by positivity).trans_eq'
      (Finset.sum_congr rfl fun k _ ↦ by rw [htc, norm_real, Real.norm_eq_abs])
  rw [show ‖Complex.taylorCoeffZero f 1‖ = |theoremCaCounterRec 1| by
    rw [htc, norm_real, Real.norm_eq_abs]] at hbound
  have hcoeff_pos : 0 ≤ 1 / (1 + |theoremCaCounterRec 1|) + (3 / 5 : ℝ) / (1 - 3 / 5) := by
    positivity
  have hnum : (1 : ℝ) <
      (∑ k ∈ Finset.range 5, |theoremCaCounterRec (k + 1)| * (3 / 5 : ℝ) ^ (k + 1)) +
        (1 / (1 + |theoremCaCounterRec 1|) + (3 / 5 : ℝ) / (1 - 3 / 5)) *
          (∑ k ∈ Finset.range 4,
            |theoremCaCounterRec (k + 2)| ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 2) - 1)) := by
    simp [Finset.sum_range_succ, theoremCaCounterRec]; norm_num
  nlinarith

end PonnusamyRefinedBohr

/-! ### Carlson coefficient inequalities (Lemma 4.3) -/

section CarlsonLemma43

/-- **Carlson's odd coefficient inequality (Lemma 4.3(a))**: for `f ∈ Complex.IsDiskSchur` and
`k : ℕ`, `‖a_{2k+1}‖ ≤ 1 - ∑_{j=0}^k ‖a_j‖^2`. -/
theorem carlson_odd_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) (k : ℕ) :
    ‖Complex.taylorCoeffZero f (2 * k + 1)‖ ≤
      1 - ‖Complex.taylorCoeffZero f 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero f j‖ ^ 2 :=
  hf.norm_taylorCoeffZero_two_mul_add_one_le k

/-- **Carlson's even coefficient inequality (Lemma 4.3(b))**: for `f ∈ Complex.IsDiskSchur` and
`1 ≤ k`, `‖a_{2k}‖ ≤ 1 - ∑_{j=0}^{k-1} ‖a_j‖^2 - ‖a_k‖^2 / (1 + ‖a_0‖)`. -/
theorem carlson_even_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {k : ℕ} (hk : 1 ≤ k) :
    ‖Complex.taylorCoeffZero f (2 * k)‖ ≤
      1 - ‖Complex.taylorCoeffZero f 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 (k - 1), ‖Complex.taylorCoeffZero f j‖ ^ 2 -
        ‖Complex.taylorCoeffZero f k‖ ^ 2 / (1 + ‖Complex.taylorCoeffZero f 0‖) :=
  hf.norm_taylorCoeffZero_two_mul_le hk

end CarlsonLemma43

/-! ### Allu–Halder operator Schwarz–Pick bound (Lemma 4.2) -/

section AlluHalderLemma42

private lemma pick_monotone_aux {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (a + r) / (1 + a * r) ≤ (b + r) / (1 + b * r) := by
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [sub_nonneg.mpr hab, show 0 ≤ 1 - r ^ 2 by nlinarith]

/-- **Unrestricted Allu–Halder operator Schwarz–Pick norm bound**: for any `f ∈ IsOpDiskSchur`
and `z ∈ Metric.ball (0 : ℂ) 1`, `‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)`. -/
theorem operator_schwarz_pick_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  refine opNorm_le_of_unit_inner_le (f z) (by positivity) fun x y hx hy ↦ ?_
  have hinner0 : ‖⟪x, f 0 y⟫_ℂ‖ ≤ ‖f 0‖ :=
    (norm_inner_le_norm x (f 0 y)).trans
      (by simpa [hx, hy] using mul_le_mul hx.le ((f 0).le_opNorm y) (norm_nonneg _) zero_le_one)
  exact ((hf.inner_isDiskSchur hx.le hy.le).norm_le_add_div_one_add_mul hz).trans
    (pick_monotone_aux (norm_nonneg _) hinner0 (norm_nonneg _) (mem_ball_zero_iff.mp hz))

/-- **Allu–Halder Lemma 4.2**: specialization of `operator_schwarz_pick_norm_le` to functions
with `f 0 = a₀ • 1` on a nontrivial complex Hilbert space. -/
theorem allu_halder_lemma4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f) {a₀ : ℂ}
    (ha0 : f 0 = a₀ • (1 : H →L[ℂ] H)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖a₀‖ + ‖z‖) / (1 + ‖a₀‖ * ‖z‖) := by
  have hnorm0 : ‖f 0‖ = ‖a₀‖ := by rw [ha0, norm_smul, norm_one, mul_one]
  simpa [hnorm0] using operator_schwarz_pick_norm_le hf hz

end AlluHalderLemma42

/-! ### Popescu's coefficient bound `(4.5)` and operator Bohr theorem (Theorem A) -/

section PopescuTheoremA

private noncomputable def iterDslopeOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℕ → (ℂ → E) → ℂ → E
  | 0, φ => φ
  | k + 1, φ => dslope (iterDslopeOp k φ) 0

private lemma taylorCoeffZeroOp_dslope_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (h0 : φ 0 = 0) (j : ℕ) :
    taylorCoeffZeroOp (dslope φ 0) j = taylorCoeffZeroOp φ (j + 1) := by
  have hd := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hφ
  let c : ℕ → E := fun n ↦ if n = 0 then 0 else taylorCoeffZeroOp (dslope φ 0) (n - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • c n) (φ z) := fun z hz ↦ by
    rw [← (by simpa [h0] using sub_smul_dslope φ 0 z : z • dslope φ 0 z = φ z)]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, smul_zero, sub_zero]
    refine ((hasSum_taylorCoeffZeroOp_mul_pow hd hz).const_smul z).congr_fun fun k ↦ ?_
    rw [ite_eq_right (fun hk0 ↦ absurd hk0 (Nat.succ_ne_zero k)), Nat.add_sub_cancel, pow_succ',
      smul_smul]
  exact (taylorCoeffZeroOp_eq_of_hasSum_on_ball hsum (j + 1)).symm

private lemma iterDslopeOp_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℂ → E} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (m : ℕ)
    (h0 : ∀ j < m, iteratedDeriv j φ 0 = 0) :
    DifferentiableOn ℂ (iterDslopeOp m φ) (Metric.ball 0 1) ∧
      (∀ z : ℂ, φ z = z ^ m • iterDslopeOp m φ z) ∧
      ∀ k : ℕ, taylorCoeffZeroOp (iterDslopeOp m φ) k = taylorCoeffZeroOp φ (k + m) := by
  induction m with
  | zero => exact ⟨hφ, fun _ ↦ by simp [iterDslopeOp], fun _ ↦ by simp [iterDslopeOp]⟩
  | succ m ih =>
    obtain ⟨hd, hmul, htc⟩ := ih fun j hj ↦ h0 j (Nat.lt_succ_of_lt hj)
    have hzero : iterDslopeOp m φ 0 = 0 := by
      have hm := htc 0
      rwa [taylorCoeffZeroOp_zero, zero_add, taylorCoeffZeroOp_def, h0 m (Nat.lt_succ_self m),
        smul_zero] at hm
    have hd' :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hd
    refine ⟨hd', fun z ↦ ?_, fun k ↦ ?_⟩
    · have hstep : z • iterDslopeOp (m + 1) φ z = iterDslopeOp m φ z := by
        simpa [iterDslopeOp, hzero] using sub_smul_dslope (iterDslopeOp m φ) 0 z
      rw [hmul z, ← hstep, pow_succ, smul_smul]
    · rw [iterDslopeOp, taylorCoeffZeroOp_dslope_zero hd hzero k, htc (k + 1), add_assoc,
        add_comm 1 m]

private lemma exists_symmetrized_isOpDiskSchur {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ g : ℂ → (H →L[ℂ] H), IsOpDiskSchur g ∧ g 0 = f 0 ∧
      taylorCoeffZeroOp g n = taylorCoeffZeroOp f n ∧
      ∀ j < n, iteratedDeriv j (fun z ↦ g z - f 0) 0 = 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := exp (2 * Real.pi * I / (n : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    rw [show ω = exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * I) by
      dsimp [ω]; congr 1; push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hω_pow : ω ^ n = 1 := by rw [← exp_nat_mul, mul_div_cancel₀ _ hn_ne, exp_two_pi_mul_I]
  let g : ℂ → (H →L[ℂ] H) := fun z ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, f (ω ^ k * z)
  have hrot_mem : ∀ (k : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      ω ^ k * z ∈ Metric.ball (0 : ℂ) 1 := fun k z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hg_schur : IsOpDiskSchur g := isOpDiskSchur_iff.mpr
    ⟨(DifferentiableOn.fun_sum fun k _ ↦
        hf.differentiableOn.comp (differentiableOn_id.const_mul (ω ^ k))
          fun _ hw ↦ hrot_mem k hw).const_smul (n : ℂ)⁻¹,
      fun z hz ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn_pos, mul_one]
        exact (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hf.norm_le_one (hrot_mem k hz)).trans_eq (by simp))⟩
  let c : ℕ → (H →L[ℂ] H) := fun m ↦
    ((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (ω ^ m) ^ k) • taylorCoeffZeroOp f m
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ z ^ m • c m) (g z) := fun z hz ↦ by
    have hterm : ∀ k ∈ Finset.range n,
        HasSum (fun m : ℕ ↦ z ^ m • ((ω ^ m) ^ k • taylorCoeffZeroOp f m)) (f (ω ^ k * z)) :=
      fun k _ ↦ (hasSum_taylorCoeffZeroOp_mul_pow hf.differentiableOn (hrot_mem k hz)).congr_fun
        fun m ↦ by simp only [smul_smul, mul_pow, ← pow_mul, mul_comm k m, mul_comm (z ^ m)]
    refine ((hasSum_sum hterm).const_smul (n : ℂ)⁻¹).congr_fun fun m ↦ ?_
    simp only [c, smul_smul, Finset.mul_sum, ← Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hg0 : g 0 = f 0 := by simpa [c, hn_ne] using taylorCoeffZeroOp_eq_of_hasSum_on_ball hg_sum 0
  have hgn : taylorCoeffZeroOp g n = taylorCoeffZeroOp f n := by
    simpa [c, hω_pow, hn_ne] using taylorCoeffZeroOp_eq_of_hasSum_on_ball hg_sum n
  refine ⟨g, hg_schur, hg0, hgn, fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos; · simp [hg0]
  have hωj_ne : ω ^ j ≠ 1 := by
    rw [← exp_nat_mul, ne_eq, exp_eq_one_iff]; rintro ⟨k, hk⟩
    have him := congrArg im hk
    rw [show (j : ℂ) * (2 * ↑Real.pi * I / (n : ℂ)) =
          (((j : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
        show (k : ℂ) * (2 * ↑Real.pi * I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by
          push_cast; ring, mul_I_im, mul_I_im, ofReal_re, ofReal_re] at him
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 : (j : ℝ) * (2 * Real.pi) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      rw [mul_div_assoc, him]
    have hjk : (j : ℝ) = (k : ℝ) * (n : ℝ) :=
      mul_right_cancel₀ (mul_pos two_pos Real.pi_pos).ne'
        (by linarith [(div_eq_iff hn_pos.ne').mp h1])
    have hk_int : (j : ℤ) = k * (n : ℤ) := by exact_mod_cast hjk
    rcases le_or_gt k 0 with hk0 | hkpos
    · have : (j : ℤ) ≤ 0 := hk_int ▸ mul_nonpos_of_nonpos_of_nonneg hk0 (Int.natCast_nonneg n)
      omega
    · have : (n : ℤ) ≤ k * (n : ℤ) := le_mul_of_one_le_left (Int.natCast_nonneg n) hkpos
      omega
  have hgeom : ∑ k ∈ Finset.range n, (ω ^ j) ^ k = 0 := by
    have hmul := geom_sum_mul (ω ^ j) n
    have hpow : (ω ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm j n, pow_mul, hω_pow, one_pow]
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωj_ne)
  have hgj : iteratedDeriv j g 0 = 0 := by
    have h := congrArg ((j.factorial : ℂ) • ·) (by
      simpa [c, hgeom] using taylorCoeffZeroOp_eq_of_hasSum_on_ball hg_sum j)
    rwa [taylorCoeffZeroOp_def, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
      smul_zero] at h
  have hg_c : ContDiffAt ℂ j g 0 :=
    (hg_schur.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
  rw [iteratedDeriv_fun_sub hg_c contDiffAt_const, hgj, iteratedDeriv_const,
    ite_eq_right (fun h0 ↦ absurd h0 hjpos.ne'), sub_zero]

private lemma norm_sub_conj_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℂ) (u w : H) :
    ‖u - starRingEnd ℂ a • w‖ ^ 2 - ‖w - a • u‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖u‖ ^ 2 - ‖w‖ ^ 2) := by
  have hcross : RCLike.re ⟪u, starRingEnd ℂ a • w⟫_ℂ = RCLike.re ⟪w, a • u⟫_ℂ := by
    rw [inner_smul_right, inner_smul_right, RCLike.re_to_complex, RCLike.re_to_complex]
    calc (starRingEnd ℂ a * ⟪u, w⟫_ℂ).re
        = (starRingEnd ℂ (starRingEnd ℂ a * ⟪u, w⟫_ℂ)).re := (Complex.conj_re _).symm
      _ = (a * ⟪w, u⟫_ℂ).re := by rw [map_mul, Complex.conj_conj, inner_conj_symm]
  rw [norm_sub_sq (𝕜 := ℂ) u _, norm_sub_sq (𝕜 := ℂ) w _, hcross, norm_smul, norm_conj, mul_pow,
    norm_smul, mul_pow]
  ring

private lemma iteratedDeriv_pow_mul_zero_op_of_lt {n m : ℕ} (hnm : n < m) {G : ℂ → ℂ}
    (hG : ContDiffAt ℂ n G 0) : iteratedDeriv n (fun u : ℂ ↦ u ^ m * G u) 0 = 0 := by
  have hp : ContDiffAt ℂ n (fun u : ℂ ↦ u ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_fun_mul hp hG]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h him), Nat.cast_zero, mul_zero,
    zero_mul]

/-- **Popescu's coefficient bound `(4.5)`**: for `f ∈ IsOpDiskSchur` on a complex Hilbert space
`H` with `f 0 = a₀ • 1` and `‖a₀‖ < 1`, every Taylor coefficient at `0` of order `n ≥ 1` satisfies
`‖taylorCoeffZeroOp f n‖ ≤ 1 - ‖a₀‖ ^ 2`. -/
theorem popescu_coeff_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f) {a₀ : ℂ}
    (ha0 : f 0 = a₀ • (1 : H →L[ℂ] H)) (ha0_lt : ‖a₀‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZeroOp f n‖ ≤ 1 - ‖a₀‖ ^ 2 := by
  obtain ⟨g, hg, hg0, hgn, hg_zero⟩ := exists_symmetrized_isOpDiskSchur hf hn
  let φ : ℂ → (H →L[ℂ] H) := fun z ↦ g z - f 0
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    hg.differentiableOn.sub (differentiableOn_const _)
  obtain ⟨hG_diff, hG_mul, hG_tc⟩ := iterDslopeOp_spec hφ_diff n hg_zero
  let G : ℂ → (H →L[ℂ] H) := iterDslopeOp n φ
  have hG0 : G 0 = taylorCoeffZeroOp f n := by
    have h0 := hG_tc 0; rw [taylorCoeffZeroOp_zero, zero_add] at h0
    have hg_c : ContDiffAt ℂ n g 0 :=
      (hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hderiv : iteratedDeriv n φ 0 = iteratedDeriv n g 0 := by
      dsimp only [φ]
      rw [iteratedDeriv_fun_sub hg_c contDiffAt_const, iteratedDeriv_const,
        ite_eq_right (fun h ↦ absurd h (by omega)), sub_zero]
    change iterDslopeOp n φ 0 = taylorCoeffZeroOp f n
    rw [h0, taylorCoeffZeroOp_def, hderiv, ← taylorCoeffZeroOp_def, hgn]
  let den : ℂ → (H →L[ℂ] H) := fun z ↦ 1 - starRingEnd ℂ a₀ • g z
  have hden_diff : DifferentiableOn ℂ den (Metric.ball 0 1) :=
    (differentiableOn_const _).sub
      ((differentiableOn_const (starRingEnd ℂ a₀)).smul hg.differentiableOn)
  have hden_unit : ∀ z ∈ Metric.ball (0 : ℂ) 1, IsUnit (den z) := fun z hz ↦
    isUnit_one_sub_of_norm_lt_one (by
      rw [norm_smul, norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.norm_le_one hz)).trans_lt ha0_lt)
  let invDen : ℂ → (H →L[ℂ] H) := fun z ↦ Ring.inverse (den z)
  have hinv_diff : DifferentiableOn ℂ invDen (Metric.ball 0 1) := hden_diff.inverse hden_unit
  let K : ℂ → (H →L[ℂ] H) := fun z ↦ G z * invDen z
  let Φ : ℂ → (H →L[ℂ] H) := fun z ↦ φ z * invDen z
  have hΦ_eq : ∀ z : ℂ, Φ z = z ^ n • K z := fun z ↦ by
    simp only [Φ, K, G, hG_mul z, smul_mul_assoc]
  have hΦ_schur : IsOpDiskSchur Φ := isOpDiskSchur_iff.mpr
    ⟨hφ_diff.mul hinv_diff, fun z hz ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; let u : H := invDen z v
      have hv : u - starRingEnd ℂ a₀ • (g z u) = v := by
        simpa [den, u] using congrArg (fun T : H →L[ℂ] H ↦ T v)
          (Ring.mul_inverse_cancel _ (hden_unit z hz))
      have hsq : ‖v‖ ^ 2 - ‖Φ z v‖ ^ 2 = (1 - ‖a₀‖ ^ 2) * (‖u‖ ^ 2 - ‖g z u‖ ^ 2) := by
        rw [show Φ z v = g z u - a₀ • u by simp [Φ, φ, u, ha0], ← hv]
        exact norm_sub_conj_smul_sq a₀ u (g z u)
      have h1a : 0 ≤ 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀, ha0_lt]
      have hgu : ‖g z u‖ ≤ ‖u‖ :=
        ((g z).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) (hg.norm_le_one hz))
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        linarith [mul_nonneg h1a (show 0 ≤ ‖u‖ ^ 2 - ‖g z u‖ ^ 2 by
          nlinarith [norm_nonneg u, norm_nonneg (g z u), hgu])])⟩
  have hK0_norm : ‖K 0‖ ≤ 1 := opNorm_le_of_unit_inner_le (K 0) zero_le_one fun x y hx hy ↦ by
    have hψ_schur := hΦ_schur.inner_isDiskSchur hx.le hy.le
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
    have hkxy_diff : DifferentiableOn ℂ (fun z ↦ ⟪x, K z y⟫_ℂ) (Metric.ball 0 1) :=
      L.differentiable.comp_differentiableOn (hG_diff.mul hinv_diff)
    have hψ_eq : ∀ z : ℂ, ⟪x, Φ z y⟫_ℂ = z ^ n * ⟪x, K z y⟫_ℂ := fun z ↦ by
      rw [hΦ_eq z, smul_apply, inner_smul_right]
    have hψ_zero : ∀ j < n, iteratedDeriv j (fun z ↦ ⟪x, Φ z y⟫_ℂ) 0 = 0 := fun j hj ↦ by
      rw [show (fun z ↦ ⟪x, Φ z y⟫_ℂ) = fun z ↦ z ^ n * ⟪x, K z y⟫_ℂ from funext hψ_eq]
      exact iteratedDeriv_pow_mul_zero_op_of_lt hj
        (hkxy_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hle_t : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖⟪x, K (r : ℂ) y⟫_ℂ‖ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
      have hbd := hψ_schur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hψ_zero hmem
      rw [hψ_eq, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le] at hbd
      exact le_of_mul_le_mul_left (hbd.trans_eq (mul_one _).symm) (pow_pos hr.1 n)
    exact le_of_tendsto ((hkxy_diff.analyticAt (isOpen_ball.mem_nhds
      (mem_ball_self one_pos))).continuousAt.norm.tendsto.comp
      ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)) hle_t
  have h1a_pos : 0 < 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀, ha0_lt]
  have hden0 : den 0 = ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hconj : starRingEnd ℂ a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
    simp only [den, hg0, ha0, smul_smul, hconj]; ext v; simp [sub_smul]
  have hinv0 : invDen 0 = ((1 - ‖a₀‖ ^ 2 : ℝ)⁻¹ : ℂ) • (1 : H →L[ℂ] H) := by
    let B : H →L[ℂ] H := ((1 - ‖a₀‖ ^ 2 : ℝ)⁻¹ : ℂ) • (1 : H →L[ℂ] H)
    have hmul_B : den 0 * B = 1 := by
      rw [hden0, smul_mul_smul_comm, mul_one,
        show (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖a₀‖ ^ 2 : ℝ)⁻¹ : ℂ)) = 1 by
          exact_mod_cast mul_inv_cancel₀ h1a_pos.ne', one_smul]
    calc invDen 0 = invDen 0 * (den 0 * B) := by rw [hmul_B, mul_one]
      _ = (invDen 0 * den 0) * B := (mul_assoc _ _ _).symm
      _ = B := by rw [Ring.inverse_mul_cancel _ (hden_unit 0 (mem_ball_self one_pos)), one_mul]
  have hK0_eq : K 0 = ((1 - ‖a₀‖ ^ 2 : ℝ)⁻¹ : ℂ) • taylorCoeffZeroOp f n := by
    simp only [K, hG0, hinv0, mul_smul_comm, mul_one]
  rwa [hK0_eq, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg h1a_pos.le,
    inv_mul_le_iff₀ h1a_pos, mul_one] at hK0_norm

private lemma isOpDiskSchur_eqOn_const_of_scalar_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {g : ℂ → (H →L[ℂ] H)} (hg : IsOpDiskSchur g) {c : ℂ}
    (hc : ‖c‖ = 1) (hg0 : g 0 = c • (1 : H →L[ℂ] H)) :
    Set.EqOn g (Function.const ℂ (g 0)) (Metric.ball 0 1) := by
  intro z hz; rw [Function.const_apply, hg0]; ext x
  by_cases hx : x = 0; · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let x₁ : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hx₁ : ‖x₁‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  have hscalar := hg.inner_isDiskSchur hx₁.le hx₁.le
  have h0_eq : ⟪x₁, g 0 x₁⟫_ℂ = c := by
    simp [hg0, inner_smul_right, inner_self_eq_norm_sq_to_K, hx₁]
  have hconst := hscalar.eqOn_const_of_norm_eq_one (mem_ball_self one_pos) (by rw [h0_eq, hc]) hz
  rw [Function.const_apply, h0_eq] at hconst
  dsimp only at hconst
  have hsq : ‖g z x₁ - c • x₁‖ ^ 2 ≤ 0 := by
    have hns := norm_sub_sq (𝕜 := ℂ) (g z x₁) (c • x₁)
    have hcross : RCLike.re ⟪g z x₁, c • x₁⟫_ℂ = 1 := by
      rw [inner_smul_right, RCLike.re_to_complex, ← inner_conj_symm (g z x₁) x₁, hconst]
      have hc2 : (c * starRingEnd ℂ c).re = ‖c‖ ^ 2 := by
        rw [mul_comm, conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hc2, hc, one_pow]
    have h1 : ‖g z x₁‖ ≤ 1 :=
      ((g z).le_opNorm x₁).trans (by rw [hx₁, mul_one]; exact hg.norm_le_one hz)
    have hnorm_g : ‖g z x₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (g z x₁)]
    have hnorm_c : ‖c • x₁‖ ^ 2 = 1 := by rw [norm_smul, hc, hx₁, mul_one, one_pow]
    linarith
  have hx₁_eq : g z x₁ = c • x₁ :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  have hx_eq : x = (‖x‖ : ℂ) • x₁ := by simp [x₁, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  nth_rw 1 [hx_eq]; rw [map_smul, hx₁_eq]
  simp only [smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [smul_smul, mul_comm (‖x‖ : ℂ) c, ← smul_smul, ← hx_eq]

/-- **Popescu's Theorem A (operator-valued Bohr theorem)**: if `f : ℂ → (H →L[ℂ] H)` is complex
differentiable on `Metric.ball 0 1` with uniform norm bound `‖f z‖ ≤ M` (`0 ≤ M`) and scalar
constant term `f 0 = a₀ • 1`, then `∑' n, ‖taylorCoeffZeroOp f n‖ * r ^ n ≤ M` for all
`r ∈ [0, 1 / 3]`, with strict inequality unless `f` is constant on `Metric.ball 0 1`. -/
theorem popescu_theoremA_of_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) {a₀ : ℂ}
    (ha0 : f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) ≤ M ∧
      ((∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ f 0) →
        ∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n < M) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hf_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 := fun z hz ↦
      norm_le_zero_iff.mp (hbound z hz)
    have hcoeff_zero : ∀ n : ℕ, taylorCoeffZeroOp f n = 0 :=
      taylorCoeffZeroOp_eq_of_hasSum_on_ball (f := f) (A := fun _ ↦ 0)
        fun z hz ↦ by rw [hf_zero z hz]; simp
    exact ⟨by simp [hcoeff_zero], fun ⟨z, hz, hne⟩ ↦
      absurd (by rw [hf_zero z hz, hf_zero 0 (mem_ball_self one_pos)]) hne⟩
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  by_cases hsub : Subsingleton H
  · exact ⟨by simp [fun n ↦ Subsingleton.elim (taylorCoeffZeroOp f n) 0, hM],
      fun ⟨z, _, hne⟩ ↦ absurd (Subsingleton.elim (f z) (f 0)) hne⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  let g : ℂ → (H →L[ℂ] H) := fun z ↦ (M : ℂ)⁻¹ • f z
  have hg_schur : IsOpDiskSchur g := isOpDiskSchur_iff.mpr ⟨hf.const_smul (M : ℂ)⁻¹, fun z hz ↦ by
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hM, inv_mul_le_iff₀ hM_pos, mul_one]
    exact hbound z hz⟩
  have hg0 : g 0 = ((M : ℂ)⁻¹ * a₀) • (1 : H →L[ℂ] H) := by simp [g, ha0, smul_smul]
  have hca_le : ‖(M : ℂ)⁻¹ * a₀‖ ≤ 1 := by
    rw [← show ‖g 0‖ = ‖(M : ℂ)⁻¹ * a₀‖ by rw [hg0, norm_smul, norm_one, mul_one]]
    exact hg_schur.norm_le_one (mem_ball_self one_pos)
  have htc_g : ∀ n : ℕ, taylorCoeffZeroOp g n = (M : ℂ)⁻¹ • taylorCoeffZeroOp f n :=
    taylorCoeffZeroOp_eq_of_hasSum_on_ball (f := g)
      (A := fun k ↦ (M : ℂ)⁻¹ • taylorCoeffZeroOp f k) fun z hz ↦
        ((hasSum_taylorCoeffZeroOp_mul_pow hf hz).const_smul (M : ℂ)⁻¹).congr_fun fun k ↦
          smul_comm (z ^ k) (M : ℂ)⁻¹ (taylorCoeffZeroOp f k)
  rcases eq_or_lt_of_le hca_le with hca_eq | hca_lt
  · have hconst_g := isOpDiskSchur_eqOn_const_of_scalar_norm_eq_one hg_schur hca_eq hg0
    have hconst_f : Set.EqOn f (Function.const ℂ (f 0)) (Metric.ball 0 1) := fun z hz ↦ by
      have hz' := hconst_g hz; simp only [g, Function.const_apply] at hz'
      simpa [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hM_pos.ne' : (M : ℂ) ≠ 0)] using
        congrArg ((M : ℂ) • ·) hz'
    have hcoeff : ∀ n : ℕ, taylorCoeffZeroOp f n = if n = 0 then f 0 else 0 :=
      taylorCoeffZeroOp_eq_of_hasSum_on_ball (f := f) (A := fun k ↦ if k = 0 then f 0 else 0)
        fun z hz ↦ by
          rw [hconst_f hz, Function.const_apply]
          simpa using hasSum_single (0 : ℕ) (f := fun k : ℕ ↦ z ^ k • if k = 0 then f 0 else 0)
            fun b hb ↦ by simp [hb]
    have htsum_eq : (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) = ‖f 0‖ := by
      rw [tsum_eq_single 0 (fun b hb ↦ by simp [hcoeff b, hb]), pow_zero, mul_one,
        taylorCoeffZeroOp_zero]
    exact ⟨htsum_eq ▸ hbound 0 (mem_ball_self one_pos), fun ⟨_, hz, hne⟩ ↦ absurd (hconst_f hz) hne⟩
  · have hcoeff_bd : ∀ k : ℕ, ‖taylorCoeffZeroOp g (k + 1)‖ ≤ 1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2 :=
      fun k ↦ popescu_coeff_bound hg_schur hg0 hca_lt (Nat.le_add_left 1 k)
    have hhr1 : r < 1 := by linarith
    have hs_tail : Summable fun k : ℕ ↦ ‖taylorCoeffZeroOp g (k + 1)‖ * r ^ (k + 1) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg hr0 _))
        (((summable_geometric_of_lt_one hr0 hhr1).mul_left r).mul_left
          (1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2) |>.congr fun k ↦ by rw [pow_succ']; ring)
    have htail_le : (∑' k : ℕ, ‖taylorCoeffZeroOp g (k + 1)‖ * r ^ (k + 1)) ≤
        (1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2) * (r / (1 - r)) := by
      have hgeom : HasSum (fun k : ℕ ↦ (1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2) * (r * r ^ k))
          ((1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2) * (r / (1 - r))) := by
        rw [div_eq_mul_inv]; exact ((hasSum_geometric_of_lt_one hr0 hhr1).mul_left r).mul_left _
      refine hasSum_le (fun k ↦ ?_) hs_tail.hasSum hgeom
      calc ‖taylorCoeffZeroOp g (k + 1)‖ * r ^ (k + 1)
          ≤ (1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2) * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg hr0 _)
        _ = (1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2) * (r * r ^ k) := by rw [pow_succ']; ring
    have hr_div : r / (1 - r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sub_pos.mpr hhr1) zero_lt_two]; linarith
    have h1a : 0 ≤ 1 - ‖(M : ℂ)⁻¹ * a₀‖ ^ 2 := by nlinarith [norm_nonneg ((M : ℂ)⁻¹ * a₀), hca_lt]
    have hs_g : Summable fun n : ℕ ↦ ‖taylorCoeffZeroOp g n‖ * r ^ n :=
      (summable_nat_add_iff 1).mp hs_tail
    have hsplit_g := hs_g.tsum_eq_zero_add
    simp only [taylorCoeffZeroOp_zero, pow_zero, mul_one] at hsplit_g
    have hg0_norm : ‖g 0‖ = ‖(M : ℂ)⁻¹ * a₀‖ := by rw [hg0, norm_smul, norm_one, mul_one]
    have hhalf := mul_le_mul_of_nonneg_left hr_div h1a
    have hpos : 0 < 1 - ‖(M : ℂ)⁻¹ * a₀‖ := sub_pos.mpr hca_lt
    have hg_sum_lt : (∑' n : ℕ, ‖taylorCoeffZeroOp g n‖ * r ^ n) < 1 := by
      rw [hsplit_g, hg0_norm]
      linarith [show 0 < (1 - ‖(M : ℂ)⁻¹ * a₀‖) ^ 2 / 2 by positivity]
    have hM_mul : (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) =
        M * ∑' n : ℕ, ‖taylorCoeffZeroOp g n‖ * r ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        rw [htc_g n, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hM]
        field_simp [hM_pos.ne']
    have hstrict : ∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n < M := by
      rw [hM_mul]; nlinarith [hg_sum_lt, hM_pos]
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- Sharpness of `1 / 3` in Popescu's Theorem A: for any nontrivial complex Hilbert space `H`
and every `r ∈ (1 / 3, 1)`, there is `f ∈ IsOpDiskSchur` with `f 0 = a₀ • 1` whose Bohr
majorant sum at `r` strictly exceeds `1`. -/
theorem popescu_theoremA_sharp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {r : ℝ} (hr1 : 1 / 3 < r) (hr2 : r < 1) :
    ∃ f : ℂ → (H →L[ℂ] H), IsOpDiskSchur f ∧
      (∃ a₀ : ℂ, f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
      1 < ∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n := by
  obtain ⟨a, _, ha_schur, _, ha_gt⟩ :=
    Complex.exists_diskMoebiusAdd_one_lt_bohrMajorantSum ⟨hr1, hr2⟩
  let f : ℂ → (H →L[ℂ] H) := fun z ↦ Complex.diskMoebiusAdd a z • (1 : H →L[ℂ] H)
  have hts : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ z ^ k •
      (Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) k • (1 : H →L[ℂ] H))) (f z) :=
    fun z hz ↦ ((Complex.hasSum_taylorCoeffZero_mul_pow ha_schur.differentiableOn hz).smul_const
      (1 : H →L[ℂ] H)).congr_fun fun k ↦ by rw [mul_comm, ← smul_smul]
  have hbohr_eq : ∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n =
      Complex.bohrMajorantSum (Complex.diskMoebiusAdd a) r := by
    rw [Complex.bohrMajorantSum_def]
    exact tsum_congr fun n ↦ by
      rw [taylorCoeffZeroOp_eq_of_hasSum_on_ball hts n, norm_smul, norm_one, mul_one]
  exact ⟨f, isOpDiskSchur_iff.mpr ⟨ha_schur.differentiableOn.smul (differentiableOn_const _),
    fun z hz ↦ by rw [norm_smul, norm_one, mul_one]; exact ha_schur.norm_le_one hz⟩,
    ⟨(a : ℂ), by simp [f]⟩, hbohr_eq ▸ ha_gt⟩

end PopescuTheoremA

end Papers.arxiv_2411_01677
