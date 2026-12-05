module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianCovariance
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import PaperLib.Statistics.SampleCovariance.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Sub-Gaussian Sample Covariance Concentration

Zero-mean properties and tail-vector bridges for `IsSubgaussianVec`, together with non-asymptotic
spectral-norm tail bounds for `empSecondMoment` and `besselSampleCov`. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.integral_inner_eq_zero_of_isSubgaussianVec`,
  `Papers.arxiv_2405_20124.integral_eq_zero_of_isSubgaussianVec`,
  `Papers.arxiv_2405_20124.isSubgaussianTailVec_of_isSubgaussianVec`:
  zero-mean property and tail-vector bridge for `IsSubgaussianVec`.
- `Papers.arxiv_2405_20124.tailConst`,
  `Papers.arxiv_2405_20124.tailConst_def`,
  `Papers.arxiv_2405_20124.tailConst_pos`:
  universal concentration constant `13890` and positivity.
- `Papers.arxiv_2405_20124.lem_operator_norm_tail_secondMoment_const`,
  `Papers.arxiv_2405_20124.lem_operator_norm_tail_secondMoment`,
  `Papers.arxiv_2405_20124.lem_operator_norm_tail_const`,
  `Papers.arxiv_2405_20124.lem_operator_norm_tail`:
  non-asymptotic operator-norm concentration for `empSecondMoment` and `besselSampleCov`.

## Source correspondence

- `main.tex`: Section 2.3.4 and Appendix C.
-/

public section

namespace Papers.arxiv_2405_20124

open MeasureTheory ProbabilityTheory Filter Set Matrix Finset
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

section SubgaussianTail

private lemma sq_le_four_mul_exp_add_exp_neg (t : ℝ) :
    t ^ 2 ≤ 4 * (Real.exp t + Real.exp (-t)) := by
  have h0 : 0 ≤ 1 + |t| / 2 := by positivity
  have hexp : 1 + |t| / 2 ≤ Real.exp (|t| / 2) := by
    linarith [Real.add_one_le_exp (|t| / 2)]
  have hsq : (1 + |t| / 2) ^ 2 ≤ Real.exp |t| := by
    calc (1 + |t| / 2) ^ 2 ≤ Real.exp (|t| / 2) ^ 2 :=
          pow_le_pow_left₀ h0 hexp 2
      _ = Real.exp (2 * (|t| / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp |t| := by ring_nf
  have h1 : t ^ 2 ≤ 4 * Real.exp |t| := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h2 : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos ht]; linarith [Real.exp_pos t]
  linarith

private lemma integrable_sq_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c P)
    (hYm : AEStronglyMeasurable Y P) :
    Integrable (fun ω ↦ Y ω ^ 2) P := by
  refine Integrable.mono' (((hY.integrable_exp_mul 1).add
    (hY.integrable_exp_mul (-1))).const_mul 4) (hYm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_of_nonneg (sq_nonneg (Y ω)), Pi.add_apply, one_mul, neg_one_mul]
  exact sq_le_four_mul_exp_add_exp_neg (Y ω)

private lemma integrable_mul_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (h₁ : HasSubgaussianMGF Y₁ c₁ P) (h₂ : HasSubgaussianMGF Y₂ c₂ P)
    (h₁m : AEStronglyMeasurable Y₁ P) (h₂m : AEStronglyMeasurable Y₂ P) :
    Integrable (fun ω ↦ Y₁ ω * Y₂ ω) P := by
  have hint1 := integrable_sq_of_hasSubgaussianMGF h₁ h₁m
  have hint2 := integrable_sq_of_hasSubgaussianMGF h₂ h₂m
  refine Integrable.mono' ((hint1.add hint2).const_mul (1 / 2 : ℝ)) (h₁m.mul h₂m)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have hle : |Y₁ ω * Y₂ ω| ≤ (1 / 2 : ℝ) * (Y₁ ω ^ 2 + Y₂ ω ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Y₁ ω - Y₂ ω), sq_nonneg (Y₁ ω + Y₂ ω)]
  exact hle

/-- Every linear projection of a sub-Gaussian random vector has zero mean. -/
theorem integral_inner_eq_zero_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {σsq : ℝ≥0}
    (hZ : IsSubgaussianVec Z σsq P) (u : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪u, Z ω⟫_ℝ ∂P = 0 :=
  HasSubgaussianMGF.integral_eq_zero (hZ u)

/-- Every sub-Gaussian random vector in `EuclideanSpace ℝ (Fin p)` has Bochner mean zero. -/
theorem integral_eq_zero_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {σsq : ℝ≥0}
    (hZ : IsSubgaussianVec Z σsq P) :
    ∫ ω, Z ω ∂P = 0 := by
  have hcoord : ∀ j : Fin p, AEMeasurable (fun ω ↦ (Z ω).ofLp j) P := fun j ↦
    (hZ.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable
  have hZ_meas : AEStronglyMeasurable Z P := by
    have hfun : AEMeasurable (fun ω (j : Fin p) ↦ (Z ω).ofLp j) P :=
      aemeasurable_pi_iff.mpr hcoord
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp_aemeasurable
      hfun).aestronglyMeasurable
  have hZ_int : Integrable Z P :=
    hZ.integrable_norm_euclideanSpace.mono' hZ_meas (ae_of_all _ fun _ ↦ le_rfl)
  ext j
  let proj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp := proj.integral_comp_comm hZ_int
  change proj (∫ ω, Z ω ∂P) = 0
  rw [← hcomp]
  exact HasSubgaussianMGF.integral_eq_zero (hZ.hasSubgaussianMGF_coord_euclideanSpace j)

/-- A `σsq`-sub-Gaussian vector with `0 < σsq` satisfies `IsSubgaussianTailVec` with tail
parameter `√(2 * σsq)`. -/
theorem isSubgaussianTailVec_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {σsq : ℝ≥0} (hσ : 0 < σsq)
    (hZ : IsSubgaussianVec Z σsq P) :
    IsSubgaussianTailVec Z (Real.sqrt (2 * (σsq : ℝ))) P := by
  have hσR : (0 : ℝ) < σsq := mod_cast hσ
  refine ⟨Real.sqrt_pos.mpr (by positivity), fun u hu t ht ↦ ?_⟩
  have hmgf : HasSubgaussianMGF (fun ω ↦ ⟪u, Z ω⟫_ℝ) σsq P :=
    hZ.hasSubgaussianMGF_inner_of_norm_le_one hu.le
  have hsub : {ω | t < |⟪Z ω, u⟫_ℝ|} ⊆ {ω | t ≤ |⟪u, Z ω⟫_ℝ|} := fun ω (hω : t < _) ↦ by
    rw [real_inner_comm] at hω
    exact hω.le
  have htail := (measureReal_mono hsub (measure_ne_top P _)).trans
    (hmgf.measure_abs_ge_le hσ ht)
  have hKsq : Real.sqrt (2 * (σsq : ℝ)) ^ 2 = 2 * (σsq : ℝ) := Real.sq_sqrt (by positivity)
  have heq : -((t / Real.sqrt (2 * (σsq : ℝ))) ^ 2) = -t ^ 2 / (2 * (σsq : ℝ)) := by
    rw [div_pow, hKsq]; ring
  rwa [heq]

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
    calc (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := pow_lt_pow_left₀ hexp1 (by norm_num) two_ne_zero
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [show (4 : ℝ) < (2.7 : ℝ) ^ 2 by norm_num]

private lemma log_five_lt_two : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 5)]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
    calc (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := pow_lt_pow_left₀ hexp1 (by norm_num) two_ne_zero
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [show (5 : ℝ) < (2.7 : ℝ) ^ 2 by norm_num]

private lemma log_eight_lt_three : Real.log 8 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 8)]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
    calc (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) three_ne_zero
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [show (8 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]

private lemma ae_zero_of_isSubgaussianVec_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hX_subg : ∀ k, IsSubgaussianVec (X k) 0 P) :
    (∀ᵐ ω ∂P, ∀ k, X k ω = 0) ∧ popSecondMoment X P = 0 := by
  have hcoord : ∀ (k : Fin n) (i : Fin p), ∀ᵐ ω ∂P, (X k ω).ofLp i = 0 := fun k i ↦
    (hX_subg k).hasSubgaussianMGF_coord_euclideanSpace i |>.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hae : ∀ᵐ ω ∂P, ∀ k, X k ω = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ (k : Fin n) (i : Fin p), (X k ω).ofLp i = 0 :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hcoord k)
    filter_upwards [hall] with ω hω k
    ext i
    exact hω k i
  have hpop : popSecondMoment X P = 0 := by
    ext i j
    rw [popSecondMoment_apply, Matrix.zero_apply]
    have hzero : ∀ k : Fin n, ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P = 0 := fun k ↦ by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hcoord k i] with ω hω
      simp [hω]
    simp [hzero]
  exact ⟨hae, hpop⟩

private lemma inner_popSecondMoment_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {σsq : ℝ≥0}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_subg : ∀ k, IsSubgaussianVec (X k) σsq P)
    (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, (popSecondMoment X P).toEuclideanLin v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, ⟪u, X k ω⟫_ℝ * ⟪v, X k ω⟫_ℝ ∂P := by
  have hint : ∀ k (i j : Fin p),
      Integrable (fun ω ↦ (X k ω).ofLp i * (X k ω).ofLp j) P := fun k i j ↦
    integrable_mul_of_hasSubgaussianMGF
      ((hX_subg k).hasSubgaussianMGF_coord_euclideanSpace i)
      ((hX_subg k).hasSubgaussianMGF_coord_euclideanSpace j)
      (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ))).measurable.comp
          (hX_meas k)).aestronglyMeasurable
      (((continuous_apply j).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ))).measurable.comp
          (hX_meas k)).aestronglyMeasurable
  have hinner_eq : ∀ k ω,
      ⟪u, X k ω⟫_ℝ * ⟪v, X k ω⟫_ℝ =
        ∑ i : Fin p, ∑ j : Fin p,
          u.ofLp i * v.ofLp j * ((X k ω).ofLp i * (X k ω).ofLp j) := by
    intro k ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_inner : ∀ k i,
      Integrable (fun ω ↦
        ∑ j : Fin p, u.ofLp i * v.ofLp j * ((X k ω).ofLp i * (X k ω).ofLp j)) P :=
    fun k i ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hint k i j).const_mul _
  have hstep1 : ∀ k : Fin n, ∫ ω, ⟪u, X k ω⟫_ℝ * ⟪v, X k ω⟫_ℝ ∂P =
      ∑ i : Fin p, ∑ j : Fin p,
        u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P := fun k ↦ by
    simp_rw [hinner_eq k]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_inner k i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint k i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  simp_rw [hstep1]
  rw [real_inner_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, popSecondMoment_apply]
  calc ∑ i : Fin p, u.ofLp i * ∑ j : Fin p,
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P) * v.ofLp j
      = ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin n,
          (n : ℝ)⁻¹ * (u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin p, ∑ k : Fin n, ∑ j : Fin p,
          (n : ℝ)⁻¹ * (u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (n : ℝ)⁻¹ * ∑ k : Fin n, ∑ i : Fin p, ∑ j : Fin p,
          u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

private lemma spectralNorm_popSecondMoment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ}
    {σsq : ℝ≥0} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_subg : ∀ k, IsSubgaussianVec (X k) σsq P) :
    Matrix.spectralNorm (popSecondMoment X P) ≤ (σsq : ℝ) := by
  refine (Matrix.spectralNorm_le_iff σsq.coe_nonneg).mpr fun v ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : popSecondMoment X P = 0 := by ext i j; simp [popSecondMoment_apply]
    simp [h0, mul_nonneg σsq.coe_nonneg (norm_nonneg v)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let v₀ : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  let w : EuclideanSpace ℝ (Fin p) := (popSecondMoment X P).toEuclideanLin v₀
  have hw_le : ‖w‖ ≤ (σsq : ℝ) := by
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]; exact σsq.coe_nonneg
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : EuclideanSpace ℝ (Fin p) := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hinner_w : ‖w‖ = ⟪u, w⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    rw [hinner_w, inner_popSecondMoment_eq hX_meas hX_subg u v₀]
    have hterm : ∀ k : Fin n, ∫ ω, ⟪u, X k ω⟫_ℝ * ⟪v₀, X k ω⟫_ℝ ∂P ≤ (σsq : ℝ) := fun k ↦ by
      have hu_mgf := (hX_subg k).hasSubgaussianMGF_inner_of_norm_le_one hu_norm.le
      have hv_mgf := (hX_subg k).hasSubgaussianMGF_inner_of_norm_le_one hv₀_norm.le
      have hu_m : AEStronglyMeasurable (fun ω ↦ ⟪u, X k ω⟫_ℝ) P :=
        ((continuous_const.inner continuous_id).measurable.comp (hX_meas k)).aestronglyMeasurable
      have hv_m : AEStronglyMeasurable (fun ω ↦ ⟪v₀, X k ω⟫_ℝ) P :=
        ((continuous_const.inner continuous_id).measurable.comp (hX_meas k)).aestronglyMeasurable
      have hint_uv := integrable_mul_of_hasSubgaussianMGF hu_mgf hv_mgf hu_m hv_m
      have hint_sq : Integrable (fun ω ↦ (⟪u, X k ω⟫_ℝ ^ 2 + ⟪v₀, X k ω⟫_ℝ ^ 2) / 2) P :=
        ((integrable_sq_of_hasSubgaussianMGF hu_mgf hu_m).add
          (integrable_sq_of_hasSubgaussianMGF hv_mgf hv_m)).div_const 2
      have hle_int := integral_mono hint_uv hint_sq fun ω ↦ by
        nlinarith [sq_nonneg (⟪u, X k ω⟫_ℝ - ⟪v₀, X k ω⟫_ℝ)]
      have hsq_u := hu_mgf.integral_sq_le
      have hsq_v := hv_mgf.integral_sq_le
      rw [integral_div, integral_add (integrable_sq_of_hasSubgaussianMGF hu_mgf hu_m)
        (integrable_sq_of_hasSubgaussianMGF hv_mgf hv_m)] at hle_int
      linarith
    calc (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, ⟪u, X k ω⟫_ℝ * ⟪v₀, X k ω⟫_ℝ ∂P
        ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (σsq : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
      _ = (σsq : ℝ) := by simp [hn_pos.ne']
  have hv_eq : v = ‖v‖ • v₀ := by
    rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  calc ‖(popSecondMoment X P).toEuclideanLin v‖
      = ‖(popSecondMoment X P).toEuclideanLin (‖v‖ • v₀)‖ := by rw [← hv_eq]
    _ = ‖v‖ * ‖w‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
    _ ≤ ‖v‖ * (σsq : ℝ) := mul_le_mul_of_nonneg_left hw_le hv_pos.le
    _ = (σsq : ℝ) * ‖v‖ := mul_comm _ _

private lemma spectralNorm_vecMulVec_self_le {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.spectralNorm (Matrix.vecMulVec v.ofLp v.ofLp) ≤ ‖v‖ ^ 2 := by
  refine (Matrix.spectralNorm_le_iff (sq_nonneg ‖v‖)).mpr fun u ↦ ?_
  have hlin : (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u = ⟪v, u⟫_ℝ • v := by
    ext i
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, norm_smul, Real.norm_eq_abs]
  calc |⟪v, u⟫_ℝ| * ‖v‖ ≤ (‖v‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v u) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖u‖ := by ring

private lemma besselSampleCov_eq_smul_empSecondMoment_sub {p n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    besselSampleCov X =
      ((n : ℝ) / ((n : ℝ) - 1)) •
        (empSecondMoment (fun k (_ : Unit) ↦ X k) () -
          Matrix.vecMulVec (TauCeti.finiteMean ℝ X).ofLp (TauCeti.finiteMean ℝ X).ofLp) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hne : (n : ℝ) ≠ 0 := by positivity
  have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
  set m := TauCeti.finiteMean ℝ X
  have hsum_X : ∀ j : Fin p, ∑ k : Fin n, (X k).ofLp j = (n : ℝ) * m.ofLp j := fun j ↦ by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j)
      (TauCeti.sum_eq_card_smul_finiteMean (R := ℝ) X)
    simpa [m, Fintype.card_fin, smul_eq_mul] using hs
  ext j l
  simp only [besselSampleCov_apply, Matrix.smul_apply, Matrix.sub_apply, empSecondMoment_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Fintype.card_fin]
  have hid : ∑ k : Fin n, (X k - m) j * (X k - m) l =
      (n : ℝ) * (((n : ℝ)⁻¹ * ∑ k : Fin n, (X k).ofLp j * (X k).ofLp l) -
        m.ofLp j * m.ofLp l) := by
    have hexp : ∑ k : Fin n, ((X k).ofLp j - m.ofLp j) * ((X k).ofLp l - m.ofLp l) =
        (∑ k : Fin n, (X k).ofLp j * (X k).ofLp l) -
          (∑ k : Fin n, (X k).ofLp j) * m.ofLp l -
          m.ofLp j * (∑ k : Fin n, (X k).ofLp l) +
          (n : ℝ) * (m.ofLp j * m.ofLp l) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [show (∑ k : Fin n, (X k - m) j * (X k - m) l) =
        ∑ k : Fin n, ((X k).ofLp j - m.ofLp j) * ((X k).ofLp l - m.ofLp l) by rfl, hexp,
      hsum_X j, hsum_X l]
    field_simp
    ring
  rw [hid]
  field_simp

private lemma probReal_ge_one_sub_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hsub : Aᶜ ⊆ B) :
    1 - P.real B ≤ P.real A := by
  have h1 : (1 : ℝ) ≤ P.real Aᶜ + P.real A := by
    have hu : (Set.univ : Set Ω) ⊆ Aᶜ ∪ A := fun ω _ ↦ by
      by_cases h : ω ∈ A
      · exact Or.inr h
      · exact Or.inl h
    have hm := (measureReal_mono hu (measure_ne_top P _)).trans (measureReal_union_le Aᶜ A)
    simpa [probReal_univ] using hm
  have h2 : P.real Aᶜ ≤ P.real B := measureReal_mono hsub (measure_ne_top P _)
  linarith

/-- Universal constant `13890` in the sub-Gaussian operator-norm tail bound. -/
def tailConst : ℝ := 13890

theorem tailConst_def : tailConst = 13890 := by rfl

theorem tailConst_pos : 0 < tailConst := by rw [tailConst_def]; norm_num

private lemma tail_p_zero_trivial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : Ω → Matrix (Fin 0) (Fin 0) ℝ) (r : ℝ) (hr : 0 ≤ r)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η / 2 ≤ P.real {ω | Matrix.spectralNorm (M ω) ≤ r} := by
  have huniv : {ω | Matrix.spectralNorm (M ω) ≤ r} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [Subsingleton.elim (M ω) 0, Matrix.spectralNorm_zero]
    exact hr
  rw [huniv, probReal_univ]
  linarith [hη.1]

/-- Non-asymptotic spectral-norm concentration for `empSecondMoment` with explicit constant
`tailConst`. -/
theorem lem_operator_norm_tail_secondMoment_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} (hn : 1 ≤ n) {σsq : ℝ≥0}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k))
    (hX_subg : ∀ k, IsSubgaussianVec (X k) σsq P)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η / 2 ≤ P.real {ω | Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) ≤
      tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
        Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))} := by
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 := hη.2
  have hlog_pos : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη_pos |>.mpr hη_lt)
  rcases eq_zero_or_pos σsq with rfl | hσ_pos
  · obtain ⟨hae, hpop⟩ := ae_zero_of_isSubgaussianVec_zero hX_subg
    let E : Set Ω := {ω | Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) ≤
      tailConst * ((0 : ℝ≥0) : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
        Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))}
    have hzero : ∀ᵐ ω ∂P, ω ∈ E := by
      filter_upwards [hae] with ω hω
      have hemp : empSecondMoment X ω = 0 := by
        ext i j; simp [empSecondMoment_apply, hω]
      simp [E, hemp, hpop]
    have hcompl : P.real Eᶜ = 0 := by
      have hn0 : P Eᶜ = 0 := ae_iff.mp hzero
      simp [Measure.real, hn0]
    have h1 := probReal_ge_one_sub_of_subset (P := P) (A := E) (Set.Subset.refl Eᶜ)
    rw [hcompl] at h1
    change 1 - η / 2 ≤ P.real E
    linarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine tail_p_zero_trivial (fun ω ↦ empSecondMoment X ω - popSecondMoment X P) _ ?_ hη
    exact mul_nonneg (mul_nonneg tailConst_pos.le σsq.coe_nonneg) (by positivity)
  let K : ℝ := Real.sqrt (2 * (σsq : ℝ))
  have htail_vec : ∀ k, IsSubgaussianTailVec (X k) K P := fun k ↦
    isSubgaussianTailVec_of_isSubgaussianVec hσ_pos (hX_subg k)
  let δ : ℝ := Real.log (4 / η)
  have hδ_pos : 0 < δ := Real.log_pos (by rw [one_lt_div hη_pos]; linarith)
  have htail := subgaussian_secondMoment_tail hn hδ_pos h_indep hX_meas htail_vec
  have hK2 : K ^ 2 = 2 * (σsq : ℝ) := Real.sq_sqrt (by positivity)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ_le : (p : ℝ) + δ ≤ 3 * ((p : ℝ) + Real.log η⁻¹) := by
    have h4 : Real.log (4 / η) = Real.log 4 + Real.log η⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hη_pos.ne')]
    dsimp only [δ]
    rw [h4]
    linarith [log_four_lt_two]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_le : 864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n) ≤
      tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
        Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by
    have hdiv : ((p : ℝ) + δ) / n ≤ 3 * (((p : ℝ) + Real.log η⁻¹) / n) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hδ_le hn_pos.le
    have hsqrt : Real.sqrt (((p : ℝ) + δ) / n) ≤
        3 * Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n) := by
      have h1 := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (by norm_num) _)
      have hs3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact h1.trans (mul_le_mul_of_nonneg_right hs3 (Real.sqrt_nonneg _))
    have hσnn : (0 : ℝ) ≤ σsq := σsq.coe_nonneg
    have hsqrt_nn : 0 ≤ Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n) := Real.sqrt_nonneg _
    have hdiv_nn : 0 ≤ ((p : ℝ) + Real.log η⁻¹) / n := by positivity
    rw [tailConst_def]
    calc 864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n)
        ≤ 864 * (2 * (σsq : ℝ)) *
            (3 * Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n) +
              3 * (((p : ℝ) + Real.log η⁻¹) / n)) := by
          rw [hK2]; gcongr
      _ = 5184 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
            Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by ring
      _ ≤ 13890 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
            Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by
          gcongr; norm_num
  have hexp : 2 * Real.exp (-δ) = η / 2 := by
    dsimp only [δ]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη_pos), inv_div]
    ring
  let G : Set Ω := {ω | Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) ≤
      tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
        Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))}
  have hsub : Gᶜ ⊆
      {ω | 864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n) <
        Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)} := by
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hr_le.trans_lt hω
  have hbound : P.real Gᶜ < η / 2 :=
    (measureReal_mono hsub (measure_ne_top P _)).trans_lt (htail.trans_eq hexp)
  have hG := probReal_ge_one_sub_of_subset (P := P) (A := G) (Set.Subset.refl Gᶜ)
  change 1 - η / 2 ≤ P.real G
  linarith

/-- Existential form of `lem_operator_norm_tail_secondMoment_const`. -/
theorem lem_operator_norm_tail_secondMoment :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p n : ℕ} (_hn : 1 ≤ n) {σsq : ℝ≥0}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)},
        iIndepFun X P → (∀ k, Measurable (X k)) →
        (∀ k, IsSubgaussianVec (X k) σsq P) →
        ∀ {η : ℝ}, η ∈ Set.Ioo (0 : ℝ) 1 →
          1 - η / 2 ≤ P.real {ω | Matrix.spectralNorm
            (empSecondMoment X ω - popSecondMoment X P) ≤
              c₀ * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
                Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))} := by
  refine ⟨tailConst, tailConst_pos, ?_⟩
  intro Ω _ P _ p n hn σsq X h_indep hX_meas hX_subg η hη
  exact lem_operator_norm_tail_secondMoment_const hn h_indep hX_meas hX_subg hη

private lemma spectralNorm_smul_add_smul_sub_smul_le {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A B C : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm (a • A + b • B - a • C) ≤
      a * Matrix.spectralNorm A + b * Matrix.spectralNorm B + a * Matrix.spectralNorm C := by
  have h1 := Matrix.spectralNorm_sub_le (a • A + b • B) (a • C)
  have h2 := Matrix.spectralNorm_add_le (a • A) (b • B)
  rw [Matrix.spectralNorm_smul, abs_of_nonneg ha] at h1
  rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h2
  linarith

private lemma spectralNorm_besselSampleCov_sub_le {p n : ℕ} (hn2 : 2 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) {s t : ℝ}
    (hM : Matrix.spectralNorm M ≤ s) (hm : ‖TauCeti.finiteMean ℝ X‖ ≤ t) :
    Matrix.spectralNorm (besselSampleCov X - M) ≤
      2 * Matrix.spectralNorm (empSecondMoment (fun k (_ : Unit) ↦ X k) () - M) +
        (2 / (n : ℝ)) * s + 2 * t ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hcoef_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hn1_pos]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hcoef1_le : 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  let E : Matrix (Fin p) (Fin p) ℝ := empSecondMoment (fun k (_ : Unit) ↦ X k) () - M
  let V : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.vecMulVec (TauCeti.finiteMean ℝ X).ofLp (TauCeti.finiteMean ℝ X).ofLp
  have hsplit : besselSampleCov X - M =
      ((n : ℝ) / ((n : ℝ) - 1)) • E + (1 / ((n : ℝ) - 1)) • M -
        ((n : ℝ) / ((n : ℝ) - 1)) • V := by
    rw [besselSampleCov_eq_smul_empSecondMoment_sub hn2 X]
    have hc : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
      field_simp [hn1_pos.ne']; ring
    ext i j
    simp only [E, V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hc]
    ring
  rw [hsplit]
  have htri : Matrix.spectralNorm
        (((n : ℝ) / ((n : ℝ) - 1)) • E + (1 / ((n : ℝ) - 1)) • M -
          ((n : ℝ) / ((n : ℝ) - 1)) • V) ≤
      (n : ℝ) / ((n : ℝ) - 1) * Matrix.spectralNorm E +
        1 / ((n : ℝ) - 1) * Matrix.spectralNorm M +
        (n : ℝ) / ((n : ℝ) - 1) * Matrix.spectralNorm V :=
    spectralNorm_smul_add_smul_sub_smul_le (div_pos hn_pos hn1_pos).le
      (div_pos one_pos hn1_pos).le E M V
  have ht1 : (n : ℝ) / ((n : ℝ) - 1) * Matrix.spectralNorm E ≤ 2 * Matrix.spectralNorm E :=
    mul_le_mul_of_nonneg_right hcoef_le (Matrix.spectralNorm_nonneg _)
  have ht2 : 1 / ((n : ℝ) - 1) * Matrix.spectralNorm M ≤ (2 / (n : ℝ)) * s :=
    mul_le_mul hcoef1_le hM (Matrix.spectralNorm_nonneg _) (by positivity)
  have ht3 : (n : ℝ) / ((n : ℝ) - 1) * Matrix.spectralNorm V ≤ 2 * t ^ 2 :=
    mul_le_mul hcoef_le
      ((spectralNorm_vecMulVec_self_le (TauCeti.finiteMean ℝ X)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hm 2))
      (Matrix.spectralNorm_nonneg _) (by positivity)
  exact htri.trans (add_le_add (add_le_add ht1 ht2) ht3)

/-- Non-asymptotic spectral-norm concentration for `besselSampleCov` with explicit constant
`tailConst`. -/
theorem lem_operator_norm_tail_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} (hn : 1 ≤ n) {σsq : ℝ≥0}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k))
    (hX_subg : ∀ k, IsSubgaussianVec (X k) σsq P)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η / 2 ≤ P.real {ω | Matrix.spectralNorm
      (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P) ≤
        tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))} := by
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 := hη.2
  have hlog_pos : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη_pos |>.mpr hη_lt)
  rcases eq_zero_or_pos σsq with rfl | hσ_pos
  · obtain ⟨hae, hpop⟩ := ae_zero_of_isSubgaussianVec_zero hX_subg
    let E : Set Ω := {ω | Matrix.spectralNorm
        (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P) ≤
        tailConst * ((0 : ℝ≥0) : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))}
    have hzero : ∀ᵐ ω ∂P, ω ∈ E := by
      filter_upwards [hae] with ω hω
      have hbess : besselSampleCov (fun k ↦ X k ω) = 0 := by
        simp_rw [hω]; exact besselSampleCov_const 0
      simp [E, hbess, hpop]
    have hcompl : P.real Eᶜ = 0 := by
      have hn0 : P Eᶜ = 0 := ae_iff.mp hzero
      simp [Measure.real, hn0]
    have h1 := probReal_ge_one_sub_of_subset (P := P) (A := E) (Set.Subset.refl Eᶜ)
    rw [hcompl] at h1
    change 1 - η / 2 ≤ P.real E
    linarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine tail_p_zero_trivial (fun ω ↦ besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P)
      _ ?_ hη
    exact mul_nonneg (mul_nonneg tailConst_pos.le σsq.coe_nonneg) (by positivity)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpop_norm : Matrix.spectralNorm (popSecondMoment X P) ≤ (σsq : ℝ) :=
    spectralNorm_popSecondMoment_le hX_meas hX_subg
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have huniv : {ω | Matrix.spectralNorm
        (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P) ≤
        tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / ((1 : ℕ) : ℝ) +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / ((1 : ℕ) : ℝ)))} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hb0 : besselSampleCov (fun k ↦ X k ω) = 0 :=
        besselSampleCov_of_card_le_one _ (by simp)
      rw [hb0, zero_sub, Matrix.spectralNorm_neg]
      have hge1 : 1 ≤ ((p : ℝ) + Real.log η⁻¹) / ((1 : ℕ) : ℝ) := by
        rw [Nat.cast_one, div_one]; linarith
      have hsq1 : 1 ≤ Real.sqrt (((p : ℝ) + Real.log η⁻¹) / ((1 : ℕ) : ℝ)) :=
        Real.one_le_sqrt.mpr hge1
      have hbound : (σsq : ℝ) ≤ tailConst * (σsq : ℝ) *
          (((p : ℝ) + Real.log η⁻¹) / ((1 : ℕ) : ℝ) +
            Real.sqrt (((p : ℝ) + Real.log η⁻¹) / ((1 : ℕ) : ℝ))) := by
        rw [tailConst_def]
        nlinarith [σsq.coe_nonneg]
      exact hpop_norm.trans hbound
    rw [huniv, probReal_univ]
    linarith [hη_pos]
  have hn2_nat : 2 ≤ n := hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let K : ℝ := Real.sqrt (2 * (σsq : ℝ))
  have htail_vec : ∀ k, IsSubgaussianTailVec (X k) K P := fun k ↦
    isSubgaussianTailVec_of_isSubgaussianVec hσ_pos (hX_subg k)
  let δ : ℝ := Real.log (8 / η)
  have hδ_pos : 0 < δ := Real.log_pos (by rw [one_lt_div hη_pos]; linarith)
  have htail1 := subgaussian_secondMoment_tail hn hδ_pos h_indep hX_meas htail_vec
  have hK2 : K ^ 2 = 2 * (σsq : ℝ) := Real.sq_sqrt (by positivity)
  let barX : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ TauCeti.finiteMean ℝ (fun k ↦ X k ω)
  let cbar : ℝ≥0 := ‖(n : ℝ)⁻¹‖₊ ^ 2 * (∑ _k : Fin n, σsq)
  have hcbar_eq : (cbar : ℝ) = (σsq : ℝ) / (n : ℝ) := by
    simp only [cbar, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, norm_inv,
      Real.norm_of_nonneg (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
    field_simp [hn_pos.ne']
  have hcbar_pos : 0 < cbar := by
    rw [← NNReal.coe_pos, hcbar_eq]
    exact div_pos (mod_cast hσ_pos) hn_pos
  have hbar_subg : IsSubgaussianVec barX cbar P := by
    have hsum : IsSubgaussianVec (fun ω ↦ ∑ k : Fin n, X k ω) (∑ _k : Fin n, σsq) P :=
      IsSubgaussianVec.sum_of_iIndepFun h_indep fun k _ ↦ hX_subg k
    have hsm := hsum.const_smul (n : ℝ)⁻¹
    refine hsm.congr (ae_of_all _ fun ω ↦ ?_)
    simp [barX, TauCeti.finiteMean_eq_inv_smul_sum]
  let tbar : ℝ := Real.sqrt (8 * (cbar : ℝ) * ((p : ℝ) * Real.log 5 + Real.log (4 / η)))
  have htbar_nonneg : 0 ≤ tbar := Real.sqrt_nonneg _
  have htail2 := hbar_subg.measure_norm_ge_le_five_pow_mul_exp hcbar_pos htbar_nonneg
  have hexp2 : (5 : ℝ) ^ p * Real.exp (-tbar ^ 2 / (8 * (cbar : ℝ))) = η / 4 := by
    have h4pos : 0 < 4 / η := div_pos (by norm_num) hη_pos
    have hrad : 0 ≤ 8 * (cbar : ℝ) * ((p : ℝ) * Real.log 5 + Real.log (4 / η)) := by
      have hlog4 : 0 < Real.log (4 / η) := Real.log_pos (by rw [one_lt_div hη_pos]; linarith)
      have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      positivity
    rw [Real.sq_sqrt hrad]
    have hdiv : -(8 * (cbar : ℝ) * ((p : ℝ) * Real.log 5 + Real.log (4 / η))) /
        (8 * (cbar : ℝ)) = -(p : ℝ) * Real.log 5 - Real.log (4 / η) := by
      have hcbar_ne : (cbar : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hcbar_pos).ne'
      field_simp [hcbar_ne]
      ring
    rw [hdiv, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log h4pos,
      ← Real.rpow_natCast 5 p, Real.rpow_def_of_pos (by norm_num), ← mul_assoc, ← Real.exp_add,
      show Real.log 5 * (p : ℝ) + -(p : ℝ) * Real.log 5 = 0 by ring, Real.exp_zero,
      one_mul, inv_div]
  have hexp1 : 2 * Real.exp (-δ) = η / 4 := by
    dsimp only [δ]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη_pos), inv_div]
    ring
  let B₁ : Set Ω := {ω | 864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n) <
    Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)}
  let B₂ : Set Ω := {ω | tbar ≤ ‖barX ω‖}
  let G : Set Ω := {ω | Matrix.spectralNorm
    (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P) ≤
      tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
        Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))}
  have hsub : Gᶜ ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) ≤
        864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n) := by
      simpa [B₁] using hnot.1
    have h2 : ‖barX ω‖ ≤ tbar := by
      have : ¬ tbar ≤ ‖barX ω‖ := hnot.2
      linarith
    have hnorm_split :=
      spectralNorm_besselSampleCov_sub_le hn2_nat (fun k ↦ X k ω) (popSecondMoment X P)
        hpop_norm h2
    have hemp_eq : empSecondMoment (fun k (_ : Unit) ↦ X k ω) () = empSecondMoment X ω := rfl
    rw [hemp_eq] at hnorm_split
    have hδ_le : (p : ℝ) + δ ≤ 4 * ((p : ℝ) + Real.log η⁻¹) := by
      have h8 : Real.log (8 / η) = Real.log 8 + Real.log η⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hη_pos.ne')]
      dsimp only [δ]
      rw [h8]
      linarith [log_eight_lt_three]
    have hterm1 : 2 * Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) ≤
        13824 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by
      have hdiv : ((p : ℝ) + δ) / n ≤ 4 * (((p : ℝ) + Real.log η⁻¹) / n) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hδ_le hn_pos.le
      have hsqrt : Real.sqrt (((p : ℝ) + δ) / n) ≤
          4 * Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n) := by
        have ha := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (by norm_num) _)
        have hs4 : Real.sqrt 4 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact ha.trans (mul_le_mul_of_nonneg_right hs4 (Real.sqrt_nonneg _))
      have hσnn : (0 : ℝ) ≤ σsq := σsq.coe_nonneg
      have hsqrt_nn : 0 ≤ Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n) := Real.sqrt_nonneg _
      have hdiv_nn : 0 ≤ ((p : ℝ) + Real.log η⁻¹) / n := by positivity
      have hb1 : 2 * (864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n)) ≤
          13824 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
            Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by
        calc 2 * (864 * K ^ 2 * (Real.sqrt (((p : ℝ) + δ) / n) + ((p : ℝ) + δ) / n))
            ≤ 2 * (864 * (2 * (σsq : ℝ)) *
                (4 * Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n) +
                  4 * (((p : ℝ) + Real.log η⁻¹) / n))) := by
              rw [hK2]; gcongr
          _ = 13824 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
                Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by ring
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hb1
    have hterm2 : (2 / (n : ℝ)) * (σsq : ℝ) ≤
        2 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n) := by
      have h1le : 1 ≤ (p : ℝ) + Real.log η⁻¹ := by linarith
      calc (2 / (n : ℝ)) * (σsq : ℝ) = 2 * (σsq : ℝ) * (1 / (n : ℝ)) := by ring
        _ ≤ 2 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n) := by gcongr
    have hterm3 : 2 * tbar ^ 2 ≤ 64 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n) := by
      have hrad : 0 ≤ 8 * (cbar : ℝ) * ((p : ℝ) * Real.log 5 + Real.log (4 / η)) := by
        have hlog4 : 0 < Real.log (4 / η) := Real.log_pos (by rw [one_lt_div hη_pos]; linarith)
        have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        positivity
      have h4 : Real.log (4 / η) = Real.log 4 + Real.log η⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hη_pos.ne')]
      have h54 : (p : ℝ) * Real.log 5 + Real.log (4 / η) ≤ 4 * ((p : ℝ) + Real.log η⁻¹) := by
        rw [h4]
        nlinarith [log_five_lt_two, log_four_lt_two]
      dsimp only [tbar]
      rw [Real.sq_sqrt hrad, hcbar_eq]
      calc 2 * (8 * ((σsq : ℝ) / (n : ℝ)) * ((p : ℝ) * Real.log 5 + Real.log (4 / η)))
          ≤ 2 * (8 * ((σsq : ℝ) / (n : ℝ)) * (4 * ((p : ℝ) + Real.log η⁻¹))) := by gcongr
        _ = 64 * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n) := by ring
    have htotal : Matrix.spectralNorm
        (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P) ≤
        tailConst * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
          Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n)) := by
      rw [tailConst_def]
      let u : ℝ := ((p : ℝ) + Real.log η⁻¹) / n
      have hsqrt_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
      have hσ_nn : (0 : ℝ) ≤ σsq := σsq.coe_nonneg
      have h66_nn : 0 ≤ 66 * (σsq : ℝ) * Real.sqrt u :=
        mul_nonneg (mul_nonneg (by norm_num) hσ_nn) hsqrt_nn
      calc Matrix.spectralNorm (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P)
          ≤ 2 * Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) +
              (2 / (n : ℝ)) * (σsq : ℝ) + 2 * tbar ^ 2 := hnorm_split
        _ ≤ 13824 * (σsq : ℝ) * (u + Real.sqrt u) + 2 * (σsq : ℝ) * u +
              64 * (σsq : ℝ) * u := add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = 13890 * (σsq : ℝ) * (u + Real.sqrt u) - 66 * (σsq : ℝ) * Real.sqrt u := by ring
        _ ≤ 13890 * (σsq : ℝ) * (u + Real.sqrt u) := sub_le_self _ h66_nn
    exact hω htotal
  have hB : P.real (B₁ ∪ B₂) < η / 2 := by
    have h1 : P.real B₁ < η / 4 := htail1.trans_eq hexp1
    have h2 : P.real B₂ ≤ η / 4 := htail2.trans_eq hexp2
    exact (measureReal_union_le B₁ B₂).trans_lt (by linarith)
  have hG := probReal_ge_one_sub_of_subset (P := P) (A := G) hsub
  exact (le_trans (by linarith [hB]) hG)

/-- Universal-constant operator-norm tail bound for the Bessel-corrected sample covariance
(`lem:operator_norm_tail`). -/
theorem lem_operator_norm_tail :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p n : ℕ} (_hn : 1 ≤ n) {σsq : ℝ≥0}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)},
        iIndepFun X P → (∀ k, Measurable (X k)) →
        (∀ k, IsSubgaussianVec (X k) σsq P) →
        ∀ {η : ℝ}, η ∈ Set.Ioo (0 : ℝ) 1 →
          1 - η / 2 ≤ P.real {ω | Matrix.spectralNorm
            (besselSampleCov (fun k ↦ X k ω) - popSecondMoment X P) ≤
              c₀ * (σsq : ℝ) * (((p : ℝ) + Real.log η⁻¹) / n +
                Real.sqrt (((p : ℝ) + Real.log η⁻¹) / n))} := by
  refine ⟨tailConst, tailConst_pos, ?_⟩
  intro Ω _ P _ p n hn σsq X h_indep hX_meas hX_subg η hη
  exact lem_operator_norm_tail_const hn h_indep hX_meas hX_subg hη

end SubgaussianTail

end Papers.arxiv_2405_20124
