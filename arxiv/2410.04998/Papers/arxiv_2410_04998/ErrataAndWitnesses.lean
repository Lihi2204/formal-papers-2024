module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v1,
   https://arxiv.org/abs/2410.04998v1, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2410_04998.BornSeries
public import Papers.arxiv_2410_04998.DomainAndGreen
public import Papers.arxiv_2410_04998.ForwardFixedPoint
public import Papers.arxiv_2410_04998.GeneralPolynomial
public import Papers.arxiv_2410_04998.InverseBornCubic
public import Papers.arxiv_2410_04998.MixedComplexPolynomial

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Concrete Non-Vacuity Witnesses and Source Discrepancy Disproofs (`arXiv:2410.04998`)

This module provides concrete intended-domain non-vacuity witnesses and formal under standard Lean
axioms
disproofs of the literal unsigned equations (125) and (247) in DeFilippis–Moskow–Schotland
(`arXiv:2410.04998`):

1. **Intended-domain joint non-vacuity witnesses**: constructs the smooth bounded unit disk
   `unitDisk := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` (`d = 2`), constant kernel
   `constKernel _ _ := 1`, wavenumber `k = 1`, `kernelMu unitDisk 1 constKernel = Real.pi`,
   nonzero constant background field `u₀ = 1`, nonzero constant susceptibility `β`, and bounded
   linear reconstruction operator `𝒦₁`, jointly satisfying Proposition 1 (`bounds_proposition`),
   Proposition 2 (`forwardopbounds`), the Born Corollary (`born_corollary`,
   `bornSeriesSum_eq_kerrFixedPoint`), Theorem 1 (`cubic_ibs_converges`), Theorem 2
   (`cubic_ibs_error_bound`, `cubic_ibs_error_bound_of_kerr_forward`), Section 5 (`L = 3`:
   `poly_inverseBornSeries_summable`, `poly_inverseBornSeries_error_bound`,
   `poly_inverseBornSeries_error_bound_of_forward`), and the Section 5 complex remark (`L = 3`:
   `mixedPoly_inverseBornSeries_summable`, `mixedPolyBornSeries_eq_integralEquation`,
   `mixedPoly_inverseBornSeries_error_bound`).
2. **Classical PDE solution witnesses**: verifies the PDE, regularity, and Neumann boundary
   conditions on `unitDisk` for non-constant background `u₀(x) = cos(x₀)`, Kerr (`u = 1, β = -1`),
   and general polynomial (`L = 3, u = 1, β₂ = -1, β₃ = 0`) data.
3. **Formal errata disproofs**: proves `erratum_eq125_unsigned_disproof` and
   `erratum_eq247_unsigned_disproof` under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`), refuting the `+k^2` sign printed in equations (125) and (247).

## Main declarations

* `Papers.«arxiv-2410.04998».unitDisk`
* `Papers.«arxiv-2410.04998».constKernel`
* `Papers.«arxiv-2410.04998».witness_prop1_and_born`
* `Papers.«arxiv-2410.04998».witness_cubic_ibs`
* `Papers.«arxiv-2410.04998».witness_poly_ibs`
* `Papers.«arxiv-2410.04998».witness_mixedPoly_ibs`
* `Papers.«arxiv-2410.04998».witness_classicalBackgroundNeumann`
* `Papers.«arxiv-2410.04998».witness_classicalKerrNeumann`
* `Papers.«arxiv-2410.04998».witness_classicalPolyNeumann`
* `Papers.«arxiv-2410.04998».erratum_eq125_unsigned_disproof`
* `Papers.«arxiv-2410.04998».erratum_eq247_unsigned_disproof`
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2410_04998

/-- Concrete smooth bounded domain `Ω = B(0, 1) ⊂ ℝ²` (`d = 2`). -/
noncomputable def unitDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem unitDisk_def : unitDisk = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [unitDisk]

theorem unitDisk_isSmoothBoundedDomain : TauCeti.PDE.IsSmoothBoundedDomain unitDisk := by
  rw [unitDisk_def]
  exact TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one

theorem unitDisk_nonempty : unitDisk.Nonempty :=
  ⟨0, by rw [unitDisk_def]; exact Metric.mem_ball_self zero_lt_one⟩

theorem unitDisk_closure_nonempty : (closure unitDisk).Nonempty :=
  unitDisk_nonempty.mono subset_closure

theorem unitDisk_frontier_nonempty : (frontier unitDisk).Nonempty :=
  nonempty_frontier_of_smooth (by decide : 1 ≤ 2) unitDisk_isSmoothBoundedDomain
    unitDisk_nonempty

theorem unitDisk_isCompact_closure : IsCompact (closure unitDisk) :=
  isCompact_closure_of_smooth unitDisk_isSmoothBoundedDomain

theorem unitDisk_isCompact_frontier : IsCompact (frontier unitDisk) :=
  isCompact_frontier_of_smooth unitDisk_isSmoothBoundedDomain

theorem unitDisk_volume : MeasureTheory.volume unitDisk = ENNReal.ofReal Real.pi := by
  rw [unitDisk_def, EuclideanSpace.volume_ball_fin_two]
  simp

theorem unitDisk_volume_real : MeasureTheory.volume.real unitDisk = Real.pi := by
  rw [Measure.real_def, unitDisk_volume, ENNReal.toReal_ofReal Real.pi_pos.le]

local instance instCompactSpaceClosureUnitDisk : CompactSpace (closure unitDisk) :=
  isCompact_iff_compactSpace.mp unitDisk_isCompact_closure

local instance instCompactSpaceFrontierUnitDisk : CompactSpace (frontier unitDisk) :=
  isCompact_iff_compactSpace.mp unitDisk_isCompact_frontier

local instance instIsFiniteMeasureVolumeRestrictUnitDisk :
    IsFiniteMeasure (MeasureTheory.volume.restrict unitDisk) :=
  ⟨by rw [Measure.restrict_apply_univ, unitDisk_volume]; exact ENNReal.ofReal_lt_top⟩

local instance instNeZeroVolumeRestrictUnitDisk :
    NeZero (MeasureTheory.volume.restrict unitDisk) := by
  refine ⟨fun h0 ↦ ?_⟩
  have h1 : (MeasureTheory.volume.restrict unitDisk) Set.univ = 0 := by rw [h0]; rfl
  rw [Measure.restrict_apply_univ, unitDisk_volume] at h1
  exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' h1

/-- Concrete origin witness point inside `closure unitDisk`. -/
noncomputable def unitDiskCenterCl : closure unitDisk :=
  ⟨0, subset_closure (by rw [unitDisk_def]; exact Metric.mem_ball_self zero_lt_one)⟩

/-- Concrete frontier witness point on `∂unitDisk`. -/
noncomputable def unitDiskFrontierPt : frontier unitDisk :=
  ⟨unitDisk_frontier_nonempty.some, unitDisk_frontier_nonempty.some_mem⟩

/-- Constant unit integral kernel `G(x, y) = 1` on `ℝ² × ℝ²`. -/
def constKernel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ _ ↦ 1

theorem constKernel_def : constKernel = fun _ _ ↦ (1 : ℝ) := by
  funext x y; rw [constKernel]

@[simp]
theorem constKernel_apply (x y : EuclideanSpace ℝ (Fin 2)) : constKernel x y = 1 := by
  rw [constKernel_def]

theorem constKernel_isL1Continuous : IsL1ContinuousKernel unitDisk constKernel := by
  rw [isL1ContinuousKernel_iff]
  refine ⟨fun x _ ↦ ?_, fun x₀ _ ↦ ?_⟩
  · rw [IntegrableOn, constKernel_def]
    exact MeasureTheory.integrable_const (1 : ℝ)
  · simpa [constKernel_def] using (tendsto_const_nhds : Tendsto (fun _ ↦ (0 : ℝ)) _ (𝓝 0))

theorem kernelMu_unitDisk_constKernel : kernelMu unitDisk 1 constKernel = Real.pi := by
  rw [kernelMu_def, one_pow, one_mul]
  have h_each : ∀ x : closure unitDisk, ∫ y in unitDisk, |constKernel x.1 y| = Real.pi := by
    intro x; simp [constKernel_def, unitDisk_volume_real]
  have : Nonempty (closure unitDisk) := unitDisk_closure_nonempty.to_subtype
  simp_rw [h_each]
  exact ciSup_const

section SharedHelpers

private lemma norm_continuousMap_const {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] [NormedAddCommGroup E] (c : E) :
    ‖ContinuousMap.const α c‖ = ‖c‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg c)]; intro x; simp
  · obtain ⟨x⟩ := ‹Nonempty α›
    simpa using ContinuousMap.norm_coe_le_norm (ContinuousMap.const α c) x

private lemma norm_lp_const_top {E : Type*} [NormedAddCommGroup E] (c : E) :
    ‖MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) c‖ =
      ‖c‖ := by
  rw [MeasureTheory.Lp.norm_const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) c
    (by simp)]
  simp

private lemma lp_const_add {E : Type*} [NormedAddCommGroup E] (a b : E) :
    MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) (a + b) =
      MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) a +
      MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) b := by
  let μ := MeasureTheory.volume.restrict unitDisk
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [MeasureTheory.Lp.coeFn_const (⊤ : ENNReal) μ (a + b),
    MeasureTheory.Lp.coeFn_const (⊤ : ENNReal) μ a,
    MeasureTheory.Lp.coeFn_const (⊤ : ENNReal) μ b,
    MeasureTheory.Lp.coeFn_add (MeasureTheory.Lp.const (⊤ : ENNReal) μ a)
      (MeasureTheory.Lp.const (⊤ : ENNReal) μ b)] with y hab ha hb hadd
  simp only [Pi.add_apply, Function.const_apply] at hadd hab ha hb
  rw [hab, hadd, ha, hb]

private lemma lp_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (a : E) :
    MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) (r • a) =
      r • MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk) a := by
  let μ := MeasureTheory.volume.restrict unitDisk
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [MeasureTheory.Lp.coeFn_const (⊤ : ENNReal) μ (r • a),
    MeasureTheory.Lp.coeFn_const (⊤ : ENNReal) μ a,
    MeasureTheory.Lp.coeFn_smul r (MeasureTheory.Lp.const (⊤ : ENNReal) μ a)] with y hra ha hsm
  simp only [Pi.smul_apply, Function.const_apply] at hsm hra ha
  rw [hra, hsm, ha]

private lemma tsum_norm_geom_tail_le {A : Type*} [NormedAddCommGroup A]
    {a : ℕ → A} {ν q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ ν * q ^ (n + 1)) :
    Summable (fun n ↦ ‖a n‖) ∧ ‖∑' n, a n‖ ≤ (ν * q) * (1 - q)⁻¹ := by
  have hgeom : Summable fun n : ℕ ↦ (ν * q) * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have h_le : ∀ n : ℕ, ‖a n‖ ≤ (ν * q) * q ^ n := fun n ↦
    (ha n).trans_eq (by rw [pow_succ']; ring)
  have hs : Summable fun n ↦ ‖a n‖ := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le
  refine ⟨hs, ?_⟩
  calc
    ‖∑' n, a n‖ ≤ ∑' n, ‖a n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, (ν * q) * q ^ n := hs.tsum_le_tsum h_le hgeom
    _ = (ν * q) * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]

private lemma ibsRadius_lower_of_bounds {C μ : ℝ} (hC0 : 0 ≤ C) (hC17 : C ≤ 17)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ 45) :
    (1 / 14000 : ℝ) ≤ (1 / (2 * μ)) * (Real.sqrt (16 * C ^ 2 + 1) - 4 * C) := by
  have h_id : (Real.sqrt (16 * C ^ 2 + 1) - 4 * C) *
      (Real.sqrt (16 * C ^ 2 + 1) + 4 * C) = 1 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ 16 * C ^ 2 + 1); nlinarith
  have hsqrt_le : Real.sqrt (16 * C ^ 2 + 1) ≤ 69 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hden_pos : 0 < Real.sqrt (16 * C ^ 2 + 1) + 4 * C := by positivity
  have hnum_ge : (1 / 137 : ℝ) ≤ Real.sqrt (16 * C ^ 2 + 1) - 4 * C := by
    have hinv := one_div_le_one_div_of_le hden_pos
      (by linarith : Real.sqrt (16 * C ^ 2 + 1) + 4 * C ≤ 137)
    rw [← eq_one_div_of_mul_eq_one_left h_id] at hinv; linarith
  have hfac_ge : (1 / 90 : ℝ) ≤ 1 / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc
    (1 / 14000 : ℝ) ≤ (1 / 90 : ℝ) * (1 / 137 : ℝ) := by norm_num
    _ ≤ (1 / (2 * μ)) * (Real.sqrt (16 * C ^ 2 + 1) - 4 * C) :=
        mul_le_mul hfac_ge hnum_ge (by norm_num) (by positivity)

private lemma ibsErrorRadius_lower_of_bounds {a μ : ℝ} (ha0 : 0 ≤ a) (ha17 : a ≤ 17)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ 45) :
    (1 / 2000 : ℝ) ≤ (1 / μ) * (1 - Real.sqrt (a / (1 + a))) := by
  have hrat_le : a / (1 + a) ≤ 17 / 18 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsqrt_le := Real.sqrt_le_sqrt hrat_le
  have h_id : (1 - Real.sqrt (17 / 18 : ℝ)) * (1 + Real.sqrt (17 / 18 : ℝ)) = 1 / 18 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17 / 18); nlinarith
  have h17_le : Real.sqrt (17 / 18 : ℝ) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
  have hsub_ge : (1 / 36 : ℝ) ≤ 1 - Real.sqrt (a / (1 + a)) := by
    have : (1 / 36 : ℝ) ≤ 1 - Real.sqrt (17 / 18 : ℝ) := by nlinarith
    linarith
  have hfac_ge : (1 / 45 : ℝ) ≤ 1 / μ := by rw [le_div_iff₀ hμ0]; linarith
  calc
    (1 / 2000 : ℝ) ≤ (1 / 45 : ℝ) * (1 / 36 : ℝ) := by norm_num
    _ ≤ (1 / μ) * (1 - Real.sqrt (a / (1 + a))) :=
        mul_le_mul hfac_ge hsub_ge (by norm_num) (by positivity)

private lemma witness_k_phi_lt_radius {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (K₁ : A →L[ℝ] B) (φ : A) {R : ℝ}
    (hK : ‖K₁‖ ≤ Real.pi⁻¹) (hφ : ‖φ‖ ≤ 1 / 10000) (hR : (1 / 14000 : ℝ) ≤ R) :
    ‖K₁ φ‖ < R := by
  have h1 : ‖K₁ φ‖ ≤ Real.pi⁻¹ * (1 / 10000 : ℝ) :=
    (K₁.le_opNorm φ).trans
      (mul_le_mul hK hφ (norm_nonneg φ) (inv_nonneg.mpr Real.pi_pos.le))
  have hpi_inv : Real.pi⁻¹ ≤ 1 / 3 := by
    rw [inv_le_comm₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by nlinarith) hR)

private lemma norm_cmmap_diag_le {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) A) (β : E) {ν μ q : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hT : ‖T‖ ≤ ν * μ ^ k) (hq : μ * ‖β‖ ≤ q) :
    ‖T (fun _ ↦ β)‖ ≤ ν * q ^ k := by
  calc
    ‖T (fun _ ↦ β)‖ ≤ ‖T‖ * ∏ _i : Fin k, ‖β‖ := T.le_opNorm (fun _ ↦ β)
    _ ≤ (ν * μ ^ k) * ‖β‖ ^ k := by
        rw [Finset.prod_const, Finset.card_fin]
        exact mul_le_mul_of_nonneg_right hT (pow_nonneg (norm_nonneg _) _)
    _ = ν * (μ * ‖β‖) ^ k := by rw [mul_assoc, ← mul_pow]
    _ ≤ ν * q ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hμ (norm_nonneg _)) hq _) hν

private lemma witness_poly_radii_ge {k1 : ℝ} (hk1_nn : 0 ≤ k1) (hk1 : k1 ≤ Real.pi⁻¹) :
    let a := k1 * (3 / 2 * (45 / 4) * Real.pi)
    let C := max 2 a
    (1 / 14000 : ℝ) ≤ (1 / (2 * (45 / 4 : ℝ) * Real.pi)) *
      (Real.sqrt (16 * C ^ 2 + 1) - 4 * C) ∧
    (1 / 2000 : ℝ) ≤ (1 / ((45 / 4 : ℝ) * Real.pi)) *
      (1 - Real.sqrt (a / (1 + a))) := by
  intro a C
  have ha_le : a ≤ 17 := by
    dsimp [a]
    calc k1 * (3 / 2 * (45 / 4) * Real.pi) ≤ Real.pi⁻¹ * (3 / 2 * (45 / 4) * Real.pi) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = 135 / 8 := by field_simp [Real.pi_ne_zero]; norm_num
      _ ≤ 17 := by norm_num
  have hC_nn : 0 ≤ C := le_trans (by norm_num) (le_max_left 2 _)
  have hC_le : C ≤ 17 := max_le (by norm_num) ha_le
  have hμ_pos : (0 : ℝ) < (45 / 4 : ℝ) * Real.pi := by positivity
  have hμ_le : (45 / 4 : ℝ) * Real.pi ≤ 45 := by linarith [Real.pi_lt_four]
  have hlow := ibsRadius_lower_of_bounds hC_nn hC_le hμ_pos hμ_le
  have hfac : 1 / (2 * ((45 / 4 : ℝ) * Real.pi)) = 1 / (2 * (45 / 4 : ℝ) * Real.pi) := by ring
  rw [hfac] at hlow
  exact ⟨hlow, ibsErrorRadius_lower_of_bounds (mul_nonneg hk1_nn (by positivity)) ha_le
    hμ_pos hμ_le⟩

private lemma norm_tsum_geom_le_ten_thousandth
    {A : Type*} [NormedAddCommGroup A]
    {a : ℕ → A} {q : ℝ} (hq0 : 0 ≤ q) (hq_le : q ≤ 45 / 1000000)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ (3 / 2 : ℝ) * q ^ (n + 1)) :
    ‖∑' n, a n‖ ≤ 1 / 10000 := by
  have h1 := (tsum_norm_geom_tail_le hq0 (hq_le.trans_lt (by norm_num)) ha).2
  have hnum : (3 / 2 : ℝ) * q * (1 - q)⁻¹ ≤ 1 / 10000 := by
    have hpos : 0 < 1 - q := by linarith
    rw [mul_inv_le_iff₀ hpos]
    linarith
  exact h1.trans hnum

end SharedHelpers

section NonVacuityWitnesses

/-- Concrete single-source constant background field `u₀ ≡ 1` on `closure unitDisk`. -/
noncomputable def unitDiskSingleU0 : C(closure unitDisk, ℝ) :=
  ContinuousMap.const (closure unitDisk) 1

theorem unitDiskSingleU0_def : unitDiskSingleU0 = ContinuousMap.const (closure unitDisk) 1 := by
  rw [unitDiskSingleU0]

@[simp]
theorem unitDiskSingleU0_apply (x : closure unitDisk) : unitDiskSingleU0 x = 1 := by
  rw [unitDiskSingleU0_def]; rfl

theorem norm_unitDiskSingleU0 : ‖unitDiskSingleU0‖ = 1 := by
  have : Nonempty (closure unitDisk) := unitDisk_closure_nonempty.to_subtype
  rw [unitDiskSingleU0_def, norm_continuousMap_const, norm_one]

/-- Concrete product-space constant background field `u₀ ≡ 1` on
`closure unitDisk × frontier unitDisk`. -/
noncomputable def unitDiskProdU0 : C(closure unitDisk × frontier unitDisk, ℝ) :=
  ContinuousMap.const (closure unitDisk × frontier unitDisk) 1

theorem unitDiskProdU0_def :
    unitDiskProdU0 = ContinuousMap.const (closure unitDisk × frontier unitDisk) 1 := by
  rw [unitDiskProdU0]

@[simp]
theorem unitDiskProdU0_apply (p : closure unitDisk × frontier unitDisk) :
    unitDiskProdU0 p = 1 := by
  rw [unitDiskProdU0_def]; rfl

theorem norm_unitDiskProdU0 : ‖unitDiskProdU0‖ = 1 := by
  have : Nonempty (closure unitDisk) := unitDisk_closure_nonempty.to_subtype
  have : Nonempty (frontier unitDisk) := unitDisk_frontier_nonempty.to_subtype
  rw [unitDiskProdU0_def, norm_continuousMap_const, norm_one]

/-- Concrete small constant susceptibility `β ≡ 10⁻⁶` in `LInfty unitDisk`. -/
noncomputable def unitDiskBetaSmall : LInfty unitDisk :=
  MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
    (1 / 1000000 : ℝ)

theorem unitDiskBetaSmall_def :
    unitDiskBetaSmall =
      MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
        (1 / 1000000 : ℝ) := by
  rw [unitDiskBetaSmall]

theorem norm_unitDiskBetaSmall : ‖unitDiskBetaSmall‖ = 1 / 1000000 := by
  rw [unitDiskBetaSmall_def, norm_lp_const_top]
  norm_num

theorem unitDiskBetaSmall_ne_zero : unitDiskBetaSmall ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_unitDiskBetaSmall]
  norm_num

theorem unitDiskBetaSmall_lt_forward_bound :
    ‖unitDiskBetaSmall‖ <
      4 / (27 * kernelMu unitDisk 1 constKernel * ‖unitDiskSingleU0‖ ^ 2) := by
  rw [norm_unitDiskBetaSmall, kernelMu_unitDisk_constKernel, norm_unitDiskSingleU0]
  have hpi := Real.pi_lt_four
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

private lemma ae_unitDiskBetaSmall_eq :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict unitDisk),
      unitDiskBetaSmall y = (1 / 1000000 : ℝ) := by
  filter_upwards [MeasureTheory.Lp.coeFn_const (⊤ : ENNReal)
    (MeasureTheory.volume.restrict unitDisk) (1 / 1000000 : ℝ)] with y hy
  rw [unitDiskBetaSmall_def]
  exact hy

private lemma witnessK1Cubic_bound (ψ : C(frontier unitDisk × frontier unitDisk, ℝ)) :
    ‖(-Real.pi⁻¹) • MeasureTheory.Lp.const (⊤ : ENNReal)
      (MeasureTheory.volume.restrict unitDisk)
      (ψ (unitDiskFrontierPt, unitDiskFrontierPt))‖ ≤ Real.pi⁻¹ * ‖ψ‖ := by
  rw [norm_smul, norm_lp_const_top, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  exact mul_le_mul_of_nonneg_left
    (ContinuousMap.norm_coe_le_norm ψ (unitDiskFrontierPt, unitDiskFrontierPt))
    (inv_nonneg.mpr Real.pi_pos.le)

/-- Concrete bounded linear operator `𝒦₁` for the cubic inverse Born series on `unitDisk`,
evaluating at `(z₀, z₀)` and rescaling by `-π⁻¹`. -/
noncomputable def witnessK1Cubic :
    C(frontier unitDisk × frontier unitDisk, ℝ) →L[ℝ] LInfty unitDisk :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        (-Real.pi⁻¹) •
          MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
            (ψ (unitDiskFrontierPt, unitDiskFrontierPt))
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [ContinuousMap.add_apply, lp_const_add, smul_add]
      map_smul' := fun r ψ ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← smul_eq_mul, lp_const_smul, smul_comm] }
    Real.pi⁻¹
    witnessK1Cubic_bound

@[simp]
theorem witnessK1Cubic_apply (ψ : C(frontier unitDisk × frontier unitDisk, ℝ)) :
    witnessK1Cubic ψ =
      (-Real.pi⁻¹) •
        MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
          (ψ (unitDiskFrontierPt, unitDiskFrontierPt)) := by
  rw [witnessK1Cubic, LinearMap.mkContinuous_apply]; rfl

theorem norm_witnessK1Cubic : ‖witnessK1Cubic‖ = Real.pi⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound witnessK1Cubic
      (inv_nonneg.mpr Real.pi_pos.le) fun ψ ↦ ?_
    rw [witnessK1Cubic_apply]
    exact witnessK1Cubic_bound ψ
  · have : Nonempty (frontier unitDisk) := unitDisk_frontier_nonempty.to_subtype
    let oneMap : C(frontier unitDisk × frontier unitDisk, ℝ) := ContinuousMap.const _ 1
    have h1 : ‖oneMap‖ = 1 := by rw [norm_continuousMap_const, norm_one]
    have h2 : ‖witnessK1Cubic oneMap‖ = Real.pi⁻¹ := by
      rw [witnessK1Cubic_apply, norm_smul, norm_lp_const_top, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
      simp [oneMap]
    have hle := witnessK1Cubic.le_opNorm oneMap
    rw [h1, h2, mul_one] at hle
    exact hle

/-- Joint non-vacuity witness for Proposition 1 (`bounds_proposition`), Proposition 2
(`forwardopbounds`), and the forward Born Corollary (`born_corollary`,
`bornSeriesSum_eq_kerrFixedPoint`) on `Ω = unitDisk`. -/
theorem witness_prop1_and_born :
    unitDiskSingleU0 ≠ 0 ∧
    unitDiskBetaSmall ≠ 0 ∧
    0 < kernelMu unitDisk 1 constKernel ∧
    ‖unitDiskBetaSmall‖ <
      4 / (27 * kernelMu unitDisk 1 constKernel * ‖unitDiskSingleU0‖ ^ 2) ∧
    (∃! u, u ∈ Metric.ball unitDiskSingleU0 (‖unitDiskSingleU0‖ / 2) ∧
      kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskSingleU0 unitDiskBetaSmall u = u) ∧
    (∀ n : ℕ,
      ‖bornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          unitDiskProdU0 n‖ ≤
        cubicNu unitDiskProdU0 * (cubicK unitDiskProdU0 * kernelMu unitDisk 1 constKernel) ^ n) ∧
    (Summable (fun n ↦ bornInteriorSingleOp unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous unitDiskSingleU0 n (fun _ ↦ unitDiskBetaSmall)) ∧
      unitDiskSingleU0 +
          ∑' n, bornInteriorSingleOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
            unitDiskSingleU0 (n + 1) (fun _ ↦ unitDiskBetaSmall) =
        kerrFixedPoint unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          unitDiskSingleU0 unitDiskBetaSmall unitDiskBetaSmall_lt_forward_bound) := by
  have hu0 : unitDiskSingleU0 ≠ 0 := by
    intro h0; have h1 : ‖unitDiskSingleU0‖ = 0 := by rw [h0, norm_zero]
    rw [norm_unitDiskSingleU0] at h1; norm_num at h1
  have hμ : 0 < kernelMu unitDisk 1 constKernel := by
    rw [kernelMu_unitDisk_constKernel]; exact Real.pi_pos
  have hprop1 := bounds_proposition unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
    unitDiskSingleU0 unitDiskBetaSmall unitDiskBetaSmall_lt_forward_bound
  have hβ_inv :
      ‖unitDiskBetaSmall‖ < 1 / (cubicK unitDiskSingleU0 * kernelMu unitDisk 1 constKernel) :=
    (inv_cubicK_mul_eq unitDisk 1 constKernel unitDiskSingleU0).symm ▸
      unitDiskBetaSmall_lt_forward_bound
  have hcor := born_corollary unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
    unitDiskSingleU0 unitDiskBetaSmall hβ_inv
  exact ⟨hu0, unitDiskBetaSmall_ne_zero, hμ, unitDiskBetaSmall_lt_forward_bound, hprop1.1,
    forwardopbounds unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous unitDiskProdU0,
    ⟨hcor.1, hcor.2.2⟩⟩

/-- Joint non-vacuity witness for Theorem 1 (`cubic_ibs_converges`), Theorem 2 direct
(`cubic_ibs_error_bound`), and Theorem 2 fixed-point corollary
(`cubic_ibs_error_bound_of_kerr_forward`) on `Ω = unitDisk`. -/
theorem witness_cubic_ibs :
    let u := unitDiskProdU0 +
      ∑' n, bornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskProdU0 (n + 1) (fun _ ↦ unitDiskBetaSmall)
    let φ := boundaryRestrictCLM unitDisk (u - unitDiskProdU0)
    let βtilde := ∑' m, inverseBornTerm
      (bornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous unitDiskProdU0)
      witnessK1Cubic (m + 1) φ
    (∀ z : frontier unitDisk,
      boundarySourceSlice u z ∈
        Metric.closedBall (boundarySourceSlice unitDiskProdU0 z)
          (‖boundarySourceSlice unitDiskProdU0 z‖ / 2) ∧
      Function.IsFixedPt
        (kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          (boundarySourceSlice unitDiskProdU0 z) unitDiskBetaSmall)
        (boundarySourceSlice u z)) ∧
    ‖witnessK1Cubic φ‖ <
      cubicIbsRadius unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 ∧
    max ‖unitDiskBetaSmall‖ ‖βtilde‖ <
      cubicIbsErrorRadius unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 ∧
    Summable (fun m ↦ inverseBornTerm
      (bornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskProdU0)
      witnessK1Cubic (m + 1) φ) ∧
    ‖unitDiskBetaSmall - βtilde‖ ≤
      (1 - ((81 / 8 : ℝ) * kernelMu unitDisk 1 constKernel * ‖witnessK1Cubic‖ *
            ‖unitDiskProdU0‖ ^ 3) /
          (1 - (27 / 4 : ℝ) * kernelMu unitDisk 1 constKernel * ‖unitDiskProdU0‖ ^ 2 *
            max ‖unitDiskBetaSmall‖ ‖βtilde‖) ^ 2 +
        (81 / 8 : ℝ) * kernelMu unitDisk 1 constKernel * ‖witnessK1Cubic‖ *
          ‖unitDiskProdU0‖ ^ 3)⁻¹ *
        ‖unitDiskBetaSmall - witnessK1Cubic
          (bornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
            unitDiskProdU0 1 (fun _ ↦ unitDiskBetaSmall))‖ := by
  intro u φ βtilde
  let q : ℝ := 27 / 1000000
  have hq_le :
      cubicK unitDiskProdU0 * kernelMu unitDisk 1 constKernel * ‖unitDiskBetaSmall‖ ≤ q := by
    rw [cubicK_def, norm_unitDiskProdU0, kernelMu_unitDisk_constKernel, norm_unitDiskBetaSmall]
    nlinarith [Real.pi_lt_four]
  have h_term_le : ∀ n : ℕ,
      ‖bornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskProdU0 (n + 1) (fun _ ↦ unitDiskBetaSmall)‖ ≤ (3 / 2 : ℝ) * q ^ (n + 1) :=
    fun n ↦ norm_cmmap_diag_le _ unitDiskBetaSmall (by norm_num)
      (mul_nonneg (cubicK_nonneg _) (kernelMu_nonneg _ _ _))
      ((norm_bornInteriorOp_le unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskProdU0 (n + 1)).trans_eq (by rw [cubicNu_def, norm_unitDiskProdU0, mul_one]))
      hq_le
  have hu_sub_le : ‖u - unitDiskProdU0‖ ≤ (1 / 10000 : ℝ) := by
    have hsub_eq : u - unitDiskProdU0 =
        ∑' n, bornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          unitDiskProdU0 (n + 1) (fun _ ↦ unitDiskBetaSmall) := by dsimp [u]; abel
    rw [hsub_eq]
    exact norm_tsum_geom_le_ten_thousandth (by norm_num) (by norm_num [q]) h_term_le
  have hφ_le : ‖φ‖ ≤ 1 / 10000 :=
    ((boundaryRestrictCLM unitDisk).le_opNorm _).trans
      ((mul_le_mul (norm_boundaryRestrictCLM_le unitDisk) hu_sub_le (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
  have hmul' : (81 / 8 : ℝ) * Real.pi * Real.pi⁻¹ * 1 ^ 3 = 81 / 8 := by
    field_simp [Real.pi_ne_zero]
  have hrad_ge : (1 / 14000 : ℝ) ≤
      cubicIbsRadius unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 := by
    have hC : cubicIbsC unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 = 81 / 8 := by
      rw [cubicIbsC_def, kernelMu_unitDisk_constKernel, norm_witnessK1Cubic, norm_unitDiskProdU0,
        hmul']
      norm_num
    rw [cubicIbsRadius_def, hC, kernelMu_unitDisk_constKernel, norm_unitDiskProdU0]
    have hlow := ibsRadius_lower_of_bounds (by norm_num : (0 : ℝ) ≤ 81 / 8)
      (by norm_num : (81 / 8 : ℝ) ≤ 17) (by positivity)
      (by linarith [Real.pi_lt_four] : (27 / 4 : ℝ) * Real.pi * 1 ^ 2 ≤ 45)
    rwa [show 1 / (2 * ((27 / 4 : ℝ) * Real.pi * 1 ^ 2)) = 2 / (27 * Real.pi * 1 ^ 2) by ring]
      at hlow
  have herr_ge : (1 / 2000 : ℝ) ≤
      cubicIbsErrorRadius unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 := by
    rw [cubicIbsErrorRadius_def, kernelMu_unitDisk_constKernel, norm_witnessK1Cubic,
      norm_unitDiskProdU0, hmul']
    have hlow := ibsErrorRadius_lower_of_bounds (by norm_num : (0 : ℝ) ≤ 81 / 8)
      (by norm_num : (81 / 8 : ℝ) ≤ 17) (by positivity)
      (by linarith [Real.pi_lt_four] : (27 / 4 : ℝ) * Real.pi * 1 ^ 2 ≤ 45)
    rwa [show 1 / ((27 / 4 : ℝ) * Real.pi * 1 ^ 2) = 4 / (27 * Real.pi * 1 ^ 2) by ring]
      at hlow
  have hK1φ_lt : ‖witnessK1Cubic φ‖ <
      cubicIbsRadius unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 :=
    witness_k_phi_lt_radius witnessK1Cubic φ norm_witnessK1Cubic.le hφ_le hrad_ge
  obtain ⟨hconv_sum, hconv_norm, hconv_lt⟩ := cubic_ibs_converges unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous witnessK1Cubic unitDiskProdU0 φ hK1φ_lt
  have hM : max ‖unitDiskBetaSmall‖ ‖βtilde‖ <
      cubicIbsErrorRadius unitDisk 1 constKernel witnessK1Cubic unitDiskProdU0 :=
    max_lt (by rw [norm_unitDiskBetaSmall]; exact lt_of_lt_of_le (by norm_num) herr_ge)
      ((norm_tsum_le_tsum_norm hconv_norm).trans_lt hconv_lt)
  let u_s := kerrFixedPoint unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
    unitDiskSingleU0 unitDiskBetaSmall unitDiskBetaSmall_lt_forward_bound
  let u_fp : C(closure unitDisk × frontier unitDisk, ℝ) :=
    ⟨fun p ↦ u_s p.1, u_s.continuous.comp continuous_fst⟩
  have hslice_u0 (z : frontier unitDisk) :
      boundarySourceSlice unitDiskProdU0 z = unitDiskSingleU0 := by
    ext x; simp [boundarySourceSlice_apply]
  have hslice_ufp (z : frontier unitDisk) : boundarySourceSlice u_fp z = u_s := by
    ext x; simp [boundarySourceSlice_apply, u_fp]
  have hfp_ball (z : frontier unitDisk) : boundarySourceSlice u_fp z ∈ Metric.closedBall
      (boundarySourceSlice unitDiskProdU0 z) (‖boundarySourceSlice unitDiskProdU0 z‖ / 2) := by
    rw [hslice_u0, hslice_ufp]; exact kerrFixedPoint_mem_closedBall _ _ _ _ _ _
  have hfp_fix (z : frontier unitDisk) : Function.IsFixedPt (kerrFixedPointOp
      unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      (boundarySourceSlice unitDiskProdU0 z) unitDiskBetaSmall) (boundarySourceSlice u_fp z) := by
    rw [hslice_u0, hslice_ufp]; exact kerrFixedPoint_eq _ _ _ _ _ _
  have hβ_fwd : ‖unitDiskBetaSmall‖ <
      4 / (27 * kernelMu unitDisk 1 constKernel * ‖unitDiskProdU0‖ ^ 2) := by
    rw [norm_unitDiskProdU0, one_pow, mul_one]
    have h := unitDiskBetaSmall_lt_forward_bound
    rwa [norm_unitDiskSingleU0, one_pow, mul_one] at h
  have hu_fp_eq : u_fp = u :=
    (hasSum_bornBoundaryOp_of_fiber_fixedPt unitDisk_isSmoothBoundedDomain 1
      constKernel_isL1Continuous unitDiskProdU0 u_fp unitDiskBetaSmall hβ_fwd hfp_ball hfp_fix).1
  have hu_ball : ∀ z, boundarySourceSlice u z ∈ Metric.closedBall
      (boundarySourceSlice unitDiskProdU0 z) (‖boundarySourceSlice unitDiskProdU0 z‖ / 2) := by
    rw [← hu_fp_eq]; exact hfp_ball
  have hu_fix : ∀ z : frontier unitDisk,
      Function.IsFixedPt
        (kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          (boundarySourceSlice unitDiskProdU0 z) unitDiskBetaSmall)
        (boundarySourceSlice u z) := by
    rw [← hu_fp_eq]; exact hfp_fix
  have herr := cubic_ibs_error_bound_of_kerr_forward unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous witnessK1Cubic unitDiskProdU0 u unitDiskBetaSmall hu_ball hu_fix
    rfl hK1φ_lt rfl hM
  exact ⟨fun z ↦ ⟨hu_ball z, hu_fix z⟩, hK1φ_lt, hM, hconv_sum, herr⟩

/-- Concrete Section 5 (`L = 3`) polynomial susceptibility witness `β⃗ ≡ 10⁻⁶`. -/
noncomputable def unitDiskBetaPolySmall : PolySusceptibility unitDisk 3 :=
  fun _ ↦ unitDiskBetaSmall

theorem unitDiskBetaPolySmall_def :
    unitDiskBetaPolySmall = fun _ : {l : ℕ // l ∈ Finset.Icc 2 3} ↦ unitDiskBetaSmall := by
  funext l; rw [unitDiskBetaPolySmall]

theorem norm_unitDiskBetaPolySmall : ‖unitDiskBetaPolySmall‖ = 1 / 1000000 := by
  have hle : ‖unitDiskBetaPolySmall‖ ≤ 1 / 1000000 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦
      by rw [unitDiskBetaPolySmall_def, norm_unitDiskBetaSmall]
  have hge : 1 / 1000000 ≤ ‖unitDiskBetaPolySmall‖ := by
    have hc := norm_polySusceptibility_coord_le unitDiskBetaPolySmall ⟨2, by decide⟩
    rw [unitDiskBetaPolySmall_def, norm_unitDiskBetaSmall] at hc; exact hc
  exact le_antisymm hle hge

private lemma witnessK1Poly_bound (ψ : C(frontier unitDisk × frontier unitDisk, ℝ)) :
    ‖(fun _ : {l : ℕ // l ∈ Finset.Icc 2 3} ↦ witnessK1Cubic ψ :
      PolySusceptibility unitDisk 3)‖ ≤ Real.pi⁻¹ * ‖ψ‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (norm_nonneg ψ))).mpr
    fun _ ↦ (witnessK1Cubic.le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right norm_witnessK1Cubic.le (norm_nonneg ψ))

/-- Concrete bounded linear operator `𝒦₁` for Section 5 (`L = 3`). -/
noncomputable def witnessK1Poly :
    C(frontier unitDisk × frontier unitDisk, ℝ) →L[ℝ] PolySusceptibility unitDisk 3 :=
  LinearMap.mkContinuous
    { toFun := fun ψ _ ↦ witnessK1Cubic ψ
      map_add' := fun ψ₁ ψ₂ ↦ by funext l; simp only [Pi.add_apply, map_add]
      map_smul' := fun r ψ ↦ by
        funext l; simp only [Pi.smul_apply, RingHom.id_apply, map_smul] }
    Real.pi⁻¹
    witnessK1Poly_bound

@[simp]
theorem witnessK1Poly_apply (ψ : C(frontier unitDisk × frontier unitDisk, ℝ))
    (l : {l : ℕ // l ∈ Finset.Icc 2 3}) :
    witnessK1Poly ψ l = witnessK1Cubic ψ := by
  rw [witnessK1Poly, LinearMap.mkContinuous_apply]; rfl

theorem norm_witnessK1Poly_le : ‖witnessK1Poly‖ ≤ Real.pi⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound witnessK1Poly
    (inv_nonneg.mpr Real.pi_pos.le) fun ψ ↦ ?_
  have h : witnessK1Poly ψ = fun _ ↦ witnessK1Cubic ψ := by
    funext l; exact witnessK1Poly_apply ψ l
  rw [h]
  exact witnessK1Poly_bound ψ

private lemma polyNu_three_unitDisk : polyNu 3 unitDiskProdU0 = 3 / 2 := by
  rw [polyNu_def, norm_unitDiskProdU0]; norm_num

private lemma polyK_three_unitDisk : polyK 3 unitDiskProdU0 = 45 / 4 := by
  rw [polyK_eq_sum (by decide : 2 ≤ 3), norm_unitDiskProdU0]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide : 2 ≠ 3)]; norm_num

/-- Joint non-vacuity witness for Section 5 general polynomial (`L = 3`):
`poly_inverseBornSeries_summable`, `poly_inverseBornSeries_error_bound`, and
`poly_inverseBornSeries_error_bound_of_forward`. -/
theorem witness_poly_ibs :
    let u := ∑' n, polyBornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      3 unitDiskProdU0 n (fun _ ↦ unitDiskBetaPolySmall)
    let φ := boundaryRestrictCLM unitDisk (u - unitDiskProdU0)
    let βtilde := ∑' m, inverseBornTerm
      (polyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        3 unitDiskProdU0)
      witnessK1Poly (m + 1) φ
    polyK 3 unitDiskProdU0 * kernelMu unitDisk 1 constKernel * ‖unitDiskBetaPolySmall‖ < 1 ∧
    ‖witnessK1Poly φ‖ <
      polyIbsRadius unitDisk 1 constKernel 3 witnessK1Poly unitDiskProdU0 ∧
    max ‖unitDiskBetaPolySmall‖ ‖βtilde‖ <
      polyIbsErrorRadius unitDisk 1 constKernel 3 witnessK1Poly unitDiskProdU0 ∧
    Summable (fun m ↦ inverseBornTerm
      (polyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        3 unitDiskProdU0)
      witnessK1Poly (m + 1) φ) ∧
    ‖unitDiskBetaPolySmall - βtilde‖ ≤
      (1 - (‖witnessK1Poly‖ * (polyNu 3 unitDiskProdU0 * polyK 3 unitDiskProdU0 *
            kernelMu unitDisk 1 constKernel)) /
          (1 - (polyK 3 unitDiskProdU0 * kernelMu unitDisk 1 constKernel) *
            max ‖unitDiskBetaPolySmall‖ ‖βtilde‖) ^ 2 +
        ‖witnessK1Poly‖ * (polyNu 3 unitDiskProdU0 * polyK 3 unitDiskProdU0 *
            kernelMu unitDisk 1 constKernel))⁻¹ *
        ‖unitDiskBetaPolySmall - witnessK1Poly
          (polyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
            3 unitDiskProdU0 1 (fun _ ↦ unitDiskBetaPolySmall))‖ := by
  intro u φ βtilde
  have hβ_fwd : polyK 3 unitDiskProdU0 * kernelMu unitDisk 1 constKernel *
      ‖unitDiskBetaPolySmall‖ < 1 := by
    rw [polyK_three_unitDisk, kernelMu_unitDisk_constKernel, norm_unitDiskBetaPolySmall]
    nlinarith [Real.pi_lt_four]
  have ⟨ha_int, _, _, _⟩ := polyBornSeries_summable unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous (by decide : 2 ≤ 3) unitDiskProdU0 unitDiskBetaPolySmall hβ_fwd
  let q : ℝ := 45 / 1000000
  have hq_le : polyK 3 unitDiskProdU0 * kernelMu unitDisk 1 constKernel *
      ‖unitDiskBetaPolySmall‖ ≤ q := by
    rw [polyK_three_unitDisk, kernelMu_unitDisk_constKernel, norm_unitDiskBetaPolySmall]
    nlinarith [Real.pi_lt_four]
  have h_term_le : ∀ n : ℕ,
      ‖polyBornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous 3
        unitDiskProdU0 (n + 1) (fun _ ↦ unitDiskBetaPolySmall)‖ ≤ (3 / 2 : ℝ) * q ^ (n + 1) :=
    fun n ↦ norm_cmmap_diag_le _ unitDiskBetaPolySmall (by norm_num)
      (mul_nonneg (polyK_nonneg (by decide : 2 ≤ 3) _) (kernelMu_nonneg _ _ _))
      ((norm_polyBornInteriorOp_le unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        (by decide : 2 ≤ 3) unitDiskProdU0 (n + 1)).trans_eq (by rw [polyNu_three_unitDisk]))
      hq_le
  have hu_sub_le : ‖u - unitDiskProdU0‖ ≤ 1 / 10000 := by
    have hsplit : u - unitDiskProdU0 =
        ∑' n, polyBornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          3 unitDiskProdU0 (n + 1) (fun _ ↦ unitDiskBetaPolySmall) := by
      dsimp [u]; rw [ha_int.tsum_eq_zero_add]; simp
    rw [hsplit]
    exact norm_tsum_geom_le_ten_thousandth (by norm_num) le_rfl h_term_le
  have hφ_le : ‖φ‖ ≤ 1 / 10000 :=
    ((boundaryRestrictCLM unitDisk).le_opNorm _).trans
      ((mul_le_mul (norm_boundaryRestrictCLM_le unitDisk) hu_sub_le (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
  have hrad_ge : (1 / 14000 : ℝ) ≤
      polyIbsRadius unitDisk 1 constKernel 3 witnessK1Poly unitDiskProdU0 := by
    rw [polyIbsRadius_def, polyIbsC_def, ibsC_def, polyNu_three_unitDisk, polyK_three_unitDisk,
      kernelMu_unitDisk_constKernel]
    exact (witness_poly_radii_ge (norm_nonneg _) norm_witnessK1Poly_le).1
  have herr_ge : (1 / 2000 : ℝ) ≤
      polyIbsErrorRadius unitDisk 1 constKernel 3 witnessK1Poly unitDiskProdU0 := by
    rw [polyIbsErrorRadius_def, ibsErrorRadius_def, polyNu_three_unitDisk, polyK_three_unitDisk,
      kernelMu_unitDisk_constKernel]
    exact (witness_poly_radii_ge (norm_nonneg _) norm_witnessK1Poly_le).2
  have hK1φ_lt : ‖witnessK1Poly φ‖ <
      polyIbsRadius unitDisk 1 constKernel 3 witnessK1Poly unitDiskProdU0 :=
    witness_k_phi_lt_radius witnessK1Poly φ norm_witnessK1Poly_le hφ_le hrad_ge
  obtain ⟨hconv_sum, hconv_norm, hconv_lt⟩ := poly_inverseBornSeries_summable
    unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous (by decide : 2 ≤ 3)
    witnessK1Poly unitDiskProdU0 φ hK1φ_lt
  have hM : max ‖unitDiskBetaPolySmall‖ ‖βtilde‖ <
      polyIbsErrorRadius unitDisk 1 constKernel 3 witnessK1Poly unitDiskProdU0 :=
    max_lt (by rw [norm_unitDiskBetaPolySmall]; exact lt_of_lt_of_le (by norm_num) herr_ge)
      ((norm_tsum_le_tsum_norm hconv_norm).trans_lt hconv_lt)
  have herr := poly_inverseBornSeries_error_bound_of_forward unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous (by decide : 2 ≤ 3) witnessK1Poly unitDiskProdU0
    unitDiskBetaPolySmall hβ_fwd rfl hK1φ_lt rfl hM
  exact ⟨hβ_fwd, hK1φ_lt, hM, hconv_sum, herr⟩

/-- Concrete complex product-space constant background field `u₀ ≡ 1` on
`closure unitDisk × frontier unitDisk`. -/
noncomputable def unitDiskComplexProdU0 : C(closure unitDisk × frontier unitDisk, ℂ) :=
  ContinuousMap.const (closure unitDisk × frontier unitDisk) 1

theorem unitDiskComplexProdU0_def :
    unitDiskComplexProdU0 = ContinuousMap.const (closure unitDisk × frontier unitDisk) 1 := by
  rw [unitDiskComplexProdU0]

theorem norm_unitDiskComplexProdU0 : ‖unitDiskComplexProdU0‖ = 1 := by
  have : Nonempty (closure unitDisk) := unitDisk_closure_nonempty.to_subtype
  have : Nonempty (frontier unitDisk) := unitDisk_frontier_nonempty.to_subtype
  rw [unitDiskComplexProdU0_def, norm_continuousMap_const, norm_one]

/-- Concrete mixed complex susceptibility witness (`L = 3`, `m ≡ 1`, `β⃗ ≡ 10⁻⁶`). -/
noncomputable def unitDiskBetaMixSmall :
    MixedPolySusceptibility unitDisk 3 (fun _ ↦ 1) :=
  fun _ _ ↦ MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
    ((1 / 1000000 : ℝ) : ℂ)

theorem unitDiskBetaMixSmall_def :
    unitDiskBetaMixSmall = fun (_ : {l : ℕ // l ∈ Finset.Icc 2 3}) (_ : Fin 1) ↦
      MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
        ((1 / 1000000 : ℝ) : ℂ) := by
  funext l r; rw [unitDiskBetaMixSmall]

theorem norm_unitDiskBetaMixSmall : ‖unitDiskBetaMixSmall‖ = 1 / 1000000 := by
  have hpt : ‖MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
      ((1 / 1000000 : ℝ) : ℂ)‖ = 1 / 1000000 := by
    rw [norm_lp_const_top, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hle : ‖unitDiskBetaMixSmall‖ ≤ 1 / 1000000 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦
        by rw [unitDiskBetaMixSmall_def]; exact hpt.le
  have hge : 1 / 1000000 ≤ ‖unitDiskBetaMixSmall‖ := by
    have hc := norm_mixedPolySusceptibility_coord_le unitDiskBetaMixSmall ⟨2, by decide⟩ 0
    rw [unitDiskBetaMixSmall_def, hpt] at hc; exact hc
  exact le_antisymm hle hge

private lemma witnessK1Mix_bound (ψ : C(frontier unitDisk × frontier unitDisk, ℂ)) :
    ‖(fun (_ : {l : ℕ // l ∈ Finset.Icc 2 3}) (_ : Fin 1) ↦
      (-Real.pi⁻¹) • MeasureTheory.Lp.const (⊤ : ENNReal)
        (MeasureTheory.volume.restrict unitDisk)
        (ψ (unitDiskFrontierPt, unitDiskFrontierPt)) :
      MixedPolySusceptibility unitDisk 3 (fun _ ↦ 1))‖ ≤ Real.pi⁻¹ * ‖ψ‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (norm_nonneg ψ))).mpr fun _ ↦ ?_
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (norm_nonneg ψ))).mpr fun _ ↦ ?_
  rw [norm_smul, norm_lp_const_top, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  exact mul_le_mul_of_nonneg_left
    (ContinuousMap.norm_coe_le_norm ψ (unitDiskFrontierPt, unitDiskFrontierPt))
    (inv_nonneg.mpr Real.pi_pos.le)

/-- Concrete bounded `ℝ`-linear operator `𝒦₁` for the Section 5 mixed complex remark (`L = 3`). -/
noncomputable def witnessK1Mix :
    C(frontier unitDisk × frontier unitDisk, ℂ) →L[ℝ]
      MixedPolySusceptibility unitDisk 3 (fun _ ↦ 1) :=
  LinearMap.mkContinuous
    { toFun := fun ψ _ _ ↦
        (-Real.pi⁻¹) •
          MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
            (ψ (unitDiskFrontierPt, unitDiskFrontierPt))
      map_add' := fun ψ₁ ψ₂ ↦ by
        funext l r
        simp only [Pi.add_apply, ContinuousMap.add_apply, lp_const_add, smul_add]
      map_smul' := fun c ψ ↦ by
        funext l r
        simp only [Pi.smul_apply, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [lp_const_smul, smul_comm] }
    Real.pi⁻¹
    witnessK1Mix_bound

@[simp]
theorem witnessK1Mix_apply (ψ : C(frontier unitDisk × frontier unitDisk, ℂ))
    (l : {l : ℕ // l ∈ Finset.Icc 2 3}) (r : Fin 1) :
    witnessK1Mix ψ l r =
      (-Real.pi⁻¹) •
        MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
          (ψ (unitDiskFrontierPt, unitDiskFrontierPt)) := by
  rw [witnessK1Mix, LinearMap.mkContinuous_apply]; rfl

theorem norm_witnessK1Mix_le : ‖witnessK1Mix‖ ≤ Real.pi⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound witnessK1Mix
    (inv_nonneg.mpr Real.pi_pos.le) fun ψ ↦ ?_
  have h : witnessK1Mix ψ = fun _ _ ↦ (-Real.pi⁻¹) •
      MeasureTheory.Lp.const (⊤ : ENNReal) (MeasureTheory.volume.restrict unitDisk)
        (ψ (unitDiskFrontierPt, unitDiskFrontierPt)) := by
    funext l r; exact witnessK1Mix_apply ψ l r
  rw [h]
  exact witnessK1Mix_bound ψ

private lemma weightedPolyNu_three_unitDisk :
    weightedPolyNu 3 unitDiskComplexProdU0 = 3 / 2 := by
  rw [weightedPolyNu_def, norm_unitDiskComplexProdU0]; norm_num

/-- Joint non-vacuity witness for the Section 5 complex `(u, \overline{u})` remark (`L = 3`,
`σ l _ := monomialConjugateMask 1 l`): `mixedPoly_inverseBornSeries_summable`,
`mixedPolyBornSeries_eq_integralEquation`, and `mixedPoly_inverseBornSeries_error_bound`. -/
theorem witness_mixedPoly_ibs :
    let m : ℕ → ℕ := fun _ ↦ 1
    let σ : (l : ℕ) → Fin (m l) → Fin l → Bool := fun l _ ↦ monomialConjugateMask 1 l
    let u := ∑' n, mixedPolyBornInteriorOp unitDisk_isSmoothBoundedDomain 1
      constKernel_isL1Continuous 3 m σ unitDiskComplexProdU0 n (fun _ ↦ unitDiskBetaMixSmall)
    let φ := boundaryRestrictComplexCLM unitDisk (u - unitDiskComplexProdU0)
    let βtilde := ∑' j, inverseBornTerm
      (mixedPolyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        3 m σ unitDiskComplexProdU0)
      witnessK1Mix (j + 1) φ
    weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 * kernelMu unitDisk 1 constKernel *
        ‖unitDiskBetaMixSmall‖ < 1 ∧
    ‖witnessK1Mix φ‖ <
      mixedPolyIbsRadius unitDisk 1 constKernel 3 m witnessK1Mix unitDiskComplexProdU0 ∧
    max ‖unitDiskBetaMixSmall‖ ‖βtilde‖ <
      mixedPolyIbsErrorRadius unitDisk 1 constKernel 3 m witnessK1Mix unitDiskComplexProdU0 ∧
    Summable (fun j ↦ inverseBornTerm
      (mixedPolyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        3 m σ unitDiskComplexProdU0)
      witnessK1Mix (j + 1) φ) ∧
    u = unitDiskComplexProdU0 + ∑ l ∈ (Finset.Icc 2 3).attach,
      ∑ r : Fin (m l.1), bornBilinearComplexOp unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous
        (∏ j : Fin l.1, mixedConjugateMask unitDisk (σ l.1 r j) u)
        (unitDiskBetaMixSmall l r) ∧
    ‖unitDiskBetaMixSmall - βtilde‖ ≤
      (1 - (‖witnessK1Mix‖ * (weightedPolyNu 3 unitDiskComplexProdU0 *
            weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 *
            kernelMu unitDisk 1 constKernel)) /
          (1 - (weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 *
            kernelMu unitDisk 1 constKernel) * max ‖unitDiskBetaMixSmall‖ ‖βtilde‖) ^ 2 +
        ‖witnessK1Mix‖ * (weightedPolyNu 3 unitDiskComplexProdU0 *
            weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 *
            kernelMu unitDisk 1 constKernel))⁻¹ *
        ‖unitDiskBetaMixSmall - witnessK1Mix
          (mixedPolyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
            3 m σ unitDiskComplexProdU0 1 (fun _ ↦ unitDiskBetaMixSmall))‖ := by
  intro m σ u φ βtilde
  have hwK : weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 = 45 / 4 := by
    rw [weightedPolyK_eq_sum _ (by decide : 2 ≤ 3), norm_unitDiskComplexProdU0]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide : 2 ≠ 3)]
    dsimp [m]; norm_num
  have hβ_fwd : weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 *
      kernelMu unitDisk 1 constKernel * ‖unitDiskBetaMixSmall‖ < 1 := by
    rw [hwK, kernelMu_unitDisk_constKernel, norm_unitDiskBetaMixSmall]
    nlinarith [Real.pi_lt_four]
  have ⟨ha_int, _, _, _⟩ := mixedPolyBornSeries_summable unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous (by decide : 2 ≤ 3) m σ unitDiskComplexProdU0
    unitDiskBetaMixSmall hβ_fwd
  have heq_int := mixedPolyBornSeries_eq_integralEquation unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous (by decide : 2 ≤ 3) m σ unitDiskComplexProdU0
    unitDiskBetaMixSmall hβ_fwd
  let q : ℝ := 45 / 1000000
  have hq_le : weightedPolyK (fun l ↦ (m l : ℝ)) 3 unitDiskComplexProdU0 *
      kernelMu unitDisk 1 constKernel * ‖unitDiskBetaMixSmall‖ ≤ q := by
    rw [hwK, kernelMu_unitDisk_constKernel, norm_unitDiskBetaMixSmall]
    nlinarith [Real.pi_lt_four]
  have h_term_le : ∀ n : ℕ,
      ‖mixedPolyBornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        3 m σ unitDiskComplexProdU0 (n + 1) (fun _ ↦ unitDiskBetaMixSmall)‖ ≤
        (3 / 2 : ℝ) * q ^ (n + 1) := fun n ↦
    norm_cmmap_diag_le _ unitDiskBetaMixSmall (by norm_num)
      (mul_nonneg (weightedPolyK_nonneg (by decide : 2 ≤ 3)
        (fun l _ ↦ Nat.cast_nonneg (m l)) _) (kernelMu_nonneg _ _ _))
      ((norm_mixedPolyBornInteriorOp_le unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous (by decide : 2 ≤ 3) m σ unitDiskComplexProdU0
        (n + 1)).trans_eq (by rw [weightedPolyNu_three_unitDisk]))
      hq_le
  have hsplit : u - unitDiskComplexProdU0 =
      ∑' n, mixedPolyBornInteriorOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        3 m σ unitDiskComplexProdU0 (n + 1) (fun _ ↦ unitDiskBetaMixSmall) := by
    dsimp [u]; rw [ha_int.tsum_eq_zero_add]; simp
  have hu_sub_le : ‖u - unitDiskComplexProdU0‖ ≤ 1 / 10000 := by
    rw [hsplit]
    exact norm_tsum_geom_le_ten_thousandth (by norm_num) le_rfl h_term_le
  have hφ_le : ‖φ‖ ≤ 1 / 10000 :=
    ((boundaryRestrictComplexCLM unitDisk).le_opNorm _).trans
      ((mul_le_mul (norm_boundaryRestrictComplexCLM_le unitDisk) hu_sub_le (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
  have hrad_ge : (1 / 14000 : ℝ) ≤
      mixedPolyIbsRadius unitDisk 1 constKernel 3 m witnessK1Mix unitDiskComplexProdU0 := by
    rw [mixedPolyIbsRadius_def, mixedPolyIbsC_def, ibsC_def, weightedPolyNu_three_unitDisk, hwK,
      kernelMu_unitDisk_constKernel]
    exact (witness_poly_radii_ge (norm_nonneg _) norm_witnessK1Mix_le).1
  have herr_ge : (1 / 2000 : ℝ) ≤
      mixedPolyIbsErrorRadius unitDisk 1 constKernel 3 m witnessK1Mix unitDiskComplexProdU0 := by
    rw [mixedPolyIbsErrorRadius_def, ibsErrorRadius_def, weightedPolyNu_three_unitDisk, hwK,
      kernelMu_unitDisk_constKernel]
    exact (witness_poly_radii_ge (norm_nonneg _) norm_witnessK1Mix_le).2
  have hK1φ_lt : ‖witnessK1Mix φ‖ <
      mixedPolyIbsRadius unitDisk 1 constKernel 3 m witnessK1Mix unitDiskComplexProdU0 :=
    witness_k_phi_lt_radius witnessK1Mix φ norm_witnessK1Mix_le hφ_le hrad_ge
  obtain ⟨hconv_sum, hconv_norm, hconv_lt⟩ := mixedPoly_inverseBornSeries_summable
    unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous (by decide : 2 ≤ 3) m σ
    witnessK1Mix unitDiskComplexProdU0 φ hK1φ_lt
  have hM : max ‖unitDiskBetaMixSmall‖ ‖βtilde‖ <
      mixedPolyIbsErrorRadius unitDisk 1 constKernel 3 m witnessK1Mix unitDiskComplexProdU0 :=
    max_lt (by rw [norm_unitDiskBetaMixSmall]; exact lt_of_lt_of_le (by norm_num) herr_ge)
      ((norm_tsum_le_tsum_norm hconv_norm).trans_lt hconv_lt)
  have h_hasSum : HasSum (fun n ↦ mixedPolyBornBoundaryOp unitDisk_isSmoothBoundedDomain 1
      constKernel_isL1Continuous 3 m σ unitDiskComplexProdU0 (n + 1)
      (fun _ ↦ unitDiskBetaMixSmall)) φ := by
    dsimp [φ]; rw [hsplit]
    simpa [mixedPolyBornBoundaryOp_apply] using
      ((summable_nat_add_iff 1).mpr ha_int).hasSum.mapL (boundaryRestrictComplexCLM unitDisk)
  have herr := mixedPoly_inverseBornSeries_error_bound unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous (by decide : 2 ≤ 3) m σ witnessK1Mix unitDiskComplexProdU0 φ
    hK1φ_lt h_hasSum rfl hM
  exact ⟨hβ_fwd, hK1φ_lt, hM, hconv_sum, heq_int, herr⟩

end NonVacuityWitnesses

section ClassicalPDEWitnesses

/-- Non-constant classical background Helmholtz PDE witness `u₀(x) = cos(x₀)` on `unitDisk` with
`k = 1` (`Δu₀ + u₀ = 0` in `unitDisk`, `∂u₀/∂ν = -sin(x₀) * x₀` on `∂unitDisk`). -/
theorem witness_classicalBackgroundNeumann :
    (∃ x y : EuclideanSpace ℝ (Fin 2), Real.cos (x 0) ≠ Real.cos (y 0)) ∧
      IsClassicalBackgroundNeumannSolution unitDisk 1 (fun x ↦ -Real.sin (x 0) * x 0)
        (fun x ↦ Real.cos (x 0)) := by
  refine ⟨⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩,
    isClassicalBackgroundNeumannSolution_iff.mpr ?_⟩
  · have hcos1 : Real.cos 1 < 1 := by
      have : Real.cos 1 < Real.cos 0 := Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by norm_num, (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le⟩ zero_lt_one
      simpa using this
    have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 :=
      PiLp.single_apply 2 ℝ (0 : Fin 2) (1 : ℝ) 0
    simp only [PiLp.zero_apply, Real.cos_zero, h0]
    exact hcos1.ne'
  · let q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    have hq_cd : ContDiff ℝ (2 : ℕ) (q : EuclideanSpace ℝ (Fin 2) → ℝ) := q.contDiff
    have hcomp_cd :
        ContDiff ℝ (2 : ℕ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0)) :=
      Real.contDiff_cos.comp hq_cd
    have hgrad_q : ∀ x : EuclideanSpace ℝ (Fin 2),
        gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x =
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      intro x
      have hinner : q = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
        ext y; simp [q, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      have hhas : HasGradientAt (q : EuclideanSpace ℝ (Fin 2) → ℝ)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
        rw [hasGradientAt_iff_hasFDerivAt, ← hinner]; exact q.hasFDerivAt
      exact hhas.gradient
    have hlap_q : ∀ x : EuclideanSpace ℝ (Fin 2),
        Δ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := fun x ↦ by
      have hfd1 : fderiv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ q :=
        funext fun y ↦ q.hasFDerivAt.fderiv
      rw [TauCeti.laplacian_eq_traceL, hfd1, (hasFDerivAt_const q x).fderiv, map_zero]
    refine ⟨⟨Set.univ, isOpen_univ, subset_univ _, hcomp_cd.contDiffOn⟩,
      fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · have hlap_comp : Δ (Real.cos ∘ (q : EuclideanSpace ℝ (Fin 2) → ℝ)) x =
          deriv (deriv Real.cos) (q x) * ‖∇ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
            deriv Real.cos (q x) * Δ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
        ContDiffAt.laplacian_comp Real.contDiff_cos.contDiffAt hq_cd.contDiffAt
      have hderiv2 : deriv (deriv Real.cos) (q x) = -Real.cos (x 0) := by
        rw [Real.deriv_cos']
        change deriv (fun t ↦ -Real.sin t) (x 0) = -Real.cos (x 0)
        rw [show (fun t ↦ -Real.sin t) = -Real.sin from rfl, deriv.neg, Real.deriv_sin]
      have hnorm_grad : ‖∇ (q : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ = 1 := by
        rw [hgrad_q x,
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0]
      have hlap_eq : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0)) x =
          -Real.cos (x 0) := by
        change Δ (Real.cos ∘ (q : EuclideanSpace ℝ (Fin 2) → ℝ)) x = -Real.cos (x 0)
        rw [hlap_comp, hderiv2, hnorm_grad, hlap_q x]; ring
      rw [hlap_eq]; ring
    · have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rwa [unitDisk_def, frontier_ball 0 one_ne_zero] at hx
      have hcl_ball :
          closure unitDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [unitDisk_def, closure_ball 0 one_ne_zero]
      have hnorm : TauCeti.PDE.boundaryOutwardUnitNormal (closure unitDisk) x = x := by
        rw [hcl_ball, TauCeti.PDE.boundaryOutwardUnitNormal_closedBall (by decide : 2 ≤ 2)
          zero_lt_one hx_sph]
        simp
      have hgrad_cos : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0)) x =
          (-Real.sin (x 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        have hq_fun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0)) = Real.cos ∘ q := by
          ext y; rfl
        have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0))
            ((-Real.sin (x 0)) • (q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
          rw [hq_fun]
          exact (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x q.hasFDerivAt
        have hdual : ((-Real.sin (x 0)) • (q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              ((-Real.sin (x 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
          ext y; simp [q, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
        exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hf)).gradient
      rw [hnorm, hgrad_cos, inner_smul_left, EuclideanSpace.inner_single_left]; simp

/-- Classical Kerr nonlinear Neumann PDE witness (`u = 1, β = -1, g = 0, k = 1`) on `unitDisk`. -/
theorem witness_classicalKerrNeumann :
    IsClassicalKerrNeumannSolution unitDisk 1 (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine isClassicalKerrNeumannSolution_iff.mpr
    ⟨⟨Set.univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp [InnerProductSpace.laplacian_const]
  · simp

/-- Classical Section 5 general polynomial Neumann PDE witness (`L = 3, u = 1, β₂ = -1, β₃ = 0,
g = 0, k = 1`) on `unitDisk`. -/
theorem witness_classicalPolyNeumann :
    IsClassicalPolyNeumannSolution unitDisk 1 3 (fun l _ ↦ if l = 2 then -1 else 0)
      (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine isClassicalPolyNeumannSolution_iff.mpr
    ⟨⟨Set.univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    simp [InnerProductSpace.laplacian_const, hIcc]
  · simp

end ClassicalPDEWitnesses

section ErrataDisproofs

private lemma ae_constKernel_betaSmall_mul_one :
    (fun y ↦ constKernel 0 y * unitDiskBetaSmall y * (1 : ℝ)) =ᵐ[
      MeasureTheory.volume.restrict unitDisk] fun _ ↦ (1 / 1000000 : ℝ) := by
  filter_upwards [ae_unitDiskBetaSmall_eq] with y hy
  rw [hy, constKernel_apply]; ring

private lemma integral_constKernel_betaSmall_mul_one :
    ∫ y in unitDisk, constKernel 0 y * unitDiskBetaSmall y * (1 : ℝ) =
      (1 / 1000000 : ℝ) * Real.pi := by
  rw [integral_congr_ae ae_constKernel_betaSmall_mul_one, MeasureTheory.setIntegral_const,
    unitDisk_volume_real, smul_eq_mul, mul_comm]

private lemma integral_constKernel_betaSmall_eq_pi (x₀ : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ∀ y ∈ unitDisk, f y = 1) :
    ∫ y in unitDisk, constKernel x₀ y * unitDiskBetaSmall y * f y =
      (1 / 1000000 : ℝ) * Real.pi := by
  have hint : (∫ y in unitDisk, constKernel x₀ y * unitDiskBetaSmall y * f y) =
      ∫ y in unitDisk, constKernel 0 y * unitDiskBetaSmall y * (1 : ℝ) := by
    refine setIntegral_congr_fun unitDisk_isSmoothBoundedDomain.isOpen.measurableSet fun y hy ↦ ?_
    simp [hf y hy, constKernel_apply]
  rw [hint, integral_constKernel_betaSmall_mul_one]

private lemma integrable_constKernel_betaSmall_mul_one :
    Integrable (fun y ↦ constKernel 0 y * unitDiskBetaSmall y * (1 : ℝ))
      (MeasureTheory.volume.restrict unitDisk) :=
  (MeasureTheory.integrable_const (1 / 1000000 : ℝ)).congr
    ae_constKernel_betaSmall_mul_one.symm

private lemma integrable_constKernel_betaSmall_mul_sq (x₀ : EuclideanSpace ℝ (Fin 2))
    (v : C(closure unitDisk × frontier unitDisk, ℝ)) (z : frontier unitDisk) :
    Integrable (fun y ↦ constKernel x₀ y * unitDiskBetaSmall y *
        (by classical exact if hy : y ∈ closure unitDisk then (v ^ 2) (⟨y, hy⟩, z) else 0))
      (MeasureTheory.volume.restrict unitDisk) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    by classical exact if hy : y ∈ closure unitDisk then (v ^ 2) (⟨y, hy⟩, z) else 0
  have hae : (fun y ↦ constKernel x₀ y * unitDiskBetaSmall y * f y) =ᵐ[
      MeasureTheory.volume.restrict unitDisk] fun y ↦ (1 / 1000000 : ℝ) * f y := by
    filter_upwards [ae_unitDiskBetaSmall_eq] with y hyβ
    rw [hyβ, constKernel_apply, one_mul]
  have hf_cont : ContinuousOn f (closure unitDisk) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (closure unitDisk).domRestrict f =
        fun y : closure unitDisk ↦ (v ^ 2) (y, z) := by
      ext y; simp [f, Set.domRestrict, y.2]
    rw [hfun]
    exact (v ^ 2).continuous.comp (continuous_id.prodMk continuous_const)
  exact ((hf_cont.integrableOn_compact unitDisk_isCompact_closure).mono_set
    subset_closure).const_mul _ |>.congr hae.symm

private lemma integral_constKernel_betaSmall_sq_nonneg (x₀ : EuclideanSpace ℝ (Fin 2))
    (v : C(closure unitDisk × frontier unitDisk, ℝ)) (z : frontier unitDisk) :
    0 ≤ ∫ y in unitDisk, constKernel x₀ y * unitDiskBetaSmall y *
      (by classical exact if hy : y ∈ closure unitDisk then (v ^ 2) (⟨y, hy⟩, z) else 0) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem unitDisk_isSmoothBoundedDomain.isOpen.measurableSet,
    ae_unitDiskBetaSmall_eq] with y hyΩ hyβ
  have hycl : y ∈ closure unitDisk := subset_closure hyΩ
  simp only [hycl, ↓reduceDIte, constKernel_apply, one_mul, hyβ, ContinuousMap.pow_apply]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- **Erratum Disproof (eq. (125))**: exhibits a concrete tuple `(Ω, k, G, u₀, β)` satisfying
`k ≠ 0` and `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)` such that the literal unsigned eq. (125)
Born series (`bornBilinearSingleOpUnsigned`, `+k^2`) converges, its first-order approximation
disagrees with `kerrFixedPointOp u₀`, and its full sum `u_unsigned` fails to be a fixed point of
`kerrFixedPointOp` (`-k^2`, eq. (98)) and differs from `kerrFixedPoint`. -/
theorem erratum_eq125_unsigned_disproof :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
      (_ : CompactSpace (closure Ω)) (k : ℝ) (_ : k ≠ 0)
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
      (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)),
      let u_unsigned := u₀ + ∑' n, bornInteriorSingleOpUnsigned hΩ k hG u₀ (n + 1) (fun _ ↦ β)
      Summable (fun n ↦ bornInteriorSingleOpUnsigned hΩ k hG u₀ n (fun _ ↦ β)) ∧
        u₀ + bornInteriorSingleOpUnsigned hΩ k hG u₀ 1 (fun _ ↦ β) ≠
          kerrFixedPointOp hΩ k hG u₀ β u₀ ∧
        kerrFixedPointOp hΩ k hG u₀ β u_unsigned ≠ u_unsigned ∧
        u_unsigned ≠ kerrFixedPoint hΩ k hG u₀ β hβ := by
  refine ⟨unitDisk, unitDisk_isSmoothBoundedDomain, instCompactSpaceClosureUnitDisk, 1,
    one_ne_zero, constKernel, constKernel_isL1Continuous, unitDiskSingleU0, unitDiskBetaSmall,
    unitDiskBetaSmall_lt_forward_bound, ?_⟩
  intro u_unsigned
  have hβ_mul :
      cubicK unitDiskSingleU0 * kernelMu unitDisk 1 constKernel * ‖unitDiskBetaSmall‖ < 1 := by
    rw [cubicK_def, norm_unitDiskSingleU0, kernelMu_unitDisk_constKernel, norm_unitDiskBetaSmall]
    nlinarith [Real.pi_lt_four]
  have hs_unsigned := bornSingleSeriesUnsigned_summable_of_mul_lt_one
    unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous unitDiskSingleU0
    unitDiskBetaSmall hβ_mul
  let x₀ : closure unitDisk := unitDiskCenterCl
  have h1_eval : ∀ x : closure unitDisk,
      bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskSingleU0 1 (fun _ ↦ unitDiskBetaSmall) x = (1 / 1000000 : ℝ) * Real.pi := by
    intro x
    rw [bornInteriorSingleOpUnsigned_one_apply, bornBilinearSingleOpUnsigned_apply, one_pow,
      one_mul]
    exact integral_constKernel_betaSmall_eq_pi x.1 _ fun y hy ↦ by simp [subset_closure hy]
  have hT_u0_eval : kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      unitDiskSingleU0 unitDiskBetaSmall unitDiskSingleU0 x₀ =
      1 - (1 / 1000000 : ℝ) * Real.pi := by
    rw [kerrFixedPointOp_apply, unitDiskSingleU0_apply, one_pow, one_mul]
    rw [integral_constKernel_betaSmall_eq_pi x₀.1 _ fun y hy ↦ by simp [subset_closure hy]]
  have hne_first :
      unitDiskSingleU0 + bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous unitDiskSingleU0 1 (fun _ ↦ unitDiskBetaSmall) ≠
      kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskSingleU0 unitDiskBetaSmall unitDiskSingleU0 := by
    intro heq
    have hval := congrArg (fun f : C(closure unitDisk, ℝ) ↦ f x₀) heq
    rw [ContinuousMap.add_apply, unitDiskSingleU0_apply, h1_eval x₀, hT_u0_eval] at hval
    linarith [Real.pi_pos]
  have hs_tail : Summable fun n ↦
      bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskSingleU0 (n + 1) (fun _ ↦ unitDiskBetaSmall) :=
    (summable_nat_add_iff 1).mpr hs_unsigned
  let q : ℝ := 27 / 1000000
  have hq_le :
      cubicK unitDiskSingleU0 * kernelMu unitDisk 1 constKernel * ‖unitDiskBetaSmall‖ ≤ q := by
    rw [cubicK_def, norm_unitDiskSingleU0, kernelMu_unitDisk_constKernel, norm_unitDiskBetaSmall]
    nlinarith [Real.pi_lt_four]
  have h_term2_le : ∀ n : ℕ,
      ‖bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        unitDiskSingleU0 (n + 2) (fun _ ↦ unitDiskBetaSmall)‖ ≤
        ((3 / 2 : ℝ) * q) * q ^ (n + 1) := by
    intro n
    have h2 := norm_bornInteriorSingleOpUnsigned_le_cubicSeq unitDisk_isSmoothBoundedDomain 1
      constKernel_isL1Continuous unitDiskSingleU0 (n + 2)
    have h3 := cubicSeq_le (norm_nonneg unitDiskSingleU0) (n + 2)
    rw [norm_unitDiskSingleU0] at h2 h3
    have hT : ‖bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous unitDiskSingleU0 (n + 2)‖ ≤
        (3 / 2 : ℝ) * (cubicK unitDiskSingleU0 * kernelMu unitDisk 1 constKernel) ^ (n + 2) := by
      refine h2.trans ((mul_le_mul_of_nonneg_right h3
        (pow_nonneg (kernelMu_nonneg _ _ _) _)).trans_eq ?_)
      rw [cubicK_def, norm_unitDiskSingleU0, mul_pow]; ring
    exact (norm_cmmap_diag_le _ unitDiskBetaSmall (by norm_num)
      (mul_nonneg (cubicK_nonneg _) (kernelMu_nonneg _ _ _)) hT hq_le).trans_eq
      (by rw [pow_succ']; ring)
  have htail2_norm :
      ‖∑' n, bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous unitDiskSingleU0 (n + 2) (fun _ ↦ unitDiskBetaSmall)‖ ≤
        1 / 100000000 :=
    (tsum_norm_geom_tail_le (by norm_num : (0 : ℝ) ≤ q) (by norm_num : q < 1)
      h_term2_le).2.trans (by norm_num [q])
  have hu_ge : ∀ x : closure unitDisk, 1 + 1 / 1000000 ≤ u_unsigned x := by
    intro x
    have hsplit : u_unsigned = unitDiskSingleU0 +
        bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          unitDiskSingleU0 1 (fun _ ↦ unitDiskBetaSmall) +
        ∑' n, bornInteriorSingleOpUnsigned unitDisk_isSmoothBoundedDomain 1
          constKernel_isL1Continuous unitDiskSingleU0 (n + 2) (fun _ ↦ unitDiskBetaSmall) := by
      dsimp [u_unsigned]; rw [hs_tail.tsum_eq_zero_add, add_assoc]
    have hlo := (abs_le.mp ((ContinuousMap.norm_coe_le_norm _ x).trans htail2_norm)).1
    rw [hsplit, ContinuousMap.add_apply, ContinuousMap.add_apply, unitDiskSingleU0_apply,
      h1_eval x]
    linarith [Real.pi_gt_three]
  have hT_le : kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      unitDiskSingleU0 unitDiskBetaSmall u_unsigned x₀ ≤ 1 := by
    rw [kerrFixedPointOp_apply, unitDiskSingleU0_apply, one_pow, one_mul]
    have h_int_nn : 0 ≤ ∫ y in unitDisk, constKernel x₀.1 y * unitDiskBetaSmall y *
        (by classical exact if hy : y ∈ closure unitDisk then u_unsigned ⟨y, hy⟩ else 0) ^ 3 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem unitDisk_isSmoothBoundedDomain.isOpen.measurableSet,
        ae_unitDiskBetaSmall_eq] with y hyΩ hyβ
      have hycl : y ∈ closure unitDisk := subset_closure hyΩ
      have hu_pos : 0 ≤ u_unsigned ⟨y, hycl⟩ := by linarith [hu_ge ⟨y, hycl⟩]
      simp only [hycl, ↓reduceDIte, constKernel_apply, one_mul, hyβ]
      exact mul_nonneg (by norm_num) (pow_nonneg hu_pos 3)
    linarith
  have hne_fp : kerrFixedPointOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      unitDiskSingleU0 unitDiskBetaSmall u_unsigned ≠ u_unsigned := by
    intro heq
    have hval := congrArg (fun f : C(closure unitDisk, ℝ) ↦ f x₀) heq
    linarith [hu_ge x₀, hT_le]
  have hne_kfp : u_unsigned ≠ kerrFixedPoint unitDisk_isSmoothBoundedDomain 1
      constKernel_isL1Continuous unitDiskSingleU0 unitDiskBetaSmall
      unitDiskBetaSmall_lt_forward_bound := by
    intro heq; apply hne_fp; rw [heq]
    exact kerrFixedPoint_eq unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      unitDiskSingleU0 unitDiskBetaSmall unitDiskBetaSmall_lt_forward_bound
  exact ⟨hs_unsigned, hne_first, hne_fp, hne_kfp⟩

/-- **Erratum Disproof (eq. (247))**: exhibits a concrete Section 5 tuple `(Ω, k, L, G, u₀, β⃗)`
(`L = 2`, `k = 1`, `Ω = unitDisk`, `G = constKernel`) satisfying the forward convergence bound
`polyK L u₀ * kernelMu Ω k G * ‖β⃗‖ < 1` such that:
1. The first-order unsigned eq. (247) Born term `u₀ + K₁_unsigned(β⃗)` disagrees with the `-k^2`
   integral operator at `u₀`;
2. The true Section 5 Born series solution `u_rep := ∑' n, polyBornInteriorOp ... n (fun _ ↦ β⃗)`
   does not satisfy the literal unsigned eq. (247) equation;
3. There exists a convergent fixed-point solution `u_unsigned` to the literal eq. (247) unsigned
   equation (matching the generating-function sum `(1 - √(1 - 4a)) / (2a)`), and no fixed point
   `v` of eq. (247) satisfies the `-k^2` integral equation (nor equals `u_rep`). -/
theorem erratum_eq247_unsigned_disproof :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
      (_ : CompactSpace (closure Ω)) (_ : CompactSpace (frontier Ω))
      (k : ℝ) (_ : k ≠ 0) (L : ℕ) (_ : 2 ≤ L)
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
      (β : PolySusceptibility Ω L),
      polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1 ∧
      u₀ + polyBornInteriorOpUnsigned hΩ k hG L u₀ 1 (fun _ ↦ β) ≠
        u₀ + ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (u₀ ^ l.1) (β l) ∧
      let u_rep := ∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)
      u_rep ≠ u₀ + ∑ l ∈ Finset.Icc 2 L, polyBornBilinearOpUnsigned hΩ k hG L l (u_rep ^ l) β ∧
      (∃ u_unsigned : C(closure Ω × frontier Ω, ℝ),
        u_unsigned = u₀ + ∑ l ∈ Finset.Icc 2 L,
          polyBornBilinearOpUnsigned hΩ k hG L l (u_unsigned ^ l) β) ∧
      (∀ v : C(closure Ω × frontier Ω, ℝ),
        v = u₀ + ∑ l ∈ Finset.Icc 2 L, polyBornBilinearOpUnsigned hΩ k hG L l (v ^ l) β →
        v ≠ u₀ + ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (v ^ l.1) (β l) ∧
          v ≠ u_rep) := by
  let β2 : PolySusceptibility unitDisk 2 := fun _ ↦ unitDiskBetaSmall
  refine ⟨unitDisk, unitDisk_isSmoothBoundedDomain, instCompactSpaceClosureUnitDisk,
    instCompactSpaceFrontierUnitDisk, 1, one_ne_zero, 2, le_rfl, constKernel,
    constKernel_isL1Continuous, unitDiskProdU0, β2, ?_⟩
  have hpolyK2 : polyK 2 unitDiskProdU0 = 4 := by
    rw [polyK_eq_sum le_rfl, Finset.Icc_self, Finset.sum_singleton, norm_unitDiskProdU0]
    norm_num
  have hβ2_norm : ‖β2‖ = 1 / 1000000 := by
    have hle : ‖β2‖ ≤ 1 / 1000000 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by
        dsimp [β2]; rw [norm_unitDiskBetaSmall]
    have hge : 1 / 1000000 ≤ ‖β2‖ := by
      have hc := norm_polySusceptibility_coord_le β2 ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
      dsimp [β2] at hc; rw [norm_unitDiskBetaSmall] at hc; exact hc
    exact le_antisymm hle hge
  have hβ2_fwd : polyK 2 unitDiskProdU0 * kernelMu unitDisk 1 constKernel * ‖β2‖ < 1 := by
    rw [hpolyK2, kernelMu_unitDisk_constKernel, hβ2_norm]
    nlinarith [Real.pi_lt_four]
  let p₀ : closure unitDisk × frontier unitDisk := (unitDiskCenterCl, unitDiskFrontierPt)
  have h_att : (Finset.Icc 2 2).attach = {⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩} := by
    ext ⟨l, hl⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact (Finset.mem_Icc.mp hl).1.antisymm' (Finset.mem_Icc.mp hl).2
  have h_sum2 (f : ℕ → ℝ) : ∑ c ∈ Finset.Icc 2 2, f c = f 2 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
  have h2_mem : (2 : ℕ) ∈ Finset.Icc 2 2 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have hb_unsigned_const : ∀ (c : ℝ) (p : closure unitDisk × frontier unitDisk),
      polyBornBilinearOpUnsigned unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        2 2 (ContinuousMap.const _ c) β2 p = ((1 / 1000000 : ℝ) * Real.pi * c) := by
    intro c p
    rw [polyBornBilinearOpUnsigned_apply_of_mem _ _ _ h2_mem, bornBilinearOpUnsigned_apply,
      one_pow, one_mul]
    have hcongr : (∫ y in unitDisk, constKernel p.1.1 y * unitDiskBetaSmall y *
          (by classical exact if hy : y ∈ closure unitDisk then
            ContinuousMap.const (closure unitDisk × frontier unitDisk) c (⟨y, hy⟩, p.2) else 0)) =
        c * ∫ y in unitDisk, constKernel 0 y * unitDiskBetaSmall y * (1 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun unitDisk_isSmoothBoundedDomain.isOpen.measurableSet
        fun y hy ↦ ?_
      simp only [subset_closure hy, ↓reduceDIte, ContinuousMap.const_apply, constKernel_apply]
      ring
    change (∫ y in unitDisk, constKernel p.1.1 y * unitDiskBetaSmall y *
      (by classical exact if hy : y ∈ closure unitDisk then
        ContinuousMap.const (closure unitDisk × frontier unitDisk) c (⟨y, hy⟩, p.2) else 0)) = _
    rw [hcongr, integral_constKernel_betaSmall_mul_one]; ring
  have hb_signed_nonpos : ∀ (v : C(closure unitDisk × frontier unitDisk, ℝ))
      (p : closure unitDisk × frontier unitDisk),
      (∑ l ∈ (Finset.Icc 2 2).attach, bornBilinearOp unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous (v ^ l.1) (β2 l)) p ≤ 0 := by
    intro v p
    rw [ContinuousMap.coe_sum, Finset.sum_apply, h_att, Finset.sum_singleton,
      bornBilinearOp_apply, one_pow, neg_mul, one_mul]
    have hint_nn := integral_constKernel_betaSmall_sq_nonneg p.1.1 v p.2
    change -(∫ y in unitDisk, constKernel p.1.1 y * unitDiskBetaSmall y *
      (by classical exact if hy : y ∈ closure unitDisk then (v ^ 2) (⟨y, hy⟩, p.2) else 0)) ≤ 0
    linarith
  have h1_ne : unitDiskProdU0 + polyBornInteriorOpUnsigned unitDisk_isSmoothBoundedDomain 1
      constKernel_isL1Continuous 2 unitDiskProdU0 1 (fun _ ↦ β2) ≠
      unitDiskProdU0 + ∑ l ∈ (Finset.Icc 2 2).attach,
        bornBilinearOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
          (unitDiskProdU0 ^ l.1) (β2 l) := by
    intro heq
    have hval := congrArg (fun f : C(closure unitDisk × frontier unitDisk, ℝ) ↦ f p₀) heq
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, unitDiskProdU0_apply] at hval
    have h_lhs : polyBornInteriorOpUnsigned unitDisk_isSmoothBoundedDomain 1
        constKernel_isL1Continuous 2 unitDiskProdU0 1 (fun _ ↦ β2) p₀ =
        (1 / 1000000 : ℝ) * Real.pi := by
      rw [polyBornInteriorOpUnsigned_one_apply, ContinuousMap.coe_sum, Finset.sum_apply, h_att,
        Finset.sum_singleton, bornBilinearOpUnsigned_apply, one_pow, one_mul]
      exact integral_constKernel_betaSmall_eq_pi p₀.1.1 _ fun y hy ↦ by simp [subset_closure hy]
    have h_rhs := hb_signed_nonpos unitDiskProdU0 p₀
    linarith [Real.pi_pos]
  let u_rep := ∑' n, polyBornInteriorOp unitDisk_isSmoothBoundedDomain 1
    constKernel_isL1Continuous 2 unitDiskProdU0 n (fun _ ↦ β2)
  have hu_rep_eq : u_rep = unitDiskProdU0 + ∑ l ∈ (Finset.Icc 2 2).attach,
      bornBilinearOp unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        (u_rep ^ l.1) (β2 l) :=
    polyBornSeries_eq_integralEquation unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
      le_rfl unitDiskProdU0 β2 hβ2_fwd
  have hu_rep_le : u_rep p₀ ≤ 1 := by
    have hev := congrArg (fun f : C(closure unitDisk × frontier unitDisk, ℝ) ↦ f p₀) hu_rep_eq
    rw [ContinuousMap.add_apply, unitDiskProdU0_apply] at hev
    linarith [hb_signed_nonpos u_rep p₀]
  have hunsigned_ge : ∀ (v : C(closure unitDisk × frontier unitDisk, ℝ)),
      v = unitDiskProdU0 + ∑ l ∈ Finset.Icc 2 2, polyBornBilinearOpUnsigned
        unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous 2 l (v ^ l) β2 →
      ∀ p, 1 + (1 / 1000000 : ℝ) * Real.pi ≤ v p := by
    intro v hv p
    have hv_ge_one : ∀ q, 1 ≤ v q := by
      intro q
      have hq := congrArg (fun f : C(closure unitDisk × frontier unitDisk, ℝ) ↦ f q) hv
      rw [ContinuousMap.add_apply, unitDiskProdU0_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        h_sum2, polyBornBilinearOpUnsigned_apply_of_mem _ _ _ h2_mem,
        bornBilinearOpUnsigned_apply, one_pow, one_mul] at hq
      have hint_nn := integral_constKernel_betaSmall_sq_nonneg q.1.1 v q.2
      change 0 ≤ ∫ y in unitDisk, constKernel q.1.1 y * (β2 ⟨2, h2_mem⟩) y *
          (by classical exact if hy : y ∈ closure unitDisk then (v ^ 2) (⟨y, hy⟩, q.2) else 0)
        at hint_nn
      linarith
    have hp := congrArg (fun f : C(closure unitDisk × frontier unitDisk, ℝ) ↦ f p) hv
    rw [ContinuousMap.add_apply, unitDiskProdU0_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      h_sum2, polyBornBilinearOpUnsigned_apply_of_mem _ _ _ h2_mem,
      bornBilinearOpUnsigned_apply, one_pow, one_mul] at hp
    let fv : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      by classical exact if hy : y ∈ closure unitDisk then (v ^ 2) (⟨y, hy⟩, p.2) else 0
    have hint_ge : (1 / 1000000 : ℝ) * Real.pi ≤
        ∫ y in unitDisk, constKernel p.1.1 y * (β2 ⟨2, h2_mem⟩) y * fv y := by
      rw [← integral_constKernel_betaSmall_mul_one]
      refine integral_mono_ae integrable_constKernel_betaSmall_mul_one
        (integrable_constKernel_betaSmall_mul_sq p.1.1 v p.2) ?_
      filter_upwards [ae_restrict_mem unitDisk_isSmoothBoundedDomain.isOpen.measurableSet,
        ae_unitDiskBetaSmall_eq] with y hyΩ hyβ
      have hycl : y ∈ closure unitDisk := subset_closure hyΩ
      have hsq : (1 : ℝ) ≤ (v (⟨y, hycl⟩, p.2)) ^ 2 :=
        one_le_pow₀ (hv_ge_one (⟨y, hycl⟩, p.2))
      change constKernel 0 y * unitDiskBetaSmall y * 1 ≤
        constKernel p.1.1 y * unitDiskBetaSmall y * fv y
      simp only [fv, hycl, ↓reduceDIte, constKernel_apply, one_mul, ContinuousMap.pow_apply, hyβ]
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    linarith
  have hrep_ne : u_rep ≠ unitDiskProdU0 + ∑ l ∈ Finset.Icc 2 2, polyBornBilinearOpUnsigned
      unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous 2 l (u_rep ^ l) β2 := by
    intro heq; have hge := hunsigned_ge u_rep heq p₀; linarith [Real.pi_pos]
  let a : ℝ := (1 / 1000000 : ℝ) * Real.pi
  have ha_pos : 0 < a := mul_pos (by norm_num) Real.pi_pos
  have ha_lt : 4 * a < 1 := by dsimp [a]; nlinarith [Real.pi_lt_four]
  let s : ℝ := (1 - Real.sqrt (1 - 4 * a)) / (2 * a)
  have hs_eq : s = 1 + a * s ^ 2 := by
    have hsq : Real.sqrt (1 - 4 * a) ^ 2 = 1 - 4 * a := Real.sq_sqrt (by linarith)
    have hs2 : 2 * a * s = 1 - Real.sqrt (1 - 4 * a) := by
      dsimp [s]; field_simp [ha_pos.ne']
    have h4a : 4 * a * (a * s ^ 2 - s + 1) = 0 := by
      have : 1 - 2 * a * s = Real.sqrt (1 - 4 * a) := by linarith
      calc 4 * a * (a * s ^ 2 - s + 1) = (1 - 2 * a * s) ^ 2 - (1 - 4 * a) := by ring
        _ = Real.sqrt (1 - 4 * a) ^ 2 - (1 - 4 * a) := by rw [this]
        _ = 0 := sub_eq_zero.mpr hsq
    linarith [(mul_eq_zero.mp h4a).resolve_left (by positivity)]
  let u_unsigned : C(closure unitDisk × frontier unitDisk, ℝ) := ContinuousMap.const _ s
  have hu_unsigned_eq : u_unsigned = unitDiskProdU0 + ∑ l ∈ Finset.Icc 2 2,
      polyBornBilinearOpUnsigned unitDisk_isSmoothBoundedDomain 1 constKernel_isL1Continuous
        2 l (u_unsigned ^ l) β2 := by
    ext p
    rw [ContinuousMap.add_apply, unitDiskProdU0_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      h_sum2]
    have hpow2 : u_unsigned ^ 2 = ContinuousMap.const _ (s ^ 2) := by ext q; simp [u_unsigned]
    rw [hpow2, hb_unsigned_const]
    exact hs_eq
  refine ⟨hβ2_fwd, h1_ne, hrep_ne, ⟨u_unsigned, hu_unsigned_eq⟩, fun v hv ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hge := hunsigned_ge v hv p₀
    have hev := congrArg (fun f : C(closure unitDisk × frontier unitDisk, ℝ) ↦ f p₀) heq
    rw [ContinuousMap.add_apply, unitDiskProdU0_apply] at hev
    linarith [hb_signed_nonpos v p₀, Real.pi_pos]
  · intro heq
    have hge := hunsigned_ge v hv p₀
    have hev := congrArg (fun f : C(closure unitDisk × frontier unitDisk, ℝ) ↦ f p₀) heq
    linarith [Real.pi_pos]

end ErrataDisproofs

end Papers.arxiv_2410_04998
