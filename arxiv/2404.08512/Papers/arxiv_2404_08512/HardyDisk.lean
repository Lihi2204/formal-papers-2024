module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Scaled Hardy-Hilbert Spaces and Bounded Holomorphic Spaces on Disks

This module develops the spaces `HInftyDisk R` (bounded holomorphic functions on the open disk
`Metric.ball (0 : ℂ) R`) and `HardyDisk ρ` (the scaled Hardy-Hilbert space on
`Metric.ball (0 : ℂ) ρ`), together with Taylor coefficients, Parseval's identity, the standard
orthonormal monomial basis, orthogonal Taylor projections, and compact embeddings between concentric
disks.

## Main declarations

- `Papers.arxiv_2404_08512.HInftyDisk`: bounded holomorphic functions on `Metric.ball (0 : ℂ) R`.
- `Papers.arxiv_2404_08512.taylorCoeffHInfty`: Taylor coefficients of a bounded holomorphic
  function
  at the origin, with Cauchy coefficient bound and radial Parseval inequality.
- `Papers.arxiv_2404_08512.HardyDisk`: the scaled Hardy-Hilbert space on `Metric.ball (0 : ℂ) ρ`,
  isometrically modeled on `TauCeti.HardySpace`.
- `Papers.arxiv_2404_08512.taylorCoeff`: Taylor coefficients of a `HardyDisk ρ` element, matching
  `iteratedDeriv n f 0 / n!`.
- `Papers.arxiv_2404_08512.norm_sq_eq_tsum_taylorCoeff` and
  `Papers.arxiv_2404_08512.norm_sq_eq_iSup_circleAverage`: Parseval and radial-mean norm formulas.
- `Papers.arxiv_2404_08512.hardyDiskBasis`: standard orthonormal basis `(z / ρ) ^ n`.
- `Papers.arxiv_2404_08512.taylorProj`: finite-rank self-adjoint Taylor projection `P_N`.
- `Papers.arxiv_2404_08512.embH2ToHInfty`,
  `Papers.arxiv_2404_08512.norm_embH2ToHInfty_sub_taylorProj_le`,
  `Papers.arxiv_2404_08512.isCompactOperator_embH2ToHInfty`:
  compact embedding `H^2(D_ρ) → H^∞(D_r)`.
- `Papers.arxiv_2404_08512.embHInftyToH2`,
  `Papers.arxiv_2404_08512.norm_embHInftyToH2_sub_taylorProj_le`,
  `Papers.arxiv_2404_08512.isCompactOperator_embHInftyToH2`:
  compact embedding `H^∞(D_R) → H^2(D_ρ)`.

## Source correspondence

- `\label{sec:2.1}` (Hardy-Hilbert space and Taylor projections): `HardyDisk`, `taylorCoeff`,
  `hardyDiskBasis`, `taylorProj`.
- `\label{lem:1}`: `embH2ToHInfty`, `norm_embH2ToHInfty_le`,
  `norm_embH2ToHInfty_sub_taylorProj_le`, `isCompactOperator_embH2ToHInfty`.
- `\label{lem:2}`: `embHInftyToH2`, `norm_embHInftyToH2_le`,
  `norm_embHInftyToH2_sub_taylorProj_le`, `isCompactOperator_embHInftyToH2`.

## Formalization Notes

- In Section 2.1 of `arXiv:2404.08512` (immediately following Equation `(6)`),
  the displayed Parseval formula writes `∑ |f_n|^2 R^{-2n}` in place of the true positive exponent
  `∑ |f_n|^2 R^{2n}` (the positive exponent is used in the proofs of `\label{lem:1}` and
  `\label{lem:2}`). Here `norm_sq_eq_tsum_taylorCoeff` states the true identity with `ρ ^ (2 * n)`.
- In the proof of `\label{lem:2}`, the displayed lower index of the tail sum reads `n = R` instead
  of `n = N`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2404_08512

/-! ### Bounded holomorphic functions on open disks -/

/-- The space `H^∞(D_R)` of bounded holomorphic complex-valued functions on the open disk
`Metric.ball (0 : ℂ) R`. -/
abbrev HInftyDisk (R : ℝ) :=
  TauCeti.boundedHolomorphicFunctions ℂ (TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) R)
    Metric.isOpen_ball)

/-- The canonical zero-extended representative of an element of `HInftyDisk R`. -/
def hInftyExtend {R : ℝ} (f : HInftyDisk R) : ℂ → ℂ :=
  TauCeti.BoundedHolomorphicFunctions.extend f

/-- Construct an element of `HInftyDisk R` from an ambient holomorphic function bounded by `C` on
`Metric.ball (0 : ℂ) R`. -/
def hInftyOf (R : ℝ) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (C : ℝ)
    (hC : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖g z‖ ≤ C) : HInftyDisk R :=
  TauCeti.BoundedHolomorphicFunctions.of ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ g hg C hC

theorem hInftyExtend_apply_of_mem {R : ℝ} (f : HInftyDisk R) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    hInftyExtend f z = (f : TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) R)
      Metric.isOpen_ball →ᵇ ℂ) ⟨z, hz⟩ :=
  TauCeti.BoundedHolomorphicFunctions.extend_apply f ⟨z, hz⟩

theorem hInftyExtend_apply_of_notMem {R : ℝ} (f : HInftyDisk R) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) R) :
    hInftyExtend f z = 0 :=
  TauCeti.BoundedHolomorphicFunctions.extend_apply_of_notMem f hz

@[simp]
theorem hInftyExtend_of {R : ℝ} (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (C : ℝ)
    (hC : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖g z‖ ≤ C) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    hInftyExtend (hInftyOf R g hg C hC) z = g z := by
  rw [hInftyExtend_apply_of_mem _ hz]
  exact TauCeti.BoundedHolomorphicFunctions.of_apply g hg C hC ⟨z, hz⟩

theorem hInftyExtend_differentiableOn {R : ℝ} (f : HInftyDisk R) :
    DifferentiableOn ℂ (hInftyExtend f) (Metric.ball 0 R) :=
  TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f

theorem hInftyExtend_analyticOnNhd {R : ℝ} (f : HInftyDisk R) :
    AnalyticOnNhd ℂ (hInftyExtend f) (Metric.ball 0 R) :=
  (hInftyExtend_differentiableOn f).analyticOnNhd Metric.isOpen_ball

theorem norm_hInftyExtend_le {R : ℝ} (f : HInftyDisk R) (z : ℂ) :
    ‖hInftyExtend f z‖ ≤ ‖f‖ :=
  TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f z

theorem hInftyExtend_zero {R : ℝ} (z : ℂ) : hInftyExtend (0 : HInftyDisk R) z = 0 := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · rw [hInftyExtend_apply_of_mem _ hz]
    rfl
  · exact hInftyExtend_apply_of_notMem _ hz

theorem hInftyExtend_add {R : ℝ} (f g : HInftyDisk R) (z : ℂ) :
    hInftyExtend (f + g) z = hInftyExtend f z + hInftyExtend g z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · simp only [hInftyExtend_apply_of_mem _ hz]
    rfl
  · simp [hInftyExtend_apply_of_notMem _ hz]

theorem hInftyExtend_sub {R : ℝ} (f g : HInftyDisk R) (z : ℂ) :
    hInftyExtend (f - g) z = hInftyExtend f z - hInftyExtend g z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · simp only [hInftyExtend_apply_of_mem _ hz]
    rfl
  · simp [hInftyExtend_apply_of_notMem _ hz]

theorem hInftyExtend_smul {R : ℝ} (c : ℂ) (f : HInftyDisk R) (z : ℂ) :
    hInftyExtend (c • f) z = c * hInftyExtend f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · simp only [hInftyExtend_apply_of_mem _ hz]
    rfl
  · simp [hInftyExtend_apply_of_notMem _ hz]

/-- Two elements of `HInftyDisk R` are equal if their zero extensions agree on `Metric.ball 0 R`. -/
theorem hInftyDisk_ext {R : ℝ} {f g : HInftyDisk R}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) R, hInftyExtend f z = hInftyExtend g z) : f = g := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro z
  rw [← hInftyExtend_apply_of_mem f z.2, ← hInftyExtend_apply_of_mem g z.2]
  exact h z.1 z.2

/-- Norm upper bound for `HInftyDisk R` from a uniform pointwise bound on
`Metric.ball (0 : ℂ) R`. -/
theorem norm_hInftyDisk_le {R : ℝ} (f : HInftyDisk R) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖hInftyExtend f z‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← Submodule.norm_coe f, BoundedContinuousFunction.norm_le hC]
  intro z
  rw [← hInftyExtend_apply_of_mem f z.2]
  exact hf z.1 z.2

/-- The `n`-th Taylor coefficient at the origin of a bounded holomorphic function on
`Metric.ball (0 : ℂ) R`. -/
def taylorCoeffHInfty (R : ℝ) (f : HInftyDisk R) (n : ℕ) : ℂ :=
  iteratedDeriv n (hInftyExtend f) 0 / (n.factorial : ℂ)

private theorem hasFPowerSeriesOnBall_hInftyExtend {R s : ℝ} (f : HInftyDisk R)
    (hs0 : 0 < s) (hsR : s < R) :
    HasFPowerSeriesOnBall (hInftyExtend f)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffHInfty R f)) 0
      (ENNReal.ofReal s) := by
  let snn : NNReal := ⟨s, hs0.le⟩
  have hsub : Metric.closedBall (0 : ℂ) (snn : ℝ) ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hsR
  have hdiff : DifferentiableOn ℂ (hInftyExtend f) (Metric.closedBall (0 : ℂ) snn) :=
    (hInftyExtend_differentiableOn f).mono hsub
  have hcauchy : HasFPowerSeriesOnBall (hInftyExtend f)
      (cauchyPowerSeries (hInftyExtend f) 0 snn) 0 snn :=
    hdiff.hasFPowerSeriesOnBall (by exact_mod_cast hs0)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (hs0.trans hsR)
  have han : AnalyticAt ℂ (hInftyExtend f) 0 := hInftyExtend_analyticOnNhd f 0 h0
  have heq : cauchyPowerSeries (hInftyExtend f) 0 snn =
      FormalMultilinearSeries.ofScalars ℂ (taylorCoeffHInfty R f) :=
    hcauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries han.hasFPowerSeriesAt
  rw [heq] at hcauchy
  have hsnn : ENNReal.ofReal s = (snn : ENNReal) := ENNReal.ofReal_eq_coe_nnreal hs0.le
  rwa [hsnn]

/-- Taylor series convergence for `f : HInftyDisk R` at every point of `Metric.ball (0 : ℂ) R`. -/
theorem hasSum_taylorCoeffHInfty_mul_pow {R : ℝ} (f : HInftyDisk R) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ taylorCoeffHInfty R f n * z ^ n) (hInftyExtend f z) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  let s : ℝ := (‖z‖ + R) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith [norm_nonneg z]
  have hzs : ‖z‖ < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hps := hasFPowerSeriesOnBall_hInftyExtend f hs0 hsR
  have hzmem : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal s) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr hzs
  have hsum := hps.hasSum (y := z) (by simpa using hzmem)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hsum

/-- Absolute summability of the Taylor series of `f : HInftyDisk R` at every radius `0 ≤ s < R`. -/
theorem summable_norm_taylorCoeffHInfty_mul_pow {R s : ℝ} (f : HInftyDisk R)
    (hs0 : 0 ≤ s) (hsR : s < R) :
    Summable fun n : ℕ ↦ ‖taylorCoeffHInfty R f n‖ * s ^ n := by
  let s' : ℝ := (s + R) / 2
  have hs'0 : 0 < s' := by dsimp [s']; linarith
  have hss' : s < s' := by dsimp [s']; linarith
  have hs'R : s' < R := by dsimp [s']; linarith
  have hps := hasFPowerSeriesOnBall_hInftyExtend f hs'0 hs'R
  let snn : NNReal := ⟨s, hs0⟩
  have hsnn : ENNReal.ofReal s = (snn : ENNReal) := ENNReal.ofReal_eq_coe_nnreal hs0
  have hrad : (snn : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffHInfty R f)).radius := by
    rw [← hsnn]
    exact ((ENNReal.ofReal_lt_ofReal_iff hs'0).mpr hss').trans_le hps.r_le
  have hsum := FormalMultilinearSeries.summable_norm_mul_pow _ hrad
  have hsnn_coe : (snn : ℝ) = s := rfl
  simpa [hsnn_coe, FormalMultilinearSeries.ofScalars_norm] using hsum

/-- Radial Parseval inequality on circles of radius `0 ≤ s < R` for `f : HInftyDisk R`. -/
theorem tsum_norm_sq_taylorCoeffHInfty_mul_pow_le {R s : ℝ} (f : HInftyDisk R)
    (hs0 : 0 ≤ s) (hsR : s < R) :
    ∑' n : ℕ, ‖taylorCoeffHInfty R f n‖ ^ 2 * s ^ (2 * n) ≤ ‖f‖ ^ 2 := by
  let g : ℕ → C(UnitAddCircle, ℂ) :=
    fun n ↦ (taylorCoeffHInfty R f n * (s : ℂ) ^ n) • fourier (T := 1) (n : ℤ)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (summable_norm_taylorCoeffHInfty_mul_pow f hs0 hsR) fun n ↦ ?_
    rw [norm_smul, fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs0]
  have hcont : Continuous fun t : UnitAddCircle ↦ hInftyExtend f (s * AddCircle.toCircle t) := by
    have hmap : Continuous fun t : UnitAddCircle ↦ (s : ℂ) * AddCircle.toCircle t := by fun_prop
    refine (hInftyExtend_differentiableOn f).continuousOn.comp_continuous hmap fun t ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs0, Circle.norm_coe, mul_one]
    exact hsR
  let F : C(UnitAddCircle, ℂ) := ⟨fun t ↦ hInftyExtend f (s * AddCircle.toCircle t), hcont⟩
  have hF_eq : F = ∑' n, g n := by
    ext t
    rw [← ContinuousMap.tsum_apply hg_sum t]
    have hzt : (s : ℂ) * AddCircle.toCircle t ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs0, Circle.norm_coe, mul_one]
      exact hsR
    refine (hasSum_taylorCoeffHInfty_mul_pow f hzt).tsum_eq.symm.trans ?_
    congr 1
    funext n
    simp only [g, ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow, mul_pow]
    ring
  let FLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F
  have hFLp_eq : FLp = ∑' n : ℕ, (taylorCoeffHInfty R f n * (s : ℂ) ^ n) •
      fourierBasis (T := 1) (n : ℤ) := by
    change ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = _
    rw [hF_eq, ContinuousLinearMap.map_tsum _ hg_sum]
    congr 1
    funext n
    simp [g, coe_fourierBasis]
  have hsum_lp : Summable fun n : ℕ ↦ (taylorCoeffHInfty R f n * (s : ℂ) ^ n) •
      fourierBasis (T := 1) (n : ℤ) := by
    refine Summable.of_norm_bounded (summable_norm_taylorCoeffHInfty_mul_pow f hs0 hsR) fun n ↦ ?_
    rw [norm_smul, (fourierBasis (T := 1)).orthonormal.1 _, mul_one, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hFLp_mem : FLp ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro k hk
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, hFLp_eq, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hsum_lp]
    have hzero : ∀ n : ℕ, innerSL ℂ (fourierBasis (T := 1) k)
        ((taylorCoeffHInfty R f n * (s : ℂ) ^ n) • fourierBasis (T := 1) (n : ℤ)) = 0 := fun n ↦ by
      have hne : k ≠ (n : ℤ) := by omega
      rw [innerSL_apply_apply, inner_smul_right,
        (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal k (n : ℤ)).trans
          (ite_eq_right hne), mul_zero]
    rw [tsum_congr hzero, tsum_zero]
  let x : TauCeti.HardySpace := ⟨FLp, hFLp_mem⟩
  have hx_repr (n : ℕ) : TauCeti.hardyBasis.repr x n = taylorCoeffHInfty R f n * (s : ℂ) ^ n := by
    rw [TauCeti.hardyBasis_repr, ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
    change ⟪fourierBasis (T := 1) (n : ℤ), FLp⟫_ℂ = _
    rw [hFLp_eq, ← innerSL_apply_apply ℂ, ContinuousLinearMap.map_tsum _ hsum_lp,
      tsum_eq_single n fun m hm ↦ ?_]
    · rw [innerSL_apply_apply, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one ((fourierBasis (T := 1)).orthonormal.1 _), mul_one]
    · have hne : (n : ℤ) ≠ (m : ℤ) := by omega
      rw [innerSL_apply_apply, inner_smul_right,
        (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal (n : ℤ) (m : ℤ)).trans
          (ite_eq_right hne), mul_zero]
  have hparseval : ∑' n : ℕ, ‖taylorCoeffHInfty R f n‖ ^ 2 * s ^ (2 * n) = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr x)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
    rw [h]
    congr 1
    funext n
    rw [Real.rpow_two, hx_repr n, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs0, mul_pow, ← pow_mul, mul_comm n 2]
  rw [hparseval]
  have hx_norm : ‖x‖ ^ 2 = ∫ t : UnitAddCircle, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    change ‖FLp‖ ^ 2 = _
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle F).fun_comp
        (fun z : ℂ ↦ ‖z‖ ^ 2))
  rw [hx_norm]
  calc
    ∫ t : UnitAddCircle, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle
      ≤ ∫ _ : UnitAddCircle, ‖f‖ ^ 2 ∂AddCircle.haarAddCircle := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          (integrable_const _) (ae_of_all _ fun t ↦ ?_)
        have hle := norm_hInftyExtend_le f (s * AddCircle.toCircle t)
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖f‖ ^ 2 := by simp

/-- Boundary Parseval summability and bound at radius `R` for `f : HInftyDisk R`. -/
theorem summable_norm_sq_taylorCoeffHInfty_mul_pow {R : ℝ} (hR : 0 ≤ R) (f : HInftyDisk R) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n)) ∧
      ∑' n : ℕ, ‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n) ≤ ‖f‖ ^ 2 := by
  have hpart (N : ℕ) :
      ∑ n ∈ Finset.range N, ‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n) ≤ ‖f‖ ^ 2 := by
    rcases eq_or_lt_of_le hR with rfl | hRpos
    · have h0 : ∀ n, taylorCoeffHInfty 0 f n = 0 := fun n ↦ by
        simp only [taylorCoeffHInfty]
        have hzero : hInftyExtend f = 0 := by
          funext z
          exact hInftyExtend_apply_of_notMem f (by simp)
        rw [hzero]
        simp
      simp [h0]
    · have htend : Tendsto
          (fun s : ℝ ↦ ∑ n ∈ Finset.range N, ‖taylorCoeffHInfty R f n‖ ^ 2 * s ^ (2 * n))
          (𝓝[<] R)
          (𝓝 (∑ n ∈ Finset.range N, ‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n))) := by
        have hc : Continuous
            fun s : ℝ ↦ ∑ n ∈ Finset.range N, ‖taylorCoeffHInfty R f n‖ ^ 2 * s ^ (2 * n) := by
          fun_prop
        exact (hc.tendsto R).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hRpos] with s hs
      have hs_nonneg : 0 ≤ s := hs.1.le
      have hsumm : Summable fun n : ℕ ↦ ‖taylorCoeffHInfty R f n‖ ^ 2 * s ^ (2 * n) := by
        have h1 := summable_norm_taylorCoeffHInfty_mul_pow f hs_nonneg hs.2
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (h1.mul_left (∑' k : ℕ, ‖taylorCoeffHInfty R f k‖ * s ^ k))
        have hle : ‖taylorCoeffHInfty R f n‖ * s ^ n ≤
            ∑' k : ℕ, ‖taylorCoeffHInfty R f k‖ * s ^ k :=
          h1.le_tsum n fun _ _ ↦ by positivity
        have hpow : s ^ (2 * n) = s ^ n * s ^ n := by rw [two_mul, pow_add]
        have hmul : ‖taylorCoeffHInfty R f n‖ ^ 2 * s ^ (2 * n) =
            (‖taylorCoeffHInfty R f n‖ * s ^ n) * (‖taylorCoeffHInfty R f n‖ * s ^ n) := by
          rw [hpow, sq]; ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      exact (hsumm.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans
        (tsum_norm_sq_taylorCoeffHInfty_mul_pow_le f hs_nonneg hs.2)
  refine ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hpart⟩

/-- **Cauchy coefficient inequality** for `f : HInftyDisk R`:
`‖taylorCoeffHInfty R f n‖ * R ^ n ≤ ‖f‖`. -/
theorem norm_taylorCoeffHInfty_mul_pow_le {R : ℝ} (hR : 0 ≤ R) (f : HInftyDisk R) (n : ℕ) :
    ‖taylorCoeffHInfty R f n‖ * R ^ n ≤ ‖f‖ := by
  obtain ⟨hsumm, hle⟩ := summable_norm_sq_taylorCoeffHInfty_mul_pow hR f
  have hsingle : ‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n) ≤ ‖f‖ ^ 2 :=
    (hsumm.le_tsum n (fun _ _ ↦ by positivity)).trans hle
  have hsq : (‖taylorCoeffHInfty R f n‖ * R ^ n) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2]
    exact hsingle
  nlinarith [norm_nonneg (taylorCoeffHInfty R f n), pow_nonneg hR n, norm_nonneg f]

/-- Additivity of `taylorCoeffHInfty`. -/
theorem taylorCoeffHInfty_add {R : ℝ} (hR : 0 < R) (f g : HInftyDisk R) (n : ℕ) :
    taylorCoeffHInfty R (f + g) n = taylorCoeffHInfty R f n + taylorCoeffHInfty R g n := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hf := (hInftyExtend_analyticOnNhd f 0 h0).contDiffAt (n := (n : WithTop ℕ∞))
  have hg := (hInftyExtend_analyticOnNhd g 0 h0).contDiffAt (n := (n : WithTop ℕ∞))
  have hfun : hInftyExtend (f + g) = hInftyExtend f + hInftyExtend g :=
    funext (hInftyExtend_add f g)
  simp only [taylorCoeffHInfty, hfun, iteratedDeriv_add hf hg, add_div]

/-- Homogeneity of `taylorCoeffHInfty`. -/
theorem taylorCoeffHInfty_smul {R : ℝ} (c : ℂ) (f : HInftyDisk R) (n : ℕ) :
    taylorCoeffHInfty R (c • f) n = c * taylorCoeffHInfty R f n := by
  have hfun : hInftyExtend (c • f) = fun z ↦ c * hInftyExtend f z :=
    funext (hInftyExtend_smul c f)
  rw [taylorCoeffHInfty, hfun, iteratedDeriv_const_mul_field, mul_div_assoc]
  rfl

/-! ### Scaled Hardy-Hilbert spaces `HardyDisk ρ` -/

/-- The scaled Hardy-Hilbert space `H^2(D_ρ)` on the open disk of radius `ρ`, modeled isometrically
on `TauCeti.HardySpace` via radial rescaling `z ↦ z / ρ`. -/
@[ext]
structure HardyDisk (ρ : ℝ) where
  /-- The underlying unit-disk Hardy function obtained by rescaling `z ↦ ρ * z`. -/
  toUnit : TauCeti.HardySpace

namespace HardyDisk

variable {ρ : ℝ}

/-- Pointwise evaluation of a `HardyDisk ρ` element on `Metric.ball (0 : ℂ) ρ`, extended by `0`
outside the disk. -/
def eval (f : HardyDisk ρ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) ρ then f.toUnit.diskFunction (z / (ρ : ℂ)) else 0

/-- Coercion of `HardyDisk ρ` to functions `ℂ → ℂ` via `HardyDisk.eval`. -/
instance : CoeFun (HardyDisk ρ) (fun _ ↦ ℂ → ℂ) where
  coe := HardyDisk.eval

theorem apply_of_mem (f : HardyDisk ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    f z = f.toUnit.diskFunction (z / (ρ : ℂ)) := by
  unfold eval
  simp [hz]

theorem apply_of_notMem (f : HardyDisk ρ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) ρ) :
    f z = 0 := by
  unfold eval
  simp [hz]

/-- Normed group structure on `HardyDisk ρ` inherited isometrically from `TauCeti.HardySpace`. -/
instance : NormedAddCommGroup (HardyDisk ρ) where
  add f g := ⟨f.toUnit + g.toUnit⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toUnit⟩
  sub f g := ⟨f.toUnit - g.toUnit⟩
  nsmul n f := ⟨n • f.toUnit⟩
  zsmul n f := ⟨n • f.toUnit⟩
  norm f := ‖f.toUnit‖
  dist f g := dist f.toUnit g.toUnit
  edist f g := edist f.toUnit g.toUnit
  add_assoc a b c := HardyDisk.ext (add_assoc a.toUnit b.toUnit c.toUnit)
  zero_add a := HardyDisk.ext (zero_add a.toUnit)
  add_zero a := HardyDisk.ext (add_zero a.toUnit)
  nsmul_zero a := HardyDisk.ext (zero_nsmul a.toUnit)
  nsmul_succ n a := HardyDisk.ext (succ_nsmul a.toUnit n)
  zsmul_zero' a := HardyDisk.ext (zero_zsmul a.toUnit)
  zsmul_succ' n a := HardyDisk.ext (by
    change ((n.succ : ℤ) • a.toUnit) = (n : ℤ) • a.toUnit + a.toUnit
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := HardyDisk.ext (by
    change Int.negSucc n • a.toUnit = -(((n + 1 : ℕ) : ℤ) • a.toUnit)
    rw [negSucc_zsmul, natCast_zsmul])
  sub_eq_add_neg a b := HardyDisk.ext (sub_eq_add_neg a.toUnit b.toUnit)
  neg_add_cancel a := HardyDisk.ext (neg_add_cancel a.toUnit)
  add_comm a b := HardyDisk.ext (add_comm a.toUnit b.toUnit)
  dist_self a := dist_self a.toUnit
  dist_comm a b := dist_comm a.toUnit b.toUnit
  dist_triangle a b c := dist_triangle a.toUnit b.toUnit c.toUnit
  eq_of_dist_eq_zero h := HardyDisk.ext (eq_of_dist_eq_zero h)
  dist_eq a b := by
    change dist a.toUnit b.toUnit = ‖-a.toUnit + b.toUnit‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  edist_dist a b := edist_dist a.toUnit b.toUnit

/-- Inner product space structure on `HardyDisk ρ` inherited isometrically from
`TauCeti.HardySpace`. -/
instance : InnerProductSpace ℂ (HardyDisk ρ) where
  smul c f := ⟨c • f.toUnit⟩
  one_smul f := HardyDisk.ext (one_smul ℂ f.toUnit)
  mul_smul c d f := HardyDisk.ext (mul_smul c d f.toUnit)
  smul_zero c := HardyDisk.ext (smul_zero c)
  smul_add c f g := HardyDisk.ext (smul_add c f.toUnit g.toUnit)
  add_smul c d f := HardyDisk.ext (add_smul c d f.toUnit)
  zero_smul f := HardyDisk.ext (zero_smul ℂ f.toUnit)
  norm_smul_le c f := norm_smul_le c f.toUnit
  inner f g := ⟪f.toUnit, g.toUnit⟫_ℂ
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner f.toUnit
  conj_inner_symm f g := inner_conj_symm f.toUnit g.toUnit
  add_left f g h := inner_add_left f.toUnit g.toUnit h.toUnit
  smul_left f g c := inner_smul_left f.toUnit g.toUnit c

@[simp]
theorem toUnit_zero : (0 : HardyDisk ρ).toUnit = 0 := rfl

@[simp]
theorem toUnit_add (f g : HardyDisk ρ) : (f + g).toUnit = f.toUnit + g.toUnit := rfl

@[simp]
theorem toUnit_neg (f : HardyDisk ρ) : (-f).toUnit = -f.toUnit := rfl

@[simp]
theorem toUnit_sub (f g : HardyDisk ρ) : (f - g).toUnit = f.toUnit - g.toUnit := rfl

@[simp]
theorem toUnit_smul (c : ℂ) (f : HardyDisk ρ) : (c • f).toUnit = c • f.toUnit := rfl

@[simp]
theorem norm_eq_toUnit (f : HardyDisk ρ) : ‖f‖ = ‖f.toUnit‖ := rfl

@[simp]
theorem inner_eq_toUnit (f g : HardyDisk ρ) : ⟪f, g⟫_ℂ = ⟪f.toUnit, g.toUnit⟫_ℂ := rfl

/-- The canonical isometric isomorphism `HardyDisk ρ ≃ₗᵢ[ℂ] TauCeti.HardySpace`. -/
@[expose] def toUnitLI (ρ : ℝ) : HardyDisk ρ ≃ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun := HardyDisk.toUnit
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `HardyDisk ρ` is a complete Hilbert space. -/
instance : CompleteSpace (HardyDisk ρ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_m := Metric.cauchySeq_iff.mp hu
  have hu' : CauchySeq fun n ↦ (u n).toUnit := Metric.cauchySeq_iff.mpr hu_m
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
  have hx_m := Metric.tendsto_atTop.mp hx
  exact ⟨⟨x⟩, Metric.tendsto_atTop.mpr hx_m⟩

/-- Two elements of `HardyDisk ρ` (`0 < ρ`) agree if their evaluations agree on
`Metric.ball 0 ρ`. -/
theorem ext_on_ball (hρ : 0 < ρ) {f g : HardyDisk ρ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) ρ, f z = g z) : f = g := by
  apply HardyDisk.ext
  rw [← sub_eq_zero]
  refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff (f.toUnit - g.toUnit)).mp fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hz : (ρ : ℂ) * w ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
    nlinarith
  have hdiv : (ρ : ℂ) * w / (ρ : ℂ) = w :=
    mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hsub := h ((ρ : ℂ) * w) hz
  rw [apply_of_mem f hz, apply_of_mem g hz, hdiv] at hsub
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hw,
    ← neg_one_smul ℂ g.toUnit, TauCeti.HardySpace.diskFunction_smul]
  simp [hsub]

@[simp]
theorem zero_apply (z : ℂ) : (0 : HardyDisk ρ) z = 0 := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) ρ
  · rw [apply_of_mem _ hz, toUnit_zero, TauCeti.HardySpace.diskFunction_zero]
  · exact apply_of_notMem _ hz

theorem add_apply (f g : HardyDisk ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    (f + g) z = f z + g z := by
  have hρ : 0 < ρ := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    linarith [norm_nonneg z]
  have hw : ‖z / (ρ : ℂ)‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
    exact hz
  rw [apply_of_mem _ hz, apply_of_mem f hz, apply_of_mem g hz, toUnit_add,
    TauCeti.HardySpace.diskFunction_add _ _ hw]

theorem smul_apply (c : ℂ) (f : HardyDisk ρ) (z : ℂ) :
    (c • f) z = c * f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) ρ
  · rw [apply_of_mem _ hz, apply_of_mem f hz, toUnit_smul,
      TauCeti.HardySpace.diskFunction_smul]
  · simp [apply_of_notMem _ hz]

theorem sub_apply (f g : HardyDisk ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, add_apply _ _ hz, ← neg_one_smul ℂ g, smul_apply]
  ring

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → HardyDisk ρ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply _ _ hz, ih, Finset.sum_insert ha]

/-- Analyticity of a `HardyDisk ρ` function on `Metric.ball (0 : ℂ) ρ`. -/
theorem analyticOnNhd (hρ : 0 < ρ) (f : HardyDisk ρ) :
    AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
  have hcomp : AnalyticOnNhd ℂ (fun z : ℂ ↦ f.toUnit.diskFunction (z / (ρ : ℂ)))
      (Metric.ball 0 ρ) := by
    intro z hz
    have hw : z / (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
      exact hz
    have hd : AnalyticAt ℂ (fun w : ℂ ↦ w / (ρ : ℂ)) z :=
      analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr hρ.ne')
    exact AnalyticAt.comp (f.toUnit.analyticOnNhd_diskFunction _ hw) hd
  exact hcomp.congr Metric.isOpen_ball fun z hz ↦ (apply_of_mem f hz).symm

/-- Holomorphy of a `HardyDisk ρ` function on `Metric.ball (0 : ℂ) ρ`. -/
theorem differentiableOn (hρ : 0 < ρ) (f : HardyDisk ρ) :
    DifferentiableOn ℂ f (Metric.ball 0 ρ) :=
  (f.analyticOnNhd hρ).differentiableOn

/-- Continuity of a `HardyDisk ρ` function on `Metric.ball (0 : ℂ) ρ`. -/
theorem continuousOn (hρ : 0 < ρ) (f : HardyDisk ρ) :
    ContinuousOn f (Metric.ball 0 ρ) :=
  (f.differentiableOn hρ).continuousOn

/-- Pointwise evaluation bound on `Metric.ball (0 : ℂ) ρ`:
`‖f z‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2)) * ‖f‖`. -/
theorem norm_apply_le (hρ : 0 < ρ) (f : HardyDisk ρ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    ‖f z‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2)) * ‖f‖ := by
  rw [apply_of_mem f hz]
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hw : ‖z / (ρ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
    exact hz
  have hbase := f.toUnit.norm_diskFunction_le hw
  have hsqrt : Real.sqrt (1 - ‖z / (ρ : ℂ)‖ ^ 2) = Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) / ρ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_pow]
    have hsub : 1 - ‖z‖ ^ 2 / ρ ^ 2 = (ρ ^ 2 - ‖z‖ ^ 2) / ρ ^ 2 := by
      field_simp [hρ.ne']
    rw [hsub, Real.sqrt_div (by nlinarith [norm_nonneg z]), Real.sqrt_sq hρ.le]
  rw [hsqrt, div_div_eq_mul_div, mul_comm ‖f.toUnit‖ ρ, mul_div_right_comm] at hbase
  exact hbase

end HardyDisk

/-! ### Taylor coefficients, Parseval identity, and orthonormal basis -/

/-- The `n`-th Taylor coefficient of `f : HardyDisk ρ` at the origin. -/
def taylorCoeff (ρ : ℝ) (f : HardyDisk ρ) (n : ℕ) : ℂ :=
  fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n / (ρ : ℂ) ^ n

/-- Taylor series expansion of `f : HardyDisk ρ` on `Metric.ball (0 : ℂ) ρ`. -/
theorem hasSum_taylorCoeff_mul_pow {ρ : ℝ} (hρ : 0 < ρ) (f : HardyDisk ρ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    HasSum (fun n : ℕ ↦ taylorCoeff ρ f n * z ^ n) (f z) := by
  rw [f.apply_of_mem hz]
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hw : ‖z / (ρ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
    exact hz
  have hsum := f.toUnit.hasSum_diskFunction hw
  refine hsum.congr_fun fun n ↦ ?_
  rw [taylorCoeff, div_pow, div_mul_eq_mul_div, mul_div_assoc]

/-- The `n`-th Taylor coefficient of `f : HardyDisk ρ` equals `iteratedDeriv n f 0 / n!`. -/
theorem taylorCoeff_eq_iteratedDeriv {ρ : ℝ} (hρ : 0 < ρ) (f : HardyDisk ρ) (n : ℕ) :
    taylorCoeff ρ f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hps : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff ρ f)) 0 (ENNReal.ofReal ρ) := by
    let ρnn : NNReal := ⟨ρ, hρ.le⟩
    have hrad : (ρnn : ENNReal) ≤
        (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff ρ f)).radius := by
      refine FormalMultilinearSeries.le_radius_of_bound _ ‖f‖ fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, taylorCoeff, norm_div, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      change ‖fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) m‖ / ρ ^ m *
        ρ ^ m ≤ ‖f‖
      rw [div_mul_cancel₀ _ (pow_pos hρ m).ne']
      exact f.toUnit.norm_fourierCoeff_le m
    have hρnn : ENNReal.ofReal ρ = (ρnn : ENNReal) := ENNReal.ofReal_eq_coe_nnreal hρ.le
    rw [← hρnn] at hrad
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hρ, fun {y} hy ↦ ?_⟩
    have hy' : y ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hρ] at hy
      simpa [Metric.mem_ball, dist_zero_right] using hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      hasSum_taylorCoeff_mul_pow hρ f hy'
  have han : AnalyticAt ℂ f 0 := f.analyticOnNhd hρ 0 h0
  have heq := hps.hasFPowerSeriesAt.eq_formalMultilinearSeries han.hasFPowerSeriesAt
  have hval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) heq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hval

/-- **Parseval's identity** in `HardyDisk ρ`:
`‖f‖ ^ 2 = ∑' n, ‖taylorCoeff ρ f n‖ ^ 2 * ρ ^ (2 * n)`. -/
theorem norm_sq_eq_tsum_taylorCoeff {ρ : ℝ} (hρ : 0 < ρ) (f : HardyDisk ρ) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖taylorCoeff ρ f n‖ ^ 2 * ρ ^ (2 * n) := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr f.toUnit)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  rw [HardyDisk.norm_eq_toUnit, h]
  congr 1
  funext n
  rw [Real.rpow_two, TauCeti.hardyBasis_repr, taylorCoeff, norm_div, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_pow, ← pow_mul, mul_comm n 2,
    div_mul_cancel₀ _ (pow_pos hρ (2 * n)).ne']

/-- Counterexample to the negative-exponent Parseval formula `∑ |f_n|² R^{-2n}`: for any radius
`1 < R`, the basis element `e_1(z) = z / R` in `HardyDisk R` satisfies
`‖e_1‖ ^ 2 = 1 ≠ R ^ (-4) = ∑' n, ‖taylorCoeff R e_1 n‖ ^ 2 * (R ^ (2 * n))⁻¹`. -/
theorem parseval_neg_exponent_counterexample {R : ℝ} (hR : 1 < R) :
    ∃ f : HardyDisk R, ‖f‖ ^ 2 ≠ ∑' n : ℕ, ‖taylorCoeff R f n‖ ^ 2 * (R ^ (2 * n))⁻¹ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let f : HardyDisk R := ⟨TauCeti.hardyBasis 1⟩
  refine ⟨f, ?_⟩
  have hnorm : ‖f‖ ^ 2 = 1 := by
    rw [HardyDisk.norm_eq_toUnit, TauCeti.hardyBasis.orthonormal.1 1, one_pow]
  have hcoeff : ∀ n : ℕ, ‖taylorCoeff R f n‖ ^ 2 * (R ^ (2 * n))⁻¹ =
      if n = 1 then (R ^ 4)⁻¹ else 0 := fun n ↦ by
    have hfc : fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        if n = 1 then 1 else 0 := by
      rw [← TauCeti.hardyBasis_repr, HilbertBasis.repr_self, lp.single_apply]
      by_cases hn : n = 1
      · subst hn; simp
      · simp [hn]
    rw [taylorCoeff, hfc]
    by_cases hn : n = 1
    · subst hn
      simp only [↓reduceIte, norm_div, norm_one, pow_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR0, div_pow, one_pow, mul_one]
      field_simp [hR0.ne']
    · simp [hn]
  rw [hnorm, tsum_congr hcoeff, tsum_ite_eq]
  have hgt1 : 1 < R ^ 4 := one_lt_pow₀ hR (by norm_num)
  exact ne_of_gt (inv_lt_one_of_one_lt₀ hgt1)

/-- Circle average identity for `f : HardyDisk ρ` on concentric circles of radius `0 ≤ s < ρ`. -/
theorem circleAverage_norm_sq_eq_unit {ρ s : ℝ} (hs0 : 0 ≤ s) (hsρ : s < ρ)
    (f : HardyDisk ρ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s =
      Real.circleAverage (fun w ↦ ‖f.toUnit.diskFunction w‖ ^ 2) 0 (s / ρ) := by
  simp only [Real.circleAverage]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmem : circleMap (0 : ℂ) s θ ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hs0]
    exact hsρ
  rw [f.apply_of_mem hmem]
  congr 3
  simp only [circleMap, zero_add, Complex.ofReal_div]
  ring

/-- Convergence of squared circle averages of `f : HardyDisk ρ` to `‖f‖ ^ 2` as `s → ρ⁻`. -/
theorem tendsto_circleAverage_norm_sq {ρ : ℝ} (hρ : 0 < ρ) (f : HardyDisk ρ) :
    Tendsto (fun s : ℝ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s)
      (𝓝[<] ρ) (𝓝 (‖f‖ ^ 2)) := by
  have hdiv : Tendsto (fun s : ℝ ↦ s / ρ) (𝓝[<] ρ) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun s : ℝ ↦ s / ρ := by fun_prop
      simpa [div_self hρ.ne'] using (hc.tendsto ρ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (div_lt_one hρ).mpr hs
  have hlim := f.toUnit.tendsto_circleAverage_norm_sq_diskFunction.comp hdiv
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with s hs
  exact (circleAverage_norm_sq_eq_unit hs.1.le hs.2 f).symm

/-- Each interior squared circle average of `f : HardyDisk ρ` is bounded by `‖f‖ ^ 2`. -/
theorem circleAverage_norm_sq_le_norm_sq {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : 0 ≤ s) (hsρ : s < ρ)
    (f : HardyDisk ρ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s ≤ ‖f‖ ^ 2 := by
  rw [circleAverage_norm_sq_eq_unit hs0 hsρ]
  set r : ℝ := s / ρ
  have hr0 : 0 ≤ r := div_nonneg hs0 hρ.le
  have hr1 : r < 1 := (div_lt_one hρ).mpr hsρ
  have hmean := (AddCircle.integral_haarAddCircle_comp_toCircle
    (T := 1) (fun w ↦ ‖f.toUnit.diskFunction w‖ ^ 2) 0 r).symm
  simp only [add_zero] at hmean
  rw [hmean]
  let g : ℕ → C(UnitAddCircle, ℂ) :=
    fun n ↦ ((r : ℂ) ^ n * fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n) •
      fourier (T := 1) (n : ℤ)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖f.toUnit‖) fun n ↦ ?_
    rw [norm_smul, fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr0, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.toUnit.norm_fourierCoeff_le n) (by positivity)
  have hcont :
      Continuous fun t : UnitAddCircle ↦ f.toUnit.diskFunction (r * AddCircle.toCircle t) :=
    f.toUnit.analyticOnNhd_diskFunction.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0, Circle.norm_coe, mul_one]
      exact hr1
  let F : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ f.toUnit.diskFunction (r * AddCircle.toCircle t), hcont⟩
  have hF_eq : F = ∑' n, g n := by
    ext t
    rw [← ContinuousMap.tsum_apply hg_sum t]
    change f.toUnit.diskFunction (r * AddCircle.toCircle t) = _
    rw [TauCeti.HardySpace.diskFunction_def]
    congr 1
    funext n
    simp only [g, ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow, mul_pow]
    ring
  let FLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F
  have hFLp_eq : FLp = ∑' n : ℕ, ((r : ℂ) ^ n *
      fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n) •
      fourierBasis (T := 1) (n : ℤ) := by
    change ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = _
    rw [hF_eq, ContinuousLinearMap.map_tsum _ hg_sum]
    congr 1
    funext n
    simp [g, coe_fourierBasis]
  have hsum_lp : Summable fun n : ℕ ↦ ((r : ℂ) ^ n *
      fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n) •
      fourierBasis (T := 1) (n : ℤ) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖f.toUnit‖) fun n ↦ ?_
    rw [norm_smul, (fourierBasis (T := 1)).orthonormal.1 _, mul_one, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.toUnit.norm_fourierCoeff_le n) (by positivity)
  have hFLp_mem : FLp ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro k hk
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, hFLp_eq, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hsum_lp]
    have hzero : ∀ n : ℕ, innerSL ℂ (fourierBasis (T := 1) k)
        (((r : ℂ) ^ n * fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n) •
          fourierBasis (T := 1) (n : ℤ)) = 0 := fun n ↦ by
      have hne : k ≠ (n : ℤ) := by omega
      rw [innerSL_apply_apply, inner_smul_right,
        (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal k (n : ℤ)).trans
          (ite_eq_right hne), mul_zero]
    rw [tsum_congr hzero, tsum_zero]
  let x : TauCeti.HardySpace := ⟨FLp, hFLp_mem⟩
  have hx_repr (n : ℕ) : TauCeti.hardyBasis.repr x n =
      (r : ℂ) ^ n * fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n := by
    rw [TauCeti.hardyBasis_repr, ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
    change ⟪fourierBasis (T := 1) (n : ℤ), FLp⟫_ℂ = _
    rw [hFLp_eq, ← innerSL_apply_apply ℂ, ContinuousLinearMap.map_tsum _ hsum_lp,
      tsum_eq_single n fun m hm ↦ ?_]
    · rw [innerSL_apply_apply, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one ((fourierBasis (T := 1)).orthonormal.1 _), mul_one]
    · have hne : (n : ℤ) ≠ (m : ℤ) := by omega
      rw [innerSL_apply_apply, inner_smul_right,
        (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal (n : ℤ) (m : ℤ)).trans
          (ite_eq_right hne), mul_zero]
  have hint : ∫ t : UnitAddCircle, ‖f.toUnit.diskFunction (r * AddCircle.toCircle t)‖ ^ 2
      ∂AddCircle.haarAddCircle = ‖x‖ ^ 2 := by
    change ∫ t : UnitAddCircle, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle = ‖FLp‖ ^ 2
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle F).symm.fun_comp
        (fun z : ℂ ↦ ‖z‖ ^ 2))
  rw [hint]
  have hx_sq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr x)
  have hf_sq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr f.toUnit)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hx_sq hf_sq
  rw [hx_sq, HardyDisk.norm_eq_toUnit, hf_sq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num))
    (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr f.toUnit)).summable (by norm_num))
  rw [Real.rpow_two, Real.rpow_two, hx_repr n, TauCeti.hardyBasis_repr, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_pow]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (pow_le_one₀ hr0 hr1.le))

/-- Radial-supremum characterization of the `HardyDisk ρ` norm:
`‖f‖ ^ 2 = ⨆ s : Set.Ico 0 ρ, Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s`. -/
theorem norm_sq_eq_iSup_circleAverage {ρ : ℝ} (hρ : 0 < ρ) (f : HardyDisk ρ) :
    ‖f‖ ^ 2 = ⨆ s : Set.Ico (0 : ℝ) ρ, Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
  have : Nonempty (Set.Ico (0 : ℝ) ρ) := ⟨⟨0, Set.left_mem_Ico.mpr hρ⟩⟩
  have hbdd : BddAbove (Set.range fun s : Set.Ico (0 : ℝ) ρ ↦
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s) :=
    ⟨‖f‖ ^ 2, by
      rintro _ ⟨⟨s, hs0, hsρ⟩, rfl⟩
      exact circleAverage_norm_sq_le_norm_sq hρ hs0 hsρ f⟩
  apply le_antisymm
  · refine le_of_tendsto (tendsto_circleAverage_norm_sq hρ f) ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with s hs
    exact le_ciSup hbdd ⟨s, hs.1.le, hs.2⟩
  · exact ciSup_le fun ⟨s, hs0, hsρ⟩ ↦ circleAverage_norm_sq_le_norm_sq hρ hs0 hsρ f

/-- The standard orthonormal monomial basis `e_n(z) = (z / ρ) ^ n` of `HardyDisk ρ`. -/
def hardyDiskBasis (ρ : ℝ) : HilbertBasis ℕ ℂ (HardyDisk ρ) :=
  HilbertBasis.ofRepr ((HardyDisk.toUnitLI ρ).trans TauCeti.hardyBasis.repr)

/-- Isometric coordinate representation `HardyDisk ρ ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)` in the monomial basis. -/
def hardyDiskRepr (ρ : ℝ) : HardyDisk ρ ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (hardyDiskBasis ρ).repr

@[simp]
theorem toUnit_hardyDiskBasis (ρ : ℝ) (n : ℕ) :
    (hardyDiskBasis ρ n).toUnit = TauCeti.hardyBasis n := by
  classical
  change (HardyDisk.toUnitLI ρ) ((hardyDiskBasis ρ) n) = TauCeti.hardyBasis n
  rw [← HilbertBasis.repr_symm_single (hardyDiskBasis ρ) n,
    ← HilbertBasis.repr_symm_single TauCeti.hardyBasis n]
  simp [hardyDiskBasis]

/-- Evaluation of the `n`-th basis vector on `Metric.ball (0 : ℂ) ρ`:
`(hardyDiskBasis ρ n) z = (z / ρ) ^ n`. -/
theorem hardyDiskBasis_apply {ρ : ℝ} (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    (hardyDiskBasis ρ n) z = (z / (ρ : ℂ)) ^ n := by
  rw [HardyDisk.apply_of_mem _ hz, toUnit_hardyDiskBasis,
    TauCeti.HardySpace.diskFunction_hardyBasis]

/-- Coordinates in the monomial basis match the scaled Fourier coefficients of `f.toUnit`. -/
theorem hardyDiskRepr_eq_fourierCoeff (ρ : ℝ) (f : HardyDisk ρ) (n : ℕ) :
    hardyDiskRepr ρ f n =
      fourierCoeff (f.toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n := by
  rw [hardyDiskRepr, HilbertBasis.repr_apply_apply, HardyDisk.inner_eq_toUnit,
    toUnit_hardyDiskBasis, ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr]

/-- Coordinates in the monomial basis match `taylorCoeff ρ f n * ρ ^ n`. -/
theorem hardyDiskRepr_apply {ρ : ℝ} (hρ : ρ ≠ 0) (f : HardyDisk ρ) (n : ℕ) :
    hardyDiskRepr ρ f n = taylorCoeff ρ f n * (ρ : ℂ) ^ n := by
  rw [hardyDiskRepr_eq_fourierCoeff, taylorCoeff,
    div_mul_cancel₀ _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hρ))]

/-- Inner product with the `n`-th basis vector equals `taylorCoeff ρ f n * ρ ^ n`. -/
theorem inner_hardyDiskBasis {ρ : ℝ} (hρ : ρ ≠ 0) (f : HardyDisk ρ) (n : ℕ) :
    ⟪hardyDiskBasis ρ n, f⟫_ℂ = taylorCoeff ρ f n * (ρ : ℂ) ^ n := by
  rw [← HilbertBasis.repr_apply_apply, ← hardyDiskRepr_apply hρ f n]
  rfl

/-! ### Taylor projections on `HardyDisk ρ` -/

/-- The `N`-th Taylor projection `P_N` on `HardyDisk ρ`, projecting orthogonally onto the span of
the first `N` monomial basis elements `e_0, ..., e_{N - 1}`. -/
def taylorProj (ρ : ℝ) (N : ℕ) : HardyDisk ρ →L[ℂ] HardyDisk ρ :=
  ∑ n ∈ Finset.range N,
    (innerSL ℂ (hardyDiskBasis ρ n)).smulRight (hardyDiskBasis ρ n)

theorem taylorProj_apply (ρ : ℝ) (N : ℕ) (f : HardyDisk ρ) :
    taylorProj ρ N f = ∑ n ∈ Finset.range N, (hardyDiskRepr ρ f n) • hardyDiskBasis ρ n := by
  rw [taylorProj, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hardyDiskRepr,
    HilbertBasis.repr_apply_apply]

/-- Pointwise Taylor polynomial formula for `taylorProj ρ N f` on `Metric.ball (0 : ℂ) ρ`. -/
theorem taylorProj_apply_of_mem {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (f : HardyDisk ρ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    (taylorProj ρ N f) z = ∑ n ∈ Finset.range N, taylorCoeff ρ f n * z ^ n := by
  rw [taylorProj_apply, HardyDisk.sum_apply _ _ hz]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [HardyDisk.smul_apply, hardyDiskBasis_apply n hz, hardyDiskRepr_apply hρ.ne', div_pow]
  have hne : (ρ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hρ.ne')
  field_simp [hne]

/-- Action of `taylorProj ρ N` in the orthonormal basis coordinates. -/
@[simp]
theorem hardyDiskRepr_taylorProj (ρ : ℝ) (N : ℕ) (f : HardyDisk ρ) (k : ℕ) :
    hardyDiskRepr ρ (taylorProj ρ N f) k = if k < N then hardyDiskRepr ρ f k else 0 := by
  rw [hardyDiskRepr, HilbertBasis.repr_apply_apply, taylorProj_apply, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp (hardyDiskBasis ρ).orthonormal, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rfl

@[simp]
theorem taylorProj_zero (ρ : ℝ) : taylorProj ρ 0 = 0 := by
  simp [taylorProj]

/-- `taylorProj ρ N` is contractive (`‖P_N‖ ≤ 1`). -/
theorem norm_taylorProj_le (ρ : ℝ) (N : ℕ) : ‖taylorProj ρ N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyDiskRepr ρ (taylorProj ρ N f))
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyDiskRepr ρ f)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1 h2
  have hsq : ‖taylorProj ρ N f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [h1, h2]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyDiskRepr ρ (taylorProj ρ N f))).summable (by norm_num))
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyDiskRepr ρ f)).summable (by norm_num))
    rw [Real.rpow_two, Real.rpow_two, hardyDiskRepr_taylorProj]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, sq, mul_zero]
      exact sq_nonneg _
  nlinarith [norm_nonneg (taylorProj ρ N f), norm_nonneg f]

/-- For `1 ≤ N`, `taylorProj ρ N` has exact operator norm `1`. -/
theorem norm_taylorProj_eq_one (ρ : ℝ) {N : ℕ} (hN : 1 ≤ N) : ‖taylorProj ρ N‖ = 1 := by
  apply le_antisymm (norm_taylorProj_le ρ N)
  have h0 : taylorProj ρ N (hardyDiskBasis ρ 0) = hardyDiskBasis ρ 0 := by
    apply (hardyDiskRepr ρ).injective
    apply lp.ext
    funext k
    rw [hardyDiskRepr_taylorProj]
    change (if k < N then (hardyDiskBasis ρ).repr (hardyDiskBasis ρ 0) k else 0) =
      (hardyDiskBasis ρ).repr (hardyDiskBasis ρ 0) k
    rw [HilbertBasis.repr_self, lp.single_apply]
    by_cases hk : k = 0
    · subst hk; simp [show 0 < N by omega]
    · simp [Pi.single_eq_of_ne hk]
  have hle := ContinuousLinearMap.le_opNorm (taylorProj ρ N) (hardyDiskBasis ρ 0)
  rw [h0, (hardyDiskBasis ρ).orthonormal.1 0, mul_one] at hle
  exact hle

/-- `taylorProj ρ N` is idempotent: `P_N ∘ P_N = P_N`. -/
theorem isIdempotentElem_taylorProj (ρ : ℝ) (N : ℕ) : IsIdempotentElem (taylorProj ρ N) := by
  change (taylorProj ρ N).comp (taylorProj ρ N) = taylorProj ρ N
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply (hardyDiskRepr ρ).injective
  apply lp.ext
  funext k
  simp only [ContinuousLinearMap.comp_apply, hardyDiskRepr_taylorProj]
  split_ifs <;> rfl

/-- The Hilbert-space adjoint of `taylorProj ρ N` is itself. -/
theorem adjoint_taylorProj (ρ : ℝ) (N : ℕ) : (taylorProj ρ N).adjoint = taylorProj ρ N := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, taylorProj_apply, taylorProj_apply,
    inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_right, inner_smul_left]
  change (starRingEnd ℂ (hardyDiskRepr ρ g n)) * ⟪hardyDiskBasis ρ n, f⟫_ℂ =
    (hardyDiskRepr ρ f n) * ⟪g, hardyDiskBasis ρ n⟫_ℂ
  rw [hardyDiskRepr, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_conj_symm, mul_comm]

/-- `taylorProj ρ N` is self-adjoint. -/
theorem isSelfAdjoint_taylorProj (ρ : ℝ) (N : ℕ) : IsSelfAdjoint (taylorProj ρ N) :=
  adjoint_taylorProj ρ N

/-- The range of `taylorProj ρ N` is finite-dimensional. -/
theorem finiteDimensional_range_taylorProj (ρ : ℝ) (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (taylorProj ρ N).toLinearMap) := by
  let S : Submodule ℂ (HardyDisk ρ) :=
    Submodule.span ℂ ((hardyDiskBasis ρ) '' (Finset.range N : Set ℕ))
  have hS : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)
  have hle : LinearMap.range (taylorProj ρ N).toLinearMap ≤ S := by
    rintro _ ⟨f, rfl⟩
    change taylorProj ρ N f ∈ S
    rw [taylorProj_apply]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨n, hn, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- `taylorProj ρ N` is a compact operator. -/
theorem isCompactOperator_taylorProj (ρ : ℝ) (N : ℕ) : IsCompactOperator (taylorProj ρ N) := by
  have hfd : FiniteDimensional ℂ (LinearMap.range (taylorProj ρ N).toLinearMap) :=
    finiteDimensional_range_taylorProj ρ N
  have hfg : ((taylorProj ρ N : HardyDisk ρ →ₗ[ℂ] HardyDisk ρ)).HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfd)
  exact hfg.isCompactOperator

/-! ### Lemma 2.1: Compact embedding `H^2(D_ρ) → H^∞(D_r)` for `0 < r < ρ` -/

private theorem norm_sub_taylorProj_apply_le {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (N : ℕ)
    (f : HardyDisk ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ‖(f - taylorProj ρ N f) z‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N * ‖f‖ := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball hrρ.le hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set w : ℂ := z / (ρ : ℂ)
  have hw_norm : ‖w‖ < r / ρ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact div_lt_div_of_pos_right hz hρ
  have hw1 : ‖w‖ < 1 := hw_norm.trans ((div_lt_one hρ).mpr hrρ)
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hr2 : (r / ρ) ^ 2 < 1 := by
    have hlt : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
    nlinarith [div_nonneg hr.le hρ.le]
  have hgeom : Summable fun n : ℕ ↦ (‖w‖ ^ 2) ^ n :=
    summable_geometric_of_lt_one (by positivity) hw2
  have hpow (n : ℕ) : ‖if n < N then (0 : ℂ) else (starRingEnd ℂ w) ^ n‖ ^ 2 =
      if n < N then 0 else (‖w‖ ^ 2) ^ n := by
    split_ifs
    · simp
    · rw [norm_pow, Complex.norm_conj, ← pow_mul, ← pow_mul, mul_comm]
  let k : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ if n < N then 0 else (starRingEnd ℂ w) ^ n,
    memℓp_gen (by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hpow]
      refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_) hgeom
      split_ifs
      · positivity
      · exact le_rfl)⟩
  have hk_sq : ‖k‖ ^ 2 ≤ (r / ρ) ^ (2 * N) / (1 - (r / ρ) ^ 2) := by
    have hk_eq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hk_eq
    rw [hk_eq]
    have htsum_direct : ∑' n : ℕ, ‖k n‖ ^ 2 = (‖w‖ ^ 2) ^ N * (1 - ‖w‖ ^ 2)⁻¹ := by
      have hk_summ : Summable fun n : ℕ ↦ ‖k n‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp k).summable (by norm_num)
      rw [← hk_summ.sum_add_tsum_nat_add N]
      have hzero : ∑ n ∈ Finset.range N, ‖k n‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          change ‖(if n < N then (0 : ℂ) else (starRingEnd ℂ w) ^ n)‖ ^ 2 = 0
          simp [Finset.mem_range.mp hn]
      rw [hzero, zero_add]
      have htail : (fun m : ℕ ↦ ‖k (m + N)‖ ^ 2) = fun m : ℕ ↦ (‖w‖ ^ 2) ^ N * (‖w‖ ^ 2) ^ m := by
        funext m
        have hnot : ¬ (m + N < N) := by omega
        have := hpow (m + N)
        simp only [hnot, ↓reduceIte] at this
        change ‖(if m + N < N then (0 : ℂ) else (starRingEnd ℂ w) ^ (m + N))‖ ^ 2 = _
        simp only [hnot, ↓reduceIte]
        rw [this, pow_add, mul_comm]
      rw [htail, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw2]
    rw [htsum_direct, ← div_eq_mul_inv, ← pow_mul]
    have hpow_le : ‖w‖ ^ (2 * N) ≤ (r / ρ) ^ (2 * N) :=
      pow_le_pow_left₀ (norm_nonneg w) hw_norm.le (2 * N)
    have hden_pos : 0 < 1 - (r / ρ) ^ 2 := by linarith
    have hden_le : 1 - (r / ρ) ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact div_le_div₀ (by positivity) hpow_le hden_pos hden_le
  have hk_norm : ‖k‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N := by
    have hrhs_sq : ((ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N) ^ 2 =
        (r / ρ) ^ (2 * N) / (1 - (r / ρ) ^ 2) := by
      have hsub_pos : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
      rw [mul_pow, div_pow, Real.sq_sqrt hsub_pos.le, ← pow_mul, mul_comm N 2]
      have h1 : 1 - (r / ρ) ^ 2 = (ρ ^ 2 - r ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
      rw [h1]
      field_simp [hρ.ne', hsub_pos.ne']
    have hrhs_nonneg : 0 ≤ (ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N := by positivity
    nlinarith [norm_nonneg k, hk_sq, hrhs_sq]
  have hinner : ⟪k, hardyDiskRepr ρ f⟫_ℂ = (f - taylorProj ρ N f) z := by
    rw [lp.inner_eq_tsum, HardyDisk.apply_of_mem _ hzρ, TauCeti.HardySpace.diskFunction_def]
    congr 1
    funext n
    rw [← hardyDiskRepr_eq_fourierCoeff ρ (f - taylorProj ρ N f) n, map_sub, lp.coeFn_sub,
      Pi.sub_apply, hardyDiskRepr_taylorProj]
    change ⟪(if n < N then (0 : ℂ) else (starRingEnd ℂ w) ^ n), hardyDiskRepr ρ f n⟫_ℂ = _
    by_cases hn : n < N
    · simp [hn]
    · simp [hn, w, mul_comm]
  calc
    ‖(f - taylorProj ρ N f) z‖ = ‖⟪k, hardyDiskRepr ρ f⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖k‖ * ‖hardyDiskRepr ρ f‖ := norm_inner_le_norm _ _
    _ = ‖k‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N * ‖f‖ :=
      mul_le_mul_of_nonneg_right hk_norm (norm_nonneg f)

/-- Canonical restriction embedding `J₁ : H^2(D_ρ) → H^∞(D_r)` for `0 < r < ρ`. -/
def embH2ToHInfty {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) : HardyDisk ρ →L[ℂ] HInftyDisk r :=
  have hρ : 0 < ρ := hr.trans hrρ
  LinearMap.mkContinuous
    { toFun := fun f ↦
        hInftyOf r f ((f.differentiableOn hρ).mono (Metric.ball_subset_ball hrρ.le))
          ((ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * ‖f‖)
          fun z hz ↦ by
            have h := norm_sub_taylorProj_apply_le hr hrρ 0 f hz
            simpa using h
      map_add' := fun f g ↦ hInftyDisk_ext fun z hz ↦ by
        rw [hInftyExtend_add, hInftyExtend_of _ _ _ _ hz, hInftyExtend_of _ _ _ _ hz,
          hInftyExtend_of _ _ _ _ hz, HardyDisk.add_apply f g (Metric.ball_subset_ball hrρ.le hz)]
      map_smul' := fun c f ↦ hInftyDisk_ext fun z hz ↦ by
        rw [RingHom.id_apply, hInftyExtend_smul, hInftyExtend_of _ _ _ _ hz,
          hInftyExtend_of _ _ _ _ hz, HardyDisk.smul_apply] }
    (ρ / Real.sqrt (ρ ^ 2 - r ^ 2))
    fun f ↦ norm_hInftyDisk_le _ (by positivity) fun z hz ↦ by
      change ‖hInftyExtend (hInftyOf r f _ _ _) z‖ ≤ _
      rw [hInftyExtend_of _ _ _ _ hz]
      have h := norm_sub_taylorProj_apply_le hr hrρ 0 f hz
      simpa using h

@[simp]
theorem hInftyExtend_embH2ToHInfty {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (f : HardyDisk ρ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    hInftyExtend (embH2ToHInfty hr hrρ f) z = f z :=
  hInftyExtend_of _ _ _ _ hz

/-- The Taylor projection `P_N` viewed as an operator `H^2(D_ρ) → H^∞(D_r)`. -/
def taylorProjH2ToHInfty {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (N : ℕ) :
    HardyDisk ρ →L[ℂ] HInftyDisk r :=
  (embH2ToHInfty hr hrρ).comp (taylorProj ρ N)

/-- `taylorProjH2ToHInfty` equals `embH2ToHInfty ∘L taylorProj`. -/
theorem taylorProjH2ToHInfty_eq {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (N : ℕ) :
    taylorProjH2ToHInfty hr hrρ N = (embH2ToHInfty hr hrρ).comp (taylorProj ρ N) := by
  unfold taylorProjH2ToHInfty; rfl

/-- Quantitative finite-rank approximation bound for `J₁ : H^2(D_ρ) → H^∞(D_r)`:
`‖J₁ - J₁ ∘ P_N‖ ≤ (ρ / √(ρ² - r²)) * (r / ρ) ^ N`. -/
theorem norm_embH2ToHInfty_sub_taylorProj_le {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (N : ℕ) :
    ‖embH2ToHInfty hr hrρ - taylorProjH2ToHInfty hr hrρ N‖ ≤
      (ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N := by
  have hρ : 0 < ρ := hr.trans hrρ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine norm_hInftyDisk_le _ (by positivity) fun z hz ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, taylorProjH2ToHInfty,
    ContinuousLinearMap.comp_apply, hInftyExtend_sub,
    hInftyExtend_embH2ToHInfty hr hrρ _ hz, hInftyExtend_embH2ToHInfty hr hrρ _ hz,
    ← HardyDisk.sub_apply f (taylorProj ρ N f) (Metric.ball_subset_ball hrρ.le hz)]
  exact norm_sub_taylorProj_apply_le hr hrρ N f hz

/-- Operator norm bound for `J₁ : H^2(D_ρ) → H^∞(D_r)`: `‖J₁‖ ≤ ρ / √(ρ² - r²)`. -/
theorem norm_embH2ToHInfty_le {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ‖embH2ToHInfty hr hrρ‖ ≤ ρ / Real.sqrt (ρ ^ 2 - r ^ 2) := by
  have h := norm_embH2ToHInfty_sub_taylorProj_le hr hrρ 0
  simpa [taylorProjH2ToHInfty] using h

/-- The embedding `J₁ : H^2(D_ρ) → H^∞(D_r)` is a compact operator. -/
theorem isCompactOperator_embH2ToHInfty {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    IsCompactOperator (embH2ToHInfty hr hrρ) := by
  have hρ : 0 < ρ := hr.trans hrρ
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun N ↦ taylorProjH2ToHInfty hr hrρ N) ?_ (Eventually.of_forall fun N ↦ ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ (ρ / Real.sqrt (ρ ^ 2 - r ^ 2)) * (r / ρ) ^ N)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hρ.le)
        ((div_lt_one hρ).mpr hrρ)).const_mul (ρ / Real.sqrt (ρ ^ 2 - r ^ 2))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    rw [norm_sub_rev]
    exact norm_embH2ToHInfty_sub_taylorProj_le hr hrρ N
  · exact (isCompactOperator_taylorProj ρ N).clm_comp (embH2ToHInfty hr hrρ)

/-! ### Lemma 2.2: Compact embedding `H^∞(D_R) → H^2(D_ρ)` for `0 < ρ < R` -/

private def embHInftyToH2Seq {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (f : HInftyDisk R) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ taylorCoeffHInfty R f n * (ρ : ℂ) ^ n, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    obtain ⟨hsumm, _⟩ := summable_norm_sq_taylorCoeffHInfty_mul_pow (hρ.trans hρR).le f
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsumm
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_pow,
      ← pow_mul, mul_comm n 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρR.le _) (by positivity))⟩

/-- Canonical restriction embedding `J₂ : H^∞(D_R) → H^2(D_ρ)` for `0 < ρ < R`. -/
def embHInftyToH2 {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) : HInftyDisk R →L[ℂ] HardyDisk ρ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hardyDiskRepr ρ).symm (embHInftyToH2Seq hρ hρR f)
      map_add' := fun f g ↦ by
        apply (hardyDiskRepr ρ).injective
        apply lp.ext
        funext n
        rw [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        change taylorCoeffHInfty R (f + g) n * (ρ : ℂ) ^ n =
          taylorCoeffHInfty R f n * (ρ : ℂ) ^ n + taylorCoeffHInfty R g n * (ρ : ℂ) ^ n
        rw [taylorCoeffHInfty_add (hρ.trans hρR), add_mul]
      map_smul' := fun c f ↦ by
        apply (hardyDiskRepr ρ).injective
        apply lp.ext
        funext n
        rw [RingHom.id_apply, LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, LinearIsometryEquiv.apply_symm_apply]
        change taylorCoeffHInfty R (c • f) n * (ρ : ℂ) ^ n =
          c * (taylorCoeffHInfty R f n * (ρ : ℂ) ^ n)
        rw [taylorCoeffHInfty_smul, mul_assoc] }
    1
    fun f ↦ by
      rw [one_mul]
      change ‖(hardyDiskRepr ρ).symm (embHInftyToH2Seq hρ hρR f)‖ ≤ ‖f‖
      rw [LinearIsometryEquiv.norm_map]
      have hsq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (embHInftyToH2Seq hρ hρR f)
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      have hle : ‖embHInftyToH2Seq hρ hρR f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [hsq]
        have hcongr : (∑' n : ℕ, ‖embHInftyToH2Seq hρ hρR f n‖ ^ (2 : ℝ)) =
            ∑' n : ℕ, ‖taylorCoeffHInfty R f n‖ ^ 2 * ρ ^ (2 * n) := by
          congr 1; funext n
          rw [Real.rpow_two]
          change ‖taylorCoeffHInfty R f n * (ρ : ℂ) ^ n‖ ^ 2 = _
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_pow,
            ← pow_mul, mul_comm n 2]
        rw [hcongr]
        exact tsum_norm_sq_taylorCoeffHInfty_mul_pow_le f hρ.le hρR
      nlinarith [norm_nonneg (embHInftyToH2Seq hρ hρR f), norm_nonneg f]

/-- Basis coordinates of `embHInftyToH2 hρ hρR f`. -/
@[simp]
theorem hardyDiskRepr_embHInftyToH2 {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (f : HInftyDisk R)
    (n : ℕ) :
    hardyDiskRepr ρ (embHInftyToH2 hρ hρR f) n = taylorCoeffHInfty R f n * (ρ : ℂ) ^ n := by
  change (hardyDiskRepr ρ ((hardyDiskRepr ρ).symm (embHInftyToH2Seq hρ hρR f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Taylor coefficients are preserved under `embHInftyToH2`. -/
@[simp]
theorem taylorCoeff_embHInftyToH2 {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (f : HInftyDisk R)
    (n : ℕ) :
    taylorCoeff ρ (embHInftyToH2 hρ hρR f) n = taylorCoeffHInfty R f n := by
  have h := hardyDiskRepr_apply hρ.ne' (embHInftyToH2 hρ hρR f) n
  rw [hardyDiskRepr_embHInftyToH2 hρ hρR f n] at h
  exact mul_right_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hρ.ne')) h.symm

/-- `embHInftyToH2` agrees pointwise with `hInftyExtend` on `Metric.ball (0 : ℂ) ρ`. -/
@[simp]
theorem embHInftyToH2_apply {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (f : HInftyDisk R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    embHInftyToH2 hρ hρR f z = hInftyExtend f z := by
  have h1 := hasSum_taylorCoeff_mul_pow hρ (embHInftyToH2 hρ hρR f) hz
  have h2 := hasSum_taylorCoeffHInfty_mul_pow f (Metric.ball_subset_ball hρR.le hz)
  simp only [taylorCoeff_embHInftyToH2 hρ hρR f] at h1
  exact h1.unique h2

/-- The Taylor projection `P_N` viewed as an operator `H^∞(D_R) → H^2(D_ρ)`. -/
def taylorProjHInftyToH2 {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (N : ℕ) :
    HInftyDisk R →L[ℂ] HardyDisk ρ :=
  (taylorProj ρ N).comp (embHInftyToH2 hρ hρR)

/-- `taylorProjHInftyToH2` equals `taylorProj ∘L embHInftyToH2`. -/
theorem taylorProjHInftyToH2_eq {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (N : ℕ) :
    taylorProjHInftyToH2 hρ hρR N = (taylorProj ρ N).comp (embHInftyToH2 hρ hρR) := by
  unfold taylorProjHInftyToH2; rfl

/-- Quantitative finite-rank approximation bound for `J₂ : H^∞(D_R) → H^2(D_ρ)`:
`‖J₂ - P_N ∘ J₂‖ ≤ (ρ / R) ^ N`. -/
theorem norm_embHInftyToH2_sub_taylorProj_le {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (N : ℕ) :
    ‖embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N‖ ≤ (ρ / R) ^ N := by
  have hR : 0 < R := hρ.trans hρR
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hsq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (hardyDiskRepr ρ ((embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N) f))
  rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hsq
  obtain ⟨hsummR, hleR⟩ := summable_norm_sq_taylorCoeffHInfty_mul_pow hR.le f
  have hbound : ‖(embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N) f‖ ^ 2 ≤
      ((ρ / R) ^ N * ‖f‖) ^ 2 := by
    rw [hsq, mul_pow, ← pow_mul, mul_comm N 2]
    have htsum_le :
        (∑' n : ℕ, ‖hardyDiskRepr ρ
          ((embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N) f) n‖ ^ (2 : ℝ)) ≤
        ∑' n : ℕ, (ρ / R) ^ (2 * N) * (‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n)) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (by simpa [ENNReal.toReal_ofNat] using
          (lp.memℓp (hardyDiskRepr ρ
            ((embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N) f))).summable (by norm_num))
        (hsummR.mul_left _)
      rw [Real.rpow_two, FunLike.coe_sub, Pi.sub_apply, taylorProjHInftyToH2,
        ContinuousLinearMap.comp_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
        hardyDiskRepr_taylorProj, hardyDiskRepr_embHInftyToH2]
      by_cases hn : n < N
      · simp only [hn, ↓reduceIte, sub_self, norm_zero, sq, mul_zero]
        positivity
      · simp only [hn, ↓reduceIte, sub_zero]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_pow,
          ← pow_mul, mul_comm n 2]
        have hpow : ρ ^ (2 * n) = (ρ / R) ^ (2 * n) * R ^ (2 * n) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_pos hR (2 * n)).ne']
        have hdec : (ρ / R) ^ (2 * n) ≤ (ρ / R) ^ (2 * N) :=
          pow_le_pow_of_le_one (div_nonneg hρ.le hR.le) ((div_le_one hR).mpr hρR.le) (by omega)
        rw [hpow]
        have h1 : ‖taylorCoeffHInfty R f n‖ ^ 2 * ((ρ / R) ^ (2 * n) * R ^ (2 * n)) =
            (ρ / R) ^ (2 * n) * (‖taylorCoeffHInfty R f n‖ ^ 2 * R ^ (2 * n)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hdec (by positivity)
    exact htsum_le.trans (by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hleR (by positivity))
  nlinarith [norm_nonneg ((embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N) f),
    mul_nonneg (pow_nonneg (div_nonneg hρ.le hR.le) N) (norm_nonneg f)]

/-- Operator norm bound for `J₂ : H^∞(D_R) → H^2(D_ρ)`: `‖J₂‖ ≤ 1`. -/
theorem norm_embHInftyToH2_le {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    ‖embHInftyToH2 hρ hρR‖ ≤ 1 := by
  have h := norm_embHInftyToH2_sub_taylorProj_le hρ hρR 0
  simpa [taylorProjHInftyToH2] using h

/-- The embedding `J₂ : H^∞(D_R) → H^2(D_ρ)` is a compact operator. -/
theorem isCompactOperator_embHInftyToH2 {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    IsCompactOperator (embHInftyToH2 hρ hρR) := by
  have hR : 0 < R := hρ.trans hρR
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun N ↦ taylorProjHInftyToH2 hρ hρR N) ?_ (Eventually.of_forall fun N ↦ ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ (ρ / R) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ.le hR.le) ((div_lt_one hR).mpr hρR)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    rw [norm_sub_rev]
    exact norm_embHInftyToH2_sub_taylorProj_le hρ hρR N
  · exact (isCompactOperator_taylorProj ρ N).comp_clm (embHInftyToH2 hρ hρR)

end Papers.arxiv_2404_08512
