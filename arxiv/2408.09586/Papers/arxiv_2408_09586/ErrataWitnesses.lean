module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Papers.arxiv_2408_09586.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexample Witnesses for Compiled-Source Discrepancies (`arXiv:2408.09586v1`)

Concrete counterexample theorems on `Ω = B_1(0) ⊂ ℝ^3` (`n = 3 > 2`, `s = 1 / 2`,
`q = 5 / 2 ∈ (2, 2^*_s) = (2, 3)`, `r = 5 > n + 1 = 4`, `μ = 5 / 2`, `K(x) = ‖x‖^{-4}`) for the
four mathematical discrepancies in `main.tex`
(`arXiv:2408.09586v1`), under standard Lean axioms:

1. `erratum_energy_primitive_mismatch`: directional derivatives of `nonlocalEnergyLiteral` and
   `localEnergyLiteral` differ from
   `nonlocalEnergyFrechet` and `localEnergyFrechet` by `-(3 / 2) ∫_Ω |φ|^{5/2} dx`, whereas the
   primitive energies `nonlocalEnergy` and `localEnergy` match the Fréchet derivatives.
2. `erratum_literal_zad_not_closed`: `g_k(x, t) = (k + 1)⁻¹ |t|^{1/2} t` lies in both literal
   control sets `Z_{ad}` and `Z^{loc}_{ad}`, converges strongly in `W^{1,5}(B_1(0) × (-M, M))`
   and uniformly on
   `B_1(0) × (-M, M)` for every `M > 0` to `0`, yet `0 ∉ Z_{ad}` and `0 ∉ Z^{loc}_{ad}`, refuting
   `\label{lem: closedAndConvex}` and `\label{lem: closedAndConvexL}`.
3. `erratum_local_lsc_global_min_vacuous`: for every `g ∈ Z^{loc}_{ad}` on `B_1(0) ⊂ ℝ^3`,
   `localEnergy` is unbounded below along `v = R • φ` as `R → ∞`, so the literal global-minimizer
   hypothesis `\eqref{eq: EnergiesLgIneq}` of `\label{lem: theLSCLemmaLoc}` is vacuously empty.
4. `erratum_a3_not_closed`: `g_k(x, t) = (k+1)^2 t^3 / (1 + (k+1)^2 t^2) + 10 |t|^{1/2} t`
   satisfies all conditions `A1`–`A4` (even with fixed `ω = 4`, `c₀ = 1`) and converges strongly in
   `W^{1,5}(B_1(0) × (-M, M))` and uniformly on `B_1(0) × (-M, M)` for every `M > 0` to
   `g_∞(x, t) = t + 10 |t|^{1/2} t`, yet `g_∞` violates `A3` (`lim_{t → 0} g_∞(x, t) / t = 1 ≠ 0`),
   refuting the Moore–Osgood claim `\eqref{eq: closedAndConvexUnifConvEq2}` in Lemmas 3.1–3.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval NNReal Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Intended-Domain Ball Carrier and Smooth Radial Bump Function -/

section Ball3Carriers

/-- Open unit ball `Ω = B_1(0) ⊂ ℝ^3` (`n = 3 > 2`). -/
@[expose] def Ω_ball3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

@[simp, grind =]
theorem coe_Ω_ball3 : (Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1 := rfl

/-- Fractional Laplacian kernel `K(x) = ‖x‖^{-(3 + 2(1/2))} = ‖x‖^{-4}` on `ℝ^3`. -/
@[expose] def K_frac3 : EuclideanSpace ℝ (Fin 3) → ℝ := fractionalKernel 3 (1 / 2)

private lemma K_frac3_def : K_frac3 = fractionalKernel 3 (1 / 2) := rfl

theorem isAdmissibleKernel_K_frac3 : IsAdmissibleKernel 3 (1 / 2) K_frac3 :=
  isAdmissibleKernel_fractionalKernel (by decide) (by norm_num) (by norm_num)

/-- Bundled Hilbert-space admissibility `Fact` for `XZeroSpace Ω_ball3 K_frac3`. -/
scoped instance instFactXZeroBall3 :
    Fact (0 < 3 ∧ MeasurableSet (Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsBounded (Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel 3 s K_frac3) :=
  XZeroSpace.fact_hilbert (by decide) measurableSet_ball Metric.isBounded_ball
    (by norm_num) isAdmissibleKernel_K_frac3

/-- Radial smooth bump function on `ℝ^3` equal to `1` on `B_{1/4}(0)` and supported in
`B_{1/2}(0) ⊂ B_1(0)`. -/
@[expose] def bumpBall3 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma bumpBall3_eq_zero_of_notMem {x : E3} (hx : x ∉ (Ω_ball3 : Set E3)) :
    bumpBall3 x = 0 := by
  rw [coe_Ω_ball3, Metric.mem_ball, not_lt] at hx
  exact bumpBall3.zero_of_le_dist (by dsimp [bumpBall3]; linarith)

/-- Smooth test function `φ ∈ C_c^∞(B_1(0))` induced by `bumpBall3`. -/
def bumpTestFun : 𝓓(Ω_ball3, ℝ) :=
  ⟨bumpBall3, bumpBall3.contDiff, bumpBall3.hasCompactSupport,
    bumpBall3.tsupport_eq.trans_subset
      (Metric.closedBall_subset_ball (by dsimp [bumpBall3]; norm_num))⟩

/-- `H_0^1(B_1(0))` element represented by `bumpBall3`. -/
def bumpH1Zero : H1ZeroSpace Ω_ball3 :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω_ball3 2 bumpTestFun,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule bumpTestFun⟩

private lemma bumpH1Zero_value_ae :
    TauCeti.W1p.value (bumpH1Zero : H1Space Ω_ball3) =ᵐ[volume.restrict (Ω_ball3 : Set _)]
      (bumpBall3 : E3 → ℝ) :=
  TauCeti.W1p.value_ofTestFunctionₗ_ae bumpTestFun

private lemma bumpBall3_diff_memLp :
    MemLp (fun z : E3 × E3 ↦ Real.sqrt (K_frac3 (z.1 - z.2)) * (bumpBall3 z.1 - bumpBall3 z.2))
      2 (volume.prod volume) := by
  have _ : Nontrivial E3 := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; decide
  have hfin : Module.finrank ℝ E3 = 3 := by simp [finrank_euclideanSpace]
  have hK_meas : Measurable K_frac3 := continuous_norm.measurable.pow_const _
  have haesm : AEStronglyMeasurable
      (fun z : E3 × E3 ↦ Real.sqrt (K_frac3 (z.1 - z.2)) * (bumpBall3 z.1 - bumpBall3 z.2))
      (volume.prod volume) :=
    ((Real.continuous_sqrt.measurable.comp (hK_meas.comp (measurable_fst.sub measurable_snd))).mul
      ((bumpBall3.continuous.comp continuous_fst).sub
        (bumpBall3.continuous.comp continuous_snd)).measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  let F : E3 × E3 → ℝ := fun z ↦ K_frac3 (z.1 - z.2) * (bumpBall3 z.1 - bumpBall3 z.2) ^ 2
  rw [(show (fun z : E3 × E3 ↦
      (Real.sqrt (K_frac3 (z.1 - z.2)) * (bumpBall3 z.1 - bumpBall3 z.2)) ^ 2) = F by
    ext z; rw [mul_pow, Real.sq_sqrt (K_frac3_def ▸ fractionalKernel_nonneg 3 (1 / 2) _)])]
  have hF_meas : Measurable F := (hK_meas.comp (measurable_fst.sub measurable_snd)).mul
    (((bumpBall3.continuous.comp continuous_fst).sub
      (bumpBall3.continuous.comp continuous_snd)).measurable.pow_const 2)
  have hind_ae :
      (Ω_ball3 : Set E3).indicator (TauCeti.W1p.value (bumpH1Zero : H1Space Ω_ball3)) =ᵐ[volume]
        (bumpBall3 : E3 → ℝ) := by
    filter_upwards [(ae_restrict_iff' Ω_ball3.isOpen.measurableSet).mp bumpH1Zero_value_ae]
      with x hx
    by_cases hxΩ : x ∈ (Ω_ball3 : Set E3)
    · rw [Set.indicator_of_mem hxΩ, hx hxΩ]
    · rw [Set.indicator_of_notMem hxΩ, bumpBall3_eq_zero_of_notMem hxΩ]
  have hg_lt : TauCeti.gagliardoEnergy 2 (1 / 2) Set.univ (bumpBall3 : E3 → ℝ) < ⊤ := by
    rw [lt_top_iff_ne_top, ← TauCeti.gagliardoEnergy_congr_ae (ae_restrict_of_ae hind_ae)]
    exact (TauCeti.W1p0.memWspZero_indicator (by norm_num) (by norm_num) (by norm_num)
      bumpH1Zero).memWsp_univ.gagliardoEnergy_ne_top
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  have hton : ∫⁻ z : E3 × E3, ENNReal.ofReal (F z) ∂(volume.prod volume) =
      TauCeti.gagliardoEnergy 2 (1 / 2) Set.univ (bumpBall3 : E3 → ℝ) := by
    rw [MeasureTheory.lintegral_prod (fun z ↦ ENNReal.ofReal (F z))
        (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable,
      TauCeti.gagliardoEnergy_def, setLIntegral_univ]
    refine lintegral_congr fun x ↦ ?_; rw [setLIntegral_univ]; refine lintegral_congr fun y ↦ ?_
    rw [show F (x, y) =
        fractionalKernel 3 (1 / 2) (x - y) * (bumpBall3 x - bumpBall3 y) ^ 2 from rfl,
      fractionalKernel_def]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hsq : ‖bumpBall3 x - bumpBall3 y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal ((bumpBall3 x - bumpBall3 y) ^ 2) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), hsq, hfin,
        ← ENNReal.ofReal_rpow_of_pos hpos, ← Real.eNorm_eq_ofReal hpos.le, eNorm_norm,
        ENNReal.div_eq_inv_mul, mul_comm, ENNReal.rpow_neg]; norm_num; ring
  exact ((lintegral_congr fun z ↦ Real.eNorm_eq_ofReal
    (mul_nonneg (K_frac3_def ▸ fractionalKernel_nonneg 3 (1 / 2) _) (sq_nonneg _))).trans
    hton).trans_lt hg_lt

private lemma bumpBall3_val_memLp : MemLp (bumpBall3 : E3 → ℝ) 2 volume :=
  bumpBall3.continuous.memLp_of_hasCompactSupport bumpBall3.hasCompactSupport

/-- `\widetilde{X}(ℝ^3)` element represented by `bumpBall3`. -/
def bumpXZero : XZeroSpace (Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))) K_frac3 where
  val := bumpBall3_val_memLp.toLp _
  diff := bumpBall3_diff_memLp.toLp _
  ae_zero_compl := by
    filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp bumpBall3_val_memLp),
      ae_restrict_mem (μ := volume) Ω_ball3.isOpen.measurableSet.compl] with x hx hcompl
    rw [hx]; exact bumpBall3_eq_zero_of_notMem hcompl
  diff_ae := by
    have hval := MemLp.coeFn_toLp bumpBall3_val_memLp
    filter_upwards [bumpBall3_diff_memLp.coeFn_toLp, Measure.quasiMeasurePreserving_fst.ae hval,
      Measure.quasiMeasurePreserving_snd.ae hval] with z hzd hz1 hz2; rw [hzd, hz1, hz2]

private lemma bumpXZero_val_ae : bumpXZero.val =ᵐ[volume] (bumpBall3 : E3 → ℝ) :=
  MemLp.coeFn_toLp bumpBall3_val_memLp

private lemma integral_bumpBall3_rpow_pos :
    0 < ∫ x in (Ω_ball3 : Set E3), |(bumpBall3 : E3 → ℝ) x| ^ (5 / 2 : ℝ) := by
  have hcont : Continuous (fun x : E3 ↦ |(bumpBall3 : E3 → ℝ) x| ^ (5 / 2 : ℝ)) :=
    (bumpBall3.continuous.abs).rpow_const fun _ ↦ Or.inr (by norm_num)
  rw [coe_Ω_ball3, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (x := (0 : E3)) (r := 1)) |>.mono_set ball_subset_closedBall)]
  refine (hcont.isOpen_support.inter isOpen_ball).measure_pos volume
    ⟨0, ?_, Metric.mem_ball_self zero_lt_one⟩
  rw [Function.mem_support, bumpBall3.one_of_mem_closedBall
    (Metric.mem_closedBall_self (by dsimp [bumpBall3]; norm_num))]; norm_num

/-- Non-triviality `bumpH1Zero ≠ 0` in `H1ZeroSpace Ω_ball3`. -/
theorem bumpH1Zero_ne_zero : bumpH1Zero ≠ 0 := by
  intro h0
  have hae : (bumpBall3 : E3 → ℝ) =ᵐ[volume.restrict (Ω_ball3 : Set E3)] 0 := by
    have hval0 : TauCeti.W1p.value (bumpH1Zero : H1Space Ω_ball3) = 0 := by
      rw [h0, ← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
    filter_upwards [bumpH1Zero_value_ae,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω_ball3 : Set E3))] with x hx1 hx2
    rw [← hx1, hval0, hx2]
  have hint0 : ∫ x in (Ω_ball3 : Set E3), |(bumpBall3 : E3 → ℝ) x| ^ (5 / 2 : ℝ) = 0 :=
    integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow (by norm_num)])
  linarith [integral_bumpBall3_rpow_pos]

/-- Non-triviality `bumpXZero ≠ 0` in `XZeroSpace Ω_ball3 K_frac3`. -/
theorem bumpXZero_ne_zero : bumpXZero ≠ 0 := by
  intro h0
  have hae : (bumpBall3 : E3 → ℝ) =ᵐ[volume.restrict (Ω_ball3 : Set E3)] 0 := by
    have hval0 : bumpXZero.val = 0 := by rw [h0, XZeroSpace.val_zero]
    filter_upwards [ae_restrict_of_ae bumpXZero_val_ae,
      ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure E3))] with x hx1 hx2
    rw [← hx1, hval0, hx2]
  have hint0 : ∫ x in (Ω_ball3 : Set E3), |(bumpBall3 : E3 → ℝ) x| ^ (5 / 2 : ℝ) = 0 :=
    integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow (by norm_num)])
  linarith [integral_bumpBall3_rpow_pos]

end Ball3Carriers

/-! ### 2. Model Superlinear-Subcritical Nonlinearity `|t|^{1/2} t` -/

section PowerNonlinearity

private def powerNonlin (t : ℝ) : ℝ := |t| ^ (1 / 2 : ℝ) * t

private lemma continuous_powerNonlin : Continuous powerNonlin :=
  ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).mul continuous_id)

private lemma powerNonlin_mul_self (t : ℝ) : powerNonlin t * t = |t| ^ (5 / 2 : ℝ) := by
  by_cases ht : t = 0
  · simp [powerNonlin, ht, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  · dsimp [powerNonlin]
    have hsq : t * t = |t| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, ← Real.rpow_natCast |t| 2]; norm_num
    rw [mul_assoc, hsq, ← Real.rpow_add (abs_pos.mpr ht)]; norm_num

private lemma hasDerivAt_powerNonlin (t : ℝ) :
    HasDerivAt powerNonlin ((3 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hneg : 0 < -t := neg_pos.mpr ht
    refine (((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hneg.ne')).comp t
      (hasDerivAt_neg t)).neg.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        dsimp [powerNonlin]; rw [abs_of_neg hs,
          show (-s) ^ (1 / 2 : ℝ) * s = -((-s) ^ (1 / 2 : ℝ) * (-s)) by ring,
          ← Real.rpow_add_one (neg_pos.mpr hs).ne']; ring_nf)).congr_deriv ?_
    rw [abs_of_neg ht]; ring_nf
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [powerNonlin, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      mul_zero, zero_add, sub_zero, smul_eq_mul]
    have hc : Tendsto (fun s : ℝ ↦ |s| ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (1 / 2 : ℝ))) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).tendsto 0
    rw [abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hc
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    calc |s| ^ (1 / 2 : ℝ) = (s⁻¹ * s) * |s| ^ (1 / 2 : ℝ) := by rw [inv_mul_cancel₀ hs, one_mul]
      _ = s⁻¹ * (|s| ^ (1 / 2 : ℝ) * s) := by ring
  · refine ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        dsimp [powerNonlin]; rw [abs_of_pos hs, ← Real.rpow_add_one hs.ne']; ring_nf)).congr_deriv
      ?_
    rw [abs_of_pos ht]; ring_nf

private lemma hasDerivAt_antiderivPower (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 / 5 : ℝ) * |s| ^ (5 / 2 : ℝ)) (powerNonlin t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hneg : 0 < -t := neg_pos.mpr ht
    refine ((((Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl hneg.ne')).comp t
      (hasDerivAt_neg t)).const_mul (2 / 5 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        dsimp; rw [abs_of_neg hs])).congr_deriv ?_
    dsimp [powerNonlin]; rw [abs_of_neg ht,
      show (-t) ^ (1 / 2 : ℝ) * t = -((-t) ^ (1 / 2 : ℝ) * (-t)) by ring,
      ← Real.rpow_add_one hneg.ne']; ring_nf
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [powerNonlin, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), mul_zero, zero_add, sub_zero, smul_eq_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : Tendsto (fun s : ℝ ↦ (2 / 5 : ℝ) * |s| ^ (3 / 2 : ℝ)) (𝓝 0)
        (𝓝 ((2 / 5 : ℝ) * |(0 : ℝ)| ^ (3 / 2 : ℝ))) :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))).tendsto 0
    rw [abs_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero] at hc
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) (hc.mono_left nhdsWithin_le_nhds)
    by_cases hs : s = 0
    · simp [hs, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · have habs : 0 < |s| := abs_pos.mpr hs
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), abs_of_nonneg (Real.rpow_nonneg habs.le _)]
      have hpow : |s|⁻¹ * |s| ^ (5 / 2 : ℝ) = |s| ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add habs]; congr 1; norm_num
      calc |s|⁻¹ * ((2 / 5 : ℝ) * |s| ^ (5 / 2 : ℝ))
          = (2 / 5 : ℝ) * (|s|⁻¹ * |s| ^ (5 / 2 : ℝ)) := by ring
        _ ≤ (2 / 5 : ℝ) * |s| ^ (3 / 2 : ℝ) := by rw [hpow]
  · refine (((Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
      (2 / 5 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds ht)
        fun s (hs : 0 < s) ↦ by dsimp; rw [abs_of_pos hs])).congr_deriv ?_
    dsimp [powerNonlin]; rw [abs_of_pos ht, ← Real.rpow_add_one ht.ne']; ring_nf

private lemma antiderivG_powerNonlin (x : E3) (t : ℝ) :
    antiderivG (fun _ s ↦ powerNonlin s) x t = (2 / 5 : ℝ) * |t| ^ (5 / 2 : ℝ) := by
  rw [antiderivG_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_antiderivPower s) (continuous_powerNonlin.intervalIntegrable 0 t)]
  simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]

private lemma powerNonlin_mul_smul (c b : ℝ) :
    powerNonlin (c * b) * (c * b) = |c| ^ (5 / 2 : ℝ) * |b| ^ (5 / 2 : ℝ) := by
  rw [powerNonlin_mul_self, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

private lemma antiderivG_powerNonlin_smul (x : E3) (c b : ℝ) :
    antiderivG (fun _ s ↦ powerNonlin s) x (c * b) =
      ((2 / 5 : ℝ) * |c| ^ (5 / 2 : ℝ)) * |b| ^ (5 / 2 : ℝ) := by
  rw [antiderivG_powerNonlin, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]

private lemma hasDerivAt_abs_one_add_rpow :
    HasDerivAt (fun h : ℝ ↦ |1 + h| ^ (5 / 2 : ℝ)) (5 / 2 : ℝ) 0 := by
  refine (((Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ))
    (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1)).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun h (hh : -1 < h) ↦ by
      dsimp; rw [abs_of_pos (by linarith)])).congr_deriv (by norm_num)

private lemma contDiff_cylinder_powerNonlin :
    ContDiff ℝ 1 (fun z : WithLp 2 (E3 × ℝ) ↦ powerNonlin z.snd) := by
  have h1 : ContDiff ℝ 1 powerNonlin := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_powerNonlin t).differentiableAt, ?_⟩
    rw [show deriv powerNonlin = fun t : ℝ ↦ (3 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ) by
      ext t; exact (hasDerivAt_powerNonlin t).deriv]
    exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
  exact h1.comp (WithLp.sndL 2 ℝ E3 ℝ).contDiff

end PowerNonlinearity

/-! ### 3. Erratum 1: Energy Primitive Mismatch -/

section Erratum1

private lemma deriv_mismatch_of_scaling (fLit fPrim : ℝ → ℝ) (E I : ℝ)
    (hLit : ∀ h : ℝ, fLit h = (1 / 2 : ℝ) * (1 + h) ^ 2 * E - |1 + h| ^ (5 / 2 : ℝ) * I)
    (hPrim : ∀ h : ℝ,
      fPrim h = (1 / 2 : ℝ) * (1 + h) ^ 2 * E - (2 / 5 : ℝ) * |1 + h| ^ (5 / 2 : ℝ) * I) :
    HasDerivAt fLit (E - (5 / 2 : ℝ) * I) 0 ∧ HasDerivAt fPrim (E - I) 0 := by
  have hsq : HasDerivAt (fun h : ℝ ↦ (1 + h) ^ 2) 2 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).congr_deriv ?_; norm_num
  exact ⟨(((hsq.const_mul (1 / 2 : ℝ)).mul_const E).sub
      (hasDerivAt_abs_one_add_rpow.mul_const I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hLit) |>.congr_deriv (by ring),
    (((hsq.const_mul (1 / 2 : ℝ)).mul_const E).sub
      ((hasDerivAt_abs_one_add_rpow.const_mul (2 / 5 : ℝ)).mul_const I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hPrim) |>.congr_deriv (by ring)⟩

private lemma h1ZeroSpace_gradient_smul_norm_sq (c : ℝ) (u : H1ZeroSpace Ω_ball3) :
    ‖TauCeti.W1p.gradient ((c • u : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3)‖ ^ 2 =
      c ^ 2 * ‖TauCeti.W1p.gradient (u : H1Space Ω_ball3)‖ ^ 2 := by
  change ‖TauCeti.W1p.gradient (c • (u : H1Space Ω_ball3))‖ ^ 2 = _
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma h1ZeroSpace_value_smul_ae (c : ℝ) (φ : H1ZeroSpace Ω_ball3)
    (hφ : TauCeti.W1p.value (φ : H1Space Ω_ball3) =ᵐ[volume.restrict (Ω_ball3 : Set _)]
      (bumpBall3 : E3 → ℝ)) :
    TauCeti.W1p.value ((c • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) =ᵐ[
      volume.restrict (Ω_ball3 : Set _)] fun x ↦ c * bumpBall3 x := by
  change TauCeti.W1p.value (c • (φ : H1Space Ω_ball3)) =ᵐ[_] _
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value (φ : H1Space Ω_ball3)), hφ] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

private lemma localEnergy_smul_eq (g : E3 → ℝ → ℝ) (c : ℝ) (u : H1ZeroSpace Ω_ball3) :
    localEnergy g (c • u) =
      (1 / 2 : ℝ) * c ^ 2 * ‖TauCeti.W1p.gradient (u : H1Space Ω_ball3)‖ ^ 2 -
        ∫ x in (Ω_ball3 : Set E3), antiderivG g x
          (TauCeti.W1p.value ((c • u : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) x) := by
  change (1 / 2 : ℝ) *
      ‖TauCeti.W1p.gradient ((c • u : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3)‖ ^ 2 -
    ∫ x in (Ω_ball3 : Set E3), antiderivG g x
      (TauCeti.W1p.value ((c • u : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) x) = _
  exact (congrArg (· - _)
    (congrArg ((1 / 2 : ℝ) * ·) (h1ZeroSpace_gradient_smul_norm_sq c u))).trans
    (congrArg (· - _) (by ring))

private lemma nonlocal_energy_deriv_mismatch (g : E3 → ℝ → ℝ) (I : ℝ)
    (hg : g = fun _ t ↦ |t| ^ (1 / 2 : ℝ) * t)
    (hI : I = ∫ x in (Ω_ball3 : Set E3), |(bumpBall3 : E3 → ℝ) x| ^ (5 / 2 : ℝ)) :
    HasDerivAt (fun h : ℝ ↦ nonlocalEnergyLiteral g ((1 + h) • bumpXZero))
      (‖bumpXZero‖ ^ 2 - (5 / 2 : ℝ) * I) 0 ∧
    HasDerivAt (fun h : ℝ ↦ nonlocalEnergy g ((1 + h) • bumpXZero))
      (nonlocalEnergyFrechet g bumpXZero bumpXZero) 0 ∧
    nonlocalEnergyFrechet g bumpXZero bumpXZero = ‖bumpXZero‖ ^ 2 - I := by
  have hnl_norm : ∀ c : ℝ, ‖c • bumpXZero‖ ^ 2 = c ^ 2 * ‖bumpXZero‖ ^ 2 := fun c ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnl_lit : ∀ h : ℝ, nonlocalEnergyLiteral g ((1 + h) • bumpXZero) =
      (1 / 2 : ℝ) * (1 + h) ^ 2 * ‖bumpXZero‖ ^ 2 - |1 + h| ^ (5 / 2 : ℝ) * I := fun h ↦ by
    change (1 / 2 : ℝ) * ‖(1 + h) • bumpXZero‖ ^ 2 -
      ∫ x in (Ω_ball3 : Set E3),
        g x (((1 + h) • bumpXZero).val x) * ((1 + h) • bumpXZero).val x = _
    rw [hnl_norm, mul_assoc, hI, hg]; congr 1
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (1 + h) bumpXZero.val),
      ae_restrict_of_ae bumpXZero_val_ae] with x hx1 hx2
    rw [XZeroSpace.val_smul, hx1, Pi.smul_apply, smul_eq_mul, hx2]
    exact powerNonlin_mul_smul (1 + h) (bumpBall3 x)
  have hnl_prim : ∀ h : ℝ, nonlocalEnergy g ((1 + h) • bumpXZero) =
      (1 / 2 : ℝ) * (1 + h) ^ 2 * ‖bumpXZero‖ ^ 2 - (2 / 5 : ℝ) * |1 + h| ^ (5 / 2 : ℝ) * I :=
      fun h ↦ by
    change (1 / 2 : ℝ) * ‖(1 + h) • bumpXZero‖ ^ 2 -
      ∫ x in (Ω_ball3 : Set E3), antiderivG g x (((1 + h) • bumpXZero).val x) = _
    rw [hnl_norm, mul_assoc, hI, hg]; congr 1
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (1 + h) bumpXZero.val),
      ae_restrict_of_ae bumpXZero_val_ae] with x hx1 hx2
    rw [XZeroSpace.val_smul, hx1, Pi.smul_apply, smul_eq_mul, hx2]
    exact antiderivG_powerNonlin_smul x (1 + h) (bumpBall3 x)
  have hnl_fr : nonlocalEnergyFrechet g bumpXZero bumpXZero = ‖bumpXZero‖ ^ 2 - I := by
    change inner ℝ bumpXZero bumpXZero -
      ∫ x in (Ω_ball3 : Set E3), g x (bumpXZero.val x) * bumpXZero.val x = _
    rw [real_inner_self_eq_norm_sq, hI, hg]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae bumpXZero_val_ae] with x hx
    rw [hx]; exact powerNonlin_mul_self _
  obtain ⟨hd1, hd2⟩ := deriv_mismatch_of_scaling
    (fun h : ℝ ↦ nonlocalEnergyLiteral g ((1 + h) • bumpXZero))
    (fun h : ℝ ↦ nonlocalEnergy g ((1 + h) • bumpXZero)) (‖bumpXZero‖ ^ 2) I hnl_lit hnl_prim
  exact ⟨hd1, hd2.congr_deriv hnl_fr.symm, hnl_fr⟩

private lemma inner_gradient_self (u : H1Space Ω_ball3) :
    inner ℝ (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient u) = ‖TauCeti.W1p.gradient u‖ ^ 2 :=
  real_inner_self_eq_norm_sq (TauCeti.W1p.gradient u)

private lemma local_energy_deriv_mismatch_of_ae (g : E3 → ℝ → ℝ) (I E : ℝ)
    (hg : g = fun _ t ↦ |t| ^ (1 / 2 : ℝ) * t)
    (hI : I = ∫ x in (Ω_ball3 : Set E3), |(bumpBall3 : E3 → ℝ) x| ^ (5 / 2 : ℝ))
    (φ : H1ZeroSpace Ω_ball3) (hE : E = ‖TauCeti.W1p.gradient (φ : H1Space Ω_ball3)‖ ^ 2)
    (hφ : TauCeti.W1p.value (φ : H1Space Ω_ball3) =ᵐ[volume.restrict (Ω_ball3 : Set _)]
      (bumpBall3 : E3 → ℝ))
    (fLit fPrim : ℝ → ℝ)
    (hfLit : ∀ h : ℝ, fLit h = localEnergyLiteral g ((1 + h) • φ))
    (hfPrim : ∀ h : ℝ, fPrim h = localEnergy g ((1 + h) • φ)) :
    HasDerivAt fLit (E - (5 / 2 : ℝ) * I) 0 ∧
    HasDerivAt fPrim (localEnergyFrechet g φ φ) 0 ∧
    localEnergyFrechet g φ φ = E - I := by
  have hquad : ∀ c : ℝ,
      (1 / 2 : ℝ) *
        ‖TauCeti.W1p.gradient ((c • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3)‖ ^ 2 =
        (1 / 2 : ℝ) * c ^ 2 * E := fun c ↦ by
    rw [hE]
    exact (congrArg ((1 / 2 : ℝ) * ·) (h1ZeroSpace_gradient_smul_norm_sq c φ)).trans (by ring)
  have hloc_lit : ∀ h : ℝ, fLit h = (1 / 2 : ℝ) * (1 + h) ^ 2 * E - |1 + h| ^ (5 / 2 : ℝ) * I :=
      fun h ↦ by
    rw [hfLit h]
    change (1 / 2 : ℝ) *
        ‖TauCeti.W1p.gradient (((1 + h) • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3)‖ ^ 2 -
      ∫ x in (Ω_ball3 : Set E3),
        g x (TauCeti.W1p.value (((1 + h) • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) x) *
          TauCeti.W1p.value (((1 + h) • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) x = _
    refine (congrArg (· - _) (hquad (1 + h))).trans
      (congrArg (((1 / 2 : ℝ) * (1 + h) ^ 2 * E) - ·) ?_)
    rw [hI, hg, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [h1ZeroSpace_value_smul_ae (1 + h) φ hφ] with x hx
    rw [hx]; exact powerNonlin_mul_smul (1 + h) (bumpBall3 x)
  have hloc_prim : ∀ h : ℝ,
      fPrim h = (1 / 2 : ℝ) * (1 + h) ^ 2 * E - (2 / 5 : ℝ) * |1 + h| ^ (5 / 2 : ℝ) * I :=
      fun h ↦ by
    rw [hfPrim h]
    change (1 / 2 : ℝ) *
        ‖TauCeti.W1p.gradient (((1 + h) • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3)‖ ^ 2 -
      ∫ x in (Ω_ball3 : Set E3), antiderivG g x
        (TauCeti.W1p.value (((1 + h) • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) x) = _
    refine (congrArg (· - _) (hquad (1 + h))).trans
      (congrArg (((1 / 2 : ℝ) * (1 + h) ^ 2 * E) - ·) ?_)
    rw [hI, hg, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [h1ZeroSpace_value_smul_ae (1 + h) φ hφ] with x hx
    rw [hx]; exact antiderivG_powerNonlin_smul x (1 + h) (bumpBall3 x)
  have hloc_fr : localEnergyFrechet g φ φ = E - I := by
    rw [hE]
    change inner ℝ (TauCeti.W1p.gradient (φ : H1Space Ω_ball3))
        (TauCeti.W1p.gradient (φ : H1Space Ω_ball3)) -
      ∫ x in (Ω_ball3 : Set E3),
        g x (TauCeti.W1p.value (φ : H1Space Ω_ball3) x) *
          TauCeti.W1p.value (φ : H1Space Ω_ball3) x = _
    refine (congrArg (· - _) (inner_gradient_self (φ : H1Space Ω_ball3))).trans
      (congrArg (fun y ↦ _ - y) ?_)
    rw [hI, hg]; refine integral_congr_ae ?_
    filter_upwards [hφ] with x hx; rw [hx]; exact powerNonlin_mul_self _
  obtain ⟨hd3, hd4⟩ := deriv_mismatch_of_scaling fLit fPrim E I hloc_lit hloc_prim
  exact ⟨hd3, hd4.congr_deriv hloc_fr.symm, hloc_fr⟩

/-- **Erratum 1 (`\label{eq: NLEnergy}` & `\label{eq: LEnergy}`, `main.tex:440, 459`)**:
for `g(x, t) = |t|^{1/2} t` (`q = 5 / 2`) on `Ω = B_1(0) ⊂ ℝ^3` and the smooth radial bump `φ`,
the directional derivatives of `nonlocalEnergyLiteral` and `localEnergyLiteral` along `φ` at `φ`
equal `[φ]^2 - (5 / 2) ∫_Ω |φ|^{5/2} dx`, differing strictly from `nonlocalEnergyFrechet` and
`localEnergyFrechet` (`[φ]^2 - ∫_Ω |φ|^{5/2} dx`), whereas `nonlocalEnergy` and `localEnergy`
have directional derivatives matching the Fréchet derivatives. -/
theorem erratum_energy_primitive_mismatch :
    let g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ |t| ^ (1 / 2 : ℝ) * t
    let I : ℝ := ∫ x in (Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))),
      |(bumpBall3 : EuclideanSpace ℝ (Fin 3) → ℝ) x| ^ (5 / 2 : ℝ)
    let E_loc : ℝ := ‖TauCeti.W1p.gradient (bumpH1Zero : H1Space Ω_ball3)‖ ^ 2
    0 < I ∧
    HasDerivAt (fun h : ℝ ↦ nonlocalEnergyLiteral g ((1 + h) • bumpXZero))
      (‖bumpXZero‖ ^ 2 - (5 / 2 : ℝ) * I) 0 ∧
    HasDerivAt (fun h : ℝ ↦ nonlocalEnergy g ((1 + h) • bumpXZero))
      (nonlocalEnergyFrechet g bumpXZero bumpXZero) 0 ∧
    nonlocalEnergyFrechet g bumpXZero bumpXZero = ‖bumpXZero‖ ^ 2 - I ∧
    ‖bumpXZero‖ ^ 2 - (5 / 2 : ℝ) * I ≠ nonlocalEnergyFrechet g bumpXZero bumpXZero ∧
    HasDerivAt (fun h : ℝ ↦ localEnergyLiteral g ((1 + h) • bumpH1Zero))
      (E_loc - (5 / 2 : ℝ) * I) 0 ∧
    HasDerivAt (fun h : ℝ ↦ localEnergy g ((1 + h) • bumpH1Zero))
      (localEnergyFrechet g bumpH1Zero bumpH1Zero) 0 ∧
    localEnergyFrechet g bumpH1Zero bumpH1Zero = E_loc - I ∧
    E_loc - (5 / 2 : ℝ) * I ≠ localEnergyFrechet g bumpH1Zero bumpH1Zero := by
  intro g I E_loc; have hI_pos : 0 < I := integral_bumpBall3_rpow_pos
  obtain ⟨hd1, hd2, hnl_fr⟩ := nonlocal_energy_deriv_mismatch g I rfl rfl
  obtain ⟨hd3, hd4, hloc_fr⟩ := local_energy_deriv_mismatch_of_ae g I E_loc rfl rfl
    bumpH1Zero rfl bumpH1Zero_value_ae _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨hI_pos, hd1, hd2, hnl_fr, ne_of_ne_of_eq (by linarith) hnl_fr.symm,
    hd3, hd4, hloc_fr, ne_of_ne_of_eq (by linarith) hloc_fr.symm⟩

end Erratum1

/-! ### 4. Erratum 2: Non-Closedness of Literal `Z_{ad}` and `Z^{loc}_{ad}` -/

section Erratum2

/-- **Erratum 2 (`\label{lem: closedAndConvex}` & `\label{lem: closedAndConvexL}`,
`main.tex:577, 599`)**: for `g_k(x, t) := (k + 1)⁻¹ |t|^{1/2} t` on `Ω = B_1(0) ⊂ ℝ^3` (`s = 1 / 2`,
`q = 5 / 2`, `r = 5`, `μ = 5 / 2`, `a₁ = 1`, `a₂ = 1`), every `g_k` satisfies both literal
admissibility predicates `IsAdmissibleControl` and `IsLocalAdmissibleControl`, `g_k → 0` strongly in
`W^{1,5}(B_1(0) × (-M, M))` and uniformly on `B_1(0) × (-M, M)` for every `M > 0`, yet `0` fails
the strict positivity `0 < μ G(x, t)` in `A4` (`\eqref{Eq: GGG}`), so `0 ∉ Z_{ad}` and
`0 ∉ Z^{loc}_{ad}`. -/
theorem erratum_literal_zad_not_closed :
    let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let gSeq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun k _ t ↦ ((k : ℝ) + 1)⁻¹ * (|t| ^ (1 / 2 : ℝ) * t)
    ∃ C : ℝ → ℝ,
      (∀ M > 0, 0 < C M) ∧
      (∀ k : ℕ, IsAdmissibleControl Ω_ball3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) C (gSeq k)) ∧
      (∀ k : ℕ, IsLocalAdmissibleControl Ω_ball3 1 1 (5 / 2) 5 (5 / 2) C (gSeq k)) ∧
      (∀ M > 0, ∃ wSeq : ℕ →
          TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        (∀ k : ℕ, ‖wSeq k‖ ≤ C M ∧ TauCeti.W1p.value (wSeq k) =ᵐ[volume.restrict
            (MeasureTheory.cylinderOpen Ω_ball3 M : Set _)]
            fun z ↦ gSeq k z.fst z.snd) ∧
        Tendsto wSeq atTop (𝓝 0)) ∧
      (∀ M > 0, TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin 3) × ℝ) ↦ gSeq k p.1 p.2)
        (fun _ ↦ 0) atTop ((Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.Ioo (-M) M)) ∧
      ¬ IsAdmissibleControl Ω_ball3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) C (fun _ _ ↦ 0) ∧
      ¬ IsLocalAdmissibleControl Ω_ball3 1 1 (5 / 2) 5 (5 / 2) C (fun _ _ ↦ 0) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let gSeq : ℕ → E3 → ℝ → ℝ := fun k _ t ↦ ((k : ℝ) + 1)⁻¹ * powerNonlin t
  have hex_w0 : ∀ M : ℝ, 0 < M →
      ∃ w : TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        TauCeti.W1p.value w =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω_ball3 M : Set _)]
          fun z ↦ powerNonlin z.snd := fun M _ ↦
    MeasureTheory.exists_w1p_cylinder_of_contDiff
      (Ω := Ω_ball3) (M := M) (r := 5) (g := fun p ↦ powerNonlin p.2)
      Metric.isBounded_ball contDiff_cylinder_powerNonlin
  let C : ℝ → ℝ := fun M ↦ if hM : 0 < M then ‖Classical.choose (hex_w0 M hM)‖ + 1 else 1
  have hC_pos : ∀ M > 0, 0 < C M := fun M hM ↦ by
    dsimp [C]; rw [dite_eq_left hM]; exact add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hk_le_one : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)
  have hwSeq_prop : ∀ M > 0, ∃ wSeq : ℕ →
      TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
      (∀ k : ℕ, ‖wSeq k‖ ≤ C M ∧ TauCeti.W1p.value (wSeq k) =ᵐ[volume.restrict
          (MeasureTheory.cylinderOpen Ω_ball3 M : Set _)]
          fun z ↦ gSeq k z.fst z.snd) ∧
      Tendsto wSeq atTop (𝓝 0) := fun M hM ↦ by
    let w0 := Classical.choose (hex_w0 M hM)
    refine ⟨fun k ↦ ((k : ℝ) + 1)⁻¹ • w0, fun k ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; dsimp [C, w0]
      rw [dite_eq_left hM]
      exact ((mul_le_mul_of_nonneg_right (hk_le_one k) (norm_nonneg w0)).trans_eq
        (one_mul _)).trans (le_add_of_nonneg_right zero_le_one)
    · rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
      filter_upwards [Lp.coeFn_smul ((k : ℝ) + 1)⁻¹ (TauCeti.W1p.value w0),
        Classical.choose_spec (hex_w0 M hM)] with z hz1 hz2
      rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
    · simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).smul_const w0
  have hcore : ∀ k : ℕ, IsControlCore Ω_ball3 1 1 (5 / 2) 5 (5 / 2) C (gSeq k) := fun k ↦ by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hC_pos,
      (continuous_const.mul (continuous_powerNonlin.comp continuous_snd)).continuousOn,
      fun _ M hM ↦ ?_, fun x _ t ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨wSeq, hwSeq, _⟩ := hwSeq_prop M hM
      refine ⟨wSeq k, ?_, ?_⟩; · convert (hwSeq k).1
      · convert (hwSeq k).2
    · dsimp [gSeq, powerNonlin]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        (show |t| ^ ((5 / 2 : ℝ) - 1) = |t| ^ (1 / 2 : ℝ) * |t| by
          by_cases ht : t = 0
          · simp [ht, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) - 1 ≠ 0)]
          · rw [show (5 / 2 : ℝ) - 1 = 1 / 2 + 1 by norm_num,
              Real.rpow_add (abs_pos.mpr ht), Real.rpow_one])]
      linarith [mul_le_mul_of_nonneg_right (hk_le_one k)
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) (1 / 2 : ℝ)) (abs_nonneg t))]
    · refine ⟨min 1 (ε ^ 2), lt_min zero_lt_one (sq_pos_of_pos hε), fun x _ t ht0 ht_lt ↦ ?_⟩
      dsimp [gSeq, powerNonlin]; have habs_pos : 0 < |t| := abs_pos.mpr ht0
      rw [← mul_assoc, mul_div_cancel_right₀ _ ht0, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹),
        abs_of_nonneg (Real.rpow_nonneg habs_pos.le _)]
      refine (mul_le_of_le_one_left (Real.rpow_nonneg habs_pos.le _) (hk_le_one k)).trans_lt ?_
      exact (Real.rpow_lt_rpow (abs_nonneg t) (lt_of_lt_of_le ht_lt (min_le_right _ _))
        (by norm_num)).trans_eq (by rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; norm_num)
  have har_k : ∀ k : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ (Ω_ball3 : Set E3), ∀ t : ℝ, ω ≤ |t| →
      0 < (5 / 2 : ℝ) * antiderivG (gSeq k) x t ∧
        (5 / 2 : ℝ) * antiderivG (gSeq k) x t ≤ t * gSeq k x t := fun k ↦ by
    refine ⟨1, zero_lt_one, fun x _ t ht ↦ ?_⟩
    have hG : antiderivG (gSeq k) x t = ((k : ℝ) + 1)⁻¹ * ((2 / 5 : ℝ) * |t| ^ (5 / 2 : ℝ)) := by
      rw [antiderivG_def, intervalIntegral.integral_const_mul]
      exact congrArg (((k : ℝ) + 1)⁻¹ * ·) (antiderivG_powerNonlin x t)
    rw [hG, show (5 / 2 : ℝ) * (((k : ℝ) + 1)⁻¹ * ((2 / 5 : ℝ) * |t| ^ (5 / 2 : ℝ))) =
      ((k : ℝ) + 1)⁻¹ * |t| ^ (5 / 2 : ℝ) by ring]
    refine ⟨mul_pos (by positivity) (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one ht) _), ?_⟩
    dsimp [gSeq]; rw [mul_left_comm, mul_comm t (powerNonlin t), powerNonlin_mul_self]
  have hunif : ∀ M > 0, TendstoUniformlyOn (fun k (p : E3 × ℝ) ↦ gSeq k p.1 p.2)
      (fun _ ↦ 0) atTop ((Ω_ball3 : Set E3) ×ˢ Set.Ioo (-M) M) := fun M hM ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * M ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (M ^ (3 / 2 : ℝ))
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with k hk p hp
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
    rw [Real.dist_eq, zero_sub, abs_neg]; dsimp [gSeq, powerNonlin]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p.2) _),
      (show |p.2| ^ (1 / 2 : ℝ) * |p.2| = |p.2| ^ (3 / 2 : ℝ) by
        by_cases hp0 : p.2 = 0
        · simp [hp0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        · rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (abs_pos.mpr hp0),
            Real.rpow_one])]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg p.2) (abs_lt.mpr hp.2).le (by norm_num))
      (by positivity)).trans_lt hk
  have hzero_fail : ∀ (ω : ℝ), 0 < ω →
      ¬ ∀ x ∈ (Ω_ball3 : Set E3), ∀ t : ℝ, ω ≤ |t| →
        0 < (5 / 2 : ℝ) * antiderivG (fun _ _ ↦ 0) x t ∧
          (5 / 2 : ℝ) * antiderivG (fun _ _ ↦ 0) x t ≤ t * (0 : ℝ) := fun ω _ h ↦ by
    have h0 := (h 0 (Metric.mem_ball_self zero_lt_one) ω (le_abs_self ω)).1
    simp [antiderivG_def] at h0
  refine ⟨C, hC_pos, fun k ↦ ⟨?_, hcore k, har_k k⟩, fun k ↦ ⟨?_, hcore k, har_k k⟩,
    hwSeq_prop, hunif, fun ⟨_, _, ω, hω, h⟩ ↦ hzero_fail ω hω h,
    fun ⟨_, _, ω, hω, h⟩ ↦ hzero_fail ω hω h⟩
  · rw [sobolevCritFrac_def]; norm_num
  · rw [sobolevCritLoc_def]; norm_num

end Erratum2

/-! ### 5. Erratum 3: Vacuous Global-Minimizer Hypothesis in `\label{lem: theLSCLemmaLoc}` -/

section Erratum3

private lemma continuousOn_antiderivG_comp {a₁ a₂ q M : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hq : 2 < q) (hM : 0 ≤ M) {g : E3 → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun p : E3 × ℝ ↦ g p.1 p.2) ((Ω_ball3 : Set E3) ×ˢ Set.univ))
    (hg_growth : ∀ x ∈ (Ω_ball3 : Set E3), ∀ t : ℝ, |g x t| ≤ a₁ + a₂ * |t| ^ (q - 1))
    {ψ : E3 → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bounds : ∀ x ∈ (Ω_ball3 : Set E3), 0 ≤ ψ x ∧ ψ x ≤ M) :
    ContinuousOn (fun x : E3 ↦ antiderivG g x (ψ x)) (Ω_ball3 : Set E3) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : ((Ω_ball3 : Set E3).domRestrict (fun x ↦ antiderivG g x (ψ x))) =
      fun y : ↥(Ω_ball3 : Set _) ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, g y.1 (τ * ψ y.1) * ψ y.1 := by
    ext y; rw [Set.domRestrict_apply, antiderivG_def]
    have hmul : (∫ τ in (0 : ℝ)..1, g y.1 (τ * ψ y.1)) * ψ y.1 =
        ∫ τ in (0 : ℝ)..ψ y.1, g y.1 τ := by
      by_cases hc : ψ y.1 = 0
      · simp [hc]
      · rw [intervalIntegral.integral_comp_mul_right (fun τ : ℝ ↦ g y.1 τ) hc,
          zero_mul, one_mul, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ hc]
    rw [← hmul, ← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (a₁ + a₂ * M ^ (q - 1)) * M)
    (fun y ↦ ((hg_cont.comp_continuous
      (continuous_const.prodMk (continuous_id.mul continuous_const))
      fun _ ↦ ⟨y.2, Set.mem_univ _⟩).mul continuous_const).aestronglyMeasurable)
    (fun y ↦ ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun τ ↦ (hg_cont.comp_continuous
      (continuous_subtype_val.prodMk
        (continuous_const.mul (hψ_cont.comp continuous_subtype_val)))
      fun y ↦ ⟨y.2, Set.mem_univ _⟩).mul (hψ_cont.comp continuous_subtype_val))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  obtain ⟨hψ0, hψM⟩ := hψ_bounds y.1 y.2
  have hs_nonneg : 0 ≤ τ * ψ y.1 := mul_nonneg hτ.1.le hψ0
  have hs_le_M : τ * ψ y.1 ≤ M := (mul_le_of_le_one_left hψ0 hτ.2).trans hψM
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ0]
  have hg_le : |g y.1 (τ * ψ y.1)| ≤ a₁ + a₂ * M ^ (q - 1) := by
    refine (hg_growth y.1 y.2 _).trans ?_; rw [abs_of_nonneg hs_nonneg]; gcongr; linarith
  exact mul_le_mul hg_le hψM hψ0 (add_nonneg ha₁.le (mul_nonneg ha₂.le (Real.rpow_nonneg hM _)))

private lemma tendsto_quad_sub_rpow_atBot {A B D μ : ℝ} (hB : 0 < B) (hμ : 2 < μ) :
    Tendsto (fun R : ℝ ↦ A * R ^ 2 - B * R ^ μ + D) atTop atBot := by
  rw [tendsto_atBot]; intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < μ - 2))
      ((|A| + |D| + |M| + 1) / B)] with R hR1 hRpow
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hBR : |A| + |D| + |M| + 1 ≤ B * R ^ (μ - 2) := by
    rw [mul_comm]; exact (div_le_iff₀ hB).mp hRpow
  have hdiff_le : A - B * R ^ (μ - 2) ≤ -(|D| + |M| + 1) := by linarith [le_abs_self A]
  have hpow : R ^ μ = R ^ 2 * R ^ (μ - 2) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]; congr 1; ring
  have hmul_le : R ^ 2 * (A - B * R ^ (μ - 2)) ≤ -(|D| + |M| + 1) :=
    (mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg R)).trans
      ((mul_le_mul_of_nonpos_right (one_le_pow₀ hR1)
        (by linarith [abs_nonneg D, abs_nonneg M])).trans_eq (one_mul _))
  have hrew : A * R ^ 2 - B * R ^ μ + D = R ^ 2 * (A - B * R ^ (μ - 2)) + D := by
    rw [hpow]; ring
  linarith [le_abs_self D, neg_abs_le M]

private lemma local_lsc_global_min_vacuous_of_ae (φ : H1ZeroSpace Ω_ball3)
    (hφ : TauCeti.W1p.value (φ : H1Space Ω_ball3) =ᵐ[volume.restrict (Ω_ball3 : Set _)]
      (bumpBall3 : E3 → ℝ))
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : E3 → ℝ → ℝ}
    (hg : IsLocalAdmissibleControl Ω_ball3 a₁ a₂ μ r q C g) :
    (∀ u : H1ZeroSpace Ω_ball3,
      ¬ ∀ v : H1ZeroSpace Ω_ball3, localEnergy g u ≤ localEnergy g v) ∧
    (∀ u : H1ZeroSpace Ω_ball3, (u, g) ∉ LocalAdmissiblePairsLiteral Ω_ball3 a₁ a₂ μ r q C) := by
  rcases hg with ⟨_, ⟨ha₁, ha₂, hμ, _, hq, _, hg_cont, _, hg_growth, _⟩, ⟨ω, hω, hg_ar⟩⟩
  let B_in : Set E3 := Metric.closedBall 0 (1 / 4)
  have hBin_sub : B_in ⊆ (Ω_ball3 : Set E3) := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨x₀, hx₀_in, hx₀_min⟩ :=
    (isCompact_closedBall (x := (0 : E3)) (r := 1 / 4)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      ((continuousOn_antiderivG_comp ha₁ ha₂ hq hω.le hg_cont hg_growth continuous_const
        fun _ _ ↦ ⟨hω.le, le_rfl⟩).mono hBin_sub)
  have hm₀_pos : 0 < antiderivG g x₀ ω :=
    pos_of_mul_pos_right (hg_ar x₀ (hBin_sub hx₀_in) ω (le_abs_self ω)).1 (by linarith)
  let c₀ : ℝ := antiderivG g x₀ ω * ω ^ (-μ)
  have hG_superquad : ∀ x ∈ B_in, ∀ t : ℝ, ω ≤ t → c₀ * t ^ μ ≤ antiderivG g x t := by
    intro x hx t ht
    have hxΩ : x ∈ (Ω_ball3 : Set E3) := hBin_sub hx; have ht_pos : 0 < t := lt_of_lt_of_le hω ht
    have hg_cont_t : Continuous (fun τ : ℝ ↦ g x τ) :=
      hg_cont.comp_continuous (continuous_const.prodMk continuous_id) fun τ ↦ ⟨hxΩ, Set.mem_univ τ⟩
    have hh_deriv : ∀ τ ∈ Icc ω t, HasDerivAt (fun s : ℝ ↦ s ^ (-μ) * antiderivG g x s)
        (τ ^ (-μ - 1) * (τ * g x τ - μ * antiderivG g x τ)) τ := fun τ hτ ↦ by
      have hτ_pos : 0 < τ := lt_of_lt_of_le hω hτ.1
      have h2 : HasDerivAt (fun s : ℝ ↦ antiderivG g x s) (g x τ) τ := by
        simpa [antiderivG_def] using
          intervalIntegral.integral_hasDerivAt_right (hg_cont_t.intervalIntegrable 0 τ)
            (hg_cont_t.stronglyMeasurableAtFilter volume (𝓝 τ)) hg_cont_t.continuousAt
      refine ((Real.hasDerivAt_rpow_const (Or.inl hτ_pos.ne')).mul h2).congr_deriv ?_
      rw [show τ ^ (-μ) = τ ^ (-μ - 1) * τ by rw [← Real.rpow_add_one hτ_pos.ne']; ring_nf]; ring
    have hh_mono : MonotoneOn (fun s : ℝ ↦ s ^ (-μ) * antiderivG g x s) (Icc ω t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc ω t)
        (fun τ hτ ↦ (hh_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hh_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        fun τ hτ ↦ by
          have hτ_mem := interior_subset hτ; rw [(hh_deriv τ hτ_mem).deriv]
          exact mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hω hτ_mem.1).le _)
            (sub_nonneg.mpr (hg_ar x hxΩ τ (hτ_mem.1.trans (le_abs_self τ))).2)
    have hω_le : c₀ ≤ ω ^ (-μ) * antiderivG g x ω := by
      dsimp [c₀]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hx₀_min hx) (Real.rpow_nonneg hω.le _)
    calc c₀ * t ^ μ ≤ (t ^ (-μ) * antiderivG g x t) * t ^ μ :=
          mul_le_mul_of_nonneg_right (hω_le.trans (hh_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht))
            (Real.rpow_nonneg ht_pos.le _)
      _ = antiderivG g x t := by
          rw [mul_right_comm, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  let M₀ : ℝ := ω * (a₁ + a₂ * ω ^ (q - 1))
  have hM₀_nonneg : 0 ≤ M₀ :=
    mul_nonneg hω.le (add_nonneg ha₁.le (mul_nonneg ha₂.le (Real.rpow_nonneg hω.le _)))
  have hG_abs_le : ∀ x ∈ (Ω_ball3 : Set E3),
      ∀ t : ℝ, 0 ≤ t → |antiderivG g x t| ≤ t * (a₁ + a₂ * t ^ (q - 1)) := fun x hx t ht ↦ by
    have habs := intervalIntegral.norm_integral_le_of_norm_le_const (C := a₁ + a₂ * t ^ (q - 1))
      fun τ hτ ↦ by
        rw [Set.uIoc_of_le ht] at hτ; rw [Real.norm_eq_abs]
        refine (hg_growth x hx τ).trans ?_; rw [abs_of_pos hτ.1]; gcongr
        · exact hτ.1.le
        · linarith
        · exact hτ.2
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, mul_comm] at habs
  have hG_lower_nonneg : ∀ x ∈ (Ω_ball3 : Set E3), ∀ t : ℝ, 0 ≤ t → -M₀ ≤ antiderivG g x t :=
      fun x hx t ht ↦ by
    by_cases htw : ω ≤ t
    · linarith [pos_of_mul_pos_right (hg_ar x hx t (htw.trans (le_abs_self t))).1
        (by linarith : 0 ≤ μ)]
    · push Not at htw
      have h1 := (abs_le.mp (hG_abs_le x hx t ht)).1
      have hpow := Real.rpow_le_rpow ht htw.le (by linarith : 0 ≤ q - 1)
      have h2 : t * (a₁ + a₂ * t ^ (q - 1)) ≤ M₀ := mul_le_mul htw.le (by gcongr)
          (add_nonneg ha₁.le (mul_nonneg ha₂.le (Real.rpow_nonneg ht _))) hω.le
      linarith
  let A : ℝ := (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (φ : H1Space Ω_ball3)‖ ^ 2
  let B : ℝ := c₀ * volume.real B_in; let D : ℝ := M₀ * volume.real (Ω_ball3 : Set E3)
  have hB_pos : 0 < B := mul_pos (mul_pos hm₀_pos (Real.rpow_pos_of_pos hω _)) <| by
    rw [measureReal_def]; exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : E3) (by norm_num)).ne' measure_closedBall_lt_top.ne
  have hE_upper : ∀ R : ℝ, ω ≤ R → localEnergy g (R • φ) ≤ A * R ^ 2 - B * R ^ μ + D := by
    intro R hR; have hR_pos : 0 < R := lt_of_lt_of_le hω hR
    let Φ : E3 → ℝ := fun x ↦ antiderivG g x (R * bumpBall3 x)
    have hΦ_contOn : ContinuousOn Φ (Ω_ball3 : Set E3) :=
      continuousOn_antiderivG_comp ha₁ ha₂ hq hR_pos.le hg_cont hg_growth
        (continuous_const.mul bumpBall3.continuous) fun _ _ ↦
        ⟨mul_nonneg hR_pos.le bumpBall3.nonneg, mul_le_of_le_one_right hR_pos.le bumpBall3.le_one⟩
    have hΦ_intOn : IntegrableOn Φ (Ω_ball3 : Set E3) volume := by
      have hΦ_ind : (Ω_ball3 : Set E3).indicator Φ = Φ := by
        ext x; by_cases hx : x ∈ (Ω_ball3 : Set E3)
        · exact Set.indicator_of_mem hx Φ
        · rw [Set.indicator_of_notMem hx]; dsimp [Φ]
          rw [bumpBall3_eq_zero_of_notMem hx, mul_zero, antiderivG_zero]
      refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
        (hΦ_ind ▸ (aestronglyMeasurable_indicator_iff Ω_ball3.isOpen.measurableSet).mpr
          (hΦ_contOn.aestronglyMeasurable Ω_ball3.isOpen.measurableSet))
        (M := R * (a₁ + a₂ * R ^ (q - 1)))
        (ae_restrict_of_forall_mem Ω_ball3.isOpen.measurableSet fun x hx ↦ ?_)
      have ht0 : 0 ≤ R * bumpBall3 x := mul_nonneg hR_pos.le bumpBall3.nonneg
      have htR : R * bumpBall3 x ≤ R := mul_le_of_le_one_right hR_pos.le bumpBall3.le_one
      have hpow := Real.rpow_le_rpow ht0 htR (by linarith : 0 ≤ q - 1)
      rw [Real.norm_eq_abs]
      exact (hG_abs_le x hx (R * bumpBall3 x) ht0).trans (mul_le_mul htR (by gcongr)
        (add_nonneg ha₁.le (mul_nonneg ha₂.le (Real.rpow_nonneg ht0 _))) hR_pos.le)
    have hint_eq : ∫ x in (Ω_ball3 : Set _),
        antiderivG g x (TauCeti.W1p.value ((R • φ : H1ZeroSpace Ω_ball3) : H1Space Ω_ball3) x) =
        ∫ x in (Ω_ball3 : Set _), Φ x := by
      refine integral_congr_ae ?_
      filter_upwards [h1ZeroSpace_value_smul_ae R φ hφ] with x hx; rw [hx]
    have hint_split : ∫ x in (Ω_ball3 : Set _), Φ x =
        (∫ x in B_in, Φ x) + (∫ x in ((Ω_ball3 : Set _) \ B_in), Φ x) := by
      conv_lhs => rw [(Set.union_sdiff_cancel hBin_sub).symm]
      exact setIntegral_union disjoint_sdiff_self_right
        (Ω_ball3.isOpen.measurableSet.diff isClosed_closedBall.measurableSet)
        (hΦ_intOn.mono_set hBin_sub) (hΦ_intOn.mono_set Set.sdiff_subset)
    have hint_in : B * R ^ μ ≤ ∫ x in B_in, Φ x := by
      have hconst1 : B * R ^ μ = ∫ _ in B_in, c₀ * R ^ μ := by
        rw [setIntegral_const, smul_eq_mul]; dsimp [B]; ring
      rw [hconst1]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        (hΦ_intOn.mono_set hBin_sub) isClosed_closedBall.measurableSet fun x hx ↦ by
          dsimp [Φ]; rw [bumpBall3.one_of_mem_closedBall hx, mul_one]; exact hG_superquad x hx R hR
    have hint_out : -D ≤ ∫ x in ((Ω_ball3 : Set _) \ B_in), Φ x := by
      have hdiff_le : -M₀ * volume.real ((Ω_ball3 : Set _) \ B_in) ≤
          ∫ x in ((Ω_ball3 : Set _) \ B_in), Φ x := by
        have hconst2 : -M₀ * volume.real ((Ω_ball3 : Set _) \ B_in) =
            ∫ _ in ((Ω_ball3 : Set _) \ B_in), (-M₀) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst2]; refine setIntegral_mono_on
          (integrableOn_const (hs := ((measure_mono Set.sdiff_subset).trans_lt
            measure_ball_lt_top).ne)) (hΦ_intOn.mono_set Set.sdiff_subset)
          (Ω_ball3.isOpen.measurableSet.diff isClosed_closedBall.measurableSet) fun x hx ↦
          hG_lower_nonneg x hx.1 (R * bumpBall3 x) (mul_nonneg hR_pos.le bumpBall3.nonneg)
      have hprod_le : M₀ * volume.real ((Ω_ball3 : Set _) \ B_in) ≤ D :=
        mul_le_mul_of_nonneg_left
          (measureReal_mono Set.sdiff_subset measure_ball_lt_top.ne) hM₀_nonneg
      linarith
    rw [localEnergy_smul_eq, hint_eq, hint_split]; dsimp [A]; rw [coe_Ω_ball3] at hint_out; linarith
  have hno_min : ∀ u : H1ZeroSpace Ω_ball3,
      ¬ ∀ v : H1ZeroSpace Ω_ball3, localEnergy g u ≤ localEnergy g v := fun u hu ↦ by
    let E_u : ℝ := localEnergy g u
    have hbot := tendsto_atBot.mp
      (tendsto_quad_sub_rpow_atBot (A := A) (B := B) (D := D) hB_pos hμ) (E_u - 1)
    obtain ⟨R, hR, hlt⟩ := ((eventually_ge_atTop ω).and
      (hbot.mono fun R (hR : A * R ^ 2 - B * R ^ μ + D ≤ E_u - 1) ↦
        (by linarith : A * R ^ 2 - B * R ^ μ + D < E_u))).exists
    exact not_lt_of_ge (hu (R • φ)) ((hE_upper R hR).trans_lt hlt)
  exact ⟨hno_min, fun u hmem ↦ hno_min u hmem.2⟩

/-- **Erratum 3 (`\label{lem: theLSCLemmaLoc}`, `main.tex:668-675`)**: for every local admissible
control `g` on `Ω = B_1(0) ⊂ ℝ^3` (including `q = 5 / 2`, `μ = 5 / 2`), the superquadratic
Ambrosetti–Rabinowitz growth `G(x, t) ≥ c₀ |t|^μ` (`μ > 2`) implies `localEnergy g (R • φ) → -∞`
as `R → ∞` for the smooth radial bump `φ`, so no `u ∈ H_0^1(B_1(0))` can ever be a global minimizer
of `localEnergy` (`LocalAdmissiblePairsLiteral` is empty). -/
theorem erratum_local_lsc_global_min_vacuous
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControl Ω_ball3 a₁ a₂ μ r q C g) :
    (∀ u : H1ZeroSpace Ω_ball3,
      ¬ ∀ v : H1ZeroSpace Ω_ball3, localEnergy g u ≤ localEnergy g v) ∧
    (∀ u : H1ZeroSpace Ω_ball3, (u, g) ∉ LocalAdmissiblePairsLiteral Ω_ball3 a₁ a₂ μ r q C) :=
  local_lsc_global_min_vacuous_of_ae bumpH1Zero bumpH1Zero_value_ae hg

end Erratum3

/-! ### 6. Erratum 4: Non-Closedness of Condition `A3` (`lim_{t → 0} g(x, t) / t = 0`) -/

section Erratum4

private def a3Bump (m t : ℝ) : ℝ := m ^ 2 * t ^ 3 / (1 + m ^ 2 * t ^ 2)

private def a3BumpDeriv (m t : ℝ) : ℝ :=
  m ^ 2 * t ^ 2 * (m ^ 2 * t ^ 2 + 3) / (1 + m ^ 2 * t ^ 2) ^ 2

private lemma a3Bump_pos_denom (m t : ℝ) : 0 < 1 + m ^ 2 * t ^ 2 := by positivity

private lemma a3Bump_sub_self (m t : ℝ) : a3Bump m t - t = -t / (1 + m ^ 2 * t ^ 2) := by
  have hd : 1 + m ^ 2 * t ^ 2 ≠ 0 := (a3Bump_pos_denom m t).ne'
  dsimp [a3Bump]; field_simp; ring

private lemma abs_a3Bump_sub_self_le {m : ℝ} (hm : 0 < m) (t : ℝ) :
    |a3Bump m t - t| ≤ 1 / (2 * m) := by
  rw [a3Bump_sub_self, abs_div, abs_neg, abs_of_pos (a3Bump_pos_denom m t),
    div_le_div_iff₀ (a3Bump_pos_denom m t) (by positivity)]
  nlinarith [sq_nonneg (m * |t| - 1), sq_abs t]

private lemma abs_a3Bump_le (m t : ℝ) : |a3Bump m t| ≤ |t| := by
  dsimp [a3Bump]
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg m), abs_pow,
    abs_of_pos (a3Bump_pos_denom m t), div_le_iff₀ (a3Bump_pos_denom m t)]
  have hpow : |t| ^ 3 = |t| * t ^ 2 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, sq_abs]
  rw [hpow]; nlinarith [abs_nonneg t, sq_nonneg (m * t)]

private lemma abs_a3Bump_div_le (m t : ℝ) : |a3Bump m t / t| ≤ m ^ 2 * t ^ 2 := by
  by_cases ht : t = 0
  · simp [ht]
  · have hd : 1 + m ^ 2 * t ^ 2 ≠ 0 := (a3Bump_pos_denom m t).ne'
    have heq : a3Bump m t / t = m ^ 2 * t ^ 2 / (1 + m ^ 2 * t ^ 2) := by
      dsimp [a3Bump]; field_simp
    rw [heq, abs_of_nonneg (by positivity), div_le_iff₀ (a3Bump_pos_denom m t)]
    nlinarith [sq_nonneg (m * t)]

private lemma hasDerivAt_a3Bump (m t : ℝ) : HasDerivAt (a3Bump m) (a3BumpDeriv m t) t := by
  have hd : 1 + m ^ 2 * t ^ 2 ≠ 0 := (a3Bump_pos_denom m t).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ m ^ 2 * s ^ 3) (m ^ 2 * (3 * t ^ 2)) t := by
    simpa using ((hasDerivAt_id t).pow 3).const_mul (m ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + m ^ 2 * s ^ 2) (m ^ 2 * (2 * t)) t := by
    simpa using (((hasDerivAt_id t).pow 2).const_mul (m ^ 2)).const_add 1
  refine (h1.div h2 hd).congr_deriv ?_
  dsimp [a3BumpDeriv]; field_simp; ring

private lemma a3BumpDeriv_nonneg (m t : ℝ) : 0 ≤ a3BumpDeriv m t := by
  dsimp [a3BumpDeriv]; positivity

private lemma a3BumpDeriv_le (m t : ℝ) : a3BumpDeriv m t ≤ 9 / 8 := by
  dsimp [a3BumpDeriv]
  rw [div_le_iff₀ (sq_pos_of_pos (a3Bump_pos_denom m t))]
  nlinarith [sq_nonneg (m ^ 2 * t ^ 2 - 3)]

private lemma abs_a3BumpDeriv_sub_one_le_one (m t : ℝ) : |a3BumpDeriv m t - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a3BumpDeriv_nonneg m t], by linarith [a3BumpDeriv_le m t]⟩

private lemma abs_a3BumpDeriv_sub_one_le_inv (m t : ℝ) :
    |a3BumpDeriv m t - 1| ≤ 1 / (1 + m ^ 2 * t ^ 2) := by
  have hd_pos : 0 < 1 + m ^ 2 * t ^ 2 := a3Bump_pos_denom m t
  have hd : 1 + m ^ 2 * t ^ 2 ≠ 0 := hd_pos.ne'
  have heq : a3BumpDeriv m t - 1 = (m ^ 2 * t ^ 2 - 1) / (1 + m ^ 2 * t ^ 2) ^ 2 := by
    dsimp [a3BumpDeriv]; field_simp; ring
  rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hd_pos),
    div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
  have habs : |m ^ 2 * t ^ 2 - 1| ≤ 1 + m ^ 2 * t ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (m * t)], by nlinarith [sq_nonneg (m * t)]⟩
  nlinarith [sq_nonneg (1 + m ^ 2 * t ^ 2)]

private lemma contDiff_a3Bump (m : ℝ) : ContDiff ℝ 1 (a3Bump m) := by
  have hnum : ContDiff ℝ 1 (fun t : ℝ ↦ m ^ 2 * t ^ 3) :=
    contDiff_const.mul (contDiff_id.pow 3)
  have hden : ContDiff ℝ 1 (fun t : ℝ ↦ 1 + m ^ 2 * t ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  exact hnum.div hden (fun t ↦ (a3Bump_pos_denom m t).ne')

private lemma antiderivG_a3Bump_bounds (m : ℝ) (x : E3) (t : ℝ) :
    0 ≤ antiderivG (fun _ s ↦ a3Bump m s) x t ∧
      antiderivG (fun _ s ↦ a3Bump m s) x t ≤ t ^ 2 / 2 := by
  have hcont : Continuous (fun s : ℝ ↦ a3Bump m s) := (contDiff_a3Bump m).continuous
  have hint_t : (∫ s in (0 : ℝ)..t, s) = t ^ 2 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := fun s _ ↦ by
      simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t)]
    ring
  rw [antiderivG_def]
  rcases le_total 0 t with ht | ht
  · refine ⟨intervalIntegral.integral_nonneg ht fun s hs ↦ ?_, ?_⟩
    · dsimp [a3Bump]; have hs0 : 0 ≤ s := hs.1; positivity
    · rw [← hint_t]
      refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
        (continuous_id.intervalIntegrable 0 t) fun s hs ↦ ?_
      exact (le_abs_self _).trans ((abs_a3Bump_le m s).trans_eq (abs_of_nonneg hs.1))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have hneg_nonneg : ∀ s ∈ Icc t 0, 0 ≤ -a3Bump m s := fun s hs ↦ by
      have hs0 : s ≤ 0 := hs.2
      have hle : a3Bump m s ≤ 0 := by
        dsimp [a3Bump]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) (Odd.pow_nonpos (by decide) hs0))
          (a3Bump_pos_denom m s).le
      linarith
    refine ⟨intervalIntegral.integral_nonneg ht hneg_nonneg, ?_⟩
    have hint_neg : (∫ s in t..(0 : ℝ), -s) = t ^ 2 / 2 := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm, hint_t]
      ring
    rw [← hint_neg]
    refine intervalIntegral.integral_mono_on ht (hcont.neg.intervalIntegrable t 0)
      (continuous_id.neg.intervalIntegrable t 0) fun s hs ↦ ?_
    have habs := abs_a3Bump_le m s
    rw [abs_of_nonpos (by linarith [hneg_nonneg s hs]), abs_of_nonpos hs.2] at habs
    exact habs

private lemma abs_le_one_add_rpow (t : ℝ) : |t| ≤ 1 + |t| ^ (3 / 2 : ℝ) := by
  by_cases ht : |t| ≤ 1
  · linarith [Real.rpow_nonneg (abs_nonneg t) (3 / 2 : ℝ)]
  · push Not at ht
    have hle : |t| ^ (1 : ℝ) ≤ |t| ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num)
    rw [Real.rpow_one] at hle; linarith

private lemma lp5_tendsto_zero_of_integral_rpow {E : Type} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = ENNReal.ofReal 5)
    {μ : Measure (WithLp 2 (E3 × ℝ))} [IsFiniteMeasure μ]
    (f : ℕ → Lp E p μ)
    (hint_lim : Tendsto (fun k : ℕ ↦ ∫ z, ‖f k z‖ ^ (5 : ℝ) ∂μ) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  subst hp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp0 : (ENNReal.ofReal 5 : ℝ≥0∞) ≠ 0 := by simp
  have hptop : (ENNReal.ofReal 5 : ℝ≥0∞) ≠ ∞ := by simp
  have hnorm_eq : ∀ k : ℕ, ‖f k‖ = (∫ z, ‖f k z‖ ^ (5 : ℝ) ∂μ) ^ (1 / 5 : ℝ) := fun k ↦ by
    rw [Lp.norm_def,
      MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
        (Lp.aestronglyMeasurable (f k)),
      ENNReal.toReal_ofReal (by norm_num)]
    have hint : Integrable (fun z ↦ ‖f k z‖ ^ (5 : ℝ)) μ := by
      simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5)] using
        ((Lp.memLp (f k)).norm_rpow hp0 hptop).integrable le_rfl
    have hlin : (∫⁻ z, ‖f k z‖ₑ ^ (5 : ℝ) ∂μ) =
        ENNReal.ofReal (∫ z, ‖f k z‖ ^ (5 : ℝ) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hlin, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div]
  simp_rw [hnorm_eq]
  rw [← Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)]
  change Tendsto ((fun x : ℝ ↦ x ^ (1 / 5 : ℝ)) ∘ fun k ↦ ∫ z, ‖f k z‖ ^ (5 : ℝ) ∂μ)
    atTop (𝓝 ((0 : ℝ) ^ (1 / 5 : ℝ)))
  exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).tendsto 0).comp hint_lim

private lemma exists_a3Bump_w1p_seq (M : ℝ) (hM : 0 < M) :
    let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let sndL : WithLp 2 (E3 × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E3 ℝ
    let e_t : WithLp 2 (E3 × ℝ) := (InnerProductSpace.toDual ℝ (WithLp 2 (E3 × ℝ))).symm sndL
    let muCyl : Measure (WithLp 2 (E3 × ℝ)) :=
      volume.restrict (MeasureTheory.cylinderOpen Ω_ball3 M : Set (WithLp 2 (E3 × ℝ)))
    ∃ uSeq : ℕ → TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
      ∃ uLin : TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        (∀ k : ℕ, ‖uSeq k‖ ≤
            (M + (9 / 8) * ‖e_t‖) * (muCyl Set.univ).toReal ^ (1 / 5 : ℝ) ∧
          TauCeti.W1p.value (uSeq k) =ᵐ[muCyl]
            fun z : WithLp 2 (E3 × ℝ) ↦ a3Bump ((k : ℝ) + 1) z.snd) ∧
        TauCeti.W1p.value uLin =ᵐ[muCyl] (fun z : WithLp 2 (E3 × ℝ) ↦ z.snd) ∧
        Tendsto uSeq atTop (𝓝 uLin) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let sndL : WithLp 2 (E3 × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E3 ℝ
  let e_t : WithLp 2 (E3 × ℝ) := (InnerProductSpace.toDual ℝ (WithLp 2 (E3 × ℝ))).symm sndL
  let muCyl : Measure (WithLp 2 (E3 × ℝ)) :=
    volume.restrict (MeasureTheory.cylinderOpen Ω_ball3 M : Set (WithLp 2 (E3 × ℝ)))
  have hfin_cyl : IsFiniteMeasure muCyl := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [MeasureTheory.coe_cylinderOpen]
    exact (MeasureTheory.isBounded_truncatedCylinderSet Metric.isBounded_ball M).measure_lt_top.ne
  have hK_comp : IsCompact (closure (MeasureTheory.cylinderOpen Ω_ball3 M :
      Set (WithLp 2 (E3 × ℝ)))) := by
    rw [MeasureTheory.coe_cylinderOpen]
    exact (MeasureTheory.isBounded_truncatedCylinderSet Metric.isBounded_ball M).isCompact_closure
  have hex_uSeq : ∀ k : ℕ,
      ∃ u : TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        TauCeti.W1p.value u =ᵐ[muCyl]
          (fun z : WithLp 2 (E3 × ℝ) ↦ a3Bump ((k : ℝ) + 1) (sndL z)) ∧
        TauCeti.W1p.gradient u =ᵐ[muCyl]
          _root_.gradient (fun z : WithLp 2 (E3 × ℝ) ↦ a3Bump ((k : ℝ) + 1) (sndL z)) := fun k ↦
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
      ((contDiff_a3Bump ((k : ℝ) + 1)).comp sndL.contDiff).contDiffOn
      hK_comp subset_closure (Set.subset_univ _)
  have hex_uLin :
      ∃ u : TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        TauCeti.W1p.value u =ᵐ[muCyl] (fun z : WithLp 2 (E3 × ℝ) ↦ sndL z) ∧
        TauCeti.W1p.gradient u =ᵐ[muCyl]
          _root_.gradient (fun z : WithLp 2 (E3 × ℝ) ↦ sndL z) :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
      sndL.contDiff.contDiffOn hK_comp subset_closure (Set.subset_univ _)
  have hgrad_uSeq : ∀ (m : ℝ) (z : WithLp 2 (E3 × ℝ)),
      _root_.gradient (fun w : WithLp 2 (E3 × ℝ) ↦ a3Bump m (sndL w)) z =
        a3BumpDeriv m z.snd • e_t := fun m z ↦ by
    have hf : HasFDerivAt (fun w : WithLp 2 (E3 × ℝ) ↦ a3Bump m (sndL w))
        (a3BumpDeriv m z.snd • sndL) z :=
      (hasDerivAt_a3Bump m (sndL z)).comp_hasFDerivAt z sndL.hasFDerivAt
    rw [_root_.gradient, hf.fderiv, map_smul]
  have hgrad_uLin : ∀ z : WithLp 2 (E3 × ℝ),
      _root_.gradient (fun w : WithLp 2 (E3 × ℝ) ↦ sndL w) z = e_t := fun z ↦ by
    rw [_root_.gradient, sndL.fderiv]
  let uSeq : ℕ → TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5) :=
    fun k ↦ Classical.choose (hex_uSeq k)
  let uLin := Classical.choose hex_uLin
  refine ⟨uSeq, uLin, fun k ↦ ⟨?_, (Classical.choose_spec (hex_uSeq k)).1⟩,
    (Classical.choose_spec hex_uLin).1, ?_⟩
  · obtain ⟨hu_val, hu_grad⟩ := Classical.choose_spec (hex_uSeq k)
    have hval_le : ‖TauCeti.W1p.value (uSeq k)‖ ≤ M * (muCyl Set.univ).toReal ^ (1 / 5 : ℝ) := by
      have hae : ∀ᵐ z ∂muCyl, ‖TauCeti.W1p.value (uSeq k) z‖ ≤ M := by
        filter_upwards [hu_val,
          ae_restrict_mem (MeasureTheory.cylinderOpen Ω_ball3 M).isOpen.measurableSet]
          with z hz1 hz2
        rw [hz1, Real.norm_eq_abs]
        have hz_snd : |z.snd| ≤ M := (abs_lt.mpr (MeasureTheory.mem_cylinderOpen.mp hz2).2).le
        exact (abs_a3Bump_le ((k : ℝ) + 1) z.snd).trans hz_snd
      have hlp := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal 5) (μ := muCyl)
        (Lp.aestronglyMeasurable (TauCeti.W1p.value (uSeq k))) hae
      rw [ENNReal.toReal_ofReal (by norm_num)] at hlp
      rw [Lp.norm_def, one_div]
      have hne_top : muCyl Set.univ ^ (5 : ℝ)⁻¹ * ENNReal.ofReal M ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (measure_ne_top muCyl _)) ENNReal.ofReal_ne_top
      have hconv := ENNReal.toReal_mono hne_top hlp
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, ← ENNReal.toReal_rpow] at hconv
      exact hconv.trans_eq (mul_comm _ _)
    have hgrad_le : ‖TauCeti.W1p.gradient (uSeq k)‖ ≤
        ((9 / 8) * ‖e_t‖) * (muCyl Set.univ).toReal ^ (1 / 5 : ℝ) := by
      have hae : ∀ᵐ z ∂muCyl, ‖TauCeti.W1p.gradient (uSeq k) z‖ ≤ (9 / 8) * ‖e_t‖ := by
        filter_upwards [hu_grad] with z hz
        rw [hz, hgrad_uSeq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (a3BumpDeriv_nonneg ((k : ℝ) + 1) z.snd)]
        exact mul_le_mul_of_nonneg_right (a3BumpDeriv_le ((k : ℝ) + 1) z.snd) (norm_nonneg e_t)
      have hlp := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal 5) (μ := muCyl)
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (uSeq k))) hae
      rw [ENNReal.toReal_ofReal (by norm_num)] at hlp
      rw [Lp.norm_def, one_div]
      have hne_top : muCyl Set.univ ^ (5 : ℝ)⁻¹ * ENNReal.ofReal (9 / 8 * ‖e_t‖) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (measure_ne_top muCyl _)) ENNReal.ofReal_ne_top
      have hconv := ENNReal.toReal_mono hne_top hlp
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at hconv
      exact hconv.trans_eq (mul_comm _ _)
    calc ‖uSeq k‖ ≤ ‖TauCeti.W1p.value (uSeq k)‖ + ‖TauCeti.W1p.gradient (uSeq k)‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient (uSeq k)
      _ ≤ (M + (9 / 8) * ‖e_t‖) * (muCyl Set.univ).toReal ^ (1 / 5 : ℝ) := by linarith
  · rw [TauCeti.W1p.tendsto_iff_value_gradient]
    have hsnd_ne : ∀ᵐ z ∂muCyl, z.snd ≠ 0 := by
      refine ae_restrict_of_ae (ae_iff.mpr ?_)
      have hpre : {z : WithLp 2 (E3 × ℝ) | ¬ z.snd ≠ 0} =
          (@WithLp.ofLp 2 (E3 × ℝ)) ⁻¹' ((Set.univ : Set E3) ×ˢ ({0} : Set ℝ)) := by
        ext z; simp
      rw [hpre, (WithLp.volume_preserving_ofLp (U := E3) (V := ℝ)).measure_preimage
        (MeasurableSet.univ.prod (MeasurableSet.singleton 0)).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hall_val := ae_all_iff.mpr fun k : ℕ ↦ (Classical.choose_spec (hex_uSeq k)).1
    have hall_sub_val := ae_all_iff.mpr fun k : ℕ ↦
      Lp.coeFn_sub (TauCeti.W1p.value (uSeq k)) (TauCeti.W1p.value uLin)
    have hall_grad := ae_all_iff.mpr fun k : ℕ ↦ (Classical.choose_spec (hex_uSeq k)).2
    have hall_sub_grad := ae_all_iff.mpr fun k : ℕ ↦
      Lp.coeFn_sub (TauCeti.W1p.gradient (uSeq k)) (TauCeti.W1p.gradient uLin)
    refine ⟨?_, ?_⟩
    · refine tendsto_sub_nhds_zero_iff.mp
        (lp5_tendsto_zero_of_integral_rpow rfl
          (fun k ↦ TauCeti.W1p.value (uSeq k) - TauCeti.W1p.value uLin) ?_)
      have hzero_int : (∫ _ : WithLp 2 (E3 × ℝ), (0 : ℝ) ∂muCyl) = 0 := integral_zero _ _
      rw [← hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ (5 : ℝ))
        (fun k ↦ (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable
            (TauCeti.W1p.value (uSeq k) - TauCeti.W1p.value uLin)).norm)
        (integrable_const _) (fun k ↦ ?_) ?_
      · filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (uSeq k)) (TauCeti.W1p.value uLin),
          (Classical.choose_spec (hex_uSeq k)).1, (Classical.choose_spec hex_uLin).1,
          ae_restrict_mem (MeasureTheory.cylinderOpen Ω_ball3 M).isOpen.measurableSet]
          with z hz0 hz1 hz2 hz3
        rw [hz0, Pi.sub_apply, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hz1, hz2, Real.norm_eq_abs]
        have hz_snd : |z.snd| ≤ M := (abs_lt.mpr (MeasureTheory.mem_cylinderOpen.mp hz3).2).le
        have hdiff : |a3Bump ((k : ℝ) + 1) z.snd - z.snd| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [abs_a3Bump_le ((k : ℝ) + 1) z.snd])
        exact Real.rpow_le_rpow (abs_nonneg _) hdiff (by norm_num)
      · filter_upwards [hall_sub_val, hall_val, (Classical.choose_spec hex_uLin).1]
          with z hzSub hzSeq hzLin
        have hlim_base : Tendsto (fun k : ℕ ↦ |a3Bump ((k : ℝ) + 1) z.snd - z.snd|) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ abs_nonneg _)
            (fun k ↦ abs_a3Bump_sub_self_le (by positivity) z.snd)
            (by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (Filter.Tendsto.const_mul_atTop (by norm_num)
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        have hpt : (fun k : ℕ ↦
            ‖(TauCeti.W1p.value (uSeq k) - TauCeti.W1p.value uLin) z‖ ^ (5 : ℝ)) =
            ((fun x : ℝ ↦ x ^ (5 : ℝ)) ∘ fun k : ℕ ↦ |a3Bump ((k : ℝ) + 1) z.snd - z.snd|) := by
          ext k; simp only [Function.comp_apply]
          rw [hzSub k, Pi.sub_apply, hzSeq k, hzLin, Real.norm_eq_abs]; rfl
        rw [hpt, ← Real.zero_rpow (by norm_num : (5 : ℝ) ≠ 0)]
        change Tendsto ((fun x : ℝ ↦ x ^ (5 : ℝ)) ∘ fun k : ℕ ↦ _) atTop (𝓝 ((0 : ℝ) ^ (5 : ℝ)))
        exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5)).tendsto 0).comp hlim_base
    · refine tendsto_sub_nhds_zero_iff.mp
        (lp5_tendsto_zero_of_integral_rpow rfl
          (fun k ↦ TauCeti.W1p.gradient (uSeq k) - TauCeti.W1p.gradient uLin) ?_)
      have hzero_int : (∫ _ : WithLp 2 (E3 × ℝ), (0 : ℝ) ∂muCyl) = 0 := integral_zero _ _
      rw [← hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖e_t‖ ^ (5 : ℝ))
        (fun k ↦ (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable
            (TauCeti.W1p.gradient (uSeq k) - TauCeti.W1p.gradient uLin)).norm)
        (integrable_const _) (fun k ↦ ?_) ?_
      · filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (uSeq k)) (TauCeti.W1p.gradient uLin),
          (Classical.choose_spec (hex_uSeq k)).2, (Classical.choose_spec hex_uLin).2]
          with z hz0 hz1 hz2
        rw [hz0, Pi.sub_apply, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hz1, hz2, hgrad_uSeq, hgrad_uLin]
        nth_rw 2 [← one_smul ℝ e_t]
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        calc |a3BumpDeriv ((k : ℝ) + 1) z.snd - 1| * ‖e_t‖ ≤ 1 * ‖e_t‖ :=
              mul_le_mul_of_nonneg_right
                (abs_a3BumpDeriv_sub_one_le_one ((k : ℝ) + 1) z.snd) (norm_nonneg e_t)
          _ = ‖e_t‖ := one_mul _
      · filter_upwards [hall_sub_grad, hall_grad, (Classical.choose_spec hex_uLin).2, hsnd_ne]
          with z hzSub hzSeq hzLin hz0
        have hlim_der : Tendsto (fun k : ℕ ↦ |a3BumpDeriv ((k : ℝ) + 1) z.snd - 1|) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ abs_nonneg _)
            (fun k ↦ abs_a3BumpDeriv_sub_one_le_inv ((k : ℝ) + 1) z.snd)
            (by
              have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * z.snd ^ 2) atTop atTop :=
                ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const
                  (sq_pos_of_ne_zero hz0)
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_atTop_add_const_left atTop (1 : ℝ) hsq))
        have hpt : (fun k : ℕ ↦
            ‖(TauCeti.W1p.gradient (uSeq k) - TauCeti.W1p.gradient uLin) z‖ ^ (5 : ℝ)) =
            ((fun x : ℝ ↦ x ^ (5 : ℝ)) ∘
              fun k : ℕ ↦ |a3BumpDeriv ((k : ℝ) + 1) z.snd - 1| * ‖e_t‖) := by
          ext k; simp only [Function.comp_apply]
          rw [hzSub k, Pi.sub_apply, hzSeq k, hzLin, hgrad_uSeq, hgrad_uLin]
          nth_rw 2 [← one_smul ℝ e_t]
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        rw [hpt, ← Real.zero_rpow (by norm_num : (5 : ℝ) ≠ 0)]
        change Tendsto ((fun x : ℝ ↦ x ^ (5 : ℝ)) ∘ fun k : ℕ ↦ _) atTop (𝓝 ((0 : ℝ) ^ (5 : ℝ)))
        exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5)).tendsto 0).comp
          (by simpa using hlim_der.mul_const ‖e_t‖)

/-- **Erratum 4 (`\label{eq: closedAndConvexUnifConvEq2}`, `main.tex:590, 603`)**: for
`g_k(x, t) := (k + 1)^2 t^3 / (1 + (k + 1)^2 t^2) + 10 |t|^{1/2} t` on `Ω = B_1(0) ⊂ ℝ^3`
(`s = 1 / 2`, `q = 5 / 2`, `r = 5`, `μ = 9 / 4`, `a₁ = 1`, `a₂ = 11`), every `g_k` satisfies all
conditions `A1`–`A4` (even with fixed `ω₀ = 4` and `c₀ = 1`) and converges strongly in
`W^{1,5}(B_1(0) × (-M, M))` and uniformly on `B_1(0) × (-M, M)` for every `M > 0` to
`g_∞(x, t) := t + 10 |t|^{1/2} t`, yet `g_∞` violates `A3` (`lim_{t → 0} g_∞(x, t) / t = 1 ≠ 0`),
refuting the Moore–Osgood limit interchange `\eqref{eq: closedAndConvexUnifConvEq2}` in Lemmas 3.1
and 3.2. -/
theorem erratum_a3_not_closed :
    let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let gSeq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun k _ t ↦ ((k : ℝ) + 1) ^ 2 * t ^ 3 / (1 + ((k : ℝ) + 1) ^ 2 * t ^ 2) +
        10 * (|t| ^ (1 / 2 : ℝ) * t)
    let gLim : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ t ↦ t + 10 * (|t| ^ (1 / 2 : ℝ) * t)
    ∃ C : ℝ → ℝ,
      (∀ M > 0, 0 < C M) ∧
      (∀ k : ℕ, IsAdmissibleControl Ω_ball3 (1 / 2) 1 11 (9 / 4) 5 (5 / 2) C (gSeq k)) ∧
      (∀ k : ℕ, IsLocalAdmissibleControl Ω_ball3 1 11 (9 / 4) 5 (5 / 2) C (gSeq k)) ∧
      (∀ M > 0, ∃ wSeq : ℕ →
          TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        ∃ wLim :
          TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        (∀ k : ℕ, ‖wSeq k‖ ≤ C M ∧ TauCeti.W1p.value (wSeq k) =ᵐ[volume.restrict
            (MeasureTheory.cylinderOpen Ω_ball3 M : Set _)]
            fun z ↦ gSeq k z.fst z.snd) ∧
        (‖wLim‖ ≤ C M ∧ TauCeti.W1p.value wLim =ᵐ[volume.restrict
            (MeasureTheory.cylinderOpen Ω_ball3 M : Set _)]
            fun z ↦ gLim z.fst z.snd) ∧
        Tendsto wSeq atTop (𝓝 wLim)) ∧
      (∀ M > 0, TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin 3) × ℝ) ↦ gSeq k p.1 p.2)
        (fun p ↦ gLim p.1 p.2) atTop
        ((Ω_ball3 : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.Ioo (-M) M)) ∧
      ¬ IsAdmissibleControl Ω_ball3 (1 / 2) 1 11 (9 / 4) 5 (5 / 2) C gLim ∧
      ¬ IsLocalAdmissibleControl Ω_ball3 1 11 (9 / 4) 5 (5 / 2) C gLim ∧
      (∀ δ : ℝ → ℝ,
        ¬ IsAdmissibleControlRepaired Ω_ball3 (1 / 2) 1 11 (9 / 4) 5 (5 / 2) 4 1 δ C gLim) ∧
      (∀ δ : ℝ → ℝ,
        ¬ IsLocalAdmissibleControlRepaired Ω_ball3 1 11 (9 / 4) 5 (5 / 2) 4 1 δ C gLim) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let gSeq : ℕ → E3 → ℝ → ℝ := fun k _ t ↦ a3Bump ((k : ℝ) + 1) t + 10 * powerNonlin t
  let gLim : E3 → ℝ → ℝ := fun _ t ↦ t + 10 * powerNonlin t
  let sndL : WithLp 2 (E3 × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E3 ℝ
  let e_t : WithLp 2 (E3 × ℝ) := (InnerProductSpace.toDual ℝ (WithLp 2 (E3 × ℝ))).symm sndL
  let muCyl : ℝ → Measure (WithLp 2 (E3 × ℝ)) := fun M ↦
    volume.restrict (MeasureTheory.cylinderOpen Ω_ball3 M : Set (WithLp 2 (E3 × ℝ)))
  have hex_wPow : ∀ M : ℝ, 0 < M →
      ∃ w : TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
        TauCeti.W1p.value w =ᵐ[muCyl M] fun z ↦ 10 * powerNonlin z.snd := fun M _ ↦
    MeasureTheory.exists_w1p_cylinder_of_contDiff
      (Ω := Ω_ball3) (M := M) (r := 5) (g := fun p ↦ 10 * powerNonlin p.2)
      Metric.isBounded_ball (contDiff_const.mul contDiff_cylinder_powerNonlin)
  let C : ℝ → ℝ := fun M ↦
    if hM : 0 < M then
      (M + (9 / 8) * ‖e_t‖) * ((muCyl M) Set.univ).toReal ^ (1 / 5 : ℝ) +
        ‖Classical.choose (Classical.choose_spec (exists_a3Bump_w1p_seq M hM))‖ +
        ‖Classical.choose (hex_wPow M hM)‖ + 1
    else 1
  have hC_pos : ∀ M > 0, 0 < C M := fun M hM ↦ by
    dsimp [C]; rw [dite_eq_left hM]; positivity
  have hwSeq_prop : ∀ M > 0, ∃ wSeq : ℕ →
      TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
      ∃ wLim :
        TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω_ball3 M) (ENNReal.ofReal 5),
      (∀ k : ℕ, ‖wSeq k‖ ≤ C M ∧ TauCeti.W1p.value (wSeq k) =ᵐ[muCyl M]
          fun z ↦ gSeq k z.fst z.snd) ∧
      (‖wLim‖ ≤ C M ∧ TauCeti.W1p.value wLim =ᵐ[muCyl M]
          fun z ↦ gLim z.fst z.snd) ∧
      Tendsto wSeq atTop (𝓝 wLim) := fun M hM ↦ by
    let uSeq := Classical.choose (exists_a3Bump_w1p_seq M hM)
    let uLin := Classical.choose (Classical.choose_spec (exists_a3Bump_w1p_seq M hM))
    obtain ⟨huSeq_prop, huLin_val, hu_tendsto⟩ :=
      Classical.choose_spec (Classical.choose_spec (exists_a3Bump_w1p_seq M hM))
    let wPow := Classical.choose (hex_wPow M hM)
    have hC_eq : C M =
        (M + (9 / 8) * ‖e_t‖) * ((muCyl M) Set.univ).toReal ^ (1 / 5 : ℝ) +
          ‖uLin‖ + ‖wPow‖ + 1 := dite_eq_left hM
    have hnonneg :
        0 ≤ (M + (9 / 8) * ‖e_t‖) * ((muCyl M) Set.univ).toReal ^ (1 / 5 : ℝ) := by
      positivity
    refine ⟨fun k ↦ uSeq k + wPow, uLin + wPow, fun k ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · calc ‖uSeq k + wPow‖ ≤ ‖uSeq k‖ + ‖wPow‖ := norm_add_le _ _
        _ ≤ C M := by linarith [(huSeq_prop k).1, norm_nonneg uLin, hC_eq]
    · rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.value (uSeq k)) (TauCeti.W1p.value wPow),
        (huSeq_prop k).2, Classical.choose_spec (hex_wPow M hM)] with z hz1 hz2 hz3
      rw [hz1, Pi.add_apply, hz2, hz3]
    · calc ‖uLin + wPow‖ ≤ ‖uLin‖ + ‖wPow‖ := norm_add_le _ _
        _ ≤ C M := by linarith [hnonneg, hC_eq]
    · rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.value uLin) (TauCeti.W1p.value wPow),
        huLin_val, Classical.choose_spec (hex_wPow M hM)] with z hz1 hz2 hz3
      rw [hz1, Pi.add_apply, hz2, hz3]
    · exact hu_tendsto.add_const wPow
  have hcore : ∀ k : ℕ, IsControlCore Ω_ball3 1 11 (9 / 4) 5 (5 / 2) C (gSeq k) := fun k ↦ by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hC_pos,
      (((contDiff_a3Bump ((k : ℝ) + 1)).continuous.comp continuous_snd).add
        (continuous_const.mul (continuous_powerNonlin.comp continuous_snd))).continuousOn,
      fun _ M hM ↦ ?_, fun x _ t ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨wSeq, _, hwSeq, _, _⟩ := hwSeq_prop M hM
      exact ⟨wSeq k, (hwSeq k).1, (hwSeq k).2⟩
    · dsimp [gSeq, powerNonlin]
      have hpow : |t| ^ ((5 / 2 : ℝ) - 1) = |t| ^ (3 / 2 : ℝ) := by norm_num
      have hpow2 : |t| ^ (1 / 2 : ℝ) * |t| = |t| ^ (3 / 2 : ℝ) := by
        by_cases ht : t = 0
        · simp [ht, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        · rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
            Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]
      rw [hpow]
      calc |a3Bump ((k : ℝ) + 1) t + 10 * (|t| ^ (1 / 2 : ℝ) * t)|
          ≤ |a3Bump ((k : ℝ) + 1) t| + |10 * (|t| ^ (1 / 2 : ℝ) * t)| := abs_add_le _ _
        _ ≤ |t| + 10 * |t| ^ (3 / 2 : ℝ) :=
          add_le_add (abs_a3Bump_le ((k : ℝ) + 1) t)
            (by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), hpow2])
        _ ≤ 1 + 11 * |t| ^ (3 / 2 : ℝ) := by linarith [abs_le_one_add_rpow t]
    · let m : ℝ := (k : ℝ) + 1
      have hm_pos : 0 < m := by positivity
      refine ⟨min 1 (min (Real.sqrt (ε / (2 * m ^ 2))) ((ε / 20) ^ 2)),
        lt_min zero_lt_one (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)),
        fun x _ t ht0 ht_lt ↦ ?_⟩
      dsimp [gSeq, powerNonlin]
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hdiv : (a3Bump m t + 10 * (|t| ^ (1 / 2 : ℝ) * t)) / t =
          a3Bump m t / t + 10 * |t| ^ (1 / 2 : ℝ) := by
        rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ ht0]
      rw [hdiv]
      have h1_lt : |a3Bump m t / t| < ε / 2 := by
        have ht_sq : |t| < Real.sqrt (ε / (2 * m ^ 2)) :=
          lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_left _ _))
        calc |a3Bump m t / t| ≤ m ^ 2 * t ^ 2 := abs_a3Bump_div_le m t
          _ = m ^ 2 * |t| ^ 2 := by rw [sq_abs]
          _ < m ^ 2 * (Real.sqrt (ε / (2 * m ^ 2))) ^ 2 := by gcongr
          _ = ε / 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp
      have h2_lt : |10 * |t| ^ (1 / 2 : ℝ)| < ε / 2 := by
        have ht_rpow : |t| < (ε / 20) ^ 2 :=
          lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_of_nonneg (Real.rpow_nonneg habs_pos.le _)]
        have hr : |t| ^ (1 / 2 : ℝ) < ε / 20 :=
          (Real.rpow_lt_rpow (abs_nonneg t) ht_rpow (by norm_num)).trans_eq
            (by rw [← Real.rpow_natCast (ε / 20) 2, ← Real.rpow_mul (by positivity)]; norm_num)
        linarith
      exact (abs_add_le _ _).trans_lt (by linarith)
  have har_k : ∀ k : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ (Ω_ball3 : Set E3), ∀ t : ℝ, ω ≤ |t| →
      0 < (9 / 4 : ℝ) * antiderivG (gSeq k) x t ∧
        (9 / 4 : ℝ) * antiderivG (gSeq k) x t ≤ t * gSeq k x t := fun k ↦ by
    refine ⟨4, by norm_num, fun x _ t ht ↦ ?_⟩
    let m : ℝ := (k : ℝ) + 1
    have hG_split : antiderivG (gSeq k) x t =
        antiderivG (fun _ s ↦ a3Bump m s) x t + 10 * ((2 / 5 : ℝ) * |t| ^ (5 / 2 : ℝ)) := by
      rw [antiderivG_def, intervalIntegral.integral_add
        ((contDiff_a3Bump m).continuous.intervalIntegrable 0 t)
        ((continuous_powerNonlin.const_mul 10).intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul]
      exact congrArg₂ (· + 10 * ·) rfl (antiderivG_powerNonlin x t)
    obtain ⟨hGb0, hGb2⟩ := antiderivG_a3Bump_bounds m x t
    have ht_pos : 0 < |t| := lt_of_lt_of_le (by norm_num) ht
    have htb_nonneg : 0 ≤ t * a3Bump m t := by
      dsimp [a3Bump]
      have heq : t * (m ^ 2 * t ^ 3 / (1 + m ^ 2 * t ^ 2)) =
          m ^ 2 * (t ^ 2) ^ 2 / (1 + m ^ 2 * t ^ 2) := by ring
      rw [heq]; positivity
    have ht_half : (2 : ℝ) ≤ |t| ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ |t| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
    have ht_52 : |t| ^ (5 / 2 : ℝ) = t ^ 2 * |t| ^ (1 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_two, sq_abs]
    have hquad_le : (9 / 8 : ℝ) * t ^ 2 ≤ |t| ^ (5 / 2 : ℝ) := by
      rw [ht_52]; nlinarith [sq_nonneg t]
    rw [hG_split]; dsimp [gSeq]
    refine ⟨by nlinarith [Real.rpow_pos_of_pos ht_pos (5 / 2 : ℝ)], ?_⟩
    have hmul_eq : t * (a3Bump m t + 10 * powerNonlin t) =
        t * a3Bump m t + 10 * |t| ^ (5 / 2 : ℝ) := by
      rw [mul_add, mul_left_comm, mul_comm t (powerNonlin t), powerNonlin_mul_self]
    rw [hmul_eq]; linarith
  have hunif : ∀ M > 0, TendstoUniformlyOn (fun k (p : E3 × ℝ) ↦ gSeq k p.1 p.2)
      (fun p ↦ gLim p.1 p.2) atTop ((Ω_ball3 : Set E3) ×ˢ Set.Ioo (-M) M) := fun M _ ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with k hk p _
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
    rw [Real.dist_eq, abs_sub_comm]; dsimp [gSeq, gLim]
    have hsub : a3Bump ((k : ℝ) + 1) p.2 + 10 * powerNonlin p.2 - (p.2 + 10 * powerNonlin p.2) =
        a3Bump ((k : ℝ) + 1) p.2 - p.2 := by ring
    rw [hsub]
    exact (abs_a3Bump_sub_self_le (by positivity) p.2).trans_lt hk
  have ha3_fail : ¬ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ (Ω_ball3 : Set E3), ∀ t : ℝ, t ≠ 0 →
      |t| < δ → |gLim x t / t| < ε := fun ha3 ↦ by
    obtain ⟨δ, hδ, hbound⟩ := ha3 (1 / 2) (by norm_num)
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_lt : |t| < δ := by
      rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (by linarith)
    have hlt := hbound 0 (Metric.mem_ball_self zero_lt_one) t ht_pos.ne' ht_lt
    dsimp [gLim, powerNonlin] at hlt
    have hdiv : (t + 10 * (|t| ^ (1 / 2 : ℝ) * t)) / t = 1 + 10 * |t| ^ (1 / 2 : ℝ) := by
      rw [add_div, div_self ht_pos.ne', ← mul_assoc, mul_div_cancel_right₀ _ ht_pos.ne']
    rw [hdiv, abs_of_pos (by positivity)] at hlt
    linarith [Real.rpow_nonneg (abs_nonneg t) (1 / 2 : ℝ)]
  refine ⟨C, hC_pos, fun k ↦ ⟨?_, hcore k, har_k k⟩, fun k ↦ ⟨?_, hcore k, har_k k⟩,
    hwSeq_prop, hunif, fun ⟨_, h1, _⟩ ↦ ha3_fail h1.2.2.2.2.2.2.2.2.2,
    fun ⟨_, h1, _⟩ ↦ ha3_fail h1.2.2.2.2.2.2.2.2.2,
    fun _ ⟨_, _, _, h1, _, _⟩ ↦ ha3_fail h1.2.2.2.2.2.2.2.2.2,
    fun _ ⟨_, _, _, h1, _, _⟩ ↦ ha3_fail h1.2.2.2.2.2.2.2.2.2⟩
  · rw [sobolevCritFrac_def]; norm_num
  · rw [sobolevCritLoc_def]; norm_num

end Erratum4

end Papers.arxiv_2408_09586

end
