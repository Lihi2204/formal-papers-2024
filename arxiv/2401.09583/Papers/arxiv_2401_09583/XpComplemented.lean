module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09583.XpwFactorization
public import PaperLib.MeasureTheory.Function.DistributionalIso.OrthogonalFactor
public import PaperLib.Probability.Moments.RosenthalSymmetric
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Orthogonal Complementation of `X_p` in `L_p[0,1]` and Dual Realization of `X_{q,w}`

This module formalizes Section 3 (Theorem `\label{Xp is orth complem}` and the realization of the
dual spaces `X_{q,w}` in `L_q[0,1]`) of arXiv:2401.09583 under standard Lean axioms:

1. **Symmetric three-valued realization on `[0, 1]`**: Using `step3` and the measure-preserving
   lifting map `unitInterval → (ℕ → unitInterval)` (`exists_measurePreserving_from_unitInterval`),
   constructs for every `2 < p < ∞` an explicit mutually independent sequence `(f_n)` of
   symmetric `{-1, 0, 1}`-valued random variables on `unitInterval` with
   `‖f_n‖_p = w_n^{2/(p-2)}` and `‖f_n‖_2 / ‖f_n‖_p = w_n` for `w = canonicalRosenthalWeight p`.
2. **Theorem `\label{Xp is orth complem}` (`xp_isOrthogComplemented`)**: Proves that the closed
   linear span `X = \overline{\mathrm{span}}\{f_n\}` in `L_p[0,1]` is topologically isomorphic to
   `RosenthalXp p` (via the two-sided sharp symmetric Rosenthal inequality) and is
   `7.35 * (p / Real.log p)`-orthogonally complemented in `L_p[0,1]`.
3. **Dual realization `X_{q,w}` in `L_q[0,1]` (`xqw_isOrthogComplemented_indep_threeValued`)**:
   For `1 < q < 2` and any `(∗)` weight `w` for `p = q / (q - 1) > 2`, combines Rosenthal's
   isomorphism theorem, dualization, and `IsOrthogComplemented.dualEquiv` to realize `X_{q,w}` as
   a `7.35 * (p / Real.log p)`-orthogonally complemented subspace of `L_q[0,1]` spanned by `(f_n)`.

## Source correspondence

Formalizes Theorem 2.4 (`\label{Xp is orth complem}`, lines 420–428) and the post-Theorem 2.10
realization of `X_{q,w}` in `L_q[0,1]` (line 567) of arXiv:2401.09583.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_09583

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace lp RosenthalXpw

namespace XpComplemented

/-! ### Part 1: Independent symmetric `{-1, 0, 1}` sequence on `unitInterval` -/

section Realization

/-- Symmetric three-valued step function on `[0, 1]`, equal to `1` on `[0, r)`, `-1` on
`(1 - r, 1]`, and `0` elsewhere. -/
@[expose] def step3 (r : ℝ) (u : unitInterval) : ℝ :=
  if (u : ℝ) < r then 1 else if 1 - r < (u : ℝ) then -1 else 0

/-- Definitional formula for `step3`. -/
theorem step3_def (r : ℝ) (u : unitInterval) :
    step3 r u = if (u : ℝ) < r then 1 else if 1 - r < (u : ℝ) then -1 else 0 := rfl

/-- `step3 r u` takes values in `{-1, 0, 1}`. -/
theorem step3_mem_threeValued (r : ℝ) (u : unitInterval) :
    step3 r u = -1 ∨ step3 r u = 0 ∨ step3 r u = 1 := by
  rw [step3_def]; split_ifs <;> simp

/-- `step3 r` is measurable on `unitInterval`. -/
theorem measurable_step3 (r : ℝ) : Measurable (step3 r) :=
  Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_subtype_coe)
      measurable_const measurable_const)

private theorem step3_symm {r : ℝ} (hr : r ≤ 1 / 2) (u : unitInterval) :
    step3 r (unitInterval.symm u) = -step3 r u := by
  rw [step3_def, step3_def, unitInterval.coe_symm_eq]
  by_cases h1 : (u : ℝ) < r <;> by_cases h2 : 1 - r < (u : ℝ)
  · linarith
  · have ha : ¬ (1 - (u : ℝ) < r) := by linarith
    have hb : 1 - r < 1 - (u : ℝ) := by linarith
    simp [h1, ha, hb]
  · have ha : 1 - (u : ℝ) < r := by linarith
    simp [h1, h2, ha]
  · have ha : ¬ (1 - (u : ℝ) < r) := by linarith
    have hb : ¬ (1 - r < 1 - (u : ℝ)) := by linarith
    simp [h1, h2, ha, hb]

/-- For `r ≤ 1 / 2`, `step3 r` is symmetric (`IdentDistrib (step3 r) (-step3 r)`). -/
theorem identDistrib_step3_neg {r : ℝ} (hr : r ≤ 1 / 2) :
    IdentDistrib (step3 r) (-step3 r) volume volume where
  aemeasurable_fst := (measurable_step3 r).aemeasurable
  aemeasurable_snd := (measurable_step3 r).neg.aemeasurable
  map_eq := by
    have hcomp : step3 r ∘ unitInterval.symm = -step3 r := funext (step3_symm hr)
    rw [← hcomp, ← Measure.map_map (measurable_step3 r) unitInterval.measurable_symm,
      unitInterval.measurePreserving_symm.map_eq]

private theorem step3_indicator_aux {α : Type*} [AddMonoidWithOne α] (rI : unitInterval)
    (hr : (rI : ℝ) ≤ 1 / 2) (φ : ℝ → α) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hm1 : φ (-1) = 1) :
    (fun u : unitInterval ↦ φ (step3 (rI : ℝ) u)) =
      fun u ↦ (Set.Iio rI).indicator (fun _ ↦ 1) u +
        (Set.Ioi (unitInterval.symm rI)).indicator (fun _ ↦ 1) u := by
  ext u; rw [step3_def]
  by_cases hlt : (u : ℝ) < (rI : ℝ)
  · have hu1 : u ∈ Set.Iio rI := hlt
    have hu2 : u ∉ Set.Ioi (unitInterval.symm rI) := fun h ↦ by
      have h' : (unitInterval.symm rI : ℝ) < u := h
      rw [unitInterval.coe_symm_eq] at h'; linarith
    simp [hlt, hu1, hu2, h1]
  · by_cases hgt : 1 - (rI : ℝ) < (u : ℝ)
    · have hu1 : u ∉ Set.Iio rI := hlt
      have hu2 : u ∈ Set.Ioi (unitInterval.symm rI) := by
        change (unitInterval.symm rI : ℝ) < u; rw [unitInterval.coe_symm_eq]; exact hgt
      simp [hlt, hgt, hu1, hu2, hm1]
    · have hu1 : u ∉ Set.Iio rI := hlt
      have hu2 : u ∉ Set.Ioi (unitInterval.symm rI) := by
        change ¬ ((unitInterval.symm rI : ℝ) < u); rw [unitInterval.coe_symm_eq]; exact hgt
      simp [hlt, hgt, hu1, hu2, h0]

/-- `L¹` norm of `step3 r` on `unitInterval` for `0 ≤ r ≤ 1 / 2`. -/
theorem eLpNorm_step3_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    eLpNorm (step3 r) 1 volume = ENNReal.ofReal (2 * r) := by
  let rI : unitInterval := ⟨r, hr0, by linarith⟩
  have hfn := step3_indicator_aux rI hr (‖·‖ₑ) eNorm_zero eNorm_one (by simp)
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_step3 r).aestronglyMeasurable,
    show step3 r = step3 (rI : ℝ) from rfl, hfn,
    lintegral_add_left (Measurable.indicator measurable_const measurableSet_Iio),
    show (fun _ : unitInterval ↦ (1 : ℝ≥0∞)) = 1 from rfl,
    lintegral_indicator_one measurableSet_Iio, lintegral_indicator_one measurableSet_Ioi,
    unitInterval.volume_Iio, unitInterval.volume_Ioi, unitInterval.coe_symm_eq]
  change ENNReal.ofReal r + ENNReal.ofReal (1 - (1 - r)) = ENNReal.ofReal (2 * r)
  rw [show 1 - (1 - r) = r by ring, ← ENNReal.ofReal_add hr0 hr0, two_mul]

/-- `L^q` norm of `step3 r` on `unitInterval` for `0 ≤ r ≤ 1 / 2` and `0 < q`. -/
theorem eLpNorm_step3_ofReal {r q : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hq : 0 < q) :
    eLpNorm (step3 r) (ENNReal.ofReal q) volume = ENNReal.ofReal ((2 * r) ^ (1 / q)) := by
  have hval : ∀ᵐ u ∂volume, step3 r u ∈ ({-1, 0, 1} : Set ℝ) :=
    Eventually.of_forall fun u ↦ by rcases step3_mem_threeValued r u with h | h | h <;> simp [h]
  rw [eLpNorm_eq_rpow_of_ae_mem_threeValued (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hval, eLpNorm_step3_one hr0 hr, ENNReal.toReal_ofReal hq.le,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

/-- Second moment `∫ (step3 r)^2 = 2 * r` on `unitInterval` for `0 ≤ r ≤ 1 / 2`. -/
theorem integral_step3_sq {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∫ u : unitInterval, (step3 r u) ^ 2 ∂volume = 2 * r := by
  let rI : unitInterval := ⟨r, hr0, by linarith⟩
  have hfn := step3_indicator_aux rI hr (· ^ 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (fun u ↦ (step3 r u) ^ 2) = fun u ↦ (step3 (rI : ℝ) u) ^ 2 from rfl, hfn,
    integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi),
    show (fun _ : unitInterval ↦ (1 : ℝ)) = 1 from rfl,
    integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi,
    Measure.real_def, Measure.real_def, unitInterval.volume_Iio, unitInterval.volume_Ioi,
    unitInterval.coe_symm_eq]
  change (ENNReal.ofReal r).toReal + (ENNReal.ofReal (1 - (1 - r))).toReal = 2 * r
  rw [show 1 - (1 - r) = r by ring, ENNReal.toReal_ofReal hr0]; ring

private abbrev prodSeqMeasure : Measure (ℕ → unitInterval) :=
  Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))

/-- Measure-preserving lifting map `unitInterval → (ℕ → unitInterval)` realizing a countable
i.i.d. uniform sequence on `[0, 1]`. -/
def prodSeqMap : unitInterval → (ℕ → unitInterval) :=
  have : StandardBorelSpace unitInterval :=
    (measurableSet_Icc : MeasurableSet (unitInterval : Set ℝ)).standardBorel
  (Measure.exists_measurePreserving_from_unitInterval
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).choose

private theorem prodSeqMap_measurePreserving :
    MeasurePreserving prodSeqMap volume prodSeqMeasure :=
  have : StandardBorelSpace unitInterval :=
    (measurableSet_Icc : MeasurableSet (unitInterval : Set ℝ)).standardBorel
  (Measure.exists_measurePreserving_from_unitInterval prodSeqMeasure).choose_spec

private theorem prodSeqMap_coord_measurePreserving (n : ℕ) :
    MeasurePreserving (fun t : unitInterval ↦ prodSeqMap t n) volume volume := by
  refine ⟨(measurable_pi_apply n).comp prodSeqMap_measurePreserving.measurable, ?_⟩
  change volume.map ((fun ω : ℕ → unitInterval ↦ ω n) ∘ prodSeqMap) = volume
  rw [← Measure.map_map (measurable_pi_apply n) prodSeqMap_measurePreserving.measurable,
    prodSeqMap_measurePreserving.map_eq]
  exact Measure.infinitePi_map_eval _ n

/-- Half-tail mass `r_n = (1 / 2) * w_n ^ (2p / (p - 2)) = (1 / 2) * (n + 1)⁻¹`. -/
@[expose] def rosenthalProb (p : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (canonicalRosenthalWeight p n) ^ (2 * p / (p - 2))

/-- Simplified formula `rosenthalProb p n = (1 / 2) * (n + 1)⁻¹` for `2 < p`. -/
theorem rosenthalProb_eq {p : ℝ} (hp : 2 < p) (n : ℕ) :
    rosenthalProb p n = (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have h2p : 2 * p ≠ 0 := (by linarith : 0 < 2 * p).ne'
  rw [rosenthalProb, canonicalRosenthalWeight_apply, ← Real.rpow_mul (by positivity),
    show -(p - 2) / (2 * p) * (2 * p / (p - 2)) = -1 by field_simp, Real.rpow_neg_one]

/-- Strict positivity of `rosenthalProb p n` for `2 < p`. -/
theorem rosenthalProb_pos {p : ℝ} (hp : 2 < p) (n : ℕ) : 0 < rosenthalProb p n := by
  rw [rosenthalProb_eq hp n]; positivity

/-- Upper bound `rosenthalProb p n ≤ 1 / 2` for `2 < p`. -/
theorem rosenthalProb_le_half {p : ℝ} (hp : 2 < p) (n : ℕ) : rosenthalProb p n ≤ 1 / 2 := by
  rw [rosenthalProb_eq hp n]
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith

/-- Explicit sequence `(f_n)` of mutually independent symmetric `{-1, 0, 1}`-valued random
variables on `unitInterval` realizing `RosenthalXp p` in `L_p[0, 1]` and `RosenthalXqw q w`
in `L_q[0, 1]`. -/
@[expose] def rosenthalRV (p : ℝ) (n : ℕ) (t : unitInterval) : ℝ :=
  step3 (rosenthalProb p n) (prodSeqMap t n)

/-- Definitional formula for `rosenthalRV`. -/
theorem rosenthalRV_def (p : ℝ) (n : ℕ) (t : unitInterval) :
    rosenthalRV p n t = step3 (rosenthalProb p n) (prodSeqMap t n) := rfl

/-- Every coordinate `rosenthalRV p n` is measurable. -/
theorem measurable_rosenthalRV (p : ℝ) (n : ℕ) : Measurable (rosenthalRV p n) :=
  (measurable_step3 _).comp ((measurable_pi_apply n).comp prodSeqMap_measurePreserving.measurable)

/-- Every `rosenthalRV p n` takes values strictly in `{-1, 0, 1}`. -/
theorem rosenthalRV_mem_threeValued (p : ℝ) (n : ℕ) (t : unitInterval) :
    rosenthalRV p n t = -1 ∨ rosenthalRV p n t = 0 ∨ rosenthalRV p n t = 1 :=
  step3_mem_threeValued _ _

/-- Every `rosenthalRV p n` belongs to `L^r(unitInterval)` for all `r : ℝ≥0∞`. -/
theorem memLp_rosenthalRV (p : ℝ) (n : ℕ) (r : ℝ≥0∞) : MemLp (rosenthalRV p n) r volume :=
  MemLp.of_bound (measurable_rosenthalRV p n).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by
      rcases rosenthalRV_mem_threeValued p n t with h | h | h <;> simp [h])

/-- The family `rosenthalRV p` is mutually independent on `(unitInterval, volume)`. -/
theorem iIndepFun_rosenthalRV (p : ℝ) : iIndepFun (rosenthalRV p) volume := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_rosenthalRV p)]
  let Y : ℕ → (ℕ → unitInterval) → ℝ := fun n ω ↦ step3 (rosenthalProb p n) (ω n)
  have hY_indep : iIndepFun Y prodSeqMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (volume : Measure unitInterval))
      fun n ↦ measurable_step3 (rosenthalProb p n)
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ (measurable_step3 _).comp (measurable_pi_apply n)
  have hL : volume.map (fun t n ↦ rosenthalRV p n t) = prodSeqMeasure.map (fun ω n ↦ Y n ω) := by
    change volume.map ((fun ω n ↦ Y n ω) ∘ prodSeqMap) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hY_meas) prodSeqMap_measurePreserving.measurable,
      prodSeqMap_measurePreserving.map_eq]
  have hR : ∀ n, prodSeqMeasure.map (Y n) = volume.map (rosenthalRV p n) := fun n ↦ by
    change prodSeqMeasure.map (Y n) = volume.map (Y n ∘ prodSeqMap)
    rw [← Measure.map_map (hY_meas n) prodSeqMap_measurePreserving.measurable,
      prodSeqMap_measurePreserving.map_eq]
  rw [hL, hY_indep.map_fun_eq_infinitePi_map hY_meas]
  exact congrArg Measure.infinitePi (funext hR)

/-- Each `rosenthalRV p n` has a symmetric distribution (`IdentDistrib f (-f)`) for `2 < p`. -/
theorem identDistrib_rosenthalRV_neg {p : ℝ} (hp : 2 < p) (n : ℕ) :
    IdentDistrib (rosenthalRV p n) (-rosenthalRV p n) volume volume := by
  have hmp := prodSeqMap_coord_measurePreserving n
  refine ⟨(measurable_rosenthalRV p n).aemeasurable,
    (measurable_rosenthalRV p n).neg.aemeasurable, ?_⟩
  have h1 : volume.map (rosenthalRV p n) = volume.map (step3 (rosenthalProb p n)) := by
    change volume.map (step3 (rosenthalProb p n) ∘ (fun t ↦ prodSeqMap t n)) = _
    rw [← Measure.map_map (measurable_step3 _) hmp.measurable, hmp.map_eq]
  have h2 : volume.map (-rosenthalRV p n) = volume.map (-step3 (rosenthalProb p n)) := by
    change volume.map ((-step3 (rosenthalProb p n)) ∘ (fun t ↦ prodSeqMap t n)) = _
    rw [← Measure.map_map (measurable_step3 _).neg hmp.measurable, hmp.map_eq]
  rw [h1, h2, (identDistrib_step3_neg (rosenthalProb_le_half hp n)).map_eq]

private theorem integral_rosenthalRV {p : ℝ} (hp : 2 < p) (n : ℕ) :
    ∫ t : unitInterval, rosenthalRV p n t ∂volume = 0 := by
  have heq : ∫ t : unitInterval, rosenthalRV p n t ∂volume =
      ∫ t : unitInterval, -rosenthalRV p n t ∂volume :=
    (identDistrib_rosenthalRV_neg hp n).integral_eq
  rw [integral_neg] at heq; linarith

/-- Exact second moment `∫ (rosenthalRV p n)^2 = w_n^{2p/(p-2)}` for `2 < p`. -/
theorem integral_rosenthalRV_sq {p : ℝ} (hp : 2 < p) (n : ℕ) :
    ∫ t : unitInterval, (rosenthalRV p n t) ^ 2 ∂volume =
      (canonicalRosenthalWeight p n) ^ (2 * p / (p - 2)) := by
  have hmp := prodSeqMap_coord_measurePreserving n
  have hsm : AEStronglyMeasurable (fun u : unitInterval ↦ (step3 (rosenthalProb p n) u) ^ 2)
      (volume.map (fun t : unitInterval ↦ prodSeqMap t n)) := by
    rw [hmp.map_eq]; exact ((measurable_step3 _).pow_const 2).aestronglyMeasurable
  have hint := integral_map hmp.measurable.aemeasurable hsm
  rw [hmp.map_eq] at hint
  change ∫ t : unitInterval, (step3 (rosenthalProb p n) (prodSeqMap t n)) ^ 2 ∂volume = _
  rw [← hint, integral_step3_sq (rosenthalProb_pos hp n).le (rosenthalProb_le_half hp n),
    rosenthalProb]
  ring

/-- Strict positivity of the second moment of `rosenthalRV p n` for `2 < p`. -/
theorem integral_rosenthalRV_sq_pos {p : ℝ} (hp : 2 < p) (n : ℕ) :
    0 < ∫ t : unitInterval, (rosenthalRV p n t) ^ 2 ∂volume := by
  rw [integral_rosenthalRV_sq hp n]
  exact Real.rpow_pos_of_pos (canonicalRosenthalWeight_pos p n) _

/-- Exact `eLpNorm` of `rosenthalRV p n` in `L^r(unitInterval)` for `2 < p` and `0 < r`. -/
theorem eLpNorm_rosenthalRV_ofReal {p : ℝ} (hp : 2 < p) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (rosenthalRV p n) (ENNReal.ofReal r) volume =
      ENNReal.ofReal ((canonicalRosenthalWeight p n) ^ (2 * p / (r * (p - 2)))) := by
  have heq : eLpNorm (rosenthalRV p n) (ENNReal.ofReal r) volume =
      eLpNorm (step3 (rosenthalProb p n)) (ENNReal.ofReal r) volume :=
    eLpNorm_comp_measurePreserving (measurable_step3 _).aestronglyMeasurable
      (prodSeqMap_coord_measurePreserving n)
  rw [heq, eLpNorm_step3_ofReal (rosenthalProb_pos hp n).le (rosenthalProb_le_half hp n) hr,
    rosenthalProb,
    show 2 * ((1 / 2 : ℝ) * (canonicalRosenthalWeight p n) ^ (2 * p / (p - 2))) =
      (canonicalRosenthalWeight p n) ^ (2 * p / (p - 2)) by ring,
    ← Real.rpow_mul (canonicalRosenthalWeight_pos p n).le]
  congr 2; field_simp

/-- The element of `Lp ℝ (ENNReal.ofReal p) volume` representing `rosenthalRV p n`. -/
@[expose] def rosenthalLp (p : ℝ) (n : ℕ) :
    Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval) :=
  (memLp_rosenthalRV p n (ENNReal.ofReal p)).toLp (rosenthalRV p n)

/-- The element of `Lp ℝ 2 volume` representing `rosenthalRV p n`. -/
@[expose] def rosenthalL2 (p : ℝ) (n : ℕ) : Lp ℝ 2 (volume : Measure unitInterval) :=
  (memLp_rosenthalRV p n 2).toLp (rosenthalRV p n)

/-- Exact `L^p` norm `‖f_n‖_p = w_n^{2/(p-2)}` for `2 < p`. -/
theorem norm_rosenthalLp {p : ℝ} (hp : 2 < p) (n : ℕ) :
    ‖rosenthalLp p n‖ = (canonicalRosenthalWeight p n) ^ (2 / (p - 2)) := by
  have hp0 : 0 < p := by linarith
  rw [rosenthalLp, Lp.norm_toLp, eLpNorm_rosenthalRV_ofReal hp n hp0,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (canonicalRosenthalWeight_pos p n).le _)]
  congr 1; have hpne : p ≠ 0 := hp0.ne'; field_simp

/-- Strict positivity of `‖rosenthalLp p n‖` for `2 < p`. -/
theorem norm_rosenthalLp_pos {p : ℝ} (hp : 2 < p) (n : ℕ) :
    0 < ‖rosenthalLp p n‖ := by
  rw [norm_rosenthalLp hp n]; exact Real.rpow_pos_of_pos (canonicalRosenthalWeight_pos p n) _

/-- Exact `L^2` norm `‖f_n‖_2 = w_n^{p/(p-2)}` for `2 < p`. -/
theorem norm_rosenthalL2 {p : ℝ} (hp : 2 < p) (n : ℕ) :
    ‖rosenthalL2 p n‖ = (canonicalRosenthalWeight p n) ^ (p / (p - 2)) := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [rosenthalL2, Lp.norm_toLp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    eLpNorm_rosenthalRV_ofReal hp n (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (canonicalRosenthalWeight_pos p n).le _)]
  congr 1; field_simp

/-- Weight ratio identity `‖f_n‖_2 / ‖f_n‖_p = canonicalRosenthalWeight p n` for `2 < p`. -/
theorem norm_rosenthalL2_div_norm_rosenthalLp {p : ℝ} (hp : 2 < p) (n : ℕ) :
    ‖rosenthalL2 p n‖ / ‖rosenthalLp p n‖ = canonicalRosenthalWeight p n := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [norm_rosenthalL2 hp n, norm_rosenthalLp hp n,
    ← Real.rpow_sub (canonicalRosenthalWeight_pos p n),
    show p / (p - 2) - 2 / (p - 2) = 1 by field_simp, Real.rpow_one]

end Realization

/-! ### Part 2: Orthogonal complementation of `X_p` in `L_p[0, 1]` -/

section XpOrthogComplemented

/-- Closed linear span `X = \overline{\mathrm{span}}\{f_n : n ∈ ℕ\}` in `L^p(unitInterval)`. -/
@[expose] def rosenthalSubspace (p : ℝ) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (Set.range (rosenthalLp p))).topologicalClosure

/-- Definitional formula for `rosenthalSubspace`. -/
theorem rosenthalSubspace_def (p : ℝ) [Fact (1 ≤ p)] :
    rosenthalSubspace p = (Submodule.span ℝ (Set.range (rosenthalLp p))).topologicalClosure :=
  rfl

/-- Completeness of the closed subspace `rosenthalSubspace p`. -/
scoped instance instCompleteSpace_rosenthalSubspace (p : ℝ) [Fact (1 ≤ p)] :
    CompleteSpace (rosenthalSubspace p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Normalized basis vector `f̃_n = ‖f_n‖_p⁻¹ • f_n` inside `rosenthalSubspace p`. -/
@[expose] def rosenthalNormLpVec (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) : rosenthalSubspace p :=
  ⟨‖rosenthalLp p n‖⁻¹ • rosenthalLp p n,
    Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))⟩

/-- Closed linear span `K₂ = \overline{\mathrm{span}}\{f_n : n ∈ ℕ\}` in `L^2(unitInterval)`. -/
@[expose] def rosenthalSpanL2 (p : ℝ) : Submodule ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (Set.range (rosenthalL2 p))).topologicalClosure

/-- Orthogonal projection existence on the closed subspace `rosenthalSpanL2 p`. -/
scoped instance instHasOrthogonalProjection_rosenthalSpanL2 (p : ℝ) :
    (rosenthalSpanL2 p).HasOrthogonalProjection :=
  have : CompleteSpace (rosenthalSpanL2 p) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (rosenthalSpanL2 p)

/-- Orthogonal projection `P : L²[0,1] →L[ℝ] L²[0,1]` onto `rosenthalSpanL2 p`. -/
@[expose] def rosenthalProjL2 (p : ℝ) :
    Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] Lp ℝ 2 (volume : Measure unitInterval) :=
  (rosenthalSpanL2 p).starProjection

private theorem rosenthalL2_inner_eq_zero {p : ℝ} (hp : 2 < p) {m n : ℕ} (hmn : m ≠ n) :
    ⟪rosenthalL2 p m, rosenthalL2 p n⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun t : unitInterval ↦
      ⟪(rosenthalL2 p m : unitInterval → ℝ) t, (rosenthalL2 p n : unitInterval → ℝ) t⟫_ℝ) =ᵐ[volume]
      fun t ↦ rosenthalRV p m t * rosenthalRV p n t := by
    filter_upwards [(memLp_rosenthalRV p m 2).coeFn_toLp,
      (memLp_rosenthalRV p n 2).coeFn_toLp] with t hm hn
    have hm' : (rosenthalL2 p m : unitInterval → ℝ) t = rosenthalRV p m t := hm
    have hn' : (rosenthalL2 p n : unitInterval → ℝ) t = rosenthalRV p n t := hn
    simp [hm', hn', mul_comm]
  rw [integral_congr_ae hae,
    show (fun t ↦ rosenthalRV p m t * rosenthalRV p n t) = rosenthalRV p m * rosenthalRV p n from
      rfl,
    ((iIndepFun_rosenthalRV p).indepFun hmn).integral_mul_eq_mul_integral
      (measurable_rosenthalRV p m).aestronglyMeasurable
      (measurable_rosenthalRV p n).aestronglyMeasurable,
    integral_rosenthalRV hp m, zero_mul]

private theorem rosenthalL2_inner_self (p : ℝ) (n : ℕ) :
    ⟪rosenthalL2 p n, rosenthalL2 p n⟫_ℝ = ∫ t : unitInterval, (rosenthalRV p n t) ^ 2 ∂volume := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(memLp_rosenthalRV p n 2).coeFn_toLp] with t ht
  have ht' : (rosenthalL2 p n : unitInterval → ℝ) t = rosenthalRV p n t := ht
  simp [ht', sq]

private theorem identDistrib_const_mul_neg {X : unitInterval → ℝ} (c : ℝ)
    (hX : IdentDistrib X (-X) volume volume) :
    IdentDistrib (fun t ↦ c * X t) (-(fun t ↦ c * X t)) volume volume := by
  rw [show (-(fun t ↦ c * X t)) = (fun x ↦ c * x) ∘ (-X) by ext t; simp [mul_neg]]
  exact hX.comp (measurable_const.mul measurable_id)

private theorem linearCombination_unitVectorBasis_apply {p : ℝ} [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (a : ℕ →₀ ℝ) (n : ℕ) :
    Finsupp.linearCombination ℝ (RosenthalXpw.unitVectorBasis p w) a n = a n := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, RosenthalXpw.sum_apply]
  by_cases hn : n ∈ a.support
  · rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd hn h)]; simp
  · rw [Finset.sum_eq_zero (fun k hk ↦ by simp [show k ≠ n from fun h ↦ hn (h ▸ hk)])]
    exact (Finsupp.notMem_support_iff.mp hn).symm

private theorem eLpNorm_const_mul_rosenthalRV {p : ℝ} (c : ℝ) (n : ℕ) (r : ℝ≥0∞) :
    eLpNorm (fun t ↦ c * rosenthalRV p n t) r volume =
      ENNReal.ofReal |c| * ENNReal.ofReal (eLpNorm (rosenthalRV p n) r volume).toReal := by
  have hc : (fun t ↦ c * rosenthalRV p n t) = c • rosenthalRV p n := rfl
  rw [hc, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_toReal (memLp_rosenthalRV p n r).eLpNorm_ne_top]

private theorem eLpNorm_two_sum_rosenthalRV {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (a : ℕ →₀ ℝ) :
    eLpNorm (fun t : unitInterval ↦ ∑ n ∈ a.support,
        (a n * ‖rosenthalLp p n‖⁻¹) * rosenthalRV p n t) 2 volume =
      ENNReal.ofReal ‖(Finsupp.linearCombination ℝ
        (RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)) a).toWeightedL2‖ := by
  let w := canonicalRosenthalWeight p
  let x := Finsupp.linearCombination ℝ (RosenthalXpw.unitVectorBasis p w) a
  let Y : ℕ → unitInterval → ℝ := fun n t ↦ (a n * ‖rosenthalLp p n‖⁻¹) * rosenthalRV p n t
  have hY_indep : iIndepFun Y volume := (iIndepFun_rosenthalRV p).comp
    (fun n u ↦ (a n * ‖rosenthalLp p n‖⁻¹) * u) fun _ ↦ measurable_const.mul measurable_id
  have hY_mean : ∀ n ∈ a.support, ∫ t : unitInterval, Y n t ∂volume = 0 := fun n _ ↦ by
    dsimp only [Y]; rw [integral_const_mul, integral_rosenthalRV hp n, mul_zero]
  have hY_L2 : ∀ n ∈ a.support, MemLp (Y n) 2 volume :=
    fun n _ ↦ (memLp_rosenthalRV p n 2).const_mul _
  have h2_eq := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ))
    (hY_indep.eLpNorm_sum_two_eq hY_mean hY_L2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    at h2_eq
  have hsum_L2 : ∑ n ∈ a.support, (eLpNorm (Y n) 2 volume) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ n ∈ a.support, ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hYn : eLpNorm (Y n) 2 volume = ENNReal.ofReal |a n * w n| := by
      rw [eLpNorm_const_mul_rosenthalRV _ n 2,
        show (eLpNorm (rosenthalRV p n) 2 volume).toReal = ‖rosenthalL2 p n‖ by
          rw [rosenthalL2, Lp.norm_toLp],
        ← abs_of_nonneg (norm_nonneg (rosenthalL2 p n)), ← ENNReal.ofReal_mul (abs_nonneg _),
        ← abs_mul, mul_assoc, inv_mul_eq_div, norm_rosenthalL2_div_norm_rosenthalLp hp n]
    have hxn : x.toFun n = a n := linearCombination_unitVectorBasis_apply a n
    simp only [RosenthalXpw.toWeightedL2_apply, Real.norm_eq_abs, hxn]
    rw [hYn, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  have hhas : HasSum (fun n ↦ ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ))
      (‖x.toWeightedL2‖ ^ (2 : ℝ)) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x.toWeightedL2
  have h0 : ∀ n ∉ a.support, ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ) = 0 := fun n hn ↦ by
    have hx0 : x n = 0 := by
      dsimp only [x]
      rw [linearCombination_unitVectorBasis_apply, Finsupp.notMem_support_iff.mp hn]
    rw [RosenthalXpw.toWeightedL2_apply]; simp [hx0]
  rw [hsum_L2, (hasSum_sum_of_ne_finset_zero h0).unique hhas,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)] at h2_eq
  calc eLpNorm (fun t ↦ ∑ n ∈ a.support, Y n t) 2 volume
      = ((eLpNorm (fun t ↦ ∑ n ∈ a.support, Y n t) 2 volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ = ((ENNReal.ofReal ‖x.toWeightedL2‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [h2_eq]
    _ = ENNReal.ofReal ‖x.toWeightedL2‖ := by rw [← ENNReal.rpow_mul]; norm_num

/-- Two-sided Rosenthal norm equivalence between finite linear combinations of the unit vector
basis of `RosenthalXp p` and `rosenthalNormLpVec p` (`2 < p`). -/
theorem norm_linearCombination_rosenthalNormLpVec_bounds {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ p)] (a : ℕ →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ
        (RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)) a‖ ≤
        ‖Finsupp.linearCombination ℝ (rosenthalNormLpVec p) a‖ ∧
      ‖Finsupp.linearCombination ℝ (rosenthalNormLpVec p) a‖ ≤
        rosenthalSymmetricConst p * ‖Finsupp.linearCombination ℝ
          (RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)) a‖ := by
  let x := Finsupp.linearCombination ℝ
    (RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)) a
  let y := Finsupp.linearCombination ℝ (rosenthalNormLpVec p) a
  let Y : ℕ → unitInterval → ℝ := fun n t ↦ (a n * ‖rosenthalLp p n‖⁻¹) * rosenthalRV p n t
  have hp0 : 0 < p := by linarith
  have hy_ae : (y.1 : unitInterval → ℝ) =ᵐ[volume] fun t ↦ ∑ n ∈ a.support, Y n t := by
    have hy1 : y.1 = ∑ n ∈ a.support, (a n * ‖rosenthalLp p n‖⁻¹) • rosenthalLp p n := by
      dsimp only [y]
      change (rosenthalSubspace p).subtype (Finsupp.linearCombination ℝ (rosenthalNormLpVec p) a) =
        _
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change a n • (‖rosenthalLp p n‖⁻¹ • rosenthalLp p n) = _; rw [smul_smul]
    rw [hy1]; refine (Lp.coeFn_fun_finsetSum a.support _).trans ?_
    have hterms : ∀ n ∈ a.support, (((a n * ‖rosenthalLp p n‖⁻¹) • rosenthalLp p n :
        Lp ℝ (ENNReal.ofReal p) volume) : unitInterval → ℝ) =ᵐ[volume] Y n := fun n _ ↦ by
      filter_upwards [Lp.coeFn_smul (a n * ‖rosenthalLp p n‖⁻¹) (rosenthalLp p n),
        (memLp_rosenthalRV p n (ENNReal.ofReal p)).coeFn_toLp] with t h1 h2
      have h2' : (rosenthalLp p n : unitInterval → ℝ) t = rosenthalRV p n t := h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2']
    filter_upwards [(Finset.eventually_all a.support).mpr hterms] with t ht
    exact Finset.sum_congr rfl fun n hn ↦ ht n hn
  have hY_indep : iIndepFun Y volume := (iIndepFun_rosenthalRV p).comp
    (fun n u ↦ (a n * ‖rosenthalLp p n‖⁻¹) * u) fun _ ↦ measurable_const.mul measurable_id
  have hros := eLpNorm_sum_two_sided_rosenthal_symmetric hp.le hY_indep
    (fun n _ ↦ identDistrib_const_mul_neg _ (identDistrib_rosenthalRV_neg hp n))
    (fun n _ ↦ (memLp_rosenthalRV p n (ENNReal.ofReal p)).const_mul _) (s := a.support)
  have hLp_sum : (∑ n ∈ a.support, (eLpNorm (Y n) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) =
      ENNReal.ofReal ‖x.toLp‖ := by
    have hsum_p : ∑ n ∈ a.support, (eLpNorm (Y n) (ENNReal.ofReal p) volume) ^ p =
        ENNReal.ofReal (∑ n ∈ a.support, ‖(x.toLp : ℕ → ℝ) n‖ ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hYn : eLpNorm (Y n) (ENNReal.ofReal p) volume = ENNReal.ofReal |a n| := by
        rw [eLpNorm_const_mul_rosenthalRV _ n (ENNReal.ofReal p),
          show (eLpNorm (rosenthalRV p n) (ENNReal.ofReal p) volume).toReal =
              ‖rosenthalLp p n‖ by rw [rosenthalLp, Lp.norm_toLp],
          abs_mul, abs_inv, abs_of_pos (norm_rosenthalLp_pos hp n),
          ENNReal.ofReal_mul (abs_nonneg _), mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_rosenthalLp_pos hp n).ne', ENNReal.ofReal_one, mul_one]
      have hxn : x.toFun n = a n := linearCombination_unitVectorBasis_apply a n
      simp only [RosenthalXpw.toLp_apply, Real.norm_eq_abs, hxn]
      rw [hYn, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    have hhas : HasSum (fun n ↦ ‖(x.toLp : ℕ → ℝ) n‖ ^ (ENNReal.ofReal p).toReal)
        (‖x.toLp‖ ^ (ENNReal.ofReal p).toReal) :=
      lp.hasSum_norm (p := ENNReal.ofReal p)
        (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0) x.toLp
    rw [ENNReal.toReal_ofReal hp0.le] at hhas
    have h0 : ∀ n ∉ a.support, ‖(x.toLp : ℕ → ℝ) n‖ ^ p = 0 := fun n hn ↦ by
      rw [RosenthalXpw.toLp_apply, linearCombination_unitVectorBasis_apply a n,
        Finsupp.notMem_support_iff.mp hn, norm_zero, Real.zero_rpow hp0.ne']
    rw [hsum_p, (hasSum_sum_of_ne_finset_zero h0).unique hhas,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hM : max (eLpNorm (fun t ↦ ∑ n ∈ a.support, Y n t) 2 volume)
      ((∑ n ∈ a.support, (eLpNorm (Y n) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p)) =
      ENNReal.ofReal ‖x‖ := by
    rw [eLpNorm_two_sum_rosenthalRV hp a, hLp_sum, max_comm,
      ← ENNReal.ofReal_max, RosenthalXpw.norm_def]
  have hy_norm : eLpNorm (fun t ↦ ∑ n ∈ a.support, Y n t) (ENNReal.ofReal p) volume =
      ENNReal.ofReal ‖y‖ := by
    rw [← eLpNorm_congr_ae hy_ae]
    change eLpNorm (y.1 : unitInterval → ℝ) (ENNReal.ofReal p) volume = ENNReal.ofReal ‖y.1‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hC_nn : 0 ≤ rosenthalSymmetricConst p := (rosenthalSymmetricConst_pos hp.le).le
  rw [hM, hy_norm, ← ENNReal.ofReal_mul hC_nn] at hros
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (norm_nonneg y)).mp hros.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (norm_nonneg x))).mp hros.2⟩

/-- Explicit topological linear equivalence `RosenthalXp p ≃L[ℝ] rosenthalSubspace p` sending the
unit vector basis vector `e_n` to `‖f_n‖_p⁻¹ • f_n`. -/
def rosenthalEquiv {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    RosenthalXp p ≃L[ℝ] rosenthalSubspace p :=
  let b := RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)
  let e : (ℕ →₀ ℝ) →ₗ[ℝ] RosenthalXp p := Finsupp.linearCombination ℝ b
  let f : (ℕ →₀ ℝ) →ₗ[ℝ] rosenthalSubspace p := Finsupp.linearCombination ℝ (rosenthalNormLpVec p)
  have h_dense : DenseRange e := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]; exact b.dense_span
  have h_bdd : ∃ C, ∀ a : ℕ →₀ ℝ, ‖f a‖ ≤ C * ‖e a‖ :=
    ⟨rosenthalSymmetricConst p, fun a ↦ (norm_linearCombination_rosenthalNormLpVec_bounds hp a).2⟩
  let Φ : RosenthalXp p →L[ℝ] rosenthalSubspace p := f.extendOfNorm e
  have h_low : ∀ x : RosenthalXp p, ‖x‖ ≤ ‖Φ x‖ := by
    refine h_dense.induction ?_ (isClosed_le continuous_norm (by fun_prop))
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.extendOfNorm_eq h_dense h_bdd a]
    exact (norm_linearCombination_rosenthalNormLpVec_bounds hp a).1
  have h_inj : Injective Φ := fun x y hxy ↦ by
    have h0 : ‖x - y‖ ≤ ‖Φ (x - y)‖ := h_low (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have h_closed : IsClosed (Set.range Φ) :=
    (Φ.isUniformEmbedding_of_bound (K := 1) fun x ↦ by
      simpa using h_low x).isUniformInducing.isComplete_range.isClosed
  have h_range_dense : Dense (Set.range Φ) := by
    have hsub : (Submodule.span ℝ (Set.range (rosenthalLp p)) :
        Set (Lp ℝ (ENNReal.ofReal p) volume)) ⊆ (rosenthalSubspace p).subtype '' Set.range Φ := by
      have hle : Submodule.span ℝ (Set.range (rosenthalLp p)) ≤
          Submodule.map (rosenthalSubspace p).subtype (LinearMap.range Φ.toLinearMap) := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨n, rfl⟩
        have hbn : Φ (b n) = rosenthalNormLpVec p n := by
          simpa [e, f, Φ, Finsupp.linearCombination_single] using
            LinearMap.extendOfNorm_eq h_dense h_bdd (Finsupp.single n 1)
        refine ⟨‖rosenthalLp p n‖ • rosenthalNormLpVec p n, ⟨‖rosenthalLp p n‖ • b n, ?_⟩, ?_⟩
        · change Φ (‖rosenthalLp p n‖ • b n) = _
          rw [map_smul, hbn]
        · change ‖rosenthalLp p n‖ • (‖rosenthalLp p n‖⁻¹ • rosenthalLp p n) = rosenthalLp p n
          rw [smul_smul, mul_inv_cancel₀ (norm_rosenthalLp_pos hp n).ne', one_smul]
      rintro z hz; rcases hle hz with ⟨w0, ⟨x0, hx0⟩, rfl⟩; exact ⟨w0, ⟨x0, hx0⟩, rfl⟩
    intro y
    have hy : y.1 ∈ closure (Submodule.span ℝ (Set.range (rosenthalLp p)) :
        Set (Lp ℝ (ENNReal.ofReal p) volume)) := by
      rw [← Submodule.topologicalClosure_coe]; exact y.2
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy
    have hu' : ∀ k, ∃ z ∈ Set.range Φ, z.1 = u k := fun k ↦ by
      rcases hsub (hu_mem k) with ⟨z, hz, hzu⟩; exact ⟨z, hz, hzu⟩
    choose z hz_mem hzu using hu'
    exact mem_closure_iff_seq_limit.mpr ⟨z, hz_mem,
      tendsto_subtype_rng.mpr (hu_lim.congr fun k ↦ (hzu k).symm)⟩
  have h_surj : Surjective Φ := fun y ↦
    Set.mem_range.mp (by rw [← h_closed.closure_eq]; exact h_range_dense y)
  let eLin : RosenthalXp p ≃ₗ[ℝ] rosenthalSubspace p :=
    LinearEquiv.ofBijective Φ.toLinearMap ⟨h_inj, h_surj⟩
  { toLinearEquiv := eLin
    continuous_toFun := Φ.continuous
    continuous_invFun := AddMonoidHomClass.continuous_of_bound eLin.symm 1 fun y ↦ by
      rw [one_mul]; have h := h_low (eLin.symm y)
      have h' : Φ (eLin.symm y) = y := eLin.apply_symm_apply y
      rwa [h'] at h }

/-- `rosenthalEquiv` maps the unit vector basis `e_n` to `rosenthalNormLpVec p n`. -/
theorem rosenthalEquiv_apply_basis {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] (n : ℕ) :
    rosenthalEquiv hp (RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p) n) =
      rosenthalNormLpVec p n := by
  let b := RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)
  let e : (ℕ →₀ ℝ) →ₗ[ℝ] RosenthalXp p := Finsupp.linearCombination ℝ b
  let f : (ℕ →₀ ℝ) →ₗ[ℝ] rosenthalSubspace p := Finsupp.linearCombination ℝ (rosenthalNormLpVec p)
  have h_dense : DenseRange e := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]; exact b.dense_span
  have h_bdd : ∃ C, ∀ a : ℕ →₀ ℝ, ‖f a‖ ≤ C * ‖e a‖ :=
    ⟨rosenthalSymmetricConst p, fun a ↦ (norm_linearCombination_rosenthalNormLpVec_bounds hp a).2⟩
  have heq := LinearMap.extendOfNorm_eq h_dense h_bdd (Finsupp.single n 1)
  simp only [e, f, Finsupp.linearCombination_single, one_smul] at heq
  exact heq

private def finSpanL2 (p : ℝ) (N : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
  Submodule.span ℝ (rosenthalL2 p '' (Finset.range N : Set ℕ))

private instance instHasOrthogonalProjection_finSpanL2 (p : ℝ) (N : ℕ) :
    (finSpanL2 p N).HasOrthogonalProjection :=
  have : FiniteDimensional ℝ (finSpanL2 p N) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.range N).finite_toSet.image _)
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finSpanL2 p N)

private theorem finSpanL2_mono (p : ℝ) : Monotone (finSpanL2 p) := fun _ _ hMN ↦
  Submodule.span_mono (Set.image_mono (Finset.range_mono hMN))

private theorem iSup_finSpanL2_closure (p : ℝ) :
    (⨆ N : ℕ, finSpanL2 p N).topologicalClosure = rosenthalSpanL2 p := by
  rw [rosenthalSpanL2]; congr 1
  refine le_antisymm (iSup_le fun N ↦ Submodule.span_mono (Set.image_subset_range _ _))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨n, rfl⟩
  exact Submodule.mem_iSup_of_mem (n + 1)
    (Submodule.subset_span ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)

private theorem starProjection_finSpanL2_eq {p : ℝ} (hp : 2 < p) (N : ℕ)
    (g : Lp ℝ 2 (volume : Measure unitInterval)) :
    (finSpanL2 p N).starProjection g =
      ∑ n ∈ Finset.range N,
        ((∫ t, rosenthalRV p n t * (g : unitInterval → ℝ) t ∂volume) /
          (∫ t, (rosenthalRV p n t) ^ 2 ∂volume)) • rosenthalL2 p n := by
  let c : ℕ → ℝ := fun n ↦
    (∫ t, rosenthalRV p n t * (g : unitInterval → ℝ) t ∂volume) /
      (∫ t, (rosenthalRV p n t) ^ 2 ∂volume)
  let v : Lp ℝ 2 (volume : Measure unitInterval) := ∑ n ∈ Finset.range N, c n • rosenthalL2 p n
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩))
    fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
  | mem _ hm =>
    rcases hm with ⟨m, hm, rfl⟩; rw [inner_sub_left]
    have h1 : ⟪g, rosenthalL2 p m⟫_ℝ =
        ∫ t, rosenthalRV p m t * (g : unitInterval → ℝ) t ∂volume := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_rosenthalRV p m 2).coeFn_toLp] with t ht
      have ht' : (rosenthalL2 p m : unitInterval → ℝ) t = rosenthalRV p m t := ht
      simp [ht', mul_comm]
    have h2 : ⟪v, rosenthalL2 p m⟫_ℝ =
        ∫ t, rosenthalRV p m t * (g : unitInterval → ℝ) t ∂volume := by
      dsimp only [v]; rw [sum_inner]
      have hsum : ∑ n ∈ Finset.range N, ⟪c n • rosenthalL2 p n, rosenthalL2 p m⟫_ℝ =
          ⟪c m • rosenthalL2 p m, rosenthalL2 p m⟫_ℝ :=
        Finset.sum_eq_single m (fun n _ hnm ↦ by
          rw [inner_smul_left, rosenthalL2_inner_eq_zero hp hnm, mul_zero])
          (fun h ↦ absurd hm h)
      rw [hsum, inner_smul_left, rosenthalL2_inner_self p m]
      exact div_mul_cancel₀ _ (integral_rosenthalRV_sq_pos hp m).ne'
    rw [h1, h2, sub_self]

private theorem starProjection_finSpanL2_tendsto {p : ℝ}
    (g : Lp ℝ 2 (volume : Measure unitInterval)) :
    Tendsto (fun N ↦ (finSpanL2 p N).starProjection g) atTop (𝓝 (rosenthalProjL2 p g)) := by
  have hcl : (⨆ N : ℕ, finSpanL2 p N).topologicalClosure = rosenthalSpanL2 p :=
    iSup_finSpanL2_closure p
  have : (⨆ N : ℕ, finSpanL2 p N).topologicalClosure.HasOrthogonalProjection := by
    rw [hcl]; infer_instance
  simpa only [hcl, rosenthalProjL2] using
    Submodule.starProjection_tendsto_closure_iSup (finSpanL2 p) (finSpanL2_mono p) g

private theorem coeFn_finsetSum_smul_rosenthal {p r : ℝ} (c : ℕ → ℝ) (N : ℕ) :
    (((∑ n ∈ Finset.range N, c n •
        (memLp_rosenthalRV p n (ENNReal.ofReal r)).toLp (rosenthalRV p n) :
        Lp ℝ (ENNReal.ofReal r) volume) : unitInterval → ℝ)) =ᵐ[volume]
      (((∑ n ∈ Finset.range N, c n • rosenthalL2 p n :
        Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ)) := by
  let fr : ℕ → Lp ℝ (ENNReal.ofReal r) (volume : Measure unitInterval) :=
    fun n ↦ (memLp_rosenthalRV p n (ENNReal.ofReal r)).toLp (rosenthalRV p n)
  have hterms : ∀ n ∈ Finset.range N,
      ((c n • fr n : Lp ℝ (ENNReal.ofReal r) volume) : unitInterval → ℝ) =ᵐ[volume]
      ((c n • rosenthalL2 p n : Lp ℝ 2 volume) : unitInterval → ℝ) := fun n _ ↦ by
    filter_upwards [Lp.coeFn_smul (c n) (fr n), Lp.coeFn_smul (c n) (rosenthalL2 p n),
      (memLp_rosenthalRV p n (ENNReal.ofReal r)).coeFn_toLp,
      (memLp_rosenthalRV p n 2).coeFn_toLp] with t hr1 hr2 hr3 hr4
    rw [hr1, hr2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, rosenthalL2, hr3, hr4]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ c n • fr n),
    Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ c n • rosenthalL2 p n),
    (Finset.eventually_all (Finset.range N)).mpr hterms] with t h1 h2 h3
  rw [h1, h2]; exact Finset.sum_congr rfl fun n hn ↦ h3 n hn

private theorem rosenthal_mem_range_extendLp {p r : ℝ} [Fact (1 ≤ r)] {C : ℝ}
    {P : Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] Lp ℝ 2 (volume : Measure unitInterval)}
    (hP : IsLpBoundedOrthogProj (ENNReal.ofReal r) C P)
    (hfix : P = rosenthalProjL2 p) (n : ℕ) :
    (memLp_rosenthalRV p n (ENNReal.ofReal r)).toLp (rosenthalRV p n) ∈
      LinearMap.range (hP.extendLp ENNReal.ofReal_ne_top).toLinearMap := by
  let fn := (memLp_rosenthalRV p n (ENNReal.ofReal r)).toLp (rosenthalRV p n)
  refine ⟨fn, ?_⟩
  have hfp : MemLp ((rosenthalL2 p n : Lp ℝ 2 (volume : Measure unitInterval)) :
      unitInterval → ℝ) (ENNReal.ofReal r) volume :=
    (memLp_rosenthalRV p n (ENNReal.ofReal r)).ae_eq (memLp_rosenthalRV p n 2).coeFn_toLp.symm
  have h_eq : hfp.toLp (rosenthalL2 p n : unitInterval → ℝ) = fn :=
    Lp.ext (hfp.coeFn_toLp.trans ((memLp_rosenthalRV p n 2).coeFn_toLp.trans
      (memLp_rosenthalRV p n (ENNReal.ofReal r)).coeFn_toLp.symm))
  have hPfix : P (rosenthalL2 p n) = rosenthalL2 p n := by
    rw [hfix, rosenthalProjL2]
    exact (rosenthalSpanL2 p).starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  apply Lp.ext
  have hQapp := hP.extendLp_apply_of_memLp ENNReal.ofReal_ne_top (rosenthalL2 p n) hfp
  rw [h_eq, hPfix] at hQapp
  exact hQapp.trans ((memLp_rosenthalRV p n 2).coeFn_toLp.trans
    (memLp_rosenthalRV p n (ENNReal.ofReal r)).coeFn_toLp.symm)

/-- `rosenthalProjL2 p` is a `p`-`(rosenthalSymmetricConst p)`-bounded orthogonal projection on
`L^2(unitInterval)` for every `2 < p < ∞`. -/
theorem isLpBoundedOrthogProj_rosenthalProjL2 {p : ℝ} (hp : 2 < p) :
    IsLpBoundedOrthogProj (ENNReal.ofReal p) (rosenthalSymmetricConst p) (rosenthalProjL2 p) := by
  have horth : IsOrthogProj (rosenthalProjL2 p) := by
    rw [rosenthalProjL2]
    exact ⟨(rosenthalSpanL2 p).isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩
  refine ⟨horth, rosenthalSymmetricConst_pos hp.le, fun g hg ↦ ?_⟩
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (starProjection_finSpanL2_tendsto g)).exists_seq_tendsto_ae
  have hae_eq : ∀ k, (((finSpanL2 p (ns k)).starProjection g :
      Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      orthogProjFinset (rosenthalRV p) (Finset.range (ns k)) volume (g : unitInterval → ℝ) :=
    fun k ↦ by
      rw [starProjection_finSpanL2_eq hp (ns k) g]
      refine (Lp.coeFn_fun_finsetSum (Finset.range (ns k)) _).trans ?_
      have hterms : ∀ n ∈ Finset.range (ns k),
          ((((∫ t, rosenthalRV p n t * (g : unitInterval → ℝ) t ∂volume) /
            (∫ t, (rosenthalRV p n t) ^ 2 ∂volume)) • rosenthalL2 p n :
            Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
          fun t ↦ ((∫ x, rosenthalRV p n x * (g : unitInterval → ℝ) x ∂volume) /
            (∫ x, (rosenthalRV p n x) ^ 2 ∂volume)) * rosenthalRV p n t := fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul
            ((∫ x, rosenthalRV p n x * (g : unitInterval → ℝ) x ∂volume) /
              (∫ x, (rosenthalRV p n x) ^ 2 ∂volume)) (rosenthalL2 p n),
          (memLp_rosenthalRV p n 2).coeFn_toLp] with t h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, rosenthalL2, h2]
      filter_upwards [(Finset.eventually_all (Finset.range (ns k))).mpr hterms] with t ht
      rw [orthogProjFinset_def]; exact Finset.sum_congr rfl fun n hn ↦ ht n hn
  have hns_proj : ∀ᵐ t ∂volume,
      Tendsto (fun k ↦ orthogProjFinset (rosenthalRV p) (Finset.range (ns k)) volume
        (g : unitInterval → ℝ) t) atTop (𝓝 ((rosenthalProjL2 p g : unitInterval → ℝ) t)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr hae_eq] with t ht hteq; exact ht.congr fun k ↦ hteq k
  have hbound : ∀ k, eLpNorm (orthogProjFinset (rosenthalRV p) (Finset.range (ns k)) volume
      (g : unitInterval → ℝ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rosenthalSymmetricConst p) *
        eLpNorm (g : unitInterval → ℝ) (ENNReal.ofReal p) volume := fun k ↦
    eLpNorm_orthogProj_indep_threeValued_le hp.le (iIndepFun_rosenthalRV p)
      (fun n _ ↦ identDistrib_rosenthalRV_neg hp n)
      (fun n _ t ↦ rosenthalRV_mem_threeValued p n t)
      (fun n _ ↦ integral_rosenthalRV_sq_pos hp n) hg
  have hmeas_seq : ∀ k, AEStronglyMeasurable (orthogProjFinset (rosenthalRV p)
      (Finset.range (ns k)) volume (g : unitInterval → ℝ)) volume := fun k ↦ by
    rw [show orthogProjFinset (rosenthalRV p) (Finset.range (ns k)) volume (g : unitInterval → ℝ) =
        fun t ↦ ∑ n ∈ Finset.range (ns k),
          ((∫ x, rosenthalRV p n x * (g : unitInterval → ℝ) x ∂volume) /
            (∫ x, (rosenthalRV p n x) ^ 2 ∂volume)) * rosenthalRV p n t by
        ext t; exact orthogProjFinset_def _ _ _ _ t]
    exact Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      ((measurable_rosenthalRV p n).aestronglyMeasurable.const_mul _)
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hmeas_seq
    (Lp.memLp (rosenthalProjL2 p g)).aestronglyMeasurable hns_proj

/-- The range of the `L^p` extension of `rosenthalProjL2 p` coincides with `rosenthalSubspace p`. -/
theorem range_extendLp_rosenthalProjL2 {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    LinearMap.range ((isLpBoundedOrthogProj_rosenthalProjL2 hp).extendLp
      ENNReal.ofReal_ne_top).toLinearMap = rosenthalSubspace p := by
  have hP := isLpBoundedOrthogProj_rosenthalProjL2 hp
  let Q := hP.extendLp (ENNReal.ofReal_ne_top (r := p))
  have hp0 : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp.le
  refine le_antisymm ?_ ?_
  · have hclosed : IsClosed (rosenthalSubspace p :
        Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))) :=
      Submodule.isClosed_topologicalClosure _
    have hmem_int : ∀ f ∈ lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p)
        (μ := (volume : Measure unitInterval)), Q f ∈ rosenthalSubspace p := by
      intro f hf
      let f_sub : lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p)
          (μ := (volume : Measure unitInterval)) := ⟨f, hf⟩
      let g₂ : Lp ℝ 2 (volume : Measure unitInterval) := lpTwoSubmodule.toL2 f_sub
      have hfp : MemLp (g₂ : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
        (Lp.memLp f).ae_eq (lpTwoSubmodule.toL2_ae f_sub).symm
      have hf_eq : hfp.toLp (g₂ : unitInterval → ℝ) = f :=
        Lp.ext (hfp.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae f_sub))
      have hQf : (Q f : unitInterval → ℝ) =ᵐ[volume] (rosenthalProjL2 p g₂ : unitInterval → ℝ) := by
        rw [← hf_eq]; exact hP.extendLp_apply_of_memLp ENNReal.ofReal_ne_top g₂ hfp
      let c : ℕ → ℝ := fun n ↦
        (∫ t, rosenthalRV p n t * (g₂ : unitInterval → ℝ) t ∂volume) /
          (∫ t, (rosenthalRV p n t) ^ 2 ∂volume)
      let a : ℕ → ℝ := fun n ↦ c n * ‖rosenthalLp p n‖
      have ha_Lp : Memℓp a (ENNReal.ofReal p) := by
        refine memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (c := (rosenthalSymmetricConst p * ‖f‖) ^ p) fun s ↦ ?_)
        let X : ℕ → unitInterval → ℝ := fun n t ↦ c n * rosenthalRV p n t
        have h1 := lp_sum_le_eLpNorm_sum_symmetric hp.le
          ((iIndepFun_rosenthalRV p).comp (fun n u ↦ c n * u)
            fun _ ↦ measurable_const.mul measurable_id)
          (fun n _ ↦ identDistrib_const_mul_neg _ (identDistrib_rosenthalRV_neg hp n))
          (fun n _ ↦ (memLp_rosenthalRV p n (ENNReal.ofReal p)).const_mul _) (s := s)
        have h2 := eLpNorm_orthogProj_indep_threeValued_le hp.le (iIndepFun_rosenthalRV p)
          (fun n _ ↦ identDistrib_rosenthalRV_neg hp n)
          (fun n _ t ↦ rosenthalRV_mem_threeValued p n t)
          (fun n _ ↦ integral_rosenthalRV_sq_pos hp n) hfp (s := s)
        have hproj_eq : orthogProjFinset (rosenthalRV p) s volume (g₂ : unitInterval → ℝ) =
            fun ω ↦ ∑ n ∈ s, ((fun u ↦ c n * u) ∘ rosenthalRV p n) ω := by
          ext ω; simp [orthogProjFinset_def, c]
        rw [hproj_eq] at h2
        have hcomb := h1.trans h2
        have hsum_X : ∑ n ∈ s, (eLpNorm (fun ω ↦ ((fun u ↦ c n * u) ∘ rosenthalRV p n) ω)
              (ENNReal.ofReal p) volume) ^ p =
            ENNReal.ofReal (∑ n ∈ s, ‖a n‖ ^ (ENNReal.ofReal p).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _,
            ENNReal.toReal_ofReal hp0.le]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hXn : eLpNorm (X n) (ENNReal.ofReal p) volume = ENNReal.ofReal |a n| := by
            rw [show X n = fun t ↦ c n * rosenthalRV p n t from rfl,
              eLpNorm_const_mul_rosenthalRV _ n (ENNReal.ofReal p),
              show (eLpNorm (rosenthalRV p n) (ENNReal.ofReal p) volume).toReal =
                  ‖rosenthalLp p n‖ by rw [rosenthalLp, Lp.norm_toLp],
              ← abs_of_pos (norm_rosenthalLp_pos hp n),
              ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
          rw [show (fun ω ↦ ((fun u ↦ c n * u) ∘ rosenthalRV p n) ω) = X n from rfl, hXn,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.norm_eq_abs]
        have hRHS : ENNReal.ofReal (rosenthalSymmetricConst p) *
            eLpNorm (g₂ : unitInterval → ℝ) (ENNReal.ofReal p) volume =
            ENNReal.ofReal (rosenthalSymmetricConst p * ‖f‖) := by
          rw [show (g₂ : unitInterval → ℝ) = (lpTwoSubmodule.toL2 f_sub : unitInterval → ℝ) from
              rfl,
            eLpNorm_congr_ae (lpTwoSubmodule.toL2_ae f_sub),
            show eLpNorm (f_sub.1 : unitInterval → ℝ) (ENNReal.ofReal p) volume =
                ENNReal.ofReal ‖f‖ by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)],
            ← ENNReal.ofReal_mul (rosenthalSymmetricConst_pos hp.le).le]
        rw [hsum_X, hRHS, ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)] at hcomb
        have hle1 : (∑ n ∈ s, ‖a n‖ ^ (ENNReal.ofReal p).toReal) ^ (1 / p) ≤
            rosenthalSymmetricConst p * ‖f‖ :=
          (ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg (rosenthalSymmetricConst_pos hp.le).le (norm_nonneg f))).mp hcomb
        have hrpow := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          hle1 hp0.le
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
      have ha_wL2 : Memℓp (fun n ↦ a n * canonicalRosenthalWeight p n) 2 := by
        refine memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (c := ‖g₂‖ ^ 2) fun s ↦ ?_)
        let N : ℕ := s.sup id + 1
        have hsum_le : ∑ n ∈ s, ‖a n * canonicalRosenthalWeight p n‖ ^ (2 : ℝ≥0∞).toReal ≤
            ∑ n ∈ Finset.range N, (c n * ‖rosenthalL2 p n‖) ^ 2 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))
            fun _ _ _ ↦ sq_nonneg _).trans_eq' (Finset.sum_congr rfl fun n _ ↦ ?_)
          rw [show a n * canonicalRosenthalWeight p n = c n * ‖rosenthalL2 p n‖ by
              dsimp only [a]; rw [mul_assoc, ← norm_rosenthalL2_div_norm_rosenthalLp hp n,
                mul_div_cancel₀ _ (norm_rosenthalLp_pos hp n).ne'],
            show (2 : ℝ≥0∞).toReal = 2 by rfl, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        refine hsum_le.trans ?_
        have hproj_sq : ‖(finSpanL2 p N).starProjection g₂‖ ^ 2 =
            ∑ n ∈ Finset.range N, (c n * ‖rosenthalL2 p n‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, starProjection_finSpanL2_eq hp N g₂, sum_inner]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [inner_sum, Finset.sum_eq_single m (fun n _ hnm ↦ by
            rw [inner_smul_left, inner_smul_right, rosenthalL2_inner_eq_zero hp hnm.symm]; ring)
            (fun h ↦ absurd hm h), real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
          dsimp only [c]; ring
        rw [← hproj_sq]
        exact sq_le_sq'
          (by linarith [norm_nonneg ((finSpanL2 p N).starProjection g₂), norm_nonneg g₂])
          (le_trans ((finSpanL2 p N).starProjection.le_opNorm g₂)
            (mul_le_of_le_one_left (norm_nonneg g₂) (finSpanL2 p N).starProjection_norm_le))
      let x : RosenthalXp p := ⟨a, ha_Lp, ha_wL2⟩
      let z : rosenthalSubspace p := rosenthalEquiv hp x
      have hz_L2_mem : MemLp (z.1 : unitInterval → ℝ) 2 volume :=
        (Lp.memLp z.1).mono_exponent h2le
      let z₂ : Lp ℝ 2 (volume : Measure unitInterval) := hz_L2_mem.toLp _
      have htend_Lp : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • rosenthalLp p n)
          atTop (𝓝 z.1) := by
        have hcomp := ((rosenthalSubspace p).subtypeL.continuous.tendsto z).comp
          (((rosenthalEquiv hp).continuous.tendsto x).comp
            ((RosenthalXpw.unitVectorBasis p
              (canonicalRosenthalWeight p)).expansion x).tendsto_sum_nat)
        refine hcomp.congr fun N ↦ ?_
        change (rosenthalSubspace p).subtype (rosenthalEquiv hp (∑ n ∈ Finset.range N,
          a n • RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p) n)) = _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_smul, map_smul, rosenthalEquiv_apply_basis hp n]
        change a n • (‖rosenthalLp p n‖⁻¹ • rosenthalLp p n) = c n • rosenthalLp p n
        rw [smul_smul]; dsimp only [a]
        rw [mul_assoc, mul_inv_cancel₀ (norm_rosenthalLp_pos hp n).ne', mul_one]
      have htend_L2_z : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • rosenthalL2 p n)
          atTop (𝓝 z₂) := by
        rw [NormedAddCommGroup.tendsto_atTop] at htend_Lp ⊢
        intro ε hε; obtain ⟨M, hM⟩ := htend_Lp ε hε
        refine ⟨M, fun N hN ↦ ?_⟩
        have hs_ae : (((∑ n ∈ Finset.range N, c n • rosenthalLp p n :
              Lp ℝ (ENNReal.ofReal p) volume) : unitInterval → ℝ) -
              (z.1 : unitInterval → ℝ)) =ᵐ[volume]
            (((∑ n ∈ Finset.range N, c n • rosenthalL2 p n :
              Lp ℝ 2 volume) : unitInterval → ℝ) - (z₂ : unitInterval → ℝ)) := by
          filter_upwards [coeFn_finsetSum_smul_rosenthal (p := p) (r := p) c N,
            hz_L2_mem.coeFn_toLp] with t ht1 ht2
          dsimp only [Pi.sub_apply]
          have h1 : (((∑ n ∈ Finset.range N, c n • rosenthalLp p n :
              Lp ℝ (ENNReal.ofReal p) volume) : unitInterval → ℝ) t) =
              (((∑ n ∈ Finset.range N, c n • rosenthalL2 p n :
                Lp ℝ 2 volume) : unitInterval → ℝ) t) := ht1
          have h2 : (z₂ : unitInterval → ℝ) t = (z.1 : unitInterval → ℝ) t := ht2
          rw [h1, h2]
        have hnorm_le : ‖(∑ n ∈ Finset.range N, c n • rosenthalL2 p n) - z₂‖ ≤
            ‖(∑ n ∈ Finset.range N, c n • rosenthalLp p n) - z.1‖ := by
          rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _),
            ← eLpNorm_congr_ae hs_ae]
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            ((eLpNorm_le_eLpNorm_of_exponent_le h2le).trans_eq
              (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm))
        exact hnorm_le.trans_lt (hM N hN)
      have hz2_eq : z₂ = rosenthalProjL2 p g₂ := tendsto_nhds_unique htend_L2_z
        ((starProjection_finSpanL2_tendsto g₂).congr fun N ↦ starProjection_finSpanL2_eq hp N g₂)
      have hQ_eq : Q f = z.1 := by
        apply Lp.ext
        filter_upwards [hQf, hz_L2_mem.coeFn_toLp] with t ht1 ht2
        rw [ht1, ← hz2_eq]; exact ht2
      rw [hQ_eq]; exact z.2
    rintro _ ⟨g, rfl⟩
    have hg_cl : g ∈ closure (lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p)
        (μ := (volume : Measure unitInterval)) : Set _) := by
      rw [(dense_lpTwoSubmodule ENNReal.ofReal_ne_top).closure_eq]; trivial
    exact (hclosed.preimage Q.continuous).closure_subset_iff.mpr hmem_int hg_cl
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨n, rfl⟩; exact rosenthal_mem_range_extendLp hP rfl n
    · have hid : Q.comp Q = Q := hP.extendLp_comp_self ENNReal.ofReal_ne_top
      have heq : (LinearMap.range Q.toLinearMap :
          Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))) = {x | Q x = x} := by
        ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hid y, fun hx ↦ ⟨x, hx⟩⟩
      change IsClosed (LinearMap.range Q.toLinearMap :
        Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)))
      rw [heq]; exact isClosed_eq Q.continuous continuous_id

/-- `rosenthalSubspace p` is `7.35 * (p / Real.log p)`-orthogonally complemented in
`L^p(unitInterval)` for every `2 < p < ∞`. -/
theorem isOrthogComplemented_rosenthalSubspace {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    IsOrthogComplemented (ENNReal.ofReal p) (7.35 * (p / Real.log p)) (rosenthalSubspace p) := by
  have hconst : rosenthalSymmetricConst p = 7.35 * (p / Real.log p) := by
    rw [rosenthalSymmetricConst_def]; norm_num
  have hP : IsLpBoundedOrthogProj (ENNReal.ofReal p) (7.35 * (p / Real.log p))
      (rosenthalProjL2 p) := by
    rw [← hconst]; exact isLpBoundedOrthogProj_rosenthalProjL2 hp
  refine ⟨Submodule.isClosed_topologicalClosure _, ENNReal.ofReal_ne_top, rosenthalProjL2 p, hP, ?_⟩
  rw [hP.extendLp_eq_of_eq (isLpBoundedOrthogProj_rosenthalProjL2 hp) ENNReal.ofReal_ne_top]
  exact (range_extendLp_rosenthalProjL2 hp).symm

/-- Orthogonal complementation of `RosenthalXp p` in `L_p[0, 1]`: for every `2 < p < ∞`,
`RosenthalXp p` is topologically isomorphic to a `7.35 * (p / Real.log p)`-orthogonally
complemented subspace of `L_p[0, 1]`. -/
theorem xp_isOrthogComplemented {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    ∃ X : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)),
      IsOrthogComplemented (ENNReal.ofReal p) (7.35 * (p / Real.log p)) X ∧
      Nonempty (RosenthalXp p ≃L[ℝ] X) :=
  ⟨rosenthalSubspace p, isOrthogComplemented_rosenthalSubspace hp, ⟨rosenthalEquiv hp⟩⟩

/-- Explicit three-valued independent symmetric random-variable realization of
`xp_isOrthogComplemented`. -/
theorem xp_isOrthogComplemented_indep_threeValued {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    ∃ (f : ℕ → unitInterval → ℝ)
      (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) (volume : Measure unitInterval)),
      iIndepFun f volume ∧
      (∀ n, IdentDistrib (f n) (-f n) volume volume) ∧
      (∀ n t, f n t = -1 ∨ f n t = 0 ∨ f n t = 1) ∧
      let X : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :=
        (Submodule.span ℝ (Set.range fun n ↦ (hf n).toLp (f n))).topologicalClosure
      IsOrthogComplemented (ENNReal.ofReal p) (7.35 * (p / Real.log p)) X ∧
      Nonempty (RosenthalXp p ≃L[ℝ] X) :=
  ⟨rosenthalRV p, fun n ↦ memLp_rosenthalRV p n (ENNReal.ofReal p),
    iIndepFun_rosenthalRV p, identDistrib_rosenthalRV_neg hp, rosenthalRV_mem_threeValued p,
    isOrthogComplemented_rosenthalSubspace hp, ⟨rosenthalEquiv hp⟩⟩

end XpOrthogComplemented

/-! ### Part 3: Dual realization of `X_{q,w}` (`1 < q < 2`) in `L_q[0, 1]` -/

section XqwOrthogComplemented

/-- Closed linear span `Y = \overline{\mathrm{span}}\{f_n : n ∈ ℕ\}` in `L^q(unitInterval)` of the
same independent symmetric `{-1, 0, 1}` sequence `(f_n)` constructed for `p`. -/
@[expose] def rosenthalDualSubspace (p q : ℝ) [Fact (1 ≤ q)] :
    Submodule ℝ (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (Set.range fun n ↦
    (memLp_rosenthalRV p n (ENNReal.ofReal q)).toLp (rosenthalRV p n))).topologicalClosure

/-- Definitional formula for `rosenthalDualSubspace`. -/
theorem rosenthalDualSubspace_def (p q : ℝ) [Fact (1 ≤ q)] :
    rosenthalDualSubspace p q = (Submodule.span ℝ (Set.range fun n ↦
      (memLp_rosenthalRV p n (ENNReal.ofReal q)).toLp (rosenthalRV p n))).topologicalClosure :=
  rfl

private def strongDualEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    StrongDual ℝ F ≃L[ℝ] StrongDual ℝ E :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.precomp ℝ (e : E →L[ℝ] F))
    (ContinuousLinearMap.precomp ℝ (e.symm : F →L[ℝ] E))
    (fun φ ↦ by ext x; simp) (fun ψ ↦ by ext y; simp)

private theorem holderConjugate_ofReal_conj {q : ℝ} (hq₁ : 1 < q) :
    (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  have hp0 : 0 < q / (q - 1) := div_pos hq0 (sub_pos.mpr hq₁)
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le)
      (inv_nonneg.mpr hq0.le), show (q / (q - 1))⁻¹ + q⁻¹ = 1 by field_simp; ring,
    ENNReal.ofReal_one]

/-- Realization of `RosenthalXqw q w` (`1 < q < 2`) as the `7.35 * (p / Real.log p)`-orthogonally
complemented subspace `rosenthalDualSubspace p q ≤ L_q[0, 1]` spanned by `rosenthalRV p`, where
`p = q / (q - 1)` is the Hölder conjugate exponent and `w` satisfies the `(∗)` weight property. -/
theorem xqw_isOrthogComplemented_rosenthalDualSubspace {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ q / (q - 1))] {w : ℕ → ℝ} (hw : IsRosenthalWeight (q / (q - 1)) w) :
    let p := q / (q - 1)
    let _ : Fact (1 ≤ q) := ⟨hq₁.le⟩
    IsOrthogComplemented (ENNReal.ofReal q) (7.35 * (p / Real.log p))
        (rosenthalDualSubspace p q) ∧
      Nonempty (RosenthalXqw q w ≃L[ℝ] rosenthalDualSubspace p q) := by
  intro p _
  have hp : 2 < p := RosenthalXqw.two_lt_conjExponent hq₁ hq₂
  have hw' := isRosenthalWeight_canonicalRosenthalWeight hp
  have hpE_gt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hqE_le2 : ENNReal.ofReal q ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq₂.le
  have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    holderConjugate_ofReal_conj hq₁
  have hX := isOrthogComplemented_rosenthalSubspace hp
  obtain ⟨hXq_compl, Φ, _, _, _⟩ :=
    hX.dualEquiv (q := ENNReal.ofReal q) hpE_gt ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hPq := hX.isLpBoundedOrthogProj_orthogProjL2.holderConjugate (q := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  let Qq := hPq.extendLp (ENNReal.ofReal_ne_top (r := q))
  let Xq : Submodule ℝ (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval)) :=
    LinearMap.range Qq.toLinearMap
  have hProj_eq : hX.orthogProjL2 = rosenthalProjL2 p := by
    refine IsOrthogComplemented.proj_unique (C₂ := rosenthalSymmetricConst p)
      ENNReal.ofReal_ne_top hX.isLpBoundedOrthogProj_orthogProjL2
      (isLpBoundedOrthogProj_rosenthalProjL2 hp) ?_
    rw [← hX.orthogProjLp_def, hX.range_orthogProjLp, range_extendLp_rosenthalProjL2 hp]
  have hXq_eq : Xq = rosenthalDualSubspace p q := by
    refine le_antisymm ?_
      (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hXq_compl.1)
    · have hclosed : IsClosed (rosenthalDualSubspace p q :
          Set (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval))) :=
        Submodule.isClosed_topologicalClosure _
      have hmem_int : ∀ g ∈ lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal q)
          (μ := (volume : Measure unitInterval)), Qq g ∈ rosenthalDualSubspace p q := by
        intro g hg
        let g_sub : lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal q)
            (μ := (volume : Measure unitInterval)) := ⟨g, hg⟩
        let g₂ : Lp ℝ 2 (volume : Measure unitInterval) := lpTwoSubmodule.toL2 g_sub
        have hgq : MemLp (g₂ : unitInterval → ℝ) (ENNReal.ofReal q) volume :=
          (Lp.memLp g).ae_eq (lpTwoSubmodule.toL2_ae g_sub).symm
        have hQg : (Qq g : unitInterval → ℝ) =ᵐ[volume]
            (rosenthalProjL2 p g₂ : unitInterval → ℝ) := by
          have hg_eq : hgq.toLp (g₂ : unitInterval → ℝ) = g :=
            Lp.ext (hgq.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae g_sub))
          rw [← hg_eq, ← hProj_eq]
          exact hPq.extendLp_apply_of_memLp ENNReal.ofReal_ne_top g₂ hgq
        let c : ℕ → ℝ := fun n ↦
          (∫ t, rosenthalRV p n t * (g₂ : unitInterval → ℝ) t ∂volume) /
            (∫ t, (rosenthalRV p n t) ^ 2 ∂volume)
        let fq : ℕ → Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval) :=
          fun n ↦ (memLp_rosenthalRV p n (ENNReal.ofReal q)).toLp (rosenthalRV p n)
        have htend_Y : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • fq n) atTop (𝓝 (Qq g)) := by
          rw [NormedAddCommGroup.tendsto_atTop]
          have htend_P := starProjection_finSpanL2_tendsto (p := p) g₂
          rw [NormedAddCommGroup.tendsto_atTop] at htend_P
          intro ε hε; obtain ⟨M, hM⟩ := htend_P ε hε
          refine ⟨M, fun N hN ↦ ?_⟩
          have hs_ae : (((∑ n ∈ Finset.range N, c n • fq n :
                Lp ℝ (ENNReal.ofReal q) volume) : unitInterval → ℝ) -
                (Qq g : unitInterval → ℝ)) =ᵐ[volume]
              ((((finSpanL2 p N).starProjection g₂ : Lp ℝ 2 volume) : unitInterval → ℝ) -
                (rosenthalProjL2 p g₂ : unitInterval → ℝ)) := by
            rw [starProjection_finSpanL2_eq hp N g₂]
            filter_upwards [coeFn_finsetSum_smul_rosenthal (p := p) (r := q) c N, hQg]
              with t ht1 ht2
            dsimp only [Pi.sub_apply, fq, c] at ht1 ⊢
            rw [ht1, ht2]
          have hnorm_le : ‖(∑ n ∈ Finset.range N, c n • fq n) - Qq g‖ ≤
              ‖(finSpanL2 p N).starProjection g₂ - rosenthalProjL2 p g₂‖ := by
            rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _),
              eLpNorm_congr_ae hs_ae]
            exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
              ((eLpNorm_le_eLpNorm_of_exponent_le hqE_le2).trans_eq
                (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm))
          exact hnorm_le.trans_lt (hM N hN)
        exact hclosed.mem_of_tendsto htend_Y (Eventually.of_forall fun N ↦
          Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _
            (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)))
      rintro _ ⟨g, rfl⟩
      have hg_cl : g ∈ closure (lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal q)
          (μ := (volume : Measure unitInterval)) : Set _) := by
        rw [(dense_lpTwoSubmodule ENNReal.ofReal_ne_top).closure_eq]; trivial
      exact (hclosed.preimage Qq.continuous).closure_subset_iff.mpr hmem_int hg_cl
    · rintro _ ⟨n, rfl⟩; exact rosenthal_mem_range_extendLp hPq hProj_eq n
  change IsOrthogComplemented (ENNReal.ofReal q) (7.35 * (p / Real.log p)) Xq at hXq_compl
  rw [hXq_eq] at hXq_compl
  refine ⟨hXq_compl, ?_⟩
  let eDual : StrongDual ℝ (rosenthalSubspace p) ≃L[ℝ] RosenthalXqw q w :=
    strongDualEquiv ((RosenthalXpw.equivOfRosenthalWeight hp hw hw').trans (rosenthalEquiv hp))
  let eSub : Xq ≃L[ℝ] rosenthalDualSubspace p q :=
    (LinearIsometryEquiv.ofEq Xq (rosenthalDualSubspace p q) hXq_eq).toContinuousLinearEquiv
  exact ⟨((eSub.symm.trans Φ).trans eDual).symm⟩

/-- Explicit three-valued independent symmetric random-variable realization of `RosenthalXqw q w`
in `L_q[0, 1]` (`1 < q < 2`). -/
theorem xqw_isOrthogComplemented_indep_threeValued {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ q / (q - 1))] {w : ℕ → ℝ} (hw : IsRosenthalWeight (q / (q - 1)) w) :
    let _ : Fact (1 ≤ q) := ⟨hq₁.le⟩
    ∃ (f : ℕ → unitInterval → ℝ)
      (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) (volume : Measure unitInterval)),
      iIndepFun f volume ∧
      (∀ n, IdentDistrib (f n) (-f n) volume volume) ∧
      (∀ n t, f n t = -1 ∨ f n t = 0 ∨ f n t = 1) ∧
      let p := q / (q - 1)
      let Y : Submodule ℝ (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval)) :=
        (Submodule.span ℝ (Set.range fun n ↦ (hf n).toLp (f n))).topologicalClosure
      IsOrthogComplemented (ENNReal.ofReal q) (7.35 * (p / Real.log p)) Y ∧
      Nonempty (RosenthalXqw q w ≃L[ℝ] Y) := by
  intro _
  let p := q / (q - 1)
  have hp : 2 < p := RosenthalXqw.two_lt_conjExponent hq₁ hq₂
  obtain ⟨hcompl, ⟨e⟩⟩ := xqw_isOrthogComplemented_rosenthalDualSubspace hq₁ hq₂ hw
  exact ⟨rosenthalRV p, fun n ↦ memLp_rosenthalRV p n (ENNReal.ofReal q),
    iIndepFun_rosenthalRV p, identDistrib_rosenthalRV_neg hp, rosenthalRV_mem_threeValued p,
    hcompl, ⟨e⟩⟩

end XqwOrthogComplemented

end XpComplemented

end Papers.arxiv_2401_09583
