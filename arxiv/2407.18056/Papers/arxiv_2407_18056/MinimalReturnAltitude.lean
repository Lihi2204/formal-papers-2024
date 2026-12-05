module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Piccioli, "Computing an Aircraft's
   Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind",
   arXiv:2407.18056 (v1), https://arxiv.org/abs/2407.18056v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2407_18056.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Minimal Return Altitude Problem: Equivalences, Counterexample, and HJB Equations

This module formalizes Section II.D and Appendix A of `arXiv:2407.18056v1` (*Computing an
Aircraft's Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind* by Giovanni
Piccioli): MRAP lower bounds and airport initial condition, the relaxed-descending inequality
$V_2 \le V$, a smooth altitude-dependent wind counterexample with $V_2(\bm y) < V(\bm y)$, the sharp
repaired equality $V_2 = V$ under altitude-independent wind, the unconditional time-reversal
equivalence $V_3 = V_2$ for arbitrary 3D winds, and the MRAP HJB derivation and windless
simplifications in 2D and 1D.

## Main declarations

- `Papers.arxiv_2407_18056.minReturnAltitude_airfield_eq`,
  `Papers.arxiv_2407_18056.hMin_le_minReturnAltitude`, and
  `Papers.arxiv_2407_18056.minReturnAltitudeRelaxed_le_minReturnAltitude`.
- `Papers.arxiv_2407_18056.lemmaA1_counterexample_altitude_wind`,
  `Papers.arxiv_2407_18056.exists_relaxedDescTraj_iff_mem_glidingReachableRegion`, and
  `Papers.arxiv_2407_18056.minReturnAltitudeRelaxed_eq_of_altitudeIndepWind`.
- `Papers.arxiv_2407_18056.exists_relaxedDescTraj_iff_exists_relaxedClimbTraj`,
  `Papers.arxiv_2407_18056.minReturnAltitudeReversed_eq_minReturnAltitudeRelaxed`, and
  `Papers.arxiv_2407_18056.minReturnAltitudeReversed_eq_minReturnAltitude`.
- `Papers.arxiv_2407_18056.climbConstraintSet`,
  `Papers.arxiv_2407_18056.sSup_norm_climbConstraintSet`, and
  `Papers.arxiv_2407_18056.sInf_neg_inner_climbConstraintSet`.
- `Papers.arxiv_2407_18056.isMRAPHJBSolution_iff_isMRAPWindlessHJBSolution`,
  `Papers.arxiv_2407_18056.mrap_1d_windless_hjb_iff`, and
  `Papers.arxiv_2407_18056.not_differentiableAt_cone_terrain_transition`.

## Source correspondence

- `apssamp.tex` Section II.D (`sec:mrap_main`, `eq:V_mrap`--`eq:HJB_mrap_inicond`) and Appendix A.1
  (`app:mrap`, `eq:mrap_app`--`eq:constraints_mrap_V3`, Lemma A.1 and Lemma A.2).
- `apssamp.tex` Appendix A.2--A.3 (`eq:HJB_deriv_mrap`--`eq:mrap_windless`, `fig:mrap_1d_sketch`).

## Formalization Notes

See `README.md#formalization-notes` for the altitude-dependent wind discrepancy in the first
lemma of Appendix A.1 (`apssamp.tex` lines 414--444), witnessed by
`lemmaA1_counterexample_altitude_wind` and repaired under altitude-independent wind by
`minReturnAltitudeRelaxed_eq_of_altitudeIndepWind`.
-/

public section

namespace Papers.arxiv_2407_18056

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ContDiff ENNReal

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Basic MRAP Properties and Airport Initial Condition -/

private lemma admissibleHeightTraj_max_le_z₀ {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : R2 × ℝ → R2} {hMin : R2 → ℝ} {y x_a : R2} {z₀ h_f : ℝ} {x a : ℝ → R2}
    (htraj : AdmissibleHeightTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a) :
    max (hMin y) (hMin x_a) ≤ z₀ := by
  rw [admissibleHeightTraj_def] at htraj; obtain ⟨hh_f, _, _, hx_eq, hx_end, hhMin, _⟩ := htraj
  have hx0 : x 0 = y := by simpa using hx_eq 0 ⟨le_rfl, hh_f⟩
  exact max_le (by simpa [hx0] using hhMin 0 ⟨le_rfl, hh_f⟩)
    (by have h := hhMin h_f ⟨hh_f, le_rfl⟩; rw [hx_end] at h; linarith)

private lemma relaxedDescTraj_max_le_z₀ {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : R2 × ℝ → R2} {hMin : R2 → ℝ} {y x_a : R2} {z₀ h_f : ℝ} {x a : ℝ → R2} {lam : ℝ → ℝ}
    (htraj : RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam) :
    max (hMin y) (hMin x_a) ≤ z₀ := by
  rw [relaxedDescTraj_def] at htraj; obtain ⟨hh_f, _, _, _, _, hx_eq, hx_end, hhMin, _⟩ := htraj
  have hx0 : x 0 = y := by simpa using hx_eq 0 ⟨le_rfl, hh_f⟩
  exact max_le (by simpa [hx0] using hhMin 0 ⟨le_rfl, hh_f⟩)
    (by have h := hhMin h_f ⟨hh_f, le_rfl⟩; rw [hx_end] at h; linarith)

/-- Return-feasible initial altitudes `{z₀ | x_a ∈ GRR(y, z₀)}` are bounded below by
`max (hMin y) (hMin x_a)`. -/
theorem bddBelow_mrap_set (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (x_a y : EuclideanSpace ℝ (Fin 2)) :
    BddBelow {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀} :=
  ⟨max (hMin y) (hMin x_a), fun _ hz ↦
    let ⟨_, _, _, htraj⟩ := mem_glidingReachableRegion_iff.mp hz
    admissibleHeightTraj_max_le_z₀ htraj⟩

/-- Return-feasible initial altitudes for the relaxed descending problem `V₂` are bounded below by
`max (hMin y) (hMin x_a)`. -/
theorem bddBelow_relaxed_mrap_set (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (x_a y : EuclideanSpace ℝ (Fin 2)) :
    BddBelow {z₀ : ℝ | ∃ h_f x a lam,
      RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam} :=
  ⟨max (hMin y) (hMin x_a), fun _ ⟨_, _, _, _, htraj⟩ ↦ relaxedDescTraj_max_le_z₀ htraj⟩

/-- Obstacle-clearance lower bound `hMin y ≤ V y` whenever `x_a` is reachable from `y`. -/
theorem hMin_le_minReturnAltitude {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {x_a y : EuclideanSpace ℝ (Fin 2)}
    (hne : {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀}.Nonempty) :
    hMin y ≤ minReturnAltitude s vStall vNeverExceed W hMin x_a y := by
  rw [minReturnAltitude_def]; exact le_csInf hne fun _ hz ↦
    let ⟨_, _, _, htraj⟩ := mem_glidingReachableRegion_iff.mp hz
    (le_max_left _ _).trans (admissibleHeightTraj_max_le_z₀ htraj)

/-- Airfield-elevation lower bound `hMin x_a ≤ V y` whenever `x_a` is reachable from `y`. -/
theorem hMin_airfield_le_minReturnAltitude {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {x_a y : EuclideanSpace ℝ (Fin 2)}
    (hne : {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀}.Nonempty) :
    hMin x_a ≤ minReturnAltitude s vStall vNeverExceed W hMin x_a y := by
  rw [minReturnAltitude_def]; exact le_csInf hne fun _ hz ↦
    let ⟨_, _, _, htraj⟩ := mem_glidingReachableRegion_iff.mp hz
    (le_max_right _ _).trans (admissibleHeightTraj_max_le_z₀ htraj)

/-- Airport initial condition `V(x_a) = hMin(x_a)` whenever the admissible airspeed set is
nonempty. -/
theorem minReturnAltitude_airfield_eq (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (x_a : EuclideanSpace ℝ (Fin 2))
    (hne : (allowedAirspeeds s vStall vNeverExceed).Nonempty) :
    minReturnAltitude s vStall vNeverExceed W hMin x_a x_a = hMin x_a := by
  obtain ⟨aTilde₀, ha₀⟩ := hne
  have hmem : hMin x_a ∈
      {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin x_a z₀} := by
    change x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin x_a (hMin x_a)
    rw [mem_glidingReachableRegion_iff]
    refine ⟨0, fun _ ↦ x_a, fun _ ↦ aTilde₀ + W (x_a, hMin x_a), ?_⟩; rw [admissibleHeightTraj_def]
    refine ⟨le_rfl, measurable_const, IntervalIntegrable.refl, ?_, rfl, ?_, ?_⟩ <;>
      intro h hh <;> obtain rfl : h = 0 := le_antisymm hh.2 hh.1
    · simp
    · simp
    · rw [mem_allowedGroundSpeeds_iff_sub]; simpa using ha₀
  refine le_antisymm ?_ (hMin_le_minReturnAltitude ⟨hMin x_a, hmem⟩); rw [minReturnAltitude_def]
  exact csInf_le (bddBelow_mrap_set s vStall vNeverExceed W hMin x_a x_a) hmem

/-! ### 2. Unconditional Relaxed-Descending Inequality $V_2 \le V$ -/

/-- Every admissible unrelaxed lost-altitude trajectory is an admissible relaxed descending
trajectory with constant relaxation factor `λ ≡ 1`. -/
theorem admissibleHeightTraj_imp_relaxedDescTraj {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {y x_a : EuclideanSpace ℝ (Fin 2)} {z₀ h_f : ℝ}
    {x a : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htraj : AdmissibleHeightTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a) :
    RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a (fun _ ↦ 1) := by
  rw [admissibleHeightTraj_def] at htraj; rw [relaxedDescTraj_def]
  obtain ⟨hh_f, ha_m, hInt, hx_eq, hx_end, hhMin, ha_adm⟩ := htraj
  exact ⟨hh_f, ha_m, measurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, by simpa using hInt,
    fun h hh ↦ by simpa using hx_eq h hh, hx_end, hhMin, ha_adm⟩

/-- Unconditional relaxed-descending lower bound `V₂(y) ≤ V(y)` whenever `x_a` is reachable from
`y` at some initial altitude. -/
theorem minReturnAltitudeRelaxed_le_minReturnAltitude {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {x_a y : EuclideanSpace ℝ (Fin 2)}
    (hne : {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀}.Nonempty) :
    minReturnAltitudeRelaxed s vStall vNeverExceed W hMin x_a y ≤
      minReturnAltitude s vStall vNeverExceed W hMin x_a y := by
  rw [minReturnAltitudeRelaxed_def, minReturnAltitude_def]
  exact csInf_le_csInf (bddBelow_relaxed_mrap_set s vStall vNeverExceed W hMin x_a y) hne
    fun _ hz ↦ let ⟨h_f, x, a, htraj⟩ := mem_glidingReachableRegion_iff.mp hz
      ⟨h_f, x, a, fun _ ↦ 1, admissibleHeightTraj_imp_relaxedDescTraj htraj⟩

/-! ### 3. Counterexample to $V_2 = V$ under Altitude-Dependent Wind -/

private noncomputable def cePolar : ℝ → ℝ := fun _ ↦ -1
private noncomputable def ceWindProfile (z : ℝ) : ℝ :=
  500 / (1 + (z / 2) ^ 12) - 4000 / (1 + (z - 4) ^ 12)
private noncomputable def ceWind (r : R2 × ℝ) : R2 := ceWindProfile r.2 • vec2 1 0
private noncomputable def ceTerrain (x : R2) : ℝ := 6 / (1 + 100 * ⟪vec2 1 0, x⟫ ^ 2)

private lemma norm_vec2_zero (c : ℝ) : ‖vec2 c 0‖ = |c| := by
  rw [norm_vec2]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_vec2_one_zero (v : R2) : ⟪vec2 1 0, v⟫ = v 0 := by
  (conv_lhs => rw [eq_vec2 v]); rw [inner_vec2]; ring

private lemma ceTerrain_coord (x : R2) : ceTerrain x = 6 / (1 + 100 * (x 0) ^ 2) := by
  simp [ceTerrain, inner_vec2_one_zero]

private lemma contDiff_ceWindProfile : ContDiff ℝ ∞ ceWindProfile :=
  (contDiff_const.div (contDiff_const.add ((contDiff_id.div_const 2).pow 12))
    fun _ ↦ by positivity).sub
    (contDiff_const.div (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 12))
      fun _ ↦ by positivity)

private lemma contDiff_ceWind : ContDiff ℝ ∞ ceWind :=
  (contDiff_ceWindProfile.comp contDiff_snd).smul_const (vec2 1 0)

private lemma contDiff_ceTerrain : ContDiff ℝ ∞ ceTerrain := by
  have hlin := (InnerProductSpace.toDual ℝ R2 (vec2 1 0)).contDiff (n := ∞)
  exact contDiff_const.div (contDiff_const.add (contDiff_const.mul (hlin.pow 2)))
    fun _ ↦ by positivity

private lemma ceWindProfile_bounds :
    (∀ z ∈ Icc (0 : ℝ) 1, 4997 / 10 ≤ ceWindProfile z ∧ ceWindProfile z ≤ 500) ∧
    (∀ z ∈ Icc (3 : ℝ) 5, ceWindProfile z ≤ -1500) ∧ (∀ z, 3 ≤ z → ceWindProfile z ≤ 1) ∧
    (∀ z, 8 ≤ z → |ceWindProfile z| ≤ 1 / 10) ∧ (∀ z, ceWindProfile z ≤ 500) := by
  have h500 : ∀ z : ℝ, 500 / (1 + (z / 2) ^ 12) ≤ 500 := fun z ↦ by
    rw [div_le_iff₀ (by positivity)]; linarith [show 0 ≤ (z / 2) ^ 12 by positivity]
  have h500_all : ∀ z : ℝ, ceWindProfile z ≤ 500 := fun z ↦ by
    dsimp [ceWindProfile]; linarith [h500 z, show 0 ≤ 4000 / (1 + (z - 4) ^ 12) by positivity]
  have h_mid : ∀ z ∈ Icc (3 : ℝ) 5, ceWindProfile z ≤ -1500 := fun z ⟨hz₃, hz₅⟩ ↦ by
    have hp12 : (z - 4) ^ 12 ≤ 1 := by
      rw [show (z - 4) ^ 12 = ((z - 4) ^ 2) ^ 6 by ring]
      exact pow_le_one₀ (sq_nonneg _) (by nlinarith)
    have h2 : 2000 ≤ 4000 / (1 + (z - 4) ^ 12) := by rw [le_div_iff₀ (by positivity)]; linarith
    dsimp [ceWindProfile]; linarith [h500 z]
  refine ⟨fun z ⟨hz₀, hz₁⟩ ↦ ?_, h_mid, fun z hz ↦ ?_, fun z hz ↦ ?_, h500_all⟩
  · have hp1 : (z / 2) ^ 12 ≤ (1 / 2) ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
    have h1 : 4998 / 10 ≤ 500 / (1 + (z / 2) ^ 12) := by
      rw [le_div_iff₀ (by positivity)]; norm_num at hp1; linarith
    have hp2 : (500000 : ℝ) ≤ (z - 4) ^ 12 := by
      rw [← show (4 - z) ^ 12 = (z - 4) ^ 12 by ring]
      exact (by norm_num : (500000 : ℝ) ≤ 3 ^ 12).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 12)
    have h2 : 4000 / (1 + (z - 4) ^ 12) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    dsimp [ceWindProfile]; exact ⟨by linarith, h500_all z⟩
  · by_cases hz4 : z ≤ 4
    · linarith [h_mid z ⟨hz, by linarith⟩]
    · push Not at hz4
      have hp : (4096 : ℝ) ≤ (z / 2) ^ 12 := (by norm_num : (4096 : ℝ) = 2 ^ 12).trans_le
        (pow_le_pow_left₀ (by positivity) (by linarith) 12)
      have h1 : 500 / (1 + (z / 2) ^ 12) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      dsimp [ceWindProfile]; linarith [show 0 ≤ 4000 / (1 + (z - 4) ^ 12) by positivity]
  · have hp1 : (50000 : ℝ) ≤ (z / 2) ^ 12 := (by norm_num : (50000 : ℝ) ≤ 4 ^ 12).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 12)
    have hp2 : (50000 : ℝ) ≤ (z - 4) ^ 12 := (by norm_num : (50000 : ℝ) ≤ 4 ^ 12).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 12)
    have h1 : 500 / (1 + (z / 2) ^ 12) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 4000 / (1 + (z - 4) ^ 12) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [abs_le]; dsimp [ceWindProfile]
    exact ⟨by linarith [show 0 ≤ 500 / (1 + (z / 2) ^ 12) by positivity],
      by linarith [show 0 ≤ 4000 / (1 + (z - 4) ^ 12) by positivity]⟩

private lemma mem_allowedAirspeeds_cePolar_iff {aTilde : R2} :
    aTilde ∈ allowedAirspeeds cePolar (√2) (√5) ↔ 1 < ‖aTilde‖ ∧ ‖aTilde‖ < 2 := by
  rw [mem_allowedAirspeeds_iff]
  have hsq : ‖airspeedVec cePolar aTilde‖ ^ 2 = ‖aTilde‖ ^ 2 + 1 := by
    rw [norm_sq_airspeedVec]; simp [cePolar]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hlo2 := pow_lt_pow_left₀ hlo (by positivity) two_ne_zero
    have hhi2 := pow_lt_pow_left₀ hhi (norm_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity), hsq] at hlo2; rw [Real.sq_sqrt (by positivity), hsq] at hhi2
    exact ⟨by nlinarith [norm_nonneg aTilde], by nlinarith [norm_nonneg aTilde]⟩
  · exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        (by rw [Real.sq_sqrt (by positivity), hsq]; nlinarith),
      lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (by rw [Real.sq_sqrt (by positivity), hsq]; nlinarith [norm_nonneg aTilde])⟩

private lemma altitudeLossVel_cePolar (p : R2) (z : ℝ) (a : R2) :
    altitudeLossVel cePolar ceWind p z a = a := by rw [altitudeLossVel_def]; simp [cePolar]

private lemma proj0_intervalIntegral {a b : ℝ} {f : ℝ → R2} (hf : IntervalIntegrable f volume a b) :
    (∫ u in a..b, f u) 0 = ∫ u in a..b, (f u) 0 := by
  let L : R2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ R2 (vec2 1 0)
  simpa [L, inner_vec2_one_zero] using (L.intervalIntegral_comp_comm hf).symm

private lemma ce_unrelaxed_reachable_at_400 :
    vec2 (807 / 2) 0 ∈ glidingReachableRegion cePolar (√2) (√5) ceWind ceTerrain 0 400 := by
  rw [mem_glidingReachableRegion_iff]
  refine ⟨1614 / 5, fun h ↦ vec2 (5 / 4 * h) 0, fun _ ↦ vec2 (5 / 4) 0, ?_⟩
  rw [admissibleHeightTraj_def]; refine ⟨by positivity, measurable_const, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [altitudeLossVel_cePolar]; exact intervalIntegrable_const
  · intro h _; simp_rw [altitudeLossVel_cePolar, intervalIntegral.integral_const, sub_zero,
      zero_add, vec2_smul]; congr 1 <;> ring
  · congr 1; norm_num
  · intro h hh; rw [ceTerrain_coord]
    have hle : (6 : ℝ) / (1 + 100 * (vec2 (5 / 4 * h) 0 0) ^ 2) ≤ 6 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (5 / 4 * h)]
    linarith [hh.2]
  · intro h hh; rw [mem_allowedGroundSpeeds_iff_sub, mem_allowedAirspeeds_cePolar_iff]
    have hw := abs_le.mp (ceWindProfile_bounds.2.2.2.1 (400 - h) (by linarith [hh.2]))
    have hsub : vec2 (5 / 4) 0 - ceWind (vec2 (5 / 4 * h) 0, 400 - h) =
        vec2 (5 / 4 - ceWindProfile (400 - h)) 0 := by simp [ceWind]
    rw [hsub, norm_vec2_zero, abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma ce_relaxed_reachable_at_10 :
    ∃ h_f x a lam,
      RelaxedDescTraj cePolar (√2) (√5) ceWind ceTerrain 0 10 (vec2 (807 / 2) 0) h_f x a lam := by
  let a : ℝ → R2 := fun u ↦ if u ≤ 2 then vec2 (5 / 4) 0
    else if u ≤ 9 then (3 / 2 + ceWindProfile (10 - u)) • vec2 1 0 else vec2 (2005 / 4) 0
  let lam : ℝ → ℝ := fun u ↦ if u ≤ 2 then 1 else if u ≤ 9 then 0 else 1
  let v : ℝ → R2 := fun u ↦ lam u • a u
  let x : ℝ → R2 := fun h ↦ ∫ u in (0 : ℝ)..h, v u
  have hv_eq : ∀ u, v u =
      if u ≤ 2 then vec2 (5 / 4) 0 else if u ≤ 9 then 0 else vec2 (2005 / 4) 0 := fun u ↦ by
    dsimp [v, lam, a]; split_ifs <;> simp
  have ha_meas : Measurable a := by
    have hc : Continuous (fun u : ℝ ↦ 3 / 2 + ceWindProfile (10 - u)) := continuous_const.add
      (contDiff_ceWindProfile.continuous.comp (continuous_const.sub continuous_id))
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (hc.measurable.smul_const _) measurable_const)
  have hlam_meas : Measurable lam := Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hv_int : ∀ b c : ℝ, b ≤ c → IntervalIntegrable v volume b c := fun b c hbc ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc]
    refine Integrable.mono' (g := fun _ ↦ (600 : ℝ)) (integrable_const (600 : ℝ))
      (hlam_meas.smul ha_meas).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [hv_eq u]; split_ifs <;> simp [norm_vec2_zero] <;> norm_num
  have hx_2 : x 2 = vec2 (5 / 2) 0 := by
    have hc : ∫ u in (0 : ℝ)..2, v u = ∫ _ in (0 : ℝ)..2, vec2 (5 / 4) 0 :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le (by norm_num)] at hu; simp [hv_eq, hu.2])
    dsimp [x]; rw [hc, intervalIntegral.integral_const]; ext i; fin_cases i <;> simp; norm_num
  have hx_mid : ∀ h ∈ Icc (2 : ℝ) 9, x h = vec2 (5 / 2) 0 := fun h hh ↦ by
    have hs := (intervalIntegral.integral_add_adjacent_intervals
      (hv_int 0 2 (by norm_num)) (hv_int 2 h hh.1)).symm
    have hz : ∫ u in (2 : ℝ)..h, v u = 0 := intervalIntegral.integral_zero_ae
      (Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hh.1] at hu; simp [hv_eq, not_le.mpr hu.1, hu.2.trans hh.2])
    dsimp [x] at hx_2 ⊢; rw [hs, hz, add_zero, hx_2]
  have hx_tail : ∀ h ∈ Icc (9 : ℝ) (49 / 5), x h = vec2 (5 / 2 + 2005 / 4 * (h - 9)) 0 :=
    fun h hh ↦ by
      have hs := (intervalIntegral.integral_add_adjacent_intervals
        (hv_int 0 9 (by norm_num)) (hv_int 9 h hh.1)).symm
      have hx9 := hx_mid 9 ⟨by norm_num, le_rfl⟩
      have hc : ∫ u in (9 : ℝ)..h, v u = ∫ _ in (9 : ℝ)..h, vec2 (2005 / 4) 0 :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hh.1] at hu
          simp [hv_eq, show ¬ u ≤ 2 by linarith [hu.1], not_le.mpr hu.1])
      dsimp [x] at hx9 ⊢
      rw [hs, hx9, hc, intervalIntegral.integral_const, vec2_smul, mul_zero, vec2_add, add_zero]
      congr 1; ring
  refine ⟨49 / 5, x, a, lam, ?_⟩
  rw [relaxedDescTraj_def]; simp_rw [altitudeLossVel_cePolar, zero_add]
  refine ⟨by norm_num, ha_meas, hlam_meas, ?_, hv_int 0 (49 / 5) (by norm_num),
    fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro _ _; dsimp [lam]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  · rw [hx_tail (49 / 5) ⟨by norm_num, le_rfl⟩]; congr 1; norm_num
  · intro h ⟨_, hh₁⟩; by_cases h2 : h ≤ 2
    · have hle : ceTerrain (x h) ≤ 6 := by
        rw [ceTerrain_coord, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((x h) 0)]
      linarith
    · push Not at h2; by_cases h9 : h ≤ 9
      · rw [hx_mid h ⟨h2.le, h9⟩, ceTerrain_coord, vec2_apply_zero]
        linarith [show (6 : ℝ) / (1 + 100 * (5 / 2 : ℝ) ^ 2) ≤ 1 by norm_num]
      · push Not at h9; rw [hx_tail h ⟨h9.le, hh₁⟩, ceTerrain_coord, vec2_apply_zero]
        have hsq := pow_le_pow_left₀ (a := (5 / 2 : ℝ)) (b := 5 / 2 + 2005 / 4 * (h - 9))
          (by positivity) (by linarith) 2
        have hter : 6 / (1 + 100 * (5 / 2 + 2005 / 4 * (h - 9)) ^ 2) ≤ 1 / 10 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
  · intro h ⟨hh₀, hh₁⟩; rw [mem_allowedGroundSpeeds_iff_sub, mem_allowedAirspeeds_cePolar_iff]
    dsimp [a]; split_ifs with h2 h9
    · have hw := abs_le.mp (ceWindProfile_bounds.2.2.2.1 (10 - h) (by linarith))
      have hsub : vec2 (5 / 4) 0 - ceWind (x h, 10 - h) =
          vec2 (5 / 4 - ceWindProfile (10 - h)) 0 := by simp [ceWind]
      rw [hsub, norm_vec2_zero, abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have hsub : (3 / 2 + ceWindProfile (10 - h)) • vec2 1 0 - ceWind (x h, 10 - h) =
          vec2 (3 / 2) 0 := by simp [ceWind]
      rw [hsub, norm_vec2_zero]; norm_num
    · have hw := ceWindProfile_bounds.1 (10 - h) ⟨by linarith, by linarith⟩
      have hsub : vec2 (2005 / 4) 0 - ceWind (x h, 10 - h) =
          vec2 (2005 / 4 - ceWindProfile (10 - h)) 0 := by simp [ceWind]
      rw [hsub, norm_vec2_zero, abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma integral_le_mul_const {f : ℝ → ℝ} {b c : ℝ} (K : ℝ) (hbc : b ≤ c)
    (hf : IntervalIntegrable f volume b c) (hK : ∀ u ∈ Icc b c, f u ≤ K) :
    ∫ u in b..c, f u ≤ K * (c - b) := by
  calc ∫ u in b..c, f u ≤ ∫ _ in b..c, K :=
        intervalIntegral.integral_mono_on (μ := volume) hbc hf intervalIntegrable_const hK
    _ = K * (c - b) := by simp [mul_comm]

private lemma ce_unrelaxed_ge_20 {z₀ : ℝ}
    (hreach : vec2 (807 / 2) 0 ∈
      glidingReachableRegion cePolar (√2) (√5) ceWind ceTerrain 0 z₀) : 20 ≤ z₀ := by
  by_contra hz_lt; push Not at hz_lt; rw [mem_glidingReachableRegion_iff] at hreach
  obtain ⟨h_f, x, a, htraj⟩ := hreach; rw [admissibleHeightTraj_def] at htraj
  simp_rw [altitudeLossVel_cePolar, zero_add] at htraj
  obtain ⟨hh_f, _, ha_int, hx_eq, hx_end, hhMin, ha_adm⟩ := htraj
  have hz₀_ge_6 : 6 ≤ z₀ := by
    have hx0 : x 0 = 0 := by simpa using hx_eq 0 ⟨le_rfl, hh_f⟩
    have h0 := hhMin 0 ⟨le_rfl, hh_f⟩; rw [hx0, ceTerrain_coord] at h0; norm_num at h0; linarith
  have hhf_le_z₀ : h_f ≤ z₀ := by
    linarith [hhMin h_f ⟨hh_f, le_rfl⟩, show 0 ≤ ceTerrain (x h_f) by dsimp [ceTerrain]; positivity]
  have ha0_upper : ∀ u ∈ Icc 0 h_f, (a u) 0 ≤ ceWindProfile (z₀ - u) + 2 := fun u hu ↦ by
    have hadm := (mem_allowedAirspeeds_cePolar_iff.mp ((mem_allowedGroundSpeeds_iff_sub).mp
      (ha_adm u hu))).2
    have hc : (a u - ceWind (x u, z₀ - u)) 0 ≤ ‖a u - ceWind (x u, z₀ - u)‖ := by
      refine (le_abs_self _).trans ?_; rw [← Real.sqrt_sq_eq_abs]
      conv_rhs => rw [eq_vec2 (a u - ceWind (x u, z₀ - u)), norm_vec2]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    linarith [show (a u - ceWind (x u, z₀ - u)) 0 = (a u) 0 - ceWindProfile (z₀ - u) by
      simp [ceWind]]
  have ha0_int : ∀ {b c}, b ∈ Icc 0 h_f → c ∈ Icc 0 h_f →
      IntervalIntegrable (fun u ↦ (a u) 0) volume b c := fun hb hc ↦ by
    let L : R2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ R2 (vec2 1 0)
    have hsub := ha_int.mono_set ((uIcc_subset_Icc hb hc).trans (by rw [uIcc_of_le hh_f]))
    have hL : (fun u ↦ (a u) 0) = fun u ↦ L (a u) := by ext u; exact (inner_vec2_one_zero _).symm
    rw [hL, intervalIntegrable_iff]; exact L.integrable_comp hsub.def'
  have hx_end0 : ∫ u in (0 : ℝ)..h_f, (a u) 0 = 807 / 2 := by
    have h := congr_arg (fun v : R2 ↦ v 0) (hx_eq h_f ⟨hh_f, le_rfl⟩)
    rw [hx_end, proj0_intervalIntegral ha_int] at h; simpa using h.symm
  by_cases hcase : 3 ≤ z₀ - h_f
  · linarith [integral_le_mul_const 3 hh_f (ha0_int ⟨le_rfl, hh_f⟩ ⟨hh_f, le_rfl⟩) fun u hu ↦ by
      linarith [ha0_upper u hu, ceWindProfile_bounds.2.2.1 (z₀ - u) (by linarith [hu.2])]]
  · push Not at hcase; let h₁ := z₀ - 5; let h₂ := z₀ - 3
    have hh₁ : h₁ ∈ Icc 0 h_f := ⟨by dsimp [h₁]; linarith, by dsimp [h₁]; linarith⟩
    have hh₂ : h₂ ∈ Icc 0 h_f := ⟨by dsimp [h₂]; linarith, by dsimp [h₂]; linarith⟩
    have hi1 := integral_le_mul_const 3 hh₁.1 (ha0_int ⟨le_rfl, hh_f⟩ hh₁) fun u hu ↦ by
      linarith [ha0_upper u ⟨hu.1, hu.2.trans hh₁.2⟩,
        ceWindProfile_bounds.2.2.1 (z₀ - u) (by dsimp [h₁] at hu; linarith [hu.2])]
    have hi2 := integral_le_mul_const (-1498) (by dsimp [h₁, h₂]; linarith) (ha0_int hh₁ hh₂)
      fun u hu ↦ by
        linarith [ha0_upper u ⟨hh₁.1.trans hu.1, hu.2.trans hh₂.2⟩, ceWindProfile_bounds.2.1
          (z₀ - u) ⟨by dsimp [h₂] at hu; linarith [hu.2], by dsimp [h₁] at hu; linarith [hu.1]⟩]
    have hi3 := integral_le_mul_const 502 hh₂.2 (ha0_int hh₂ ⟨hh_f, le_rfl⟩) fun u hu ↦ by
      linarith [ha0_upper u ⟨hh₂.1.trans hu.1, hu.2⟩, ceWindProfile_bounds.2.2.2.2 (z₀ - u)]
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (ha0_int ⟨le_rfl, hh_f⟩ hh₁) (ha0_int hh₁ hh₂)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (ha0_int ⟨le_rfl, hh_f⟩ hh₂) (ha0_int hh₂ ⟨hh_f, le_rfl⟩)
    dsimp [h₁, h₂] at hi1 hi2 hi3 hs1 hs2; linarith

/-- Smooth counterexample under altitude-dependent wind `W(x, z)`: there exist smooth polar, wind,
and terrain functions satisfying all standing physical assumptions for which both return-altitude
problems are feasible yet `V₂(y) < V(y)`. -/
theorem lemmaA1_counterexample_altitude_wind :
    ∃ (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
      (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (x_a y : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ s ∧ (∀ v ≥ 0, s v < 0) ∧ 0 < vStall ∧ vStall < vNeverExceed ∧
      (allowedAirspeeds s vStall vNeverExceed).Nonempty ∧ ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ hMin ∧
      (∀ x, 0 ≤ hMin x) ∧
      {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀}.Nonempty ∧
      {z₀ : ℝ | ∃ h_f x a lam,
        RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam}.Nonempty ∧
      minReturnAltitudeRelaxed s vStall vNeverExceed W hMin x_a y <
        minReturnAltitude s vStall vNeverExceed W hMin x_a y := by
  refine ⟨cePolar, √2, √5, ceWind, ceTerrain, vec2 (807 / 2) 0, 0, contDiff_const,
    fun _ _ ↦ by simp [cePolar], by positivity, Real.sqrt_lt_sqrt (by positivity) (by norm_num),
    ⟨vec2 (3 / 2) 0, by rw [mem_allowedAirspeeds_cePolar_iff, norm_vec2_zero]; norm_num⟩,
    contDiff_ceWind, contDiff_ceTerrain, fun _ ↦ by dsimp [ceTerrain]; positivity,
    ⟨400, ce_unrelaxed_reachable_at_400⟩, ⟨10, ce_relaxed_reachable_at_10⟩, ?_⟩
  have hV2 : minReturnAltitudeRelaxed cePolar (√2) (√5) ceWind ceTerrain (vec2 (807 / 2) 0) 0 ≤
      10 := by
    rw [minReturnAltitudeRelaxed_def]
    exact csInf_le (bddBelow_relaxed_mrap_set _ _ _ _ _ _ _) ce_relaxed_reachable_at_10
  have hV : 20 ≤ minReturnAltitude cePolar (√2) (√5) ceWind ceTerrain (vec2 (807 / 2) 0) 0 := by
    rw [minReturnAltitude_def]
    exact le_csInf ⟨400, ce_unrelaxed_reachable_at_400⟩ fun _ hz ↦ ce_unrelaxed_ge_20 hz
  linarith

/-! ### 4. Sharp Repaired Equality $V_2 = V$ under Altitude-Independent Wind -/

private lemma relaxedDescTraj_imp_mem_glidingReachableRegion_of_altitudeIndepWind
    {s : ℝ → ℝ} {vStall vNeverExceed : ℝ} {W : R2 × ℝ → R2} {hMin : R2 → ℝ}
    (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂)) {y x_a : R2} {z₀ h_f : ℝ} {x a : ℝ → R2} {lam : ℝ → ℝ}
    (htraj : RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam) :
    x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀ := by
  rw [relaxedDescTraj_def] at htraj
  obtain ⟨hh_f, ha_meas, hlam_meas, hlam_Icc, hF_int_orig, hx_eq, hx_end, hhMin, ha_adm⟩ := htraj
  have hvel_z : ∀ p z₁ z₂ a₀, altitudeLossVel s W p z₁ a₀ = altitudeLossVel s W p z₂ a₀ :=
    fun p z₁ z₂ a₀ ↦ by simp only [altitudeLossVel_def, hW p z₁ z₂]
  have hadm_z : ∀ p z₁ z₂, allowedGroundSpeeds s vStall vNeverExceed W (p, z₁) =
      allowedGroundSpeeds s vStall vNeverExceed W (p, z₂) :=
    fun p z₁ z₂ ↦ by simp only [allowedGroundSpeeds_def, hW p z₁ z₂]
  let F : ℝ → R2 := fun u ↦ altitudeLossVel s W (x u) z₀ (a u)
  have hF_int : IntervalIntegrable (fun u ↦ lam u • F u) volume 0 h_f :=
    hF_int_orig.congr fun u _ ↦ by dsimp [F]; rw [hvel_z (x u) (z₀ - u) z₀ (a u)]
  have hx_F : ∀ h ∈ Icc 0 h_f, x h = y + ∫ u in (0 : ℝ)..h, lam u • F u := fun h hh ↦ by
    rw [hx_eq h hh]; congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [F]; rw [hvel_z (x u) (z₀ - u) z₀ _]
  have hlam_int_Icc : IntegrableOn lam (Icc 0 h_f) volume := Integrable.of_mem_Icc 0 1
    hlam_meas.aemeasurable ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hlam_Icc u hu)
  have hlam_int : IntervalIntegrable lam volume 0 h_f :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh_f).mpr hlam_int_Icc
  have hlam_sub : ∀ {b c}, b ∈ Icc 0 h_f → c ∈ Icc 0 h_f → IntervalIntegrable lam volume b c :=
    fun hb hc ↦ hlam_int.mono_set ((uIcc_subset_Icc hb hc).trans (by rw [uIcc_of_le hh_f]))
  let hBar : ℝ → ℝ := fun h ↦ ∫ u in (0 : ℝ)..h, lam u
  let H : ℝ := hBar h_f
  have hH_nonneg : 0 ≤ H :=
    intervalIntegral.integral_nonneg (μ := volume) hh_f fun u hu ↦ (hlam_Icc u hu).1
  have hhBar_zero : hBar 0 = 0 := intervalIntegral.integral_same
  have hhBar_lip : ∀ h₁ ∈ Icc 0 h_f, ∀ h₂ ∈ Icc 0 h_f, |hBar h₂ - hBar h₁| ≤ |h₂ - h₁| := by
    intro h₁ hh₁ h₂ hh₂; dsimp [hBar]
    rw [intervalIntegral.integral_interval_sub_left (hlam_sub ⟨le_rfl, hh_f⟩ hh₂)
      (hlam_sub ⟨le_rfl, hh_f⟩ hh₁), ← Real.norm_eq_abs]
    simpa only [one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      fun u hu ↦ by
        have hu' : u ∈ Icc 0 h_f := (uIoc_subset_uIcc.trans (uIcc_subset_Icc hh₁ hh₂)) hu
        rw [Real.norm_eq_abs, abs_of_nonneg (hlam_Icc u hu').1]; exact (hlam_Icc u hu').2
  have hhBar_mono : MonotoneOn hBar (Icc 0 h_f) := fun h₁ hh₁ h₂ hh₂ hle ↦ by
    have hd := intervalIntegral.integral_interval_sub_left (hlam_sub ⟨le_rfl, hh_f⟩ hh₂)
      (hlam_sub ⟨le_rfl, hh_f⟩ hh₁)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hle fun u hu ↦
      (hlam_Icc u ⟨hh₁.1.trans hu.1, hu.2.trans hh₂.2⟩).1
    dsimp [hBar]; linarith
  have hhBar_le_self : ∀ h ∈ Icc 0 h_f, hBar h ≤ h := fun h hh ↦ by
    have h1 := hhBar_lip 0 ⟨le_rfl, hh_f⟩ h hh
    rw [hhBar_zero, sub_zero, sub_zero, abs_of_nonneg hh.1] at h1; exact (le_abs_self _).trans h1
  let clamp : ℝ → ℝ := fun h ↦ max 0 (min h_f h)
  have hhBar_clamp_cont : Continuous (fun h ↦ hBar (clamp h)) := by
    have hc : ContinuousOn hBar (Icc 0 h_f) := Metric.continuousOn_iff.mpr fun h₁ hh₁ ε hε ↦
      ⟨ε, hε, fun h₂ hh₂ hd ↦ by
        rw [Real.dist_eq] at hd ⊢
        exact (hhBar_lip h₁ hh₁ h₂ hh₂).trans_lt (by simpa [abs_sub_comm] using hd)⟩
    exact hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hh_f (min_le_left _ _)⟩
  let S : ℝ → Set ℝ := fun τ ↦ {h ∈ Icc 0 h_f | τ ≤ hBar h}
  have hS_bdd : ∀ τ, BddBelow (S τ) := fun _ ↦ ⟨0, fun _ hh ↦ hh.1.1⟩
  have hS_ne : ∀ {τ}, τ ≤ H → (S τ).Nonempty := fun hτ ↦ ⟨h_f, ⟨hh_f, le_rfl⟩, hτ⟩
  have hS_closed : ∀ τ, IsClosed (S τ) := fun τ ↦ by
    have heq : S τ = Icc 0 h_f ∩ (fun h ↦ hBar (clamp h)) ⁻¹' Ici τ := by
      ext h; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
      exact ⟨fun ⟨hh, hτ⟩ ↦ ⟨hh, by simpa [clamp, min_eq_right hh.2, max_eq_right hh.1] using hτ⟩,
        fun ⟨hh, hτ⟩ ↦ ⟨hh, by simpa [clamp, min_eq_right hh.2, max_eq_right hh.1] using hτ⟩⟩
    exact heq ▸ isClosed_Icc.inter (isClosed_Ici.preimage hhBar_clamp_cont)
  let σ : ℝ → ℝ := fun τ ↦ if τ ≤ 0 then 0 else if H < τ then h_f else sInf (S τ)
  have hσ_zero : σ 0 = 0 := by simp [σ]
  have hσ_mono : Monotone σ := fun τ₁ τ₂ hle ↦ by
    dsimp [σ]; by_cases h₁ : τ₁ ≤ 0
    · simp only [h₁, ↓reduceIte]; split_ifs with h₂ h₃
      · exact le_rfl
      · exact hh_f
      · exact le_csInf (hS_ne (not_lt.mp h₃)) fun _ hh ↦ hh.1.1
    · have h₁' : ¬ τ₂ ≤ 0 := by linarith
      simp only [h₁, h₁', ↓reduceIte]; by_cases h₂ : H < τ₂
      · simp only [h₂, ↓reduceIte]; split_ifs with h₃
        · exact le_rfl
        · exact csInf_le (hS_bdd τ₁) ⟨⟨hh_f, le_rfl⟩, not_lt.mp h₃⟩
      · have h₂' : ¬ H < τ₁ := by linarith
        simp only [h₂, h₂', ↓reduceIte]
        exact csInf_le_csInf (hS_bdd τ₁) (hS_ne (not_lt.mp h₂)) fun _ ⟨hh, hτ⟩ ↦ ⟨hh, hle.trans hτ⟩
  have hσ_meas : Measurable σ := hσ_mono.measurable
  have hσ_Ioc : ∀ τ ∈ Ioc 0 H, σ τ ∈ Icc 0 h_f ∧ hBar (σ τ) = τ := fun τ ⟨hτ₀, hτH⟩ ↦ by
    have hσ_eq : σ τ = sInf (S τ) := by simp [σ, not_le.mpr hτ₀, not_lt.mpr hτH]
    have hmem : σ τ ∈ S τ := hσ_eq ▸ (hS_closed τ).csInf_mem (hS_ne hτH) (hS_bdd τ)
    refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩; by_contra hlt; push Not at hlt
    have hσ_pos : 0 < σ τ := by
      by_contra hle0; have h0 : σ τ = 0 := le_antisymm (not_lt.mp hle0) hmem.1.1
      have hτ_le0 := hmem.2; rw [h0, hhBar_zero] at hτ_le0; linarith
    let δ := (hBar (σ τ) - τ) / 2; let h' := max 0 (σ τ - δ)
    have hh'_mem : h' ∈ Icc 0 h_f :=
      ⟨le_max_left _ _, max_le hh_f (by dsimp [δ]; linarith [hmem.1.2])⟩
    have hh'_lt : h' < σ τ := max_lt hσ_pos (by dsimp [δ]; linarith)
    have hdiff : σ τ - h' ≤ δ := by
      dsimp [h']; rcases max_cases 0 (σ τ - δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hlip := hhBar_lip h' hh'_mem (σ τ) hmem.1
    rw [abs_of_nonneg (by linarith [hhBar_mono hh'_mem hmem.1 hh'_lt.le]),
      abs_of_nonneg (by linarith)] at hlip
    linarith [show σ τ ≤ h' from
      hσ_eq ▸ csInf_le (hS_bdd τ) ⟨hh'_mem, by dsimp [δ] at hdiff; linarith⟩]
  have hσ_Icc : ∀ τ ∈ Icc 0 H, σ τ ∈ Icc 0 h_f ∧ hBar (σ τ) = τ ∧ τ ≤ σ τ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · exact ⟨⟨by rw [hσ_zero], by rw [hσ_zero]; exact hh_f⟩, by rw [hσ_zero, hhBar_zero],
        by rw [hσ_zero]⟩
    · obtain ⟨hmem, heq⟩ := hσ_Ioc τ ⟨hpos, hτ.2⟩
      exact ⟨hmem, heq, heq.symm.trans_le (hhBar_le_self (σ τ) hmem)⟩
  have hgalois : ∀ τ ∈ Ioc 0 H, ∀ r ∈ Icc 0 h_f, σ τ ≤ r ↔ τ ≤ hBar r := fun τ hτ r hr ↦ by
    obtain ⟨hmem, heq⟩ := hσ_Ioc τ hτ
    refine ⟨fun hle ↦ heq ▸ hhBar_mono hmem hr hle, fun hle ↦ ?_⟩
    rw [show σ τ = sInf (S τ) by simp [σ, not_le.mpr hτ.1, not_lt.mpr hτ.2]]
    exact csInf_le (hS_bdd τ) ⟨hr, hle⟩
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 H)
  let ν : Measure ℝ := (volume.restrict (Icc 0 h_f)).withDensity (fun u ↦ ENNReal.ofReal (lam u))
  have _ : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have _ : IsFiniteMeasure (Measure.map σ μ₀) := Measure.isFiniteMeasure_map μ₀ σ
  have hmap_eq : Measure.map σ μ₀ = ν := by
    refine Measure.ext_of_Iic (Measure.map σ μ₀) ν fun r ↦ ?_
    rw [Measure.map_apply hσ_meas measurableSet_Iic,
      Measure.restrict_apply (hσ_meas measurableSet_Iic), withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    by_cases hr₀ : r < 0
    · have hpre : σ ⁻¹' Iic r ∩ Ioc 0 H = ∅ := eq_empty_iff_forall_notMem.mpr
        fun τ ⟨hle, hτ⟩ ↦ by linarith [(hσ_Ioc τ hτ).1.1, mem_Iic.mp hle]
      have hinter : Iic r ∩ Icc 0 h_f = ∅ := eq_empty_iff_forall_notMem.mpr
        fun u ⟨hu1, hu2, _⟩ ↦ by linarith [mem_Iic.mp hu1]
      simp [hpre, hinter]
    · push Not at hr₀; by_cases hrhf : r ≤ h_f
      · have hpre : σ ⁻¹' Iic r ∩ Ioc 0 H = Ioc 0 (hBar r) := by
          ext τ; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
          refine ⟨fun ⟨hle, hτ⟩ ↦ ⟨hτ.1, (hgalois τ hτ r ⟨hr₀, hrhf⟩).mp hle⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
          have hτH : τ ≤ H := h1.trans (hhBar_mono ⟨hr₀, hrhf⟩ ⟨hh_f, le_rfl⟩ hrhf)
          exact ⟨(hgalois τ ⟨h0, hτH⟩ r ⟨hr₀, hrhf⟩).mpr h1, h0, hτH⟩
        have hinter : Iic r ∩ Icc 0 h_f = Icc 0 r := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hrhf⟩⟩
        rw [hpre, hinter, Real.volume_Ioc, sub_zero,
          ← ofReal_integral_eq_lintegral_ofReal (hlam_int_Icc.mono_set (Icc_subset_Icc_right hrhf))
            ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
              (hlam_Icc u ⟨hu.1, hu.2.trans hrhf⟩).1),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₀]
      · push Not at hrhf
        have hpre : σ ⁻¹' Iic r ∩ Ioc 0 H = Ioc 0 H :=
          inter_eq_right.mpr fun τ hτ ↦ (hσ_Ioc τ hτ).1.2.trans hrhf.le
        have hinter : Iic r ∩ Icc 0 h_f = Icc 0 h_f :=
          inter_eq_right.mpr fun _ hu ↦ hu.2.trans hrhf.le
        rw [hpre, hinter, Real.volume_Ioc, sub_zero,
          ← ofReal_integral_eq_lintegral_ofReal hlam_int_Icc
            ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ (hlam_Icc u hu).1),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh_f]
  have hF_int_ν : Integrable F ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hlam_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hh_f).mp hF_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp [ENNReal.toReal_ofReal (hlam_Icc u hu).1]
  have hF_comp_int : IntervalIntegrable (fun τ ↦ F (σ τ)) volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH_nonneg]
    exact (hmap_eq.symm ▸ hF_int_ν).comp_measurable hσ_meas
  have hF_integral_eq : ∀ t ∈ Icc 0 H,
      ∫ τ in (0 : ℝ)..t, F (σ τ) = ∫ u in (0 : ℝ)..(σ t), lam u • F u := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hσ_zero]
    · obtain ⟨hr_mem, hr_eq⟩ := hσ_Ioc t ⟨ht_pos, ht.2⟩
      have hmap_int : Integrable F (Measure.map σ μ₀) := hmap_eq.symm ▸ hF_int_ν
      have hset := setIntegral_map (s := Icc 0 (σ t)) measurableSet_Icc
        hmap_int.aestronglyMeasurable hσ_meas.aemeasurable
      have hrhs : ∫ τ in σ ⁻¹' Icc 0 (σ t), F (σ τ) ∂μ₀ = ∫ τ in (0 : ℝ)..t, F (σ τ) := by
        dsimp [μ₀]; rw [Measure.restrict_restrict (hσ_meas measurableSet_Icc)]
        have hpre : σ ⁻¹' Icc 0 (σ t) ∩ Ioc 0 H = Ioc 0 t := by
          ext τ; simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_Ioc]
          exact ⟨fun ⟨⟨_, hle⟩, hτ⟩ ↦ ⟨hτ.1, hr_eq ▸ (hgalois τ hτ (σ t) hr_mem).mp hle⟩,
            fun ⟨hτ0, hτt⟩ ↦ ⟨⟨(hσ_Ioc τ ⟨hτ0, hτt.trans ht.2⟩).1.1,
              (hgalois τ ⟨hτ0, hτt.trans ht.2⟩ (σ t) hr_mem).mpr (hr_eq.symm ▸ hτt)⟩,
              hτ0, hτt.trans ht.2⟩⟩
        rw [hpre, intervalIntegral.integral_of_le ht_pos.le]
      have hlhs : ∫ u in Icc 0 (σ t), F u ∂Measure.map σ μ₀ =
          ∫ u in (0 : ℝ)..(σ t), lam u • F u := by
        rw [hmap_eq]; dsimp [ν]
        have hres : ((volume.restrict (Icc 0 h_f)).withDensity
            (fun u ↦ ENNReal.ofReal (lam u))).restrict (Icc 0 (σ t)) =
            (volume.restrict (Icc 0 (σ t))).withDensity (fun u ↦ ENNReal.ofReal (lam u)) := by
          rw [restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
            inter_eq_left.mpr (Icc_subset_Icc_right hr_mem.2)]
        change ∫ u, F u ∂((volume.restrict (Icc 0 h_f)).withDensity
          (fun u ↦ ENNReal.ofReal (lam u))).restrict (Icc 0 (σ t)) = _
        rw [hres, integral_withDensity_eq_integral_toReal_smul₀
          hlam_meas.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
            rw [ENNReal.toReal_ofReal (hlam_Icc u ⟨hu.1, hu.2.trans hr_mem.2⟩).1],
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr_mem.1]
      exact (hrhs.symm.trans hset.symm).trans hlhs
  have hx_H_eq_xa : x (σ H) = x_a := by
    obtain ⟨hσH_mem, hσH_eq, _⟩ := hσ_Icc H ⟨hH_nonneg, le_rfl⟩
    have hlam_tail_zero : ∫ u in (σ H)..h_f, lam u = 0 := by
      rw [← intervalIntegral.integral_interval_sub_left hlam_int (hlam_sub ⟨le_rfl, hh_f⟩ hσH_mem)]
      change H - hBar (σ H) = 0; rw [hσH_eq, sub_self]
    have hlam_ae_zero : lam =ᵐ[volume.restrict (Ioc (σ H) h_f)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hσH_mem.2
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
          (hlam_Icc u ⟨hσH_mem.1.trans hu.1.le, hu.2⟩).1)
        (hlam_sub hσH_mem ⟨hh_f, le_rfl⟩)).mp hlam_tail_zero
    have hF_tail_zero : ∫ u in (σ H)..h_f, lam u • F u = 0 := by
      rw [intervalIntegral.integral_of_le hσH_mem.2]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hlam_ae_zero] with u hu; simp at hu; simp [hu]
    have hF_σH := hF_int.mono_set ((uIcc_subset_Icc ⟨le_rfl, hh_f⟩ hσH_mem).trans
      (by rw [uIcc_of_le hh_f]))
    have hF_tail := hF_int.mono_set ((uIcc_subset_Icc hσH_mem ⟨hh_f, le_rfl⟩).trans
      (by rw [uIcc_of_le hh_f]))
    rw [← hx_end, hx_F h_f ⟨hh_f, le_rfl⟩, hx_F (σ H) hσH_mem,
      ← intervalIntegral.integral_add_adjacent_intervals hF_σH hF_tail, hF_tail_zero, add_zero]
  rw [mem_glidingReachableRegion_iff]; refine ⟨H, fun τ ↦ x (σ τ), fun τ ↦ a (σ τ), ?_⟩
  rw [admissibleHeightTraj_def]
  refine ⟨hH_nonneg, ha_meas.comp hσ_meas,
    hF_comp_int.congr fun τ _ ↦ by dsimp [F]; rw [hvel_z (x (σ τ)) z₀ (z₀ - τ) (a (σ τ))],
    fun t ht ↦ ?_, hx_H_eq_xa,
    fun t ht ↦ by have ⟨hm, _, hle⟩ := hσ_Icc t ht; linarith [hhMin (σ t) hm],
    fun t ht ↦ by rw [hadm_z (x (σ t)) (z₀ - t) (z₀ - σ t)]; exact ha_adm (σ t) (hσ_Icc t ht).1⟩
  rw [hx_F (σ t) (hσ_Icc t ht).1, ← hF_integral_eq t ht]; congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp [F]; rw [hvel_z _ z₀ (z₀ - τ) _]

/-- Trajectory-level equivalence under an altitude-independent wind field `W (x, z₁) = W (x, z₂)`:
an initial altitude `z₀` admits a relaxed descending trajectory from `y` to `x_a` if and only if
`x_a ∈ GRR(y, z₀)`. -/
theorem exists_relaxedDescTraj_iff_mem_glidingReachableRegion (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂))
    (y : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ) (x_a : EuclideanSpace ℝ (Fin 2)) :
    (∃ h_f x a lam, RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam) ↔
      x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀ := by
  rw [mem_glidingReachableRegion_iff]
  exact ⟨fun ⟨_, _, _, _, htraj⟩ ↦ mem_glidingReachableRegion_iff.mp
      (relaxedDescTraj_imp_mem_glidingReachableRegion_of_altitudeIndepWind hW htraj),
    fun ⟨h_f, x, a, htraj⟩ ↦ ⟨h_f, x, a, fun _ ↦ 1, admissibleHeightTraj_imp_relaxedDescTraj htraj⟩⟩

/-- When the wind field is independent of altitude, `V₂(y) = V(y)` for all `y ∈ ℝ²`. -/
theorem minReturnAltitudeRelaxed_eq_of_altitudeIndepWind (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂))
    (x_a y : EuclideanSpace ℝ (Fin 2)) :
    minReturnAltitudeRelaxed s vStall vNeverExceed W hMin x_a y =
      minReturnAltitude s vStall vNeverExceed W hMin x_a y := by
  rw [minReturnAltitudeRelaxed_def, minReturnAltitude_def]; congr 1; ext z₀
  exact exists_relaxedDescTraj_iff_mem_glidingReachableRegion
    s vStall vNeverExceed W hMin hW y z₀ x_a

/-! ### 5. Unconditional Time-Reversal Equivalence $V_3 = V_2$ -/

private lemma reverse_integral_traj {h_f : ℝ} {p₀ p₁ : R2} {x G : ℝ → R2} (hh_f : 0 ≤ h_f)
    (hInt : IntervalIntegrable G volume 0 h_f)
    (hx_eq : ∀ h ∈ Icc 0 h_f, x h = p₀ + ∫ u in (0 : ℝ)..h, G u) (hx_end : x h_f = p₁) :
    IntervalIntegrable (fun h ↦ -G (h_f - h)) volume 0 h_f ∧
      (∀ h ∈ Icc 0 h_f, x (h_f - h) = p₁ + ∫ u in (0 : ℝ)..h, -G (h_f - u)) ∧
      x (h_f - h_f) = p₀ := by
  refine ⟨?_, fun h hh ↦ ?_, by rw [sub_self]; simpa using hx_eq 0 ⟨le_rfl, hh_f⟩⟩
  · have hc := hInt.comp_sub_left h_f; rw [sub_self, sub_zero] at hc; exact hc.symm.neg
  · have hm : h_f - h ∈ Icc 0 h_f := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have h1 := hInt.mono_set ((uIcc_subset_Icc ⟨le_rfl, hh_f⟩ hm).trans (by rw [uIcc_of_le hh_f]))
    have h2 := hInt.mono_set ((uIcc_subset_Icc hm ⟨hh_f, le_rfl⟩).trans (by rw [uIcc_of_le hh_f]))
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left G h_f, sub_zero,
      ← hx_end, hx_eq h_f ⟨hh_f, le_rfl⟩, hx_eq (h_f - h) hm,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]; abel

/-- Unconditional time-reversal trajectory equivalence: for any 3D wind field `W`, an initial
altitude `z₀` admits a relaxed descending trajectory from `y` to `x_a` iff `z₀ = zBar₀ + h_f` for a
relaxed climbing trajectory from `x_a` at `zBar₀` to `y`. -/
theorem exists_relaxedDescTraj_iff_exists_relaxedClimbTraj (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2)) :
    (∃ h_f x a lam, RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam) ↔
      (∃ zBar₀ h_f x a lam,
        RelaxedClimbTraj s vStall vNeverExceed W hMin x_a zBar₀ y h_f x a lam ∧
          z₀ = zBar₀ + h_f) := by
  constructor
  · rintro ⟨h_f, x₂, a₂, lam₂, htraj⟩; rw [relaxedDescTraj_def] at htraj
    obtain ⟨hh_f, ha_m, hlam_m, hlam_Icc, hInt, hx_eq, hx_end, hhMin, ha_adm⟩ := htraj
    obtain ⟨hInt', hx_eq', hx_end'⟩ := reverse_integral_traj hh_f hInt hx_eq hx_end
    have hrev : Measurable (fun h : ℝ ↦ h_f - h) := measurable_const.sub measurable_id
    refine ⟨z₀ - h_f, h_f, fun h ↦ x₂ (h_f - h), fun h ↦ -a₂ (h_f - h), fun h ↦ lam₂ (h_f - h),
      ?_, by ring⟩; rw [relaxedClimbTraj_def]
    have hG : ∀ u, lam₂ (h_f - u) • climbVel s W (x₂ (h_f - u)) (z₀ - h_f + u) (-a₂ (h_f - u)) =
        -(lam₂ (h_f - u) • altitudeLossVel s W (x₂ (h_f - u)) (z₀ - (h_f - u)) (a₂ (h_f - u))) :=
      fun u ↦ by rw [show z₀ - h_f + u = z₀ - (h_f - u) by ring]; simp
    refine ⟨hh_f, (ha_m.comp hrev).neg, hlam_m.comp hrev,
      fun h hh ↦ hlam_Icc _ ⟨by linarith [hh.2], by linarith [hh.1]⟩,
      hInt'.congr fun u _ ↦ (hG u).symm, fun h hh ↦ (hx_eq' h hh).trans
        (congr_arg (x_a + ·) (intervalIntegral.integral_congr fun u _ ↦ (hG u).symm)), hx_end',
      fun h hh ↦ ?_, fun h hh ↦ ?_⟩
    · simpa [show z₀ - h_f + h = z₀ - (h_f - h) by ring] using
        hhMin (h_f - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
    · simpa [show z₀ - h_f + h = z₀ - (h_f - h) by ring] using
        ha_adm (h_f - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
  · rintro ⟨zBar₀, h_f, x₃, a₃, lam₃, htraj, rfl⟩; rw [relaxedClimbTraj_def] at htraj
    obtain ⟨hh_f, ha_m, hlam_m, hlam_Icc, hInt, hx_eq, hx_end, hhMin, ha_adm⟩ := htraj
    obtain ⟨hInt', hx_eq', hx_end'⟩ := reverse_integral_traj hh_f hInt hx_eq hx_end
    have hrev : Measurable (fun h : ℝ ↦ h_f - h) := measurable_const.sub measurable_id
    refine ⟨h_f, fun h ↦ x₃ (h_f - h), fun h ↦ -a₃ (h_f - h), fun h ↦ lam₃ (h_f - h), ?_⟩
    rw [relaxedDescTraj_def]
    have hG : ∀ u, lam₃ (h_f - u) •
        altitudeLossVel s W (x₃ (h_f - u)) (zBar₀ + h_f - u) (-a₃ (h_f - u)) =
        -(lam₃ (h_f - u) • climbVel s W (x₃ (h_f - u)) (zBar₀ + (h_f - u)) (a₃ (h_f - u))) :=
      fun u ↦ by rw [show zBar₀ + h_f - u = zBar₀ + (h_f - u) by ring]; simp
    refine ⟨hh_f, (ha_m.comp hrev).neg, hlam_m.comp hrev,
      fun h hh ↦ hlam_Icc _ ⟨by linarith [hh.2], by linarith [hh.1]⟩,
      hInt'.congr fun u _ ↦ (hG u).symm, fun h hh ↦ (hx_eq' h hh).trans
        (congr_arg (y + ·) (intervalIntegral.integral_congr fun u _ ↦ (hG u).symm)), hx_end',
      fun h hh ↦ ?_, fun h hh ↦ ?_⟩
    · simpa [show zBar₀ + h_f - h = zBar₀ + (h_f - h) by ring] using
        hhMin (h_f - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
    · simpa [show zBar₀ + h_f - h = zBar₀ + (h_f - h) by ring] using
        ha_adm (h_f - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩

/-- Unconditional time-reversal equality `V₃(y) = V₂(y)` for all 3D wind fields `W` and all
horizontal positions `y ∈ ℝ²`. -/
theorem minReturnAltitudeReversed_eq_minReturnAltitudeRelaxed (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (x_a y : EuclideanSpace ℝ (Fin 2)) :
    minReturnAltitudeReversed s vStall vNeverExceed W hMin x_a y =
       minReturnAltitudeRelaxed s vStall vNeverExceed W hMin x_a y := by
  rw [minReturnAltitudeReversed_def, minReturnAltitudeRelaxed_def]; congr 1; ext z₀
  exact (exists_relaxedDescTraj_iff_exists_relaxedClimbTraj
    s vStall vNeverExceed W hMin y z₀ x_a).symm

/-- Combined equivalence `V₃(y) = V(y)` under altitude-independent wind. -/
theorem minReturnAltitudeReversed_eq_minReturnAltitude (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ) (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂))
    (x_a y : EuclideanSpace ℝ (Fin 2)) :
    minReturnAltitudeReversed s vStall vNeverExceed W hMin x_a y =
      minReturnAltitude s vStall vNeverExceed W hMin x_a y :=
  (minReturnAltitudeReversed_eq_minReturnAltitudeRelaxed s vStall vNeverExceed W hMin x_a y).trans
    (minReturnAltitudeRelaxed_eq_of_altitudeIndepWind s vStall vNeverExceed W hMin hW x_a y)

/-! ### 6. MRAP HJB Constrained Climb Velocity and Windless Simplifications -/

/-- Constrained climbing horizontal velocity set `C(a) ⊆ ℝ²` along unit direction `aHat`. -/
def climbConstraintSet (gTilde : ℝ) (aHat gradHMin : EuclideanSpace ℝ (Fin 2))
    (V_y hMin_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ν | ∃ lam ∈ Icc (0 : ℝ) 1, ν = (lam * gTilde) • aHat ∧
    (V_y = hMin_y → (lam * gTilde) * ⟪gradHMin, aHat⟫ ≤ 1)}

/-- Explicit set-builder formula for `climbConstraintSet`. -/
theorem climbConstraintSet_def (gTilde : ℝ) (aHat gradHMin : EuclideanSpace ℝ (Fin 2))
    (V_y hMin_y : ℝ) :
    climbConstraintSet gTilde aHat gradHMin V_y hMin_y =
      {ν | ∃ lam ∈ Icc (0 : ℝ) 1, ν = (lam * gTilde) • aHat ∧
        (V_y = hMin_y → (lam * gTilde) * ⟪gradHMin, aHat⟫ ≤ 1)} := by rfl

/-- Membership characterization for `climbConstraintSet`. -/
@[simp]
theorem mem_climbConstraintSet_iff {gTilde : ℝ} {aHat gradHMin : EuclideanSpace ℝ (Fin 2)}
    {V_y hMin_y : ℝ} {ν : EuclideanSpace ℝ (Fin 2)} :
    ν ∈ climbConstraintSet gTilde aHat gradHMin V_y hMin_y ↔
      ∃ lam ∈ Icc (0 : ℝ) 1, ν = (lam * gTilde) • aHat ∧
        (V_y = hMin_y → (lam * gTilde) * ⟪gradHMin, aHat⟫ ≤ 1) := by rfl

/-- Norm maximization over `C(a)` at obstacle contact `V(y) = hMin(y)`. -/
theorem sSup_norm_climbConstraintSet_of_eq {gTilde : ℝ}
    {aHat gradHMin : EuclideanSpace ℝ (Fin 2)} {V_y hMin_y : ℝ}
    (hg : 0 < gTilde) (haHat : aHat ∈ unitCircle) (heq : V_y = hMin_y) :
    sSup (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) =
      (max (1 / gTilde) ⟪gradHMin, aHat⟫)⁻¹ := by
  rw [mem_unitCircle_iff] at haHat; let M := (max (1 / gTilde) ⟪gradHMin, aHat⟫)⁻¹
  have hd_pos : 0 < max (1 / gTilde) ⟪gradHMin, aHat⟫ :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hM_pos : 0 < M := inv_pos.mpr hd_pos
  have hM_le_g : M ≤ gTilde := by
    dsimp [M]; rw [inv_le_comm₀ hd_pos hg, one_div]; exact le_max_left _ _
  have hub : ∀ r ∈ norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y, r ≤ M := by
    rintro r ⟨ν, ⟨lam, hlam, rfl, hslope⟩, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam.1 hg.le), haHat, mul_one]
    dsimp [M]; rw [inv_eq_one_div, le_div_iff₀ hd_pos]
    rcases max_cases (1 / gTilde) ⟪gradHMin, aHat⟫ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, mul_one_div]; exact (div_le_one hg).mpr (mul_le_of_le_one_left hg.le hlam.2)
    · rw [hm]; exact hslope heq
  have hmem : M ∈ norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y := by
    refine ⟨(M / gTilde * gTilde) • aHat,
      ⟨M / gTilde, ⟨by positivity, (div_le_one hg).mpr hM_le_g⟩, rfl, fun _ ↦ ?_⟩, ?_⟩
    · rw [div_mul_cancel₀ _ hg.ne']
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hM_pos.le).trans_eq
        (inv_mul_cancel₀ hd_pos.ne')
    · rw [div_mul_cancel₀ _ hg.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, haHat, mul_one]
  exact le_antisymm (csSup_le ⟨M, hmem⟩ hub) (le_csSup ⟨M, hub⟩ hmem)

/-- Norm maximization over `C(a)` strictly above obstacles `hMin(y) < V(y)`. -/
theorem sSup_norm_climbConstraintSet_of_gt {gTilde : ℝ}
    {aHat gradHMin : EuclideanSpace ℝ (Fin 2)} {V_y hMin_y : ℝ}
    (hg : 0 < gTilde) (haHat : aHat ∈ unitCircle) (hlt : hMin_y < V_y) :
    sSup (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) = gTilde := by
  rw [mem_unitCircle_iff] at haHat
  have hub : ∀ r ∈ norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y, r ≤ gTilde := by
    rintro r ⟨ν, ⟨lam, hlam, rfl, _⟩, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam.1 hg.le), haHat, mul_one]
    exact mul_le_of_le_one_left hg.le hlam.2
  have hmem : gTilde ∈ norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y := by
    refine ⟨(1 * gTilde) • aHat, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl, fun h ↦ absurd h hlt.ne'⟩, ?_⟩
    rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hg, haHat, mul_one]
  exact le_antisymm (csSup_le ⟨gTilde, hmem⟩ hub) (le_csSup ⟨gTilde, hub⟩ hmem)

/-- Combined piecewise norm maximization formula over `C(a)`. -/
theorem sSup_norm_climbConstraintSet {gTilde : ℝ}
    {aHat gradHMin : EuclideanSpace ℝ (Fin 2)} {V_y hMin_y : ℝ}
    (hg : 0 < gTilde) (haHat : aHat ∈ unitCircle) (hle : hMin_y ≤ V_y) :
    sSup (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) =
      if V_y = hMin_y then (max (1 / gTilde) ⟪gradHMin, aHat⟫)⁻¹ else gTilde := by
  split_ifs with heq
  · exact sSup_norm_climbConstraintSet_of_eq hg haHat heq
  · exact sSup_norm_climbConstraintSet_of_gt hg haHat (lt_of_le_of_ne hle (Ne.symm heq))

/-- Directional inner-product minimization over `climbConstraintSet` when `0 ≤ ⟪p, aHat⟫`:
$\inf_{\bm \nu \in C(\bm a)} \langle -\bm p, \bm \nu\rangle = -\langle \bm p, \hat{\bm a}\rangle
\sup_{\bm \nu \in C(\bm a)} \|\bm \nu\|$. -/
theorem sInf_neg_inner_climbConstraintSet {gTilde : ℝ}
    {p aHat gradHMin : EuclideanSpace ℝ (Fin 2)} {V_y hMin_y : ℝ}
    (hg : 0 < gTilde) (haHat : aHat ∈ unitCircle) (hle : hMin_y ≤ V_y) (hp : 0 ≤ ⟪p, aHat⟫) :
    sInf ((fun ν ↦ ⟪-p, ν⟫) '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) =
      -⟪p, aHat⟫ * sSup (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) := by
  have ha_norm : ‖aHat‖ = 1 := (mem_unitCircle_iff _).mp haHat
  have h0_mem : (0 : R2) ∈ climbConstraintSet gTilde aHat gradHMin V_y hMin_y :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp, fun _ ↦ by simp⟩
  have hbdd_norm : BddAbove (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) := by
    refine ⟨gTilde, ?_⟩; rintro r ⟨ν, ⟨lam, hlam, rfl, _⟩, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam.1 hg.le), ha_norm, mul_one]
    exact mul_le_of_le_one_left hg.le hlam.2
  have hval : ∀ ν ∈ climbConstraintSet gTilde aHat gradHMin V_y hMin_y,
      ⟪-p, ν⟫ = -⟪p, aHat⟫ * ‖ν‖ := by
    rintro ν ⟨lam, hlam, rfl, _⟩
    rw [inner_neg_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hlam.1 hg.le), ha_norm, mul_one]; ring
  let S := (fun ν ↦ ⟪-p, ν⟫) '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y
  have hlb : ∀ y ∈ S,
      -⟪p, aHat⟫ * sSup (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y) ≤ y := by
    rintro _ ⟨ν, hν, rfl⟩; dsimp only; rw [hval ν hν, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd_norm ⟨ν, hν, rfl⟩) hp
  refine le_antisymm ?_ (le_csInf ⟨⟪-p, 0⟫, 0, h0_mem, rfl⟩ hlb)
  have hM := sSup_norm_climbConstraintSet (gradHMin := gradHMin) hg haHat hle
  let M := sSup (norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y)
  have hM_mem : M ∈ norm '' climbConstraintSet gTilde aHat gradHMin V_y hMin_y := by
    dsimp [M]; rw [hM]; split_ifs with heq
    · have hd_pos : 0 < max (1 / gTilde) ⟪gradHMin, aHat⟫ :=
        lt_of_lt_of_le (by positivity) (le_max_left _ _)
      let c := (max (1 / gTilde) ⟪gradHMin, aHat⟫)⁻¹
      have hc_le : c ≤ gTilde := by
        dsimp [c]; rw [inv_le_comm₀ hd_pos hg, one_div]; exact le_max_left _ _
      refine ⟨(c / gTilde * gTilde) • aHat,
        ⟨c / gTilde, ⟨by positivity, (div_le_one hg).mpr hc_le⟩, rfl, fun _ ↦ ?_⟩, ?_⟩
      · rw [div_mul_cancel₀ _ hg.ne']
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.mpr hd_pos).le).trans_eq
          (inv_mul_cancel₀ hd_pos.ne')
      · rw [div_mul_cancel₀ _ hg.ne', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
          ha_norm, mul_one]
    · exact ⟨(1 * gTilde) • aHat, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl, fun h ↦ absurd h heq⟩,
        by rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hg, ha_norm, mul_one]⟩
  obtain ⟨ν₀, hν₀, hnorm₀⟩ := hM_mem
  exact (csInf_le ⟨-⟪p, aHat⟫ * M, hlb⟩ ⟨ν₀, hν₀, rfl⟩).trans_eq
    (by dsimp only; rw [hval ν₀ hν₀, hnorm₀])

private lemma vec2_one_zero_mem_unitCircle : vec2 1 0 ∈ unitCircle := by
  rw [mem_unitCircle_iff, norm_vec2]; norm_num

private instance instNonemptyUnitCircle : Nonempty unitCircle :=
  ⟨⟨vec2 1 0, vec2_one_zero_mem_unitCircle⟩⟩

private lemma norm_inv_smul_mem_unitCircle {v : R2} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ unitCircle := by
  rw [mem_unitCircle_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma inner_norm_inv_smul_self {v : R2} (hv : v ≠ 0) : ⟪v, ‖v‖⁻¹ • v⟫ = ‖v‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

private lemma iSup_unitCircle_inner_eq_norm (v : R2) :
    (⨆ aHat : unitCircle, ⟪v, (aHat : R2)⟫) = ‖v‖ := by
  let f : unitCircle → ℝ := fun aHat ↦ ⟪v, (aHat : R2)⟫
  have hub : ∀ aHat : unitCircle, f aHat ≤ ‖v‖ := fun aHat ↦ by
    simpa [(mem_unitCircle_iff _).mp aHat.2] using real_inner_le_norm v (aHat : R2)
  have hbdd : BddAbove (range f) := ⟨‖v‖, fun _ ⟨u, hu⟩ ↦ hu ▸ hub u⟩
  apply le_antisymm (ciSup_le hub)
  by_cases hv : v = 0
  · simp [hv, f]
  · exact (inner_norm_inv_smul_self hv).symm.trans_le
      (le_ciSup hbdd ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_unitCircle hv⟩)

/-- Terrain-tracking directional maximizer when $1 / g \le \|\nabla h_{\min}(\bm y)\|$. -/
theorem terrain_tracking_ansatz_attained {gConst : ℝ} {gradHMin : EuclideanSpace ℝ (Fin 2)}
    (hg : 0 < gConst) (hst : 1 / gConst ≤ ‖gradHMin‖) :
    ‖gradHMin‖⁻¹ • gradHMin ∈ unitCircle ∧
      ⟪gradHMin, ‖gradHMin‖⁻¹ • gradHMin⟫ /
        max (1 / gConst) ⟪gradHMin, ‖gradHMin‖⁻¹ • gradHMin⟫ = 1 := by
  have hnorm_pos : 0 < ‖gradHMin‖ := lt_of_lt_of_le (by positivity) hst
  have hne : gradHMin ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  exact ⟨norm_inv_smul_mem_unitCircle hne,
    by rw [inner_norm_inv_smul_self hne, max_eq_right hst, div_self hnorm_pos.ne']⟩

/-- Terrain-tracking directional supremum identity when $1 / g \le \|\nabla h_{\min}(\bm y)\|$. -/
theorem terrain_tracking_ansatz_iSup_eq_one {gConst : ℝ} {gradHMin : EuclideanSpace ℝ (Fin 2)}
    (hg : 0 < gConst) (hst : 1 / gConst ≤ ‖gradHMin‖) :
    (⨆ aHat : unitCircle, ⟪gradHMin, (aHat : EuclideanSpace ℝ (Fin 2))⟫ /
      max (1 / gConst) ⟪gradHMin, (aHat : EuclideanSpace ℝ (Fin 2))⟫) = 1 := by
  let f : unitCircle → ℝ := fun aHat ↦
    ⟪gradHMin, (aHat : R2)⟫ / max (1 / gConst) ⟪gradHMin, (aHat : R2)⟫
  have hub : ∀ aHat : unitCircle, f aHat ≤ 1 := fun aHat ↦
    (div_le_one (lt_of_lt_of_le (by positivity) (le_max_left _ _))).mpr (le_max_right _ _)
  obtain ⟨hmem, hatt⟩ := terrain_tracking_ansatz_attained hg hst
  exact le_antisymm (ciSup_le hub) (hatt.symm.trans_le
    (le_ciSup (f := f) ⟨1, fun _ ⟨u, hu⟩ ↦ hu ▸ hub u⟩ ⟨‖gradHMin‖⁻¹ • gradHMin, hmem⟩))

/-- Fermat contact-point gradient equality: if `hMin ≤ V` near `y`, `V y = hMin y`, and both are
differentiable at `y`, then `gradient V y = gradient hMin y`. -/
theorem gradient_eq_of_contact_point {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {V hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hΩ : Ω ∈ 𝓝 y) (hle : ∀ x ∈ Ω, hMin x ≤ V x) (heq : V y = hMin y)
    (hV : DifferentiableAt ℝ V y) (hhMin : DifferentiableAt ℝ hMin y) :
    gradient V y = gradient hMin y := by
  have hmin : IsLocalMin (fun x ↦ V x - hMin x) y := by
    filter_upwards [hΩ] with x hx; linarith [hle x hx]
  exact (InnerProductSpace.toDual ℝ R2).injective
    (by simp [sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hV.hasFDerivAt.sub hhMin.hasFDerivAt))])

/-- Equivalence of the general MRAP HJB equation and the simplified windless MRAP HJB equation for
a constant positive glide ratio `gConst` on an open domain `Ω`. -/
theorem isMRAPHJBSolution_iff_isMRAPWindlessHJBSolution {gConst : ℝ}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {x_a : EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : 0 < gConst) (hΩ : IsOpen Ω) :
    IsMRAPHJBSolution (fun _ _ _ ↦ gConst) hMin x_a Ω V ↔
      IsMRAPWindlessHJBSolution gConst hMin x_a Ω V := by
  rw [isMRAPHJBSolution_def, isMRAPWindlessHJBSolution_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hobs ↦ forall₂_congr fun y hy ↦
    and_congr_right fun hV_diff ↦ ?_
  have hfree_iff : ((⨆ aHat : unitCircle, ⟪gradient V y, (aHat : R2)⟫ * gConst) = 1) ↔
      ‖gradient V y‖ = 1 / gConst := by
    have hiSup : (⨆ aHat : unitCircle, ⟪gradient V y, (aHat : R2)⟫ * gConst) =
        gConst * ‖gradient V y‖ := by
      calc (⨆ aHat : unitCircle, ⟪gradient V y, (aHat : R2)⟫ * gConst)
          = ⨆ aHat : unitCircle, ⟪gConst • gradient V y, (aHat : R2)⟫ := by
              congr 1; ext aHat; rw [real_inner_smul_left, mul_comm]
        _ = ‖gConst • gradient V y‖ := iSup_unitCircle_inner_eq_norm _
        _ = gConst * ‖gradient V y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    rw [hiSup]
    exact ⟨fun h1 ↦ by rw [eq_div_iff hg.ne', mul_comm]; exact h1,
      fun h1 ↦ by rw [h1, mul_one_div_cancel hg.ne']⟩
  have hcontact_iff : ∀ (heq : V y = hMin y) (hhMin_d : DifferentiableAt ℝ hMin y),
      ((⨆ aHat : unitCircle, ⟪gradient V y, (aHat : R2)⟫ *
        (max (1 / gConst) ⟪gradient hMin y, (aHat : R2)⟫)⁻¹) = 1) ↔
        ‖gradient V y‖ = max (1 / gConst) ‖gradient hMin y‖ := fun heq hhMin_d ↦ by
    rw [gradient_eq_of_contact_point (hΩ.mem_nhds hy.1) hobs heq hV_diff hhMin_d]
    simp_rw [← div_eq_mul_inv]
    refine ⟨fun hsup ↦ ?_, fun hmax ↦ terrain_tracking_ansatz_iSup_eq_one hg
      ((le_max_left (1 / gConst) ‖gradient hMin y‖).trans_eq hmax.symm)⟩
    have hst : 1 / gConst ≤ ‖gradient hMin y‖ := by
      by_contra hlt; push Not at hlt
      have hub : ∀ aHat : unitCircle, ⟪gradient hMin y, (aHat : R2)⟫ /
          max (1 / gConst) ⟪gradient hMin y, (aHat : R2)⟫ ≤ gConst * ‖gradient hMin y‖ :=
        fun aHat ↦ by
          have hcs : ⟪gradient hMin y, (aHat : R2)⟫ ≤ ‖gradient hMin y‖ := by
            simpa [(mem_unitCircle_iff _).mp aHat.2] using
              real_inner_le_norm (gradient hMin y) (aHat : R2)
          rw [max_eq_left (hcs.trans hlt.le), div_eq_mul_inv, one_div, inv_inv, mul_comm]
          exact mul_le_mul_of_nonneg_left hcs hg.le
      have hle := ciSup_le hub; rw [hsup] at hle
      linarith [show gConst * ‖gradient hMin y‖ < 1 by
        calc gConst * ‖gradient hMin y‖ < gConst * (1 / gConst) := mul_lt_mul_of_pos_left hlt hg
          _ = 1 := mul_one_div_cancel hg.ne']
    exact (max_eq_right hst).symm
  exact ⟨fun ⟨hc, hf⟩ ↦ ⟨fun hlt ↦ hfree_iff.mp (hf hlt),
      fun heq ↦ let ⟨hd, hs⟩ := hc heq; ⟨hd, (hcontact_iff heq hd).mp hs⟩⟩,
    fun ⟨hf, hc⟩ ↦ ⟨fun heq ↦ let ⟨hd, hs⟩ := hc heq; ⟨hd, (hcontact_iff heq hd).mpr hs⟩,
      fun hlt ↦ hfree_iff.mpr (hf hlt)⟩⟩

/-- One-dimensional Fermat contact-point derivative equality: if `hMin ≤ V` near `y`,
`V y = hMin y`, and both are differentiable at `y`, then `deriv V y = deriv hMin y`. -/
theorem deriv_eq_of_contact_point {Ω₁ : Set ℝ} {V hMin : ℝ → ℝ} {y : ℝ}
    (hΩ₁ : Ω₁ ∈ 𝓝 y) (hle : ∀ x ∈ Ω₁, hMin x ≤ V x) (heq : V y = hMin y)
    (hV : DifferentiableAt ℝ V y) (hhMin : DifferentiableAt ℝ hMin y) :
    deriv V y = deriv hMin y := by
  have hmin : IsLocalMin (fun x ↦ V x - hMin x) y := by
    filter_upwards [hΩ₁] with x hx; linarith [hle x hx]
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hV.hasDerivAt.sub hhMin.hasDerivAt))

/-- One-dimensional windless MRAP HJB simplification. -/
theorem mrap_1d_windless_hjb_iff {gConst : ℝ} {Ω₁ : Set ℝ} {V hMin : ℝ → ℝ} {y : ℝ}
    (hg : 0 < gConst) (hΩ₁ : Ω₁ ∈ 𝓝 y) (hobs : ∀ x ∈ Ω₁, hMin x ≤ V x)
    (hV : DifferentiableAt ℝ V y) (hhMin : DifferentiableAt ℝ hMin y) :
    ((V y = hMin y → max (deriv V y / max (1 / gConst) (deriv hMin y))
        ((-deriv V y) / max (1 / gConst) (-deriv hMin y)) = 1) ∧
      (hMin y < V y → max (deriv V y * gConst) ((-deriv V y) * gConst) = 1)) ↔
      ((hMin y < V y → |deriv V y| = 1 / gConst) ∧
        (V y = hMin y → |deriv V y| = max |deriv hMin y| (1 / gConst))) := by
  have hfree : (max (deriv V y * gConst) ((-deriv V y) * gConst) = 1) ↔
      |deriv V y| = 1 / gConst := by
    rw [← max_mul_of_nonneg _ _ hg.le, ← abs_eq_max_neg]
    exact ⟨fun h ↦ (eq_div_iff hg.ne').mpr h, fun h ↦ by rw [h, one_div_mul_cancel hg.ne']⟩
  have hcontact : ∀ (heq : V y = hMin y),
      (max (deriv V y / max (1 / gConst) (deriv hMin y))
        ((-deriv V y) / max (1 / gConst) (-deriv hMin y)) = 1) ↔
        |deriv V y| = max |deriv hMin y| (1 / gConst) := fun heq ↦ by
    rw [deriv_eq_of_contact_point hΩ₁ hobs heq hV hhMin]; let d := deriv hMin y
    change (max (d / max (1 / gConst) d) ((-d) / max (1 / gConst) (-d)) = 1) ↔
      |d| = max |d| (1 / gConst)
    have hlhs : max (d / max (1 / gConst) d) ((-d) / max (1 / gConst) (-d)) =
        |d| / max (1 / gConst) |d| := by
      have hg0 : (0 : ℝ) ≤ 1 / gConst := by positivity
      rcases le_total 0 d with hd0 | hd0
      · rw [abs_of_nonneg hd0, max_eq_left
          ((div_nonpos_of_nonpos_of_nonneg (by linarith) (hg0.trans (le_max_left _ _))).trans
            (div_nonneg hd0 (hg0.trans (le_max_left _ _))))]
      · rw [abs_of_nonpos hd0, max_eq_right
          ((div_nonpos_of_nonpos_of_nonneg hd0 (hg0.trans (le_max_left _ _))).trans
            (div_nonneg (by linarith) (hg0.trans (le_max_left _ _))))]
    rw [hlhs, max_comm |d| (1 / gConst),
      div_eq_one_iff_eq (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne']
  exact ⟨fun ⟨hc, hf⟩ ↦ ⟨fun hlt ↦ hfree.mp (hf hlt), fun heq ↦ (hcontact heq).mp (hc heq)⟩,
    fun ⟨hf, hc⟩ ↦ ⟨fun heq ↦ (hcontact heq).mpr (hc heq), fun hlt ↦ hfree.mpr (hf hlt)⟩⟩

/-- One-dimensional cone-to-terrain transition non-differentiability: even for the smooth terrain
$h_{\min}(y) = y^2$ and positive glide ratio $g > 0$, the envelope
$V(y) = \max(|y| / g, h_{\min}(y))$ satisfies the windless slope equation on $(0, 1 / g)$ and
$(1 / g, \infty)$ with distinct one-sided derivatives $1 / g \ne 2 / g$ at $y_* = 1 / g$, so $V$ is
not differentiable at $y_*$. -/
theorem not_differentiableAt_cone_terrain_transition {gConst : ℝ} (hg : 0 < gConst) :
    let hMin : ℝ → ℝ := fun y ↦ y ^ 2
    let V : ℝ → ℝ := fun y ↦ max (|y| / gConst) (hMin y)
    let yStar : ℝ := 1 / gConst
    ContDiff ℝ ∞ hMin ∧ V 0 = hMin 0 ∧ (∀ y, hMin y ≤ V y) ∧ V yStar = hMin yStar ∧
      HasDerivWithinAt V (1 / gConst) (Iic yStar) yStar ∧
      HasDerivWithinAt V (2 / gConst) (Ici yStar) yStar ∧
      ¬ DifferentiableAt ℝ V yStar := by
  intro hMin V yStar
  have hyStar_pos : 0 < yStar := one_div_pos.mpr hg
  have hleft_eq : EqOn V (fun y ↦ y * (1 / gConst)) (Ioc 0 yStar) := fun y ⟨hy0, hyle⟩ ↦ by
    dsimp [V, hMin]
    rw [abs_of_pos hy0, div_eq_mul_one_div]
    exact max_eq_left (by
      have : y * y ≤ y * (1 / gConst) := mul_le_mul_of_nonneg_left hyle hy0.le
      nlinarith)
  have hright_eq : EqOn V hMin (Ici yStar) := fun y (hyle : yStar ≤ y) ↦ by
    dsimp [V, hMin]
    have hy0 : 0 < y := hyStar_pos.trans_le hyle
    rw [abs_of_pos hy0, div_eq_mul_one_div]
    exact max_eq_right (by
      have : y * (1 / gConst) ≤ y * y := mul_le_mul_of_nonneg_left hyle hy0.le
      nlinarith)
  have hleft_d : HasDerivWithinAt V (1 / gConst) (Iic yStar) yStar := by
    have hd : HasDerivWithinAt (fun y : ℝ ↦ y * (1 / gConst)) (1 / gConst) (Iic yStar) yStar := by
      simpa using ((hasDerivAt_id yStar).mul_const (1 / gConst)).hasDerivWithinAt
    refine hd.congr_of_eventuallyEq_of_mem ?_ le_rfl
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hyStar_pos),
      self_mem_nhdsWithin] with y hy1 hy2
    exact hleft_eq ⟨hy1, hy2⟩
  have hright_d : HasDerivWithinAt V (2 / gConst) (Ici yStar) yStar := by
    have hd : HasDerivWithinAt hMin (2 / gConst) (Ici yStar) yStar := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * yStar ^ (2 - 1)) yStar :=
        hasDerivAt_pow 2 yStar
      simpa [hMin, yStar, div_eq_mul_inv] using hsq.hasDerivWithinAt
    exact hd.congr hright_eq (hright_eq le_rfl)
  refine ⟨contDiff_id.pow 2, by simp [V, hMin], fun y ↦ le_max_right _ _, hright_eq le_rfl,
    hleft_d, hright_d, fun hdiff ↦ ?_⟩
  have heq1 : deriv V yStar = 1 / gConst :=
    (uniqueDiffWithinAt_Iic yStar).eq_deriv (Iic yStar) hdiff.hasDerivAt.hasDerivWithinAt hleft_d
  have heq2 : deriv V yStar = 2 / gConst :=
    (uniqueDiffWithinAt_Ici yStar).eq_deriv (Ici yStar) hdiff.hasDerivAt.hasDerivWithinAt hright_d
  have : (1 / gConst : ℝ) = 2 / gConst := heq1.symm.trans heq2
  linarith [show (2 / gConst : ℝ) = 2 * (1 / gConst) by ring, one_div_pos.mpr hg]

end Papers.arxiv_2407_18056
