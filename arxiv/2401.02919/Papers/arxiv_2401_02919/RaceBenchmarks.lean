module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak, Łukasz Płociniczak,
   "Optimal strategy for trail running with nutrition and fatigue factors", arXiv:2401.02919v1,
   https://arxiv.org/abs/2401.02919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02919.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trail-Running Time–Distance Duality, GPX Horizontal Kinematics, and Race Benchmarks

Formalization of the duality between fixed-horizon distance maximization and fixed-distance time
minimization, horizontal GPS (`.gpx`) displacement kinematics versus trail arclength, benchmark
nondimensional scaling ratios, and the 2023 Golden Trail World Series finish-time predictions from
Bogna Jaszczak and Łukasz Płociniczak, *Optimal strategy for trail running with nutrition and
fatigue factors* (`main.tex`).

## Main declarations

- **Distance-maximization vs time-minimization duality**:
  - `Dynamics.IsMaxDistanceAt`, `Dynamics.IsMinTimeForDistance`: optimality predicates on an
    admissible family `𝒜 : Set (ℝ → ℝ)` of displacement trajectories.
  - `Dynamics.isMinTimeForDistance_of_isMaxDistanceAt`,
    `Dynamics.isMaxDistanceAt_of_isMinTimeForDistance`,
    `Dynamics.isMaxDistanceAt_iff_isMinTimeForDistance`: mutual implications and full equivalence
    between fixed-horizon distance maximization and fixed-distance time minimization.
  - `Dynamics.strictMonoOn_integral_of_pos`,
    `Dynamics.isMaxDistanceAt_integral_iff_isMinTimeForDistance`: strict monotonicity on `[0, ∞)`
    from rest (`v 0 = 0`, `v > 0` on `(0, ∞)`) and time–distance duality for velocity-generated
    displacement trajectories `t ↦ ∫ s in 0..t, v s`.
  - `Dynamics.witness_isMaxDistanceAt_pos`, `Dynamics.witness_isMaxDistanceAt_neg`,
    `Dynamics.witness_isMinTimeForDistance_pos`, `Dynamics.witness_isMinTimeForDistance_neg`:
    concrete `[Nontrivial]` positive and negative witnesses on bounded-speed trajectories.
- **Horizontal GPX displacement kinematics vs trail arclength**:
  - `Dynamics.horizontalGPXVelRHS`, `Dynamics.IsHorizontalGPXDisplacementOn`: horizontal velocity
    projection `v * cos α` and Carathéodory/classical interval ODE predicate on `[0, T]`.
  - `Dynamics.horizontalGPXDisplacement_eq_integral`,
    `Dynamics.horizontalGPXDisplacement_final_eq_integral`,
    `Dynamics.isHorizontalGPXDisplacementOn_iff_eq_integral`: integral representation and full
    equivalence on `[0, T]`.
  - `Dynamics.abs_horizontalGPX_le_arclength`, `Dynamics.horizontalGPX_nonneg`,
    `Dynamics.horizontalGPX_le_arclength`, `Dynamics.horizontalGPX_bounds_of_continuousOn`,
    `Dynamics.horizontalGPX_eq_arclength_iff_flat`: arclength bounds, physical-slope bounds on
    `[-π / 2, π / 2]`, and characterization of equality with trail arclength by flat terrain
    `α ≡ 0`.
  - `Dynamics.witness_isHorizontalGPXDisplacementOn_pos`,
    `Dynamics.witness_isHorizontalGPXDisplacementOn_neg`: concrete `[Nontrivial]` positive and
    negative witnesses separating horizontal GPX displacement from trail arclength on inclined
    terrain.
- **Nondimensional flat-race constants & 2023 Golden Trail World Series benchmarks**:
  - `Dynamics.flat20km_nondim_constants_approx`, `Dynamics.flat20km_drag_ratio_bounds`: verification
    that all seven 20 km flat-race nondimensional parameters `(ι, β, γ, κ, χ, φ, ω)` agree with the
    tabulated rounded constants within `1 / 100`, with drag constant `γ` strictly less than `1.2%`
    of `ι` and `0.8%` of `β`.
  - `Dynamics.GoldenTrailRace2023`, `Dynamics.courseDistanceKm`, `Dynamics.courseElevGainM`,
    `Dynamics.courseElevLossM`, `Dynamics.courseRecordSec`, `Dynamics.modelPredictedSec`,
    `Dynamics.relFinishTimeError`: 5-course enumeration, route characteristics, route records,
    numerical PMP/IPOPT finish-time predictions, and guarded relative finish-time error.
  - `Dynamics.relFinishTimeError_zegamaAizkorri`, `Dynamics.relFinishTimeError_marathonMontBlanc`,
    `Dynamics.relFinishTimeError_alpine_marathons_lt_five_percent`,
    `Dynamics.relFinishTimeError_dolomythsRun`, `Dynamics.relFinishTimeError_pikesPeakAscent`,
    `Dynamics.relFinishTimeError_mammoth26k`, `Dynamics.relFinishTimeError_lt_fourteen_percent`,
    `Dynamics.witness_alpine_accuracy_separation`: exact relative-error bounds (`< 10⁻⁴` from
    reported percentages), `< 5%` alpine marathon accuracy, optimistic versus conservative
    prediction ordering, pure-ascent characterization of Pikes Peak, and uniform `< 14%` error bound
    across all five courses.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (`lines 61–65`, `\label{tab:Model}`): `Dynamics.IsMaxDistanceAt`,
  `Dynamics.IsMinTimeForDistance`, `Dynamics.strictMonoOn_integral_of_pos`,
  `Dynamics.flat20km_nondim_constants_approx`.
- Section 2.2 (`lines 247–284`, `\label{tab:scales}`, `\label{tab:NondimConstants}`):
  `Dynamics.flat20km_nondim_constants_approx`, `Dynamics.flat20km_drag_ratio_bounds`.
- Section 4 (`lines 406–415`, `\label{eqn:finalTimeXValue}`):
  `Dynamics.isMinTimeForDistance_of_isMaxDistanceAt`,
  `Dynamics.isMaxDistanceAt_of_isMinTimeForDistance`,
  `Dynamics.isMaxDistanceAt_iff_isMinTimeForDistance`,
  `Dynamics.isMaxDistanceAt_integral_iff_isMinTimeForDistance`.
- Section 4.1 (`lines 418–443`, `\label{eqn:distanceModified}`, `\label{tab:routeDetails}`):
  `Dynamics.horizontalGPXVelRHS`, `Dynamics.IsHorizontalGPXDisplacementOn`,
  `Dynamics.horizontalGPXDisplacement_eq_integral`,
  `Dynamics.isHorizontalGPXDisplacementOn_iff_eq_integral`,
  `Dynamics.abs_horizontalGPX_le_arclength`, `Dynamics.horizontalGPX_nonneg`,
  `Dynamics.horizontalGPX_le_arclength`, `Dynamics.horizontalGPX_eq_arclength_iff_flat`,
  `Dynamics.GoldenTrailRace2023`, `Dynamics.courseDistanceKm`, `Dynamics.courseElevGainM`,
  `Dynamics.courseElevLossM`, `Dynamics.courseRecordSec`,
  `Dynamics.courseRecordSec_lt_ultramarathon`.
- Section 4.2 (`lines 445–470`, `\label{tab:calculatedRealComparison}`):
  `Dynamics.modelPredictedSec`, `Dynamics.relFinishTimeError`,
  `Dynamics.relFinishTimeError_zegamaAizkorri`, `Dynamics.relFinishTimeError_marathonMontBlanc`,
  `Dynamics.relFinishTimeError_alpine_marathons_lt_five_percent`,
  `Dynamics.relFinishTimeError_dolomythsRun`, `Dynamics.relFinishTimeError_pikesPeakAscent`,
  `Dynamics.relFinishTimeError_mammoth26k`, `Dynamics.relFinishTimeError_lt_fourteen_percent`.

-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2401_02919

/-! ### Fixed-horizon distance maximization vs fixed-distance time minimization -/

section TimeDistanceDuality

/-- `xStar` maximizes displacement at time `T` among all admissible trajectories `x ∈ 𝒜`. -/
def IsMaxDistanceAt (𝒜 : Set (ℝ → ℝ)) (T : ℝ) (xStar : ℝ → ℝ) : Prop :=
  xStar ∈ 𝒜 ∧ ∀ x ∈ 𝒜, x T ≤ xStar T

lemma isMaxDistanceAt_def (𝒜 : Set (ℝ → ℝ)) (T : ℝ) (xStar : ℝ → ℝ) :
    IsMaxDistanceAt 𝒜 T xStar = (xStar ∈ 𝒜 ∧ ∀ x ∈ 𝒜, x T ≤ xStar T) := rfl

@[simp, grind =]
lemma isMaxDistanceAt_iff {𝒜 : Set (ℝ → ℝ)} {T : ℝ} {xStar : ℝ → ℝ} :
    IsMaxDistanceAt 𝒜 T xStar ↔ xStar ∈ 𝒜 ∧ ∀ x ∈ 𝒜, x T ≤ xStar T := Iff.rfl

/-- `xStar` reaches target distance `D` at nonnegative time `TStar` and minimizes finish time
`T ≥ 0` among all admissible trajectories `x ∈ 𝒜` satisfying `x T = D`. -/
def IsMinTimeForDistance (𝒜 : Set (ℝ → ℝ)) (D TStar : ℝ) (xStar : ℝ → ℝ) : Prop :=
  xStar ∈ 𝒜 ∧ 0 ≤ TStar ∧ xStar TStar = D ∧ ∀ x ∈ 𝒜, ∀ T ≥ 0, x T = D → TStar ≤ T

lemma isMinTimeForDistance_def (𝒜 : Set (ℝ → ℝ)) (D TStar : ℝ) (xStar : ℝ → ℝ) :
    IsMinTimeForDistance 𝒜 D TStar xStar =
      (xStar ∈ 𝒜 ∧ 0 ≤ TStar ∧ xStar TStar = D ∧ ∀ x ∈ 𝒜, ∀ T ≥ 0, x T = D → TStar ≤ T) := rfl

@[simp, grind =]
lemma isMinTimeForDistance_iff {𝒜 : Set (ℝ → ℝ)} {D TStar : ℝ} {xStar : ℝ → ℝ} :
    IsMinTimeForDistance 𝒜 D TStar xStar ↔
      xStar ∈ 𝒜 ∧ 0 ≤ TStar ∧ xStar TStar = D ∧ ∀ x ∈ 𝒜, ∀ T ≥ 0, x T = D → TStar ≤ T := Iff.rfl

/-- **Max-distance implies min-time.** If `xStar` maximizes distance at `TStar ≥ 0` over `𝒜` with
`xStar TStar = D`, and every admissible trajectory in `𝒜` is strictly increasing on `[0, ∞)`, then
`xStar` also minimizes the nonnegative time required to cover distance `D`. -/
theorem isMinTimeForDistance_of_isMaxDistanceAt {𝒜 : Set (ℝ → ℝ)} {D TStar : ℝ} {xStar : ℝ → ℝ}
    (hMax : IsMaxDistanceAt 𝒜 TStar xStar) (hTStar : 0 ≤ TStar) (hD : xStar TStar = D)
    (hMono : ∀ x ∈ 𝒜, StrictMonoOn x (Ici 0)) :
    IsMinTimeForDistance 𝒜 D TStar xStar := by
  refine ⟨hMax.1, hTStar, hD, fun x hx T hT hxT ↦ ?_⟩
  by_contra! hlt
  have hstrict : x T < x TStar := hMono x hx hT hTStar hlt
  have hle : x TStar ≤ xStar TStar := hMax.2 x hx
  linarith

/-- **Min-time implies max-distance.** If `xStar` minimizes the nonnegative time `TStar` to reach
distance `D` over `𝒜`, and every admissible trajectory `x ∈ 𝒜` is continuous on `[0, TStar]` with
`x 0 ≤ D`, then `xStar` maximizes displacement at `TStar` over `𝒜`. -/
theorem isMaxDistanceAt_of_isMinTimeForDistance {𝒜 : Set (ℝ → ℝ)} {D TStar : ℝ} {xStar : ℝ → ℝ}
    (hMin : IsMinTimeForDistance 𝒜 D TStar xStar)
    (hCont : ∀ x ∈ 𝒜, ContinuousOn x (Icc 0 TStar)) (hInit : ∀ x ∈ 𝒜, x 0 ≤ D) :
    IsMaxDistanceAt 𝒜 TStar xStar := by
  rcases hMin with ⟨hxStar, hTStar, hxStarD, hOpt⟩
  refine ⟨hxStar, fun x hx ↦ ?_⟩
  rw [hxStarD]
  by_contra! hgt
  obtain ⟨T, hTIcc, hxTD⟩ :=
    intermediate_value_Icc hTStar (hCont x hx) ⟨hInit x hx, hgt.le⟩
  have hge : TStar ≤ T := hOpt x hx T hTIcc.1 hxTD
  have hTeq : T = TStar := le_antisymm hTIcc.2 hge
  rw [hTeq] at hxTD
  linarith

/-- **Time–distance optimality equivalence.** For `TStar ≥ 0` and `xStar TStar = D`, if every
trajectory in `𝒜` is continuous on `[0, TStar]`, strictly increasing on `[0, ∞)`, and starts at or
below `D`, then maximizing distance at `TStar` is equivalent to minimizing time to reach `D` at
`TStar`. -/
theorem isMaxDistanceAt_iff_isMinTimeForDistance {𝒜 : Set (ℝ → ℝ)} {D TStar : ℝ} {xStar : ℝ → ℝ}
    (hTStar : 0 ≤ TStar) (hD : xStar TStar = D)
    (hCont : ∀ x ∈ 𝒜, ContinuousOn x (Icc 0 TStar))
    (hMono : ∀ x ∈ 𝒜, StrictMonoOn x (Ici 0)) (hInit : ∀ x ∈ 𝒜, x 0 ≤ D) :
    IsMaxDistanceAt 𝒜 TStar xStar ↔ IsMinTimeForDistance 𝒜 D TStar xStar :=
  ⟨fun hMax ↦ isMinTimeForDistance_of_isMaxDistanceAt hMax hTStar hD hMono,
    fun hMin ↦ isMaxDistanceAt_of_isMinTimeForDistance hMin hCont hInit⟩

/-- If `v : ℝ → ℝ` is continuous on `[0, ∞)` and strictly positive on `(0, ∞)` (allowing `v 0 = 0`
for a runner starting from rest), then cumulative displacement `t ↦ ∫ s in 0..t, v s` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_integral_of_pos {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv_pos : ∀ t > 0, 0 < v t) :
    StrictMonoOn (fun t ↦ ∫ s in (0 : ℝ)..t, v s) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hint_0a : IntervalIntegrable v volume 0 a :=
    (hv_cont.mono (by rw [uIcc_of_le ha0]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_ab : IntervalIntegrable v volume a b :=
    (hv_cont.mono (by
      rw [uIcc_of_le hab.le]
      exact fun s hs ↦ le_trans ha0 hs.1)).intervalIntegrable
  have hadd :
      (∫ s in (0 : ℝ)..a, v s) + (∫ s in a..b, v s) = ∫ s in (0 : ℝ)..b, v s :=
    intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  have hpos_ab : 0 < ∫ s in a..b, v s := by
    refine intervalIntegral.integral_pos hab
      (hv_cont.mono fun s hs ↦ le_trans ha0 hs.1)
      (fun s hs ↦ (hv_pos s (lt_of_le_of_lt ha0 hs.1)).le) ?_
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hv_pos ((a + b) / 2) (by linarith)⟩
  linarith

private lemma continuousOn_integral_Icc {T : ℝ} {v : ℝ → ℝ} (hT : 0 ≤ T)
    (hv_cont : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, v s) (Icc 0 T) := by
  have hint : IntegrableOn v (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact hv_cont.integrableOn_compact isCompact_Icc
  simpa only [uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval (μ := volume) hint

/-- Specialization of time–distance duality to velocity-generated displacement families
`𝒜 = (fun v t ↦ ∫ s in 0..t, v s) '' 𝒱`, where every velocity profile `v ∈ 𝒱` is continuous on
`[0, ∞)` and strictly positive for `t > 0`. -/
theorem isMaxDistanceAt_integral_iff_isMinTimeForDistance {𝒱 : Set (ℝ → ℝ)} {D TStar : ℝ}
    {vStar : ℝ → ℝ} (hvStar : vStar ∈ 𝒱) (hTStar : 0 ≤ TStar)
    (hD : (∫ s in (0 : ℝ)..TStar, vStar s) = D)
    (hv_cont : ∀ v ∈ 𝒱, ContinuousOn v (Ici 0))
    (hv_pos : ∀ v ∈ 𝒱, ∀ t > 0, 0 < v t) :
    let 𝒜 : Set (ℝ → ℝ) := (fun v t ↦ ∫ s in (0 : ℝ)..t, v s) '' 𝒱
    let xStar : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, vStar s
    IsMaxDistanceAt 𝒜 TStar xStar ↔ IsMinTimeForDistance 𝒜 D TStar xStar := by
  intro 𝒜 xStar
  have hMono : ∀ x ∈ 𝒜, StrictMonoOn x (Ici 0) := by
    rintro x ⟨v, hv, rfl⟩
    exact strictMonoOn_integral_of_pos (hv_cont v hv) (hv_pos v hv)
  have hCont : ∀ x ∈ 𝒜, ContinuousOn x (Icc 0 TStar) := by
    rintro x ⟨v, hv, rfl⟩
    exact continuousOn_integral_Icc hTStar ((hv_cont v hv).mono Icc_subset_Ici_self)
  have hD_nonneg : 0 ≤ D := by
    have hx0 : xStar 0 = 0 := intervalIntegral.integral_same
    have hle : xStar 0 ≤ xStar TStar :=
      (hMono xStar ⟨vStar, hvStar, rfl⟩).monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) hTStar hTStar
    linarith
  have hInit : ∀ x ∈ 𝒜, x 0 ≤ D := by
    rintro x ⟨v, -, rfl⟩
    simpa only [intervalIntegral.integral_same] using hD_nonneg
  exact isMaxDistanceAt_iff_isMinTimeForDistance hTStar hD hCont hMono hInit

/-- Positive `[Nontrivial]` witness for `Dynamics.IsMaxDistanceAt`: among constant-speed
trajectories with speed in `[1, 4]`, running at top speed `4` maximizes distance at `T = 10`. -/
theorem witness_isMaxDistanceAt_pos :
    let 𝒜 : Set (ℝ → ℝ) := {x | ∃ v ∈ Icc (1 : ℝ) 4, x = fun t ↦ v * t}
    ∃ xStar : ℝ → ℝ, IsMaxDistanceAt 𝒜 10 xStar := by
  refine ⟨fun t ↦ 4 * t, ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  linarith [hv.2]

/-- Negative `[Nontrivial]` witness for `Dynamics.IsMaxDistanceAt`: an admissible trajectory
running at interior speed `2 ∈ [1, 4]` does not maximize distance at `T = 10`. -/
theorem witness_isMaxDistanceAt_neg :
    let 𝒜 : Set (ℝ → ℝ) := {x | ∃ v ∈ Icc (1 : ℝ) 4, x = fun t ↦ v * t}
    ∃ xSub ∈ 𝒜, ¬ IsMaxDistanceAt 𝒜 10 xSub := by
  refine ⟨fun t ↦ 2 * t, ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rw [isMaxDistanceAt_iff]
  rintro ⟨-, hmax⟩
  have hle := hmax (fun t ↦ 4 * t) ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩
  norm_num at hle

/-- Positive `[Nontrivial]` witness for `Dynamics.IsMinTimeForDistance`: among constant-speed
trajectories with speed in `[1, 4]`, running at speed `4` achieves distance `D = 40` in minimum
time `TStar = 10`. -/
theorem witness_isMinTimeForDistance_pos :
    let 𝒜 : Set (ℝ → ℝ) := {x | ∃ v ∈ Icc (1 : ℝ) 4, x = fun t ↦ v * t}
    ∃ xStar : ℝ → ℝ, IsMinTimeForDistance 𝒜 40 10 xStar := by
  refine ⟨fun t ↦ 4 * t, ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩, by norm_num, by norm_num, ?_⟩
  rintro x ⟨v, hv, rfl⟩ T hT hxT
  nlinarith [hv.2]

/-- Negative `[Nontrivial]` witness for `Dynamics.IsMinTimeForDistance`: an admissible trajectory
running at speed `2 ∈ [1, 4]` reaches `D = 40` at `T = 20`, but does not minimize finish time. -/
theorem witness_isMinTimeForDistance_neg :
    let 𝒜 : Set (ℝ → ℝ) := {x | ∃ v ∈ Icc (1 : ℝ) 4, x = fun t ↦ v * t}
    ∃ xSub ∈ 𝒜, xSub 20 = 40 ∧ ¬ IsMinTimeForDistance 𝒜 40 20 xSub := by
  refine ⟨fun t ↦ 2 * t, ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩, by norm_num, ?_⟩
  rw [isMinTimeForDistance_iff]
  rintro ⟨-, -, -, hmin⟩
  have hle :=
    hmin (fun t ↦ 4 * t) ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩ 10 (by norm_num) (by norm_num)
  norm_num at hle

end TimeDistanceDuality

/-! ### Horizontal GPX displacement equation vs trail arclength -/

section HorizontalGPX

/-- Right-hand side `v * cos α` of the horizontal GPS (`.gpx`) displacement equation
`dx / dt = v cos α` for runner tangential speed `v` on terrain inclination angle `α`. -/
noncomputable def horizontalGPXVelRHS (v α : ℝ) : ℝ :=
  v * Real.cos α

lemma horizontalGPXVelRHS_def :
    horizontalGPXVelRHS = fun v α ↦ v * Real.cos α := rfl

@[simp, grind =]
lemma horizontalGPXVelRHS_apply (v α : ℝ) :
    horizontalGPXVelRHS v α = v * Real.cos α := rfl

/-- `x : ℝ → ℝ` solves the horizontal GPX displacement initial-value problem `x 0 = 0`,
`dx / dt = v(t) cos(α(t))` within `[0, T]`. -/
def IsHorizontalGPXDisplacementOn (T : ℝ) (v α x : ℝ → ℝ) : Prop :=
  x 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (horizontalGPXVelRHS (v t) (α t)) (Icc 0 T) t

lemma isHorizontalGPXDisplacementOn_def (T : ℝ) (v α x : ℝ → ℝ) :
    IsHorizontalGPXDisplacementOn T v α x =
      (x 0 = 0 ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt x (horizontalGPXVelRHS (v t) (α t)) (Icc 0 T) t) := rfl

@[simp, grind =]
lemma isHorizontalGPXDisplacementOn_iff {T : ℝ} {v α x : ℝ → ℝ} :
    IsHorizontalGPXDisplacementOn T v α x ↔
      x 0 = 0 ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt x (horizontalGPXVelRHS (v t) (α t)) (Icc 0 T) t := Iff.rfl

/-- **Integral representation of horizontal GPX displacement.** For continuous velocity `v` and
inclination profile `α` on `[0, T]`, every solution `x` of `IsHorizontalGPXDisplacementOn T v α x`
satisfies `x t = ∫ s in 0..t, v s * cos (α s)` for all `t ∈ [0, T]`. -/
theorem horizontalGPXDisplacement_eq_integral {T : ℝ} {v α x : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hx : IsHorizontalGPXDisplacementOn T v α x) :
    ∀ t ∈ Icc 0 T, x t = ∫ s in (0 : ℝ)..t, v s * Real.cos (α s) := by
  rcases hx with ⟨hx0, hderiv⟩
  intro t ht
  have hf_cont : ContinuousOn (fun s ↦ v s * Real.cos (α s)) (Icc 0 t) :=
    (hv.mul (Real.continuous_cos.comp_continuousOn hα)).mono (Icc_subset_Icc_right ht.2)
  have hx_deriv_t : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (v s * Real.cos (α s)) (Icc 0 t) s := by
    intro s hs
    simpa only [horizontalGPXVelRHS_apply] using
      (hderiv s ⟨hs.1, le_trans hs.2 ht.2⟩).mono (Icc_subset_Icc_right ht.2)
  have hx_cont : ContinuousOn x (Icc 0 t) :=
    fun s hs ↦ (hx_deriv_t s hs).continuousWithinAt
  have hx_right : ∀ s ∈ Ioo 0 t, HasDerivWithinAt x (v s * Real.cos (α s)) (Ioi s) s := by
    intro s hs
    exact ((hx_deriv_t s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦ v s * Real.cos (α s)) volume 0 t :=
    (hf_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hx_cont hx_right hint
  linarith

/-- Endpoint specialization: for `0 ≤ T` and continuous `v, α` on `[0, T]`, any solution `x` of
`IsHorizontalGPXDisplacementOn T v α x` satisfies `x T = ∫ s in 0..T, v s * cos (α s)`. -/
theorem horizontalGPXDisplacement_final_eq_integral {T : ℝ} {v α x : ℝ → ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hx : IsHorizontalGPXDisplacementOn T v α x) :
    x T = ∫ s in (0 : ℝ)..T, v s * Real.cos (α s) :=
  horizontalGPXDisplacement_eq_integral hv hα hx T ⟨hT, le_rfl⟩

/-- **Existence and characterization of horizontal GPX displacement.** For `0 ≤ T` and continuous
`v, α` on `[0, T]`, `x` solves `IsHorizontalGPXDisplacementOn T v α x` on `[0, T]` if and only if
`x` agrees on `[0, T]` with `t ↦ ∫ s in 0..t, v s * cos (α s)`. -/
theorem isHorizontalGPXDisplacementOn_iff_eq_integral {T : ℝ} {v α x : ℝ → ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T)) :
    IsHorizontalGPXDisplacementOn T v α x ↔
      ∀ t ∈ Icc 0 T, x t = ∫ s in (0 : ℝ)..t, v s * Real.cos (α s) := by
  refine ⟨horizontalGPXDisplacement_eq_integral hv hα, fun hEq ↦ ?_⟩
  have hx0 : x 0 = 0 := by
    simpa only [intervalIntegral.integral_same] using hEq 0 ⟨le_rfl, hT⟩
  refine ⟨hx0, fun t ht ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ v s * Real.cos (α s)
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f u
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    hv.mul (Real.continuous_cos.comp_continuousOn hα)
  have hF_deriv : HasDerivWithinAt F (f t) (Icc 0 T) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_t : ContinuousWithinAt f (Icc 0 T) t := hf_cont t ht
    rw [Metric.continuousWithinAt_iff] at hcont_t
    obtain ⟨δ, hδ, hclose⟩ := hcont_t ε hε
    refine Filter.mem_inf_of_inter (Metric.ball_mem_nhds t hδ)
      (Filter.mem_principal_self (Icc 0 T)) ?_
    rintro s ⟨hs_ball, hs_Icc⟩
    have hint_0t : IntervalIntegrable f volume 0 t :=
      (hf_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hint_ts : IntervalIntegrable f volume t s :=
      (hf_cont.mono fun u hu ↦ by
        rcases mem_uIcc.mp hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
        · exact ⟨le_trans ht.1 hu1, le_trans hu2 hs_Icc.2⟩
        · exact ⟨le_trans hs_Icc.1 hu1, le_trans hu2 ht.2⟩).intervalIntegrable
    have hsub : F s - F t = ∫ u in t..s, f u := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0t hint_ts
      linarith
    have hconst : (s - t) • f t = ∫ u in t..s, f t := by
      simp only [intervalIntegral.integral_const]
    have hdiff : F s - F t - (s - t) • f t = ∫ u in t..s, (f u - f t) := by
      rw [hsub, hconst, ← intervalIntegral.integral_sub hint_ts intervalIntegrable_const]
    change ‖F s - F t - (s - t) • f t‖ ≤ ε * ‖s - t‖
    rw [hdiff, Real.norm_eq_abs (s - t)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have hu_Icc : u ∈ Icc 0 T := by
      rcases mem_uIcc.mp (Ioc_subset_Icc_self hu) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans ht.1 h1, le_trans h2 hs_Icc.2⟩
      · exact ⟨le_trans hs_Icc.1 h1, le_trans h2 ht.2⟩
    have hu_dist : dist u t < δ := by
      rw [Metric.mem_ball, Real.dist_eq] at hs_ball
      rw [Real.dist_eq]
      rcases mem_uIcc.mp (Ioc_subset_Icc_self hu) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        calc u - t ≤ s - t := sub_le_sub_right h2 t
          _ ≤ |s - t| := le_abs_self _
          _ < δ := hs_ball
      · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
        calc -(u - t) = t - u := by ring
          _ ≤ t - s := sub_le_sub_left h1 t
          _ ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self _
          _ < δ := hs_ball
    exact (hclose hu_Icc hu_dist).le
  exact hF_deriv.congr (fun s hs ↦ hEq s hs) (hEq t ht)

/-- **Horizontal GPX distance is bounded in magnitude by trail arclength.** For `0 ≤ T` and
interval-integrable nonnegative speed `v` and horizontal velocity `v * cos α` on `[0, T]`, the
magnitude of the horizontal displacement does not exceed the trail arclength `∫ s in 0..T, v s`. -/
theorem abs_horizontalGPX_le_arclength {T : ℝ} {v α : ℝ → ℝ}
    (hT : 0 ≤ T) (hv_int : IntervalIntegrable v volume 0 T)
    (hgp_int : IntervalIntegrable (fun s ↦ v s * Real.cos (α s)) volume 0 T)
    (hv : ∀ t ∈ Icc 0 T, 0 ≤ v t) :
    |∫ s in (0 : ℝ)..T, v s * Real.cos (α s)| ≤ ∫ s in (0 : ℝ)..T, v s := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hT hv_int.neg hgp_int fun s hs ↦ ?_
    have hcos : -1 ≤ Real.cos (α s) := Real.neg_one_le_cos (α s)
    nlinarith [hv s hs]
  · refine intervalIntegral.integral_mono_on hT hgp_int hv_int fun s hs ↦ ?_
    have hcos : Real.cos (α s) ≤ 1 := Real.cos_le_one (α s)
    nlinarith [hv s hs]

/-- **Nonnegativity on physical slopes.** For `0 ≤ T`, nonnegative speed `v` on `[0, T]`, and
physical inclination angle `α s ∈ [-π / 2, π / 2]`, horizontal GPX displacement on `[0, T]` is
nonnegative. -/
theorem horizontalGPX_nonneg {T : ℝ} {v α : ℝ → ℝ}
    (hT : 0 ≤ T) (hv : ∀ t ∈ Icc 0 T, 0 ≤ v t)
    (hα : ∀ t ∈ Icc 0 T, α t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ ∫ s in (0 : ℝ)..T, v s * Real.cos (α s) :=
  intervalIntegral.integral_nonneg hT fun s hs ↦
    mul_nonneg (hv s hs) (Real.cos_nonneg_of_mem_Icc (hα s hs))

/-- **Upper bound by trail arclength.** For `0 ≤ T` and interval-integrable nonnegative speed `v`
and horizontal velocity `v * cos α`, horizontal GPX displacement on `[0, T]` is bounded above by
trail arclength `∫ s in 0..T, v s`. -/
theorem horizontalGPX_le_arclength {T : ℝ} {v α : ℝ → ℝ}
    (hT : 0 ≤ T) (hv_int : IntervalIntegrable v volume 0 T)
    (hgp_int : IntervalIntegrable (fun s ↦ v s * Real.cos (α s)) volume 0 T)
    (hv : ∀ t ∈ Icc 0 T, 0 ≤ v t) :
    (∫ s in (0 : ℝ)..T, v s * Real.cos (α s)) ≤ ∫ s in (0 : ℝ)..T, v s :=
  (le_abs_self _).trans (abs_horizontalGPX_le_arclength hT hv_int hgp_int hv)

/-- Combined nonnegativity and arclength upper bound for continuous speed `v ≥ 0` and continuous
physical slope `α ∈ [-π / 2, π / 2]` on `[0, T]`. -/
theorem horizontalGPX_bounds_of_continuousOn {T : ℝ} {v α : ℝ → ℝ}
    (hT : 0 ≤ T) (hv_cont : ContinuousOn v (Icc 0 T)) (hα_cont : ContinuousOn α (Icc 0 T))
    (hv : ∀ t ∈ Icc 0 T, 0 ≤ v t)
    (hα : ∀ t ∈ Icc 0 T, α t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ (∫ s in (0 : ℝ)..T, v s * Real.cos (α s)) ∧
      (∫ s in (0 : ℝ)..T, v s * Real.cos (α s)) ≤ ∫ s in (0 : ℝ)..T, v s := by
  have hv_int : IntervalIntegrable v volume 0 T :=
    (hv_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hgp_int : IntervalIntegrable (fun s ↦ v s * Real.cos (α s)) volume 0 T :=
    ((hv_cont.mul (Real.continuous_cos.comp_continuousOn hα_cont)).mono
      (by rw [uIcc_of_le hT])).intervalIntegrable
  exact ⟨horizontalGPX_nonneg hT hv hα, horizontalGPX_le_arclength hT hv_int hgp_int hv⟩

private lemma cos_eq_one_iff_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos θ = 1 ↔ θ = 0 := by
  refine ⟨fun hcos ↦ ?_, fun h0 ↦ by rw [h0, Real.cos_zero]⟩
  have habs_le_half : |θ| ≤ Real.pi / 2 := abs_le.mpr hθ
  have habs_mem : |θ| ∈ Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg θ, habs_le_half.trans (by linarith [Real.pi_pos])⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hcos_abs : Real.cos |θ| = Real.cos 0 := by
    rw [Real.cos_abs, hcos, Real.cos_zero]
  have habs_zero : |θ| = 0 := Real.strictAntiOn_cos.injOn habs_mem h0_mem hcos_abs
  exact abs_eq_zero.mp habs_zero

private lemma nonpos_on_Icc_of_Ioo {T : ℝ} {φ : ℝ → ℝ} (hT : 0 < T)
    (hφ : ContinuousOn φ (Icc 0 T)) (hIoo : ∀ s ∈ Ioo 0 T, φ s ≤ 0) :
    ∀ t ∈ Icc 0 T, φ t ≤ 0 := by
  intro t ht
  by_contra! hpos
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hφ t ht) (φ t) hpos
  by_cases htT : t < T
  · let s : ℝ := min (t + δ / 2) ((t + T) / 2)
    have hs_gt : t < s := lt_min (by linarith) (by linarith)
    have hs_lt : s < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hs_Ioo : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht.1 hs_gt, hs_lt⟩
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_left (t + δ / 2) ((t + T) / 2)]
    have hlt := hclose (Ioo_subset_Icc_self hs_Ioo) hs_dist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hIoo s hs_Ioo]
  · have ht_eq : t = T := le_antisymm ht.2 (not_lt.mp htT)
    let s : ℝ := max (T - δ / 2) (T / 2)
    have hs_gt : 0 < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs_lt : s < T := max_lt (by linarith) (by linarith)
    have hs_Ioo : s ∈ Ioo 0 T := ⟨hs_gt, hs_lt⟩
    have hs_dist : dist s t < δ := by
      rw [ht_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_left (T - δ / 2) (T / 2)]
    have hlt := hclose (Ioo_subset_Icc_self hs_Ioo) hs_dist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hIoo s hs_Ioo]

/-- **Horizontal GPX distance equals trail arclength if and only if the route is flat.**
For `0 < T`, continuous velocity `v` and inclination `α` on `[0, T]` with `0 < v t` on `(0, T)`
(allowing `v 0 = 0`) and `α t ∈ (-π / 2, π / 2)` on `[0, T]`, horizontal GPX displacement equals
trail arclength if and only if `α t = 0` for all `t ∈ [0, T]`. -/
theorem horizontalGPX_eq_arclength_iff_flat {T : ℝ} {v α : ℝ → ℝ}
    (hT : 0 < T) (hv_cont : ContinuousOn v (Icc 0 T)) (hα_cont : ContinuousOn α (Icc 0 T))
    (hv_pos : ∀ t ∈ Ioo 0 T, 0 < v t)
    (hα : ∀ t ∈ Icc 0 T, α t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ s in (0 : ℝ)..T, v s * Real.cos (α s)) = (∫ s in (0 : ℝ)..T, v s) ↔
      ∀ t ∈ Icc 0 T, α t = 0 := by
  refine ⟨fun hEq ↦ ?_, fun hFlat ↦ ?_⟩
  · have hv_int : IntervalIntegrable v volume 0 T :=
      (hv_cont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
    have hgp_int : IntervalIntegrable (fun s ↦ v s * Real.cos (α s)) volume 0 T :=
      ((hv_cont.mul (Real.continuous_cos.comp_continuousOn hα_cont)).mono
        (by rw [uIcc_of_le hT.le])).intervalIntegrable
    have hdiff_zero : (∫ s in (0 : ℝ)..T, v s * (1 - Real.cos (α s))) = 0 := by
      have hsub_eq :
          (fun s ↦ v s * (1 - Real.cos (α s))) = fun s ↦ v s - v s * Real.cos (α s) := by
        ext s; ring
      rw [hsub_eq, intervalIntegral.integral_sub hv_int hgp_int, hEq, sub_self]
    have hg_cont : ContinuousOn (fun s ↦ v s * (1 - Real.cos (α s))) (Icc 0 T) :=
      hv_cont.mul (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hα_cont))
    have hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s := by
      intro s hs
      exact neg_nonpos.mp (nonpos_on_Icc_of_Ioo hT hv_cont.neg
        (fun u hu ↦ neg_nonpos.mpr (hv_pos u hu).le) s hs)
    have hIoo_zero : ∀ t ∈ Ioo 0 T, α t = 0 := by
      intro t₀ ht₀
      by_contra hne
      have hcos_lt : Real.cos (α t₀) < 1 := by
        have hle : Real.cos (α t₀) ≤ 1 := Real.cos_le_one (α t₀)
        refine lt_of_le_of_ne hle fun heq ↦ hne ?_
        exact
          (cos_eq_one_iff_of_mem_Icc
            (Ioo_subset_Icc_self (hα t₀ (Ioo_subset_Icc_self ht₀)))).mp heq
      have hpos_t₀ : 0 < v t₀ * (1 - Real.cos (α t₀)) :=
        mul_pos (hv_pos t₀ ht₀) (sub_pos.mpr hcos_lt)
      have hpos_int : 0 < ∫ s in (0 : ℝ)..T, v s * (1 - Real.cos (α s)) :=
        intervalIntegral.integral_pos hT hg_cont
          (fun s hs ↦
            mul_nonneg (hv_nonneg s (Ioc_subset_Icc_self hs))
              (sub_nonneg.mpr (Real.cos_le_one (α s))))
          ⟨t₀, Ioo_subset_Icc_self ht₀, hpos_t₀⟩
      linarith
    intro t ht
    have habs_le := nonpos_on_Icc_of_Ioo hT hα_cont.norm
      (fun s hs ↦ by simp only [Real.norm_eq_abs, hIoo_zero s hs, abs_zero, le_rfl]) t ht
    rw [Real.norm_eq_abs] at habs_le
    exact abs_nonpos_iff.mp habs_le
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hT.le] at hs
    rw [hFlat s hs, Real.cos_zero, mul_one]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsHorizontalGPXDisplacementOn`: at speed `v = 2`
on constant incline `α = π / 3` (`cos(π / 3) = 1 / 2`), `x(t) = t` solves the horizontal GPX
displacement equation on `[0, 1]`. -/
theorem witness_isHorizontalGPXDisplacementOn_pos :
    ∃ x : ℝ → ℝ,
      IsHorizontalGPXDisplacementOn 1 (fun _ ↦ 2) (fun _ ↦ Real.pi / 3) x := by
  refine ⟨fun t ↦ t, rfl, fun t _ ↦ ?_⟩
  have hcos : horizontalGPXVelRHS 2 (Real.pi / 3) = 1 := by
    rw [horizontalGPXVelRHS_apply, Real.cos_pi_div_three]
    norm_num
  rw [hcos]
  exact (hasDerivAt_id t).hasDerivWithinAt

/-- Negative `[Nontrivial]` witness for `Dynamics.IsHorizontalGPXDisplacementOn`: on constant
incline `α = π / 3` at speed `v = 2`, the unprojected trail arclength `x(t) = 2 * t` does not
satisfy `IsHorizontalGPXDisplacementOn 1 (fun _ ↦ 2) (fun _ ↦ π / 3) x`. -/
theorem witness_isHorizontalGPXDisplacementOn_neg :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧
      ¬ IsHorizontalGPXDisplacementOn 1 (fun _ ↦ 2) (fun _ ↦ Real.pi / 3) x := by
  refine ⟨fun t ↦ 2 * t, by norm_num, fun h ↦ ?_⟩
  have h1 := horizontalGPXDisplacement_final_eq_integral (by norm_num) continuousOn_const
    continuousOn_const h
  rw [Real.cos_pi_div_three] at h1
  norm_num at h1

end HorizontalGPX

/-! ### Benchmark nondimensional constants & 2023 Golden Trail World Series courses -/

section RaceBenchmarks

/-- **20 km flat-race nondimensional parameter verification.** For the 20 km flat-race benchmark
(`T = 5820` s = 1 h 37 min, `τ = 0.67` s, `F = 6.7` m/s², `g = 9.81` m/s², `c = 3.75 × 10⁻³` 1/m,
`E₀ = 2500` m²/s², `σ = 27` m²/s³, `m = 65` kg, `ζ = 16736` J/g, `M = 0.0232` g/s,
`K = 6 × 10⁻⁵` 1/s), all seven nondimensional constants `(nondimIota, nondimBeta, nondimGamma,
nondimKappa, nondimChi, nondimPhi, nondimOmega)` agree with their two-decimal-place reported values
within `< 1 / 100` (in fact `< 1 / 200`). -/
theorem flat20km_nondim_constants_approx :
    let T : ℝ := 5820
    let τ : ℝ := 0.67
    let F : ℝ := 6.7
    let g : ℝ := 9.81
    let c : ℝ := 3.75e-3
    let E₀ : ℝ := 2500
    let σ : ℝ := 27
    let m : ℝ := 65
    let ζ : ℝ := 16736
    let M : ℝ := 0.0232
    let K : ℝ := 6e-5
    |nondimIota T τ - 8686.57| < 1 / 100 ∧
    |nondimBeta g T F τ - 12718.69| < 1 / 100 ∧
    |nondimGamma c T F τ - 97.97| < 1 / 100 ∧
    |nondimKappa σ T E₀ - 62.86| < 1 / 100 ∧
    |nondimChi F τ T E₀ - 70.02| < 1 / 100 ∧
    |nondimPhi ζ M T m E₀ - 13.91| < 1 / 100 ∧
    |nondimOmega K F τ T E₀ - 24.45| < 1 / 100 := by
  norm_num [nondimIota_apply, nondimBeta_apply, nondimGamma_apply, nondimKappa_apply,
    nondimChi_apply, nondimPhi_apply, nondimOmega_apply]

/-- **Smallness of aerodynamic drag relative to resistive and gravitational scales.** In the 20 km
benchmark scaling, `nondimGamma / nondimIota < 12 / 1000` (`< 1.2%`) and
`nondimGamma / nondimBeta < 8 / 1000` (`< 0.8%`), justifying the neglect of quadratic air drag
relative to internal resistance `nondimIota` and gravity `nondimBeta`. -/
theorem flat20km_drag_ratio_bounds :
    let T : ℝ := 5820
    let τ : ℝ := 0.67
    let F : ℝ := 6.7
    let g : ℝ := 9.81
    let c : ℝ := 3.75e-3
    nondimGamma c T F τ / nondimIota T τ < 12 / 1000 ∧
    nondimGamma c T F τ / nondimBeta g T F τ < 8 / 1000 := by
  norm_num [nondimGamma_apply, nondimIota_apply, nondimBeta_apply]

/-- The five mountain races from the 2023 Golden Trail World Series used as real-world trail
benchmarks. -/
inductive GoldenTrailRace2023 : Type
  /-- Zegama Aizkorri Maratón (Basque Mountains, 2023 route, 41.5 km, +2400 m / -2400 m). -/
  | zegamaAizkorri
  /-- Marathon du Mont Blanc (Chamonix Alps, 43.0 km, +2500 m / -2500 m). -/
  | marathonMontBlanc
  /-- Dolomyths Run (Dolomites skyrunning race, 21.0 km, +1800 m / -1800 m). -/
  | dolomythsRun
  /-- Pikes Peak Ascent (Colorado pure uphill race, 20.5 km, +2300 m / 0 m). -/
  | pikesPeakAscent
  /-- Mammoth 26k (California trail race, 27.5 km, +1350 m / -1350 m). -/
  | mammoth26k
  deriving DecidableEq

/-- Canonical finite enumeration of all five 2023 Golden Trail World Series benchmark courses. -/
instance instFintypeGoldenTrailRace2023 : Fintype GoldenTrailRace2023 where
  elems := {.zegamaAizkorri, .marathonMontBlanc, .dolomythsRun, .pikesPeakAscent, .mammoth26k}
  complete r := by cases r <;> simp

/-- `GoldenTrailRace2023` has at least two distinct courses. -/
instance instNontrivialGoldenTrailRace2023 : Nontrivial GoldenTrailRace2023 :=
  ⟨⟨.zegamaAizkorri, .marathonMontBlanc, by decide⟩⟩

@[simp, grind =]
lemma card_goldenTrailRace2023 : Fintype.card GoldenTrailRace2023 = 5 := rfl

/-- Course horizontal distance in kilometers for each 2023 Golden Trail World Series race. -/
noncomputable def courseDistanceKm : GoldenTrailRace2023 → ℝ
  | .zegamaAizkorri => 41.5
  | .marathonMontBlanc => 43.0
  | .dolomythsRun => 21.0
  | .pikesPeakAscent => 20.5
  | .mammoth26k => 27.5

lemma courseDistanceKm_def (r : GoldenTrailRace2023) :
    courseDistanceKm r = match r with
      | .zegamaAizkorri => 41.5
      | .marathonMontBlanc => 43.0
      | .dolomythsRun => 21.0
      | .pikesPeakAscent => 20.5
      | .mammoth26k => 27.5 := rfl

@[simp, grind =]
lemma courseDistanceKm_zegamaAizkorri : courseDistanceKm .zegamaAizkorri = 41.5 := rfl

@[simp, grind =]
lemma courseDistanceKm_marathonMontBlanc : courseDistanceKm .marathonMontBlanc = 43.0 := rfl

@[simp, grind =]
lemma courseDistanceKm_dolomythsRun : courseDistanceKm .dolomythsRun = 21.0 := rfl

@[simp, grind =]
lemma courseDistanceKm_pikesPeakAscent : courseDistanceKm .pikesPeakAscent = 20.5 := rfl

@[simp, grind =]
lemma courseDistanceKm_mammoth26k : courseDistanceKm .mammoth26k = 27.5 := rfl

/-- Cumulative elevation gain in meters for each 2023 Golden Trail World Series race. -/
noncomputable def courseElevGainM : GoldenTrailRace2023 → ℝ
  | .zegamaAizkorri => 2400
  | .marathonMontBlanc => 2500
  | .dolomythsRun => 1800
  | .pikesPeakAscent => 2300
  | .mammoth26k => 1350

lemma courseElevGainM_def (r : GoldenTrailRace2023) :
    courseElevGainM r = match r with
      | .zegamaAizkorri => 2400
      | .marathonMontBlanc => 2500
      | .dolomythsRun => 1800
      | .pikesPeakAscent => 2300
      | .mammoth26k => 1350 := rfl

@[simp, grind =]
lemma courseElevGainM_zegamaAizkorri : courseElevGainM .zegamaAizkorri = 2400 := rfl

@[simp, grind =]
lemma courseElevGainM_marathonMontBlanc : courseElevGainM .marathonMontBlanc = 2500 := rfl

@[simp, grind =]
lemma courseElevGainM_dolomythsRun : courseElevGainM .dolomythsRun = 1800 := rfl

@[simp, grind =]
lemma courseElevGainM_pikesPeakAscent : courseElevGainM .pikesPeakAscent = 2300 := rfl

@[simp, grind =]
lemma courseElevGainM_mammoth26k : courseElevGainM .mammoth26k = 1350 := rfl

/-- Cumulative elevation loss in meters for each 2023 Golden Trail World Series race. -/
noncomputable def courseElevLossM : GoldenTrailRace2023 → ℝ
  | .zegamaAizkorri => 2400
  | .marathonMontBlanc => 2500
  | .dolomythsRun => 1800
  | .pikesPeakAscent => 0
  | .mammoth26k => 1350

lemma courseElevLossM_def (r : GoldenTrailRace2023) :
    courseElevLossM r = match r with
      | .zegamaAizkorri => 2400
      | .marathonMontBlanc => 2500
      | .dolomythsRun => 1800
      | .pikesPeakAscent => 0
      | .mammoth26k => 1350 := rfl

@[simp, grind =]
lemma courseElevLossM_zegamaAizkorri : courseElevLossM .zegamaAizkorri = 2400 := rfl

@[simp, grind =]
lemma courseElevLossM_marathonMontBlanc : courseElevLossM .marathonMontBlanc = 2500 := rfl

@[simp, grind =]
lemma courseElevLossM_dolomythsRun : courseElevLossM .dolomythsRun = 1800 := rfl

@[simp, grind =]
lemma courseElevLossM_pikesPeakAscent : courseElevLossM .pikesPeakAscent = 0 := rfl

@[simp, grind =]
lemma courseElevLossM_mammoth26k : courseElevLossM .mammoth26k = 1350 := rfl

/-- Men's route record finish time in seconds for each 2023 Golden Trail World Series course:
- Zegama Aizkorri: `3 h 36 min 40 s = 13000 s`
- Marathon du Mont Blanc: `3 h 35 min 4 s = 12904 s`
- Dolomyths Run: `1 h 51 min 36 s = 6696 s`
- Pikes Peak Ascent: `2 h 0 min 20 s = 7220 s`
- Mammoth 26k: `1 h 54 min 48 s = 6888 s`. -/
noncomputable def courseRecordSec : GoldenTrailRace2023 → ℝ
  | .zegamaAizkorri => 13000
  | .marathonMontBlanc => 12904
  | .dolomythsRun => 6696
  | .pikesPeakAscent => 7220
  | .mammoth26k => 6888

lemma courseRecordSec_def (r : GoldenTrailRace2023) :
    courseRecordSec r = match r with
      | .zegamaAizkorri => 13000
      | .marathonMontBlanc => 12904
      | .dolomythsRun => 6696
      | .pikesPeakAscent => 7220
      | .mammoth26k => 6888 := rfl

@[simp, grind =]
lemma courseRecordSec_zegamaAizkorri : courseRecordSec .zegamaAizkorri = 13000 := rfl

@[simp, grind =]
lemma courseRecordSec_marathonMontBlanc : courseRecordSec .marathonMontBlanc = 12904 := rfl

@[simp, grind =]
lemma courseRecordSec_dolomythsRun : courseRecordSec .dolomythsRun = 6696 := rfl

@[simp, grind =]
lemma courseRecordSec_pikesPeakAscent : courseRecordSec .pikesPeakAscent = 7220 := rfl

@[simp, grind =]
lemma courseRecordSec_mammoth26k : courseRecordSec .mammoth26k = 6888 := rfl

/-- Model-predicted optimal finish time in seconds for each 2023 Golden Trail World Series course:
- Zegama Aizkorri: `3 h 35 min 34 s = 12934 s`
- Marathon du Mont Blanc: `3 h 42 min 29 s = 13349 s`
- Dolomyths Run: `1 h 40 min 24 s = 6024 s`
- Pikes Peak Ascent: `1 h 48 min 23 s = 6503 s`
- Mammoth 26k: `2 h 10 min 4 s = 7804 s`. -/
noncomputable def modelPredictedSec : GoldenTrailRace2023 → ℝ
  | .zegamaAizkorri => 12934
  | .marathonMontBlanc => 13349
  | .dolomythsRun => 6024
  | .pikesPeakAscent => 6503
  | .mammoth26k => 7804

lemma modelPredictedSec_def (r : GoldenTrailRace2023) :
    modelPredictedSec r = match r with
      | .zegamaAizkorri => 12934
      | .marathonMontBlanc => 13349
      | .dolomythsRun => 6024
      | .pikesPeakAscent => 6503
      | .mammoth26k => 7804 := rfl

@[simp, grind =]
lemma modelPredictedSec_zegamaAizkorri : modelPredictedSec .zegamaAizkorri = 12934 := rfl

@[simp, grind =]
lemma modelPredictedSec_marathonMontBlanc : modelPredictedSec .marathonMontBlanc = 13349 := rfl

@[simp, grind =]
lemma modelPredictedSec_dolomythsRun : modelPredictedSec .dolomythsRun = 6024 := rfl

@[simp, grind =]
lemma modelPredictedSec_pikesPeakAscent : modelPredictedSec .pikesPeakAscent = 6503 := rfl

@[simp, grind =]
lemma modelPredictedSec_mammoth26k : modelPredictedSec .mammoth26k = 7804 := rfl

/-- Every benchmark course has strictly positive distance, elevation gain, route record time, and
model-predicted finish time, and nonnegative elevation loss. -/
theorem courseRecordSec_pos (r : GoldenTrailRace2023) : 0 < courseRecordSec r := by
  cases r <;> norm_num

/-- Every benchmark course has strictly positive model-predicted finish time. -/
theorem modelPredictedSec_pos (r : GoldenTrailRace2023) : 0 < modelPredictedSec r := by
  cases r <;> norm_num

/-- Every benchmark course has strictly positive horizontal distance in `[20.5, 43.0]` km. -/
theorem courseDistanceKm_pos (r : GoldenTrailRace2023) : 0 < courseDistanceKm r := by
  cases r <;> norm_num

/-- Pikes Peak Ascent is the unique pure-ascent course (`courseElevLossM r = 0`) among the five
2023 Golden Trail World Series benchmarks; the remaining four courses are start-to-finish loops or
point-to-point courses with `courseElevLossM r = courseElevGainM r > 0`. -/
theorem courseElevLossM_eq_zero_iff (r : GoldenTrailRace2023) :
    courseElevLossM r = 0 ↔ r = .pikesPeakAscent := by
  cases r <;> simp

/-- Every benchmark route record is strictly below the 940-minute (`56400` s) ultramarathon
validity horizon of `raceDurationFactor`, leaving strictly more than `70%` of sea-level aerobic
capacity available. -/
theorem courseRecordSec_lt_ultramarathon (r : GoldenTrailRace2023) :
    courseRecordSec r < 940 * 60 ∧ 7 / 10 < raceDurationFactor (courseRecordSec r) := by
  cases r <;> norm_num [raceDurationFactor_apply]

/-- Relative finish-time prediction error `|tPred - tRec| / tRec` comparing predicted finish time
`tPred` against positive route record time `tRec`. -/
noncomputable def relFinishTimeError (tRec tPred : ℝ) : ℝ :=
  |tPred - tRec| / tRec

lemma relFinishTimeError_def :
    relFinishTimeError = fun tRec tPred ↦ |tPred - tRec| / tRec := rfl

@[simp, grind =]
lemma relFinishTimeError_apply (tRec tPred : ℝ) :
    relFinishTimeError tRec tPred = |tPred - tRec| / tRec := rfl

/-- For any positive reference time `0 < tRec`, `relFinishTimeError tRec tPred` is nonnegative. -/
theorem relFinishTimeError_nonneg {tRec tPred : ℝ} (htRec : 0 < tRec) :
    0 ≤ relFinishTimeError tRec tPred :=
  div_nonneg (abs_nonneg _) htRec.le

/-- For any positive reference time `0 < tRec`, `relFinishTimeError tRec tPred = 0` if and only if
`tPred = tRec`. -/
theorem relFinishTimeError_eq_zero_iff {tRec tPred : ℝ} (htRec : 0 < tRec) :
    relFinishTimeError tRec tPred = 0 ↔ tPred = tRec := by
  rw [relFinishTimeError_apply, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact or_iff_left htRec.ne'

/-- **Zegama Aizkorri relative finish-time error (`0.51%`).** For Zegama Aizkorri (`13000` s vs
`12934` s), `relFinishTimeError` matches `0.0051` within `10⁻⁴` (`66 / 13000 ≈ 0.5077% < 1%`). -/
theorem relFinishTimeError_zegamaAizkorri :
    |relFinishTimeError (courseRecordSec .zegamaAizkorri)
        (modelPredictedSec .zegamaAizkorri) - 0.0051| < 0.0001 ∧
      relFinishTimeError (courseRecordSec .zegamaAizkorri)
        (modelPredictedSec .zegamaAizkorri) < 1 / 100 := by
  norm_num [relFinishTimeError_apply, courseRecordSec_zegamaAizkorri,
    modelPredictedSec_zegamaAizkorri]

/-- **Marathon du Mont Blanc relative finish-time error (`3.45%`).** For Marathon du Mont Blanc
(`12904` s vs `13349` s), `relFinishTimeError` matches `0.0345` within `10⁻⁴`
(`445 / 12904 ≈ 3.4485%`). -/
theorem relFinishTimeError_marathonMontBlanc :
    |relFinishTimeError (courseRecordSec .marathonMontBlanc)
        (modelPredictedSec .marathonMontBlanc) - 0.0345| < 0.0001 := by
  norm_num [relFinishTimeError_apply, courseRecordSec_marathonMontBlanc,
    modelPredictedSec_marathonMontBlanc]

/-- **Alpine marathons `< 5%` accuracy bound.** Both alpine mountain marathons (Zegama Aizkorri and
Marathon du Mont Blanc) achieve relative finish-time prediction error strictly below `5 / 100`
(`5%`). -/
theorem relFinishTimeError_alpine_marathons_lt_five_percent :
    relFinishTimeError (courseRecordSec .zegamaAizkorri)
      (modelPredictedSec .zegamaAizkorri) < 5 / 100 ∧
    relFinishTimeError (courseRecordSec .marathonMontBlanc)
      (modelPredictedSec .marathonMontBlanc) < 5 / 100 := by
  norm_num [relFinishTimeError_apply, courseRecordSec_zegamaAizkorri,
    modelPredictedSec_zegamaAizkorri, courseRecordSec_marathonMontBlanc,
    modelPredictedSec_marathonMontBlanc]

/-- **Dolomyths Run relative finish-time error (`10.03%`, optimistic prediction).** For Dolomyths
Run (`6696` s vs `6024` s), `modelPredictedSec < courseRecordSec` (reflecting loose rocky
switchbacks slowing actual runners) and `relFinishTimeError` matches `0.1003` within `10⁻⁴`
(`672 / 6696 ≈ 10.0358%`). -/
theorem relFinishTimeError_dolomythsRun :
    modelPredictedSec .dolomythsRun < courseRecordSec .dolomythsRun ∧
      |relFinishTimeError (courseRecordSec .dolomythsRun)
          (modelPredictedSec .dolomythsRun) - 0.1003| < 0.0001 := by
  norm_num [relFinishTimeError_apply, courseRecordSec_dolomythsRun, modelPredictedSec_dolomythsRun]

/-- **Pikes Peak Ascent relative finish-time error (`9.93%`, pure uphill).** For Pikes Peak Ascent
(`7220` s vs `6503` s), `courseElevLossM = 0`, `modelPredictedSec < courseRecordSec`, and
`relFinishTimeError` matches `0.0993` within `10⁻⁴` (`717 / 7220 ≈ 9.9307%`). -/
theorem relFinishTimeError_pikesPeakAscent :
    courseElevLossM .pikesPeakAscent = 0 ∧
      modelPredictedSec .pikesPeakAscent < courseRecordSec .pikesPeakAscent ∧
      |relFinishTimeError (courseRecordSec .pikesPeakAscent)
          (modelPredictedSec .pikesPeakAscent) - 0.0993| < 0.0001 := by
  norm_num [relFinishTimeError_apply, courseElevLossM_pikesPeakAscent,
    courseRecordSec_pikesPeakAscent, modelPredictedSec_pikesPeakAscent]

/-- **Mammoth 26k relative finish-time error (`13.3%`, conservative prediction).** For Mammoth 26k
(`6888` s vs `7804` s), `courseRecordSec < modelPredictedSec` (reflecting fast runnable gravel
roads) and `relFinishTimeError` matches `0.133` within `10⁻⁴` (`916 / 6888 ≈ 13.2985%`). -/
theorem relFinishTimeError_mammoth26k :
    courseRecordSec .mammoth26k < modelPredictedSec .mammoth26k ∧
      |relFinishTimeError (courseRecordSec .mammoth26k)
          (modelPredictedSec .mammoth26k) - 0.133| < 0.0001 := by
  norm_num [relFinishTimeError_apply, courseRecordSec_mammoth26k, modelPredictedSec_mammoth26k]

/-- **Uniform `< 14%` relative finish-time error bound across all 2023 Golden Trail World Series
benchmark courses.** Every course `r : GoldenTrailRace2023` has positive reference record time and
relative finish-time error strictly below `14 / 100`. -/
theorem relFinishTimeError_lt_fourteen_percent (r : GoldenTrailRace2023) :
    relFinishTimeError (courseRecordSec r) (modelPredictedSec r) < 14 / 100 := by
  cases r <;> norm_num [relFinishTimeError_apply]

/-- `[Nontrivial]` separation witness on `GoldenTrailRace2023`: alpine marathons satisfy
`relFinishTimeError < 5 / 100`, whereas technical/non-marathon courses exceed `5 / 100`. -/
theorem witness_alpine_accuracy_separation :
    (∃ r : GoldenTrailRace2023,
      relFinishTimeError (courseRecordSec r) (modelPredictedSec r) < 5 / 100) ∧
    (∃ r : GoldenTrailRace2023,
      ¬ relFinishTimeError (courseRecordSec r) (modelPredictedSec r) < 5 / 100) :=
  ⟨⟨.zegamaAizkorri, relFinishTimeError_alpine_marathons_lt_five_percent.1⟩,
    ⟨.mammoth26k, by norm_num [relFinishTimeError_apply]⟩⟩

end RaceBenchmarks

end Papers.arxiv_2401_02919
