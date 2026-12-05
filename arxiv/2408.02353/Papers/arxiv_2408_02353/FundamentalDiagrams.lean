module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandan Maiti, Bhargava Rama Chilukuri, "An
   areal continuum model for mixed traffic", arXiv:2408.02353, https://arxiv.org/abs/2408.02353v1,
   DOI: https://doi.org/10.1016/j.physa.2026.131465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Areal Fundamental Diagrams for Stream and Multi-Class Mixed Traffic

Steady-state speed–density and flow–density fundamental diagrams in areal variables, oblique
cumulative curves, multi-class closures, and three-city calibrations from Nandan Maiti and
Bhargava Rama Chilukuri, *An areal continuum model for mixed traffic* (`arXiv:2408.02353v1`).

## Main declarations

* Oblique cumulative curves: `avgCumulativeRate`, `obliqueCumulativeCurve`,
  `obliqueCumulativeCurve_avgCumulativeRate_eq`, `hasDerivAt_obliqueCumulativeCurve`,
  `affine_on_iff_obliqueCumulativeCurve_affine_on`.
* Stream models: `greenshieldsSpeed`, `greenshieldsFlow`, `strictConcaveOn_greenshieldsFlow`,
  `greenshieldsFlow_le_capacity`, `greenshieldsFlow_eq_capacity_iff`, `greenbergSpeed`,
  `greenbergFlow`, `hasDerivAt_greenbergFlow`, `greenbergFlow_le_capacity`,
  `greenbergFlow_eq_capacity_iff`, `underwoodSpeed`, `underwoodFlow`, `underwoodSpeed_pos`,
  `hasDerivAt_underwoodFlow`, `underwoodFlow_le_capacity`, `underwoodFlow_eq_capacity_iff`,
  `delCastilloSpeed`, `delCastilloFlow`, `tendsto_delCastilloSpeed_nhdsGT_zero`,
  `hasDerivAt_delCastilloFlow_kJam`, `daganzoSpeed`, `daganzoFlow`,
  `continuousOn_daganzoFlow_Ici_iff`, `daganzoFlow_eq_min`, `concaveOn_daganzoFlow_Ici`,
  `smuldersWaveSpeedParam`, `smuldersSpeed`, `smuldersFlow`, `smuldersCapacityDensity`,
  `smuldersCapacity`, `continuousOn_smuldersFlow_Ici_iff`, `continuousOn_smuldersSpeed_Ioi_iff`,
  `strictAntiOn_smuldersSpeed_Icc`, `concaveOn_smuldersFlow_Icc_iff`,
  `strictMonoOn_smuldersFlow_Icc`, `strictAntiOn_smuldersFlow_Icc`,
  `smuldersFlow_le_smuldersCapacity`, `smuldersFlow_eq_smuldersCapacity_iff`.
* Multi-class & empirical models: `totalArealDensity`, `multiClassFlow`, `multiClassStreamFlow`,
  `multiClassStreamSpeed`, `smuldersClassWaveSpeed`, `smuldersClassSpeed`,
  `strictMonoOn_smuldersWaveSpeedParam`, `StudyLocation`, `VehicleClass`, `empiricalJamDensity`,
  `table3VMax`, `table3VCrit`, `table3KCrit`, `table3PrintedWaveSpeed`, `table3ExactWaveSpeed`,
  `concaveOn_table3ExactStreamFlow`, `table4VMax`, `table4VCrit`, `table4KCrit`,
  `table4PrintedWaveSpeed`, `table4ExactWaveSpeed`, `table4KCrit_strict_order`,
  `table4ExactWaveSpeed_strict_order`, `table4ExactWaveSpeed_chennai_car`,
  `table4PrintedWaveSpeed_chennai_car`.

## Source correspondence

* Staged source: `arXiv:2408.02353v1` (`cas-refs.tex`, lines 322–502 and 799–886).
* Section 3.1, Table `\label{tab:dimen}` — `StudyLocation`, `VehicleClass`.
* Section 3.2, Table `\label{tab:speed_density_models}`, `\eqref{eq:str_wave}`, Table
  `\label{tab:model_com_stream}` — oblique curves, all six FDs, and `table3*` calibrations.
* Section 3.3, `\eqref{eq:mc_exp}`, `\eqref{eq:str_fd_smulder1}`, `\eqref{eq:str_wave1}`, Table
  `\label{tab:model_com_smulders}`, Appendix Tables `\label{tab:model_com_tw}`,
  `\label{tab:model_com_hvs}` — multi-class FDs and `table4*`.

## Formalization Notes

* Formalization note on Table `\label{tab:model_com_smulders}` and Appendix Table
  `\label{tab:model_com_car}` (`arXiv:2408.02353v1`): for Chennai cars (`v_{cr} = 25`,
  `k_{a,cr} = 200`, `k_{a,jam} = 1000`), `\eqref{eq:str_wave1}` gives `6.25`
  (`table4ExactWaveSpeed_chennai_car`) whereas the table prints `5.25`
  (`table4PrintedWaveSpeed_chennai_car`), reversing cars and two-wheelers (`5.94`) in Chennai
  (`table4PrintedWaveSpeed_chennai_car_lt_twoWheeler`), while exact `\eqref{eq:str_wave1}` wave
  speeds satisfy `twoWheeler < car < heavyVehicle` in all three cities
  (`table4ExactWaveSpeed_strict_order`).
-/

public section
noncomputable section
open Filter Topology
namespace ArealContinuumTraffic

/-! ### Section 3.2: Oblique Cumulative Curves -/

/-- Average rate `(F tE - F tS) / (tE - tS)` of a cumulative curve `F` over `[tS, tE]`. -/
def avgCumulativeRate (F : ℝ → ℝ) (tS tE : ℝ) : ℝ := (F tE - F tS) / (tE - tS)
theorem avgCumulativeRate_def (F : ℝ → ℝ) (a b : ℝ) :
    avgCumulativeRate F a b = (F b - F a) / (b - a) := by rfl
/-- Oblique cumulative curve `F t - r0 * t` with background trend rate `r0`. -/
def obliqueCumulativeCurve (F : ℝ → ℝ) (r0 t : ℝ) : ℝ := F t - r0 * t
theorem obliqueCumulativeCurve_def (F : ℝ → ℝ) (r t : ℝ) :
    obliqueCumulativeCurve F r t = F t - r * t := by rfl
/-- With rate `avgCumulativeRate F tS tE` (`tS ≠ tE`), `obliqueCumulativeCurve` agrees at ends. -/
theorem obliqueCumulativeCurve_avgCumulativeRate_eq (F : ℝ → ℝ) {tS tE : ℝ} (hne : tS ≠ tE) :
    obliqueCumulativeCurve F (avgCumulativeRate F tS tE) tE =
      obliqueCumulativeCurve F (avgCumulativeRate F tS tE) tS := by
  have hmul := div_mul_cancel₀ (F tE - F tS) (sub_ne_zero.mpr hne.symm)
  rw [obliqueCumulativeCurve_def, obliqueCumulativeCurve_def, avgCumulativeRate_def]; linarith
/-- Differentiating `obliqueCumulativeCurve F r0` shifts the derivative `f'` of `F` by `-r0`. -/
theorem hasDerivAt_obliqueCumulativeCurve {F : ℝ → ℝ} {f' t : ℝ} (hF : HasDerivAt F f' t)
    (r0 : ℝ) : HasDerivAt (obliqueCumulativeCurve F r0) (f' - r0) t := by
  have hsub := hF.sub ((hasDerivAt_id t).const_mul r0); rw [mul_one] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [Pi.sub_apply, obliqueCumulativeCurve_def])
/-- `F` has slope `r` on `s` iff `obliqueCumulativeCurve F r0` has slope `r - r0` on `s`. -/
theorem affine_on_iff_obliqueCumulativeCurve_affine_on (F : ℝ → ℝ) (s : Set ℝ) (t0 r r0 : ℝ) :
    (∀ t ∈ s, F t - F t0 = r * (t - t0)) ↔ ∀ t ∈ s,
      obliqueCumulativeCurve F r0 t - obliqueCumulativeCurve F r0 t0 = (r - r0) * (t - t0) := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩ <;>
    · specialize h t ht; simp only [obliqueCumulativeCurve_def] at h ⊢; linarith
/-! ### Section 3.2: Greenshields (1935) Fundamental Diagram -/
/-- Greenshields linear speed–density relation `vMax * (1 - kA / kJam)`. -/
def greenshieldsSpeed (vMax kJam kA : ℝ) : ℝ := vMax * (1 - kA / kJam)
theorem greenshieldsSpeed_def (v kj k : ℝ) : greenshieldsSpeed v kj k = v * (1 - k / kj) := by rfl
/-- Greenshields parabolic flow–density relation `kA * greenshieldsSpeed vMax kJam kA`. -/
def greenshieldsFlow (vMax kJam kA : ℝ) : ℝ := kA * greenshieldsSpeed vMax kJam kA
theorem greenshieldsFlow_def (v kj k : ℝ) :
    greenshieldsFlow v kj k = k * greenshieldsSpeed v kj k := by rfl
section Greenshields
variable {vMax kJam kA : ℝ}
@[simp, grind =] theorem greenshieldsSpeed_zero (v kj : ℝ) :
    greenshieldsSpeed v kj 0 = v := by simp [greenshieldsSpeed_def]
@[simp, grind =] theorem greenshieldsFlow_zero (v kj : ℝ) :
    greenshieldsFlow v kj 0 = 0 := by simp [greenshieldsFlow_def]
/-- Greenshields speed vanishes at `kJam ≠ 0`. -/
theorem greenshieldsSpeed_kJam (hkJam : kJam ≠ 0) :
    greenshieldsSpeed vMax kJam kJam = 0 := by simp [greenshieldsSpeed_def, hkJam]
theorem greenshieldsSpeed_eq_zero_iff (hvMax : vMax ≠ 0) (hkJam : kJam ≠ 0) :
    greenshieldsSpeed vMax kJam kA = 0 ↔ kA = kJam := by
  rw [greenshieldsSpeed_def, mul_eq_zero, or_iff_right hvMax, sub_eq_zero, eq_comm,
    div_eq_one_iff_eq hkJam]
@[simp, grind =] theorem greenshieldsFlow_kJam (v kj : ℝ) : greenshieldsFlow v kj kj = 0 := by
  rcases eq_or_ne kj 0 with rfl | h; · simp
  rw [greenshieldsFlow_def, greenshieldsSpeed_kJam h, mul_zero]
/-- For `vMax ≠ 0` and `kJam ≠ 0`, `greenshieldsFlow` vanishes precisely at `0` and `kJam`. -/
theorem greenshieldsFlow_eq_zero_iff (hvMax : vMax ≠ 0) (hkJam : kJam ≠ 0) :
    greenshieldsFlow vMax kJam kA = 0 ↔ kA = 0 ∨ kA = kJam := by
  rw [greenshieldsFlow_def, mul_eq_zero, greenshieldsSpeed_eq_zero_iff hvMax hkJam]
/-- Symmetry of Greenshields flow about `kJam / 2` when `kJam ≠ 0`. -/
theorem greenshieldsFlow_symm (hkJam : kJam ≠ 0) :
    greenshieldsFlow vMax kJam (kJam - kA) = greenshieldsFlow vMax kJam kA := by
  rw [greenshieldsFlow_def, greenshieldsFlow_def, greenshieldsSpeed_def, greenshieldsSpeed_def]
  field_simp [hkJam]; ring
/-- Greenshields speed is strictly decreasing on `ℝ` for `0 < vMax` and `0 < kJam`. -/
theorem strictAnti_greenshieldsSpeed (hvMax : 0 < vMax) (hkJam : 0 < kJam) :
    StrictAnti (greenshieldsSpeed vMax kJam) := fun _ _ hxy ↦ by
  rw [greenshieldsSpeed_def, greenshieldsSpeed_def]
  exact mul_lt_mul_of_pos_left (by linarith [div_lt_div_of_pos_right hxy hkJam]) hvMax
/-- Greenshields flow is strictly concave on `Set.univ` for `0 < vMax` and `0 < kJam`. -/
theorem strictConcaveOn_greenshieldsFlow (hvMax : 0 < vMax) (hkJam : 0 < kJam) :
    StrictConcaveOn ℝ Set.univ (greenshieldsFlow vMax kJam) := by
  have hsec : ∀ {u v : ℝ}, u < v → (greenshieldsFlow vMax kJam v - greenshieldsFlow vMax kJam u) /
      (v - u) = vMax - vMax / kJam * (u + v) := fun {u v} huv ↦ by
    rw [greenshieldsFlow_def, greenshieldsFlow_def, greenshieldsSpeed_def, greenshieldsSpeed_def]
    field_simp [(sub_pos.mpr huv).ne', hkJam.ne']; ring
  refine strictConcaveOn_of_slope_strict_anti_adjacent convex_univ fun {_ _ _} _ _ hxy hyz ↦ ?_
  rw [hsec hyz, hsec hxy]; have hpos := div_pos hvMax hkJam; nlinarith
private lemma greenshieldsFlow_capacity_sub_eq (vMax : ℝ) (hkJam : kJam ≠ 0) (kA : ℝ) :
    vMax * kJam / 4 - greenshieldsFlow vMax kJam kA = vMax / kJam * (kA - kJam / 2) ^ 2 := by
  rw [greenshieldsFlow_def, greenshieldsSpeed_def]; field_simp [hkJam]; ring
@[simp, grind =] theorem greenshieldsFlow_half_kJam (v kj : ℝ) :
    greenshieldsFlow v kj (kj / 2) = v * kj / 4 := by
  rcases eq_or_ne kj 0 with rfl | h; · simp
  linarith [greenshieldsFlow_capacity_sub_eq v h (kj / 2)]
/-- Global capacity bound `greenshieldsFlow vMax kJam kA ≤ vMax * kJam / 4`. -/
theorem greenshieldsFlow_le_capacity (hvMax : 0 < vMax) (hkJam : 0 < kJam) (kA : ℝ) :
    greenshieldsFlow vMax kJam kA ≤ vMax * kJam / 4 := by
  have hsq := mul_nonneg (div_nonneg hvMax.le hkJam.le) (sq_nonneg (kA - kJam / 2))
  linarith [greenshieldsFlow_capacity_sub_eq vMax hkJam.ne' kA]
/-- Greenshields flow attains `vMax * kJam / 4` uniquely at `kJam / 2` (`0 < vMax`, `0 < kJam`). -/
theorem greenshieldsFlow_eq_capacity_iff (hvMax : 0 < vMax) (hkJam : 0 < kJam) (kA : ℝ) :
    greenshieldsFlow vMax kJam kA = vMax * kJam / 4 ↔ kA = kJam / 2 := by
  have h := greenshieldsFlow_capacity_sub_eq vMax hkJam.ne' kA; have hpos := div_pos hvMax hkJam
  refine ⟨fun heq ↦ ?_, fun hEq ↦ hEq ▸ greenshieldsFlow_half_kJam vMax kJam⟩
  linarith [sq_eq_zero_iff.mp (by nlinarith : (kA - kJam / 2) ^ 2 = 0)]
end Greenshields
/-! ### Section 3.2: Greenberg (1959) Fundamental Diagram -/
/-- Greenberg logarithmic speed–density relation `vCrit * Real.log (kJam / kA)`. -/
def greenbergSpeed (vCrit kJam kA : ℝ) : ℝ := vCrit * Real.log (kJam / kA)
theorem greenbergSpeed_def (vc kj k : ℝ) : greenbergSpeed vc kj k = vc * Real.log (kj / k) := by rfl
/-- Greenberg flow–density relation `kA * greenbergSpeed vCrit kJam kA`. -/
def greenbergFlow (vCrit kJam kA : ℝ) : ℝ := kA * greenbergSpeed vCrit kJam kA
theorem greenbergFlow_def (vc kj k : ℝ) :
    greenbergFlow vc kj k = k * greenbergSpeed vc kj k := by rfl
section Greenberg
variable {vCrit kJam kA : ℝ}
/-- Greenberg speed vanishes at `0 < kJam`. -/
theorem greenbergSpeed_kJam (hkJam : 0 < kJam) :
    greenbergSpeed vCrit kJam kJam = 0 := by simp [greenbergSpeed_def, hkJam.ne']
/-- Greenberg flow vanishes at `0 < kJam`. -/
theorem greenbergFlow_kJam (hkJam : 0 < kJam) :
    greenbergFlow vCrit kJam kJam = 0 := by rw [greenbergFlow_def, greenbergSpeed_kJam hkJam]; simp
/-- Greenberg speed is strictly decreasing on `Set.Ioi 0` when `0 < vCrit` and `0 < kJam`. -/
theorem strictAntiOn_greenbergSpeed (hvCrit : 0 < vCrit) (hkJam : 0 < kJam) :
    StrictAntiOn (greenbergSpeed vCrit kJam) (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  rw [greenbergSpeed_def, greenbergSpeed_def]; exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hkJam hy) (div_lt_div_of_pos_left hkJam hx hxy)) hvCrit
/-- Derivative `vCrit * (Real.log (kJam / kA) - 1)` of Greenberg flow (`0 < kJam`, `0 < kA`). -/
theorem hasDerivAt_greenbergFlow (vCrit : ℝ) (hkJam : 0 < kJam) (hkA : 0 < kA) :
    HasDerivAt (greenbergFlow vCrit kJam) (vCrit * (Real.log (kJam / kA) - 1)) kA := by
  have hcomb := (((hasDerivAt_id kA).mul_const (Real.log kJam)).sub
    ((hasDerivAt_id kA).mul (Real.hasDerivAt_log hkA.ne'))).const_mul vCrit
  have hderiv : vCrit * (1 * Real.log kJam - (1 * Real.log kA + id kA * kA⁻¹)) =
      vCrit * (Real.log (kJam / kA) - 1) := by
    dsimp only [id]; rw [Real.log_div hkJam.ne' hkA.ne', mul_inv_cancel₀ hkA.ne']; ring
  rw [hderiv] at hcomb; refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hkA] with x hx
  simp only [Pi.sub_apply, Pi.mul_apply, id, greenbergFlow_def, greenbergSpeed_def,
    Real.log_div hkJam.ne' hx.ne']; ring
/-- Greenberg speed equals `vCrit` at `kJam / Real.exp 1` (`0 < kJam`). -/
theorem greenbergSpeed_div_exp_one (hkJam : 0 < kJam) :
    greenbergSpeed vCrit kJam (kJam / Real.exp 1) = vCrit := by
  have hdiv : kJam / (kJam / Real.exp 1) = Real.exp 1 := by
    field_simp [hkJam.ne', (Real.exp_pos 1).ne']
  rw [greenbergSpeed_def, hdiv, Real.log_exp, mul_one]
/-- Greenberg flow equals `vCrit * kJam / Real.exp 1` at `kJam / Real.exp 1` (`0 < kJam`). -/
theorem greenbergFlow_div_exp_one (hkJam : 0 < kJam) :
    greenbergFlow vCrit kJam (kJam / Real.exp 1) = vCrit * kJam / Real.exp 1 := by
  rw [greenbergFlow_def, greenbergSpeed_div_exp_one hkJam]; ring
private lemma greenbergFlow_lt_of_ne (hvCrit : 0 < vCrit) (hkJam : 0 < kJam) (hkA : 0 < kA)
    (hne : kA ≠ kJam / Real.exp 1) : greenbergFlow vCrit kJam kA < vCrit * kJam / Real.exp 1 := by
  have he := Real.exp_pos 1; have hz := div_pos hkJam (mul_pos he hkA)
  have hzne : kJam / (Real.exp 1 * kA) ≠ 1 := fun h1 ↦ hne <| by
    rw [div_eq_one_iff_eq (mul_pos he hkA).ne'] at h1; exact (eq_div_iff he.ne').mpr (by linarith)
  have hsplit : kJam / (Real.exp 1 * kA) = (kJam / kA) / Real.exp 1 := by ring
  have hsub : greenbergFlow vCrit kJam kA - vCrit * kJam / Real.exp 1 =
      vCrit * kA * (Real.log (kJam / (Real.exp 1 * kA)) - (kJam / (Real.exp 1 * kA) - 1)) := by
    rw [hsplit, Real.log_div (div_pos hkJam hkA).ne' he.ne', Real.log_exp, greenbergFlow_def,
      greenbergSpeed_def]; field_simp [he.ne', hkA.ne']; ring
  linarith [mul_neg_of_pos_of_neg (mul_pos hvCrit hkA)
    (sub_neg.mpr (Real.log_lt_sub_one_of_pos hz hzne))]
/-- Global capacity bound `greenbergFlow ≤ vCrit * kJam / Real.exp 1` on `Set.Ioi 0`. -/
theorem greenbergFlow_le_capacity (hvCrit : 0 < vCrit) (hkJam : 0 < kJam) (hkA : 0 < kA) :
    greenbergFlow vCrit kJam kA ≤ vCrit * kJam / Real.exp 1 := by
  rcases eq_or_ne kA (kJam / Real.exp 1) with rfl | hne
  · exact (greenbergFlow_div_exp_one hkJam).le
  · exact (greenbergFlow_lt_of_ne hvCrit hkJam hkA hne).le
/-- On `Ioi 0`, Greenberg flow attains `vCrit * kJam / Real.exp 1` uniquely at `kJam / exp 1`. -/
theorem greenbergFlow_eq_capacity_iff (hvCrit : 0 < vCrit) (hkJam : 0 < kJam) (hkA : 0 < kA) :
    greenbergFlow vCrit kJam kA = vCrit * kJam / Real.exp 1 ↔ kA = kJam / Real.exp 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (greenbergFlow_lt_of_ne hvCrit hkJam hkA hne).ne h,
    fun h ↦ h ▸ greenbergFlow_div_exp_one hkJam⟩
end Greenberg
/-! ### Section 3.2: Underwood (1961) Fundamental Diagram -/
/-- Underwood exponential speed–density relation `vMax * Real.exp (-kA / kCrit)`. -/
def underwoodSpeed (vMax kCrit kA : ℝ) : ℝ := vMax * Real.exp (-kA / kCrit)
theorem underwoodSpeed_def (v kc k : ℝ) : underwoodSpeed v kc k = v * Real.exp (-k / kc) := by rfl
/-- Underwood flow–density relation `kA * underwoodSpeed vMax kCrit kA`. -/
def underwoodFlow (vMax kCrit kA : ℝ) : ℝ := kA * underwoodSpeed vMax kCrit kA
theorem underwoodFlow_def (v kc k : ℝ) :
    underwoodFlow v kc k = k * underwoodSpeed v kc k := by rfl
section Underwood
variable {vMax kCrit : ℝ}
@[simp, grind =] theorem underwoodSpeed_zero (v kc : ℝ) :
    underwoodSpeed v kc 0 = v := by simp [underwoodSpeed_def]
@[simp, grind =] theorem underwoodFlow_zero (v kc : ℝ) :
    underwoodFlow v kc 0 = 0 := by simp [underwoodFlow_def]
@[simp, grind =] theorem underwoodFlow_kCrit (v kc : ℝ) :
    underwoodFlow v kc kc = v * kc / Real.exp 1 := by
  rcases eq_or_ne kc 0 with rfl | h; · simp
  rw [underwoodFlow_def, underwoodSpeed_def, neg_div, div_self h, Real.exp_neg]; ring
/-- Underwood speed is strictly positive for all `kA : ℝ` when `0 < vMax` (no finite jam root). -/
theorem underwoodSpeed_pos (hvMax : 0 < vMax) (kCrit kA : ℝ) :
    0 < underwoodSpeed vMax kCrit kA := mul_pos hvMax (Real.exp_pos _)
/-- Underwood speed is strictly decreasing on `ℝ` for `0 < vMax` and `0 < kCrit`. -/
theorem strictAnti_underwoodSpeed (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) :
    StrictAnti (underwoodSpeed vMax kCrit) := fun _ _ hxy ↦ by
  rw [underwoodSpeed_def, underwoodSpeed_def]; exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hxy) hkCrit)) hvMax
/-- Exact derivative `vMax * (1 - kA / kCrit) * Real.exp (-kA / kCrit)` of `underwoodFlow`. -/
theorem hasDerivAt_underwoodFlow (vMax kCrit kA : ℝ) :
    HasDerivAt (underwoodFlow vMax kCrit)
      (vMax * (1 - kA / kCrit) * Real.exp (-kA / kCrit)) kA := by
  have harg : HasDerivAt (fun x ↦ -x / kCrit) (-1 / kCrit) kA := by
    simpa [neg_div] using ((hasDerivAt_id kA).neg).div_const kCrit
  have hspd : HasDerivAt (underwoodSpeed vMax kCrit)
      (vMax * (Real.exp (-kA / kCrit) * (-1 / kCrit))) kA :=
    (harg.exp.const_mul vMax).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hprod := (hasDerivAt_id kA).mul hspd
  have hval : 1 * underwoodSpeed vMax kCrit kA +
      id kA * (vMax * (Real.exp (-kA / kCrit) * (-1 / kCrit))) =
      vMax * (1 - kA / kCrit) * Real.exp (-kA / kCrit) := by
    dsimp only [id]; rw [underwoodSpeed_def]; ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [Pi.mul_apply, underwoodFlow_def])
private lemma underwoodFlow_lt_of_ne (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) {kA : ℝ}
    (hne : kA ≠ kCrit) : underwoodFlow vMax kCrit kA < vMax * kCrit / Real.exp 1 := by
  have hxne : kA / kCrit - 1 ≠ 0 := fun h0 ↦
    hne ((div_eq_one_iff_eq hkCrit.ne').mp (sub_eq_zero.mp h0))
  have hexp : Real.exp (-kA / kCrit) * Real.exp (kA / kCrit - 1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hlin : vMax * kCrit * Real.exp (-kA / kCrit) * ((kA / kCrit - 1) + 1) =
      underwoodFlow vMax kCrit kA := by
    rw [sub_add_cancel, underwoodFlow_def, underwoodSpeed_def]; field_simp [hkCrit.ne']
  have hsub : vMax * kCrit / Real.exp 1 - underwoodFlow vMax kCrit kA =
      vMax * kCrit * Real.exp (-kA / kCrit) *
        (Real.exp (kA / kCrit - 1) - ((kA / kCrit - 1) + 1)) := by
    rw [div_eq_mul_inv, ← hexp, ← hlin]; ring
  linarith [mul_pos (mul_pos (mul_pos hvMax hkCrit) (Real.exp_pos (-kA / kCrit)))
    (sub_pos.mpr (Real.add_one_lt_exp hxne))]
/-- Global capacity bound `underwoodFlow vMax kCrit kA ≤ vMax * kCrit / Real.exp 1`. -/
theorem underwoodFlow_le_capacity (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) (kA : ℝ) :
    underwoodFlow vMax kCrit kA ≤ vMax * kCrit / Real.exp 1 := by
  rcases eq_or_ne kA kCrit with rfl | hne
  · exact (underwoodFlow_kCrit vMax kA).le
  · exact (underwoodFlow_lt_of_ne hvMax hkCrit hne).le
/-- Underwood flow attains `vMax * kCrit / Real.exp 1` uniquely at `kCrit` (globally & `Ici 0`). -/
theorem underwoodFlow_eq_capacity_iff (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) (kA : ℝ) :
    underwoodFlow vMax kCrit kA = vMax * kCrit / Real.exp 1 ↔ kA = kCrit :=
  ⟨fun h ↦ by_contra fun hne ↦ (underwoodFlow_lt_of_ne hvMax hkCrit hne).ne h,
    fun h ↦ h ▸ underwoodFlow_kCrit vMax kCrit⟩
end Underwood
/-! ### Section 3.2: Del Castillo & Benítez (1995) Fundamental Diagram -/
/-- Del Castillo–Benítez double-exponential speed–density relation. -/
def delCastilloSpeed (vMax ωA kJam kA : ℝ) : ℝ :=
  vMax * (1 - Real.exp (1 - Real.exp (ωA / vMax * (kJam / kA - 1))))
theorem delCastilloSpeed_def (v w kj k : ℝ) :
    delCastilloSpeed v w kj k = v * (1 - Real.exp (1 - Real.exp (w / v * (kj / k - 1)))) := by rfl
/-- Del Castillo–Benítez flow–density relation `kA * delCastilloSpeed vMax ωA kJam kA`. -/
def delCastilloFlow (vMax ωA kJam kA : ℝ) : ℝ := kA * delCastilloSpeed vMax ωA kJam kA
theorem delCastilloFlow_def (v w kj k : ℝ) :
    delCastilloFlow v w kj k = k * delCastilloSpeed v w kj k := by rfl
section DelCastillo
variable {vMax ωA kJam kA : ℝ}
/-- Del Castillo–Benítez speed vanishes at `kJam ≠ 0`. -/
theorem delCastilloSpeed_kJam (hkJam : kJam ≠ 0) :
    delCastilloSpeed vMax ωA kJam kJam = 0 := by simp [delCastilloSpeed_def, hkJam]
@[simp, grind =] theorem delCastilloFlow_zero (v w kj : ℝ) :
    delCastilloFlow v w kj 0 = 0 := by simp [delCastilloFlow_def]
@[simp, grind =] theorem delCastilloFlow_kJam (v w kj : ℝ) : delCastilloFlow v w kj kj = 0 := by
  rcases eq_or_ne kj 0 with rfl | h; · simp
  rw [delCastilloFlow_def, delCastilloSpeed_kJam h, mul_zero]
/-- Del Castillo–Benítez speed is strictly positive on `Set.Ioo 0 kJam` (`0 < vMax`, `0 < ωA`). -/
theorem delCastilloSpeed_pos_of_mem_Ioo (hvMax : 0 < vMax) (hωA : 0 < ωA)
    (hkA : kA ∈ Set.Ioo 0 kJam) : 0 < delCastilloSpeed vMax ωA kJam kA := by
  have hexp1 := Real.one_lt_exp_iff.mpr
    (mul_pos (div_pos hωA hvMax) (sub_pos.mpr ((one_lt_div hkA.1).mpr hkA.2)))
  have hexp2 : Real.exp (1 - Real.exp (ωA / vMax * (kJam / kA - 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  rw [delCastilloSpeed_def]; exact mul_pos hvMax (by linarith)
/-- Del Castillo–Benítez speed is strictly decreasing on `Set.Ioi 0`. -/
theorem strictAntiOn_delCastilloSpeed (hvMax : 0 < vMax) (hωA : 0 < ωA) (hkJam : 0 < kJam) :
    StrictAntiOn (delCastilloSpeed vMax ωA kJam) (Set.Ioi 0) := fun x hx y _ hxy ↦ by
  have hdiv : kJam / y < kJam / x := div_lt_div_of_pos_left hkJam hx hxy
  have hexp1 := Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (by linarith : kJam / y - 1 < kJam / x - 1) (div_pos hωA hvMax))
  have hexp2 := Real.exp_lt_exp.mpr
    (by linarith : 1 - Real.exp (ωA / vMax * (kJam / x - 1)) <
      1 - Real.exp (ωA / vMax * (kJam / y - 1)))
  rw [delCastilloSpeed_def, delCastilloSpeed_def]; exact mul_lt_mul_of_pos_left (by linarith) hvMax
/-- Right-hand free-flow limit `delCastilloSpeed vMax ωA kJam kA → vMax` as `kA → 0⁺`. -/
theorem tendsto_delCastilloSpeed_nhdsGT_zero (hvMax : 0 < vMax) (hωA : 0 < ωA) (hkJam : 0 < kJam) :
    Tendsto (delCastilloSpeed vMax ωA kJam) (𝓝[>] 0) (𝓝 vMax) := by
  have h1 := Tendsto.const_mul_atTop hkJam (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h2 : Tendsto (fun x : ℝ ↦ kJam / x - 1) (𝓝[>] 0) atTop :=
    (Tendsto.atTop_add h1 (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun _ ↦ by
      simp [div_eq_mul_inv, sub_eq_add_neg]
  have h4 := Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (div_pos hωA hvMax) h2)
  have h5 : Tendsto (fun x : ℝ ↦ 1 - Real.exp (ωA / vMax * (kJam / x - 1))) (𝓝[>] 0) atBot :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp h4)).congr
      fun _ ↦ by simp [sub_eq_add_neg]
  simpa using ((tendsto_const_nhds (x := vMax)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.tendsto_exp_atBot.comp h5))).congr fun x ↦ (delCastilloSpeed_def vMax ωA kJam x).symm
/-- At jam density `kJam`, `delCastilloFlow` has derivative `-ωA` (`vMax ≠ 0`, `kJam ≠ 0`). -/
theorem hasDerivAt_delCastilloFlow_kJam (hvMax : vMax ≠ 0) (hkJam : kJam ≠ 0) (ωA : ℝ) :
    HasDerivAt (delCastilloFlow vMax ωA kJam) (-ωA) kJam := by
  have hinv : HasDerivAt (fun x : ℝ ↦ kJam / x - 1) (kJam * -(kJam ^ 2)⁻¹) kJam := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hkJam).const_mul kJam).sub_const 1
  have hexp1 : HasDerivAt (fun x ↦ 1 - Real.exp (ωA / vMax * (kJam / x - 1)))
      (0 - Real.exp (ωA / vMax * (kJam / kJam - 1)) * (ωA / vMax * (kJam * -(kJam ^ 2)⁻¹))) kJam :=
    ((hasDerivAt_const kJam (1 : ℝ)).sub (hinv.const_mul (ωA / vMax)).exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply])
  have hspd : HasDerivAt (delCastilloSpeed vMax ωA kJam)
      (vMax * (0 - Real.exp (1 - Real.exp (ωA / vMax * (kJam / kJam - 1))) *
        (0 - Real.exp (ωA / vMax * (kJam / kJam - 1)) * (ωA / vMax * (kJam * -(kJam ^ 2)⁻¹)))))
      kJam := (((hasDerivAt_const kJam (1 : ℝ)).sub hexp1.exp).const_mul vMax).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply, delCastilloSpeed_def])
  have hprod := (hasDerivAt_id kJam).mul hspd
  have hval : 1 * delCastilloSpeed vMax ωA kJam kJam + id kJam *
      (vMax * (0 - Real.exp (1 - Real.exp (ωA / vMax * (kJam / kJam - 1))) *
        (0 - Real.exp (ωA / vMax * (kJam / kJam - 1)) * (ωA / vMax * (kJam * -(kJam ^ 2)⁻¹))))) =
      -ωA := by
    dsimp only [id]; simp only [delCastilloSpeed_kJam hkJam, div_self hkJam, sub_self, mul_zero,
      Real.exp_zero]; field_simp [hvMax, hkJam]; ring
  rw [hval] at hprod; exact hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply, delCastilloFlow_def])
end DelCastillo
/-! ### Section 3.2: Daganzo (1994) and Smulders (1990) Two-Regime Fundamental Diagrams -/
private lemma continuousOn_ite_le_iff {s : Set ℝ} {kCrit : ℝ} {f g : ℝ → ℝ}
    (hs0 : ∀ x ∈ s, 0 ≤ x) (hkCrit : kCrit ∈ s) (hs_right : Set.Ioi kCrit ⊆ s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ if 0 ≤ x ∧ x ≤ kCrit then f x else g x) s ↔ f kCrit = g kCrit := by
  let h : ℝ → ℝ := fun x ↦ if 0 ≤ x ∧ x ≤ kCrit then f x else g x
  have h_kCrit : h kCrit = f kCrit :=
    ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hs0 kCrit hkCrit, le_rfl⟩ hc
  constructor
  · intro hcont; let u : ℕ → ℝ := fun n ↦ kCrit + ((n : ℝ) + 1)⁻¹
    have hu_gt : ∀ n, kCrit < u n := fun n ↦ by
      dsimp [u]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hu_within : Tendsto u atTop (𝓝[s] kCrit) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
        (by simpa [u] using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        (Eventually.of_forall fun n ↦ hs_right (hu_gt n))
    have hh_lim : Tendsto (h ∘ u) atTop (𝓝 (f kCrit)) :=
      h_kCrit ▸ (hcont kCrit hkCrit).tendsto.comp hu_within
    have hfun_eq : h ∘ u = g ∘ u := by
      ext n; exact ite_eq_right_iff.mpr fun hc ↦ by linarith [hc.2, hu_gt n]
    exact tendsto_nhds_unique hh_lim (hfun_eq ▸ (hg kCrit hkCrit).tendsto.comp hu_within)
  · intro heq
    have hs_union : s = (s ∩ Set.Iic kCrit) ∪ (s ∩ Set.Ici kCrit) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
      exact ⟨fun hx ↦ (le_total x kCrit).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
        fun hx ↦ hx.elim And.left And.left⟩
    have hleft : ContinuousOn h (s ∩ Set.Iic kCrit) :=
      (hf.mono Set.inter_subset_left).congr fun x hx ↦
        ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hs0 x hx.1, hx.2⟩ hc
    have hright : ContinuousOn h (s ∩ Set.Ici kCrit) :=
      (hg.mono Set.inter_subset_left).congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact h_kCrit.trans heq
        · exact ite_eq_right_iff.mpr fun hc ↦ by linarith [hc.2]
    rw [hs_union]; intro x hx; refine ContinuousWithinAt.union ?_ ?_
    · exact if hx1 : x ≤ kCrit then hleft x ⟨hx.elim And.left And.left, hx1⟩
      else continuousWithinAt_of_notMem_closure fun hcl ↦
        hx1 (isClosed_Iic.closure_subset (closure_mono Set.inter_subset_right hcl))
    · exact if hx2 : kCrit ≤ x then hright x ⟨hx.elim And.left And.left, hx2⟩
      else continuousWithinAt_of_notMem_closure fun hcl ↦
        hx2 (isClosed_Ici.closure_subset (closure_mono Set.inter_subset_right hcl))

/-- Daganzo double-regime speed–density relation (`vMax` on `[0, kCrit]`, congested otherwise). -/
def daganzoSpeed (vMax ωA kCrit kJam kA : ℝ) : ℝ :=
  if 0 ≤ kA ∧ kA ≤ kCrit then vMax else ωA * (kJam / kA - 1)
theorem daganzoSpeed_def (v w kc kj k : ℝ) :
    daganzoSpeed v w kc kj k = if 0 ≤ k ∧ k ≤ kc then v else w * (kj / k - 1) := by rfl
/-- Daganzo triangular flow–density relation `kA * daganzoSpeed vMax ωA kCrit kJam kA`. -/
def daganzoFlow (vMax ωA kCrit kJam kA : ℝ) : ℝ := kA * daganzoSpeed vMax ωA kCrit kJam kA
theorem daganzoFlow_def (v w kc kj k : ℝ) :
    daganzoFlow v w kc kj k = k * daganzoSpeed v w kc kj k := by rfl
/-- Stream congestion wave-speed parameter `vCrit * kCrit / (kJam - kCrit)`. -/
def smuldersWaveSpeedParam (vCrit kCrit kJam : ℝ) : ℝ := vCrit * kCrit / (kJam - kCrit)
theorem smuldersWaveSpeedParam_def (vc kc kj : ℝ) :
    smuldersWaveSpeedParam vc kc kj = vc * kc / (kj - kc) := by rfl
/-- Smulders double-regime speed–density relation. -/
def smuldersSpeed (vMax vCrit kCrit kJam ωA kA : ℝ) : ℝ :=
  if 0 ≤ kA ∧ kA ≤ kCrit then vMax - (vMax - vCrit) * kA / kCrit else ωA * (kJam / kA - 1)
theorem smuldersSpeed_def (vf vc kc kj w k : ℝ) :
    smuldersSpeed vf vc kc kj w k =
      if 0 ≤ k ∧ k ≤ kc then vf - (vf - vc) * k / kc else w * (kj / k - 1) := by rfl
/-- Smulders piecewise parabolic–linear flow–density relation. -/
def smuldersFlow (vMax vCrit kCrit kJam ωA kA : ℝ) : ℝ :=
  kA * smuldersSpeed vMax vCrit kCrit kJam ωA kA
theorem smuldersFlow_def (vf vc kc kj w k : ℝ) :
    smuldersFlow vf vc kc kj w k = k * smuldersSpeed vf vc kc kj w k := by rfl
/-- Density at which Smulders flow attains capacity on `[0, kJam]`. -/
def smuldersCapacityDensity (vMax vCrit kCrit : ℝ) : ℝ :=
  if vMax ≤ 2 * vCrit then kCrit else vMax * kCrit / (2 * (vMax - vCrit))
theorem smuldersCapacityDensity_def (vf vc kc : ℝ) :
    smuldersCapacityDensity vf vc kc = if vf ≤ 2 * vc then kc else vf * kc / (2 * (vf - vc)) := by
  rfl
/-- Maximum areal flow capacity of the Smulders fundamental diagram. -/
def smuldersCapacity (vMax vCrit kCrit : ℝ) : ℝ :=
  if vMax ≤ 2 * vCrit then vCrit * kCrit else vMax ^ 2 * kCrit / (4 * (vMax - vCrit))
theorem smuldersCapacity_def (vf vc kc : ℝ) :
    smuldersCapacity vf vc kc =
      if vf ≤ 2 * vc then vc * kc else vf ^ 2 * kc / (4 * (vf - vc)) := by rfl

section TwoRegimeProps
variable {vMax vCrit kCrit kJam ωA kA : ℝ}
@[simp, grind =] theorem smuldersSpeed_self (v kc kj w k : ℝ) :
    smuldersSpeed v v kc kj w k = daganzoSpeed v w kc kj k := by
  simp [smuldersSpeed_def, daganzoSpeed_def]
@[simp, grind =] theorem smuldersFlow_self (v kc kj w k : ℝ) :
    smuldersFlow v v kc kj w k = daganzoFlow v w kc kj k := by
  simp [smuldersFlow_def, daganzoFlow_def]
/-- Linear free-flow formula for `smuldersSpeed` on `[0, kCrit]`. -/
theorem smuldersSpeed_of_nonneg_of_le (hk0 : 0 ≤ kA) (hk : kA ≤ kCrit) :
    smuldersSpeed vMax vCrit kCrit kJam ωA kA = vMax - (vMax - vCrit) * kA / kCrit := by
  rw [smuldersSpeed_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hk0, hk⟩ hc
/-- Hyperbolic congested formula for `smuldersSpeed` above `kCrit`. -/
theorem smuldersSpeed_of_lt (hk : kCrit < kA) :
    smuldersSpeed vMax vCrit kCrit kJam ωA kA = ωA * (kJam / kA - 1) := by
  rw [smuldersSpeed_def]; exact ite_eq_right_iff.mpr fun hc ↦ by linarith [hc.2]
/-- Parabolic free-flow formula for `smuldersFlow` on `[0, kCrit]`. -/
theorem smuldersFlow_of_nonneg_of_le (hk0 : 0 ≤ kA) (hk : kA ≤ kCrit) :
    smuldersFlow vMax vCrit kCrit kJam ωA kA = vMax * kA - (vMax - vCrit) / kCrit * kA ^ 2 := by
  rw [smuldersFlow_def, smuldersSpeed_of_nonneg_of_le hk0 hk]; ring
/-- Linear congested formula `smuldersFlow = ωA * (kJam - kA)` for `0 ≤ kCrit < kA`. -/
theorem smuldersFlow_of_lt (hkCrit : 0 ≤ kCrit) (hk : kCrit < kA) :
    smuldersFlow vMax vCrit kCrit kJam ωA kA = ωA * (kJam - kA) := by
  rw [smuldersFlow_def, smuldersSpeed_of_lt hk]; field_simp [(hkCrit.trans_lt hk).ne']
/-- Smulders speed at zero areal density equals `vMax` when `0 ≤ kCrit`. -/
theorem smuldersSpeed_zero (hkCrit : 0 ≤ kCrit) :
    smuldersSpeed vMax vCrit kCrit kJam ωA 0 = vMax := by
  rw [smuldersSpeed_of_nonneg_of_le le_rfl hkCrit]; ring
@[simp, grind =] theorem smuldersFlow_zero (vf vc kc kj w : ℝ) :
    smuldersFlow vf vc kc kj w 0 = 0 := by simp [smuldersFlow_def]
@[simp, grind =] theorem daganzoFlow_zero (v w kc kj : ℝ) : daganzoFlow v w kc kj 0 = 0 := by
  simp [daganzoFlow_def]
/-- Smulders speed at `0 < kCrit` equals `vCrit`. -/
theorem smuldersSpeed_kCrit (hkCrit : 0 < kCrit) :
    smuldersSpeed vMax vCrit kCrit kJam ωA kCrit = vCrit := by
  rw [smuldersSpeed_of_nonneg_of_le hkCrit.le le_rfl, mul_div_cancel_right₀ _ hkCrit.ne']; ring
/-- Smulders flow at `0 < kCrit` equals `vCrit * kCrit`. -/
theorem smuldersFlow_kCrit (hkCrit : 0 < kCrit) :
    smuldersFlow vMax vCrit kCrit kJam ωA kCrit = vCrit * kCrit := by
  rw [smuldersFlow_def, smuldersSpeed_kCrit hkCrit, mul_comm]
/-- Smulders speed vanishes at `kJam` (`0 ≤ kCrit < kJam`). -/
theorem smuldersSpeed_kJam (hkCrit : 0 ≤ kCrit) (hkJam : kCrit < kJam) :
    smuldersSpeed vMax vCrit kCrit kJam ωA kJam = 0 := by
  rw [smuldersSpeed_of_lt hkJam, div_self (hkCrit.trans_lt hkJam).ne', sub_self, mul_zero]
/-- Smulders flow vanishes at `kJam` (`0 ≤ kCrit < kJam`). -/
theorem smuldersFlow_kJam (hkCrit : 0 ≤ kCrit) (hkJam : kCrit < kJam) :
    smuldersFlow vMax vCrit kCrit kJam ωA kJam = 0 := by
  rw [smuldersFlow_of_lt hkCrit hkJam, sub_self, mul_zero]
/-- Constant free-flow branch `daganzoSpeed = vMax` on `[0, kCrit]`. -/
theorem daganzoSpeed_of_nonneg_of_le (hk0 : 0 ≤ kA) (hk : kA ≤ kCrit) :
    daganzoSpeed vMax ωA kCrit kJam kA = vMax := by
  simpa using smuldersSpeed_of_nonneg_of_le (vMax := vMax) (vCrit := vMax)
    (kJam := kJam) (ωA := ωA) hk0 hk
/-- Hyperbolic congested branch of `daganzoSpeed` above `kCrit`. -/
theorem daganzoSpeed_of_lt (hk : kCrit < kA) :
    daganzoSpeed vMax ωA kCrit kJam kA = ωA * (kJam / kA - 1) :=
  (smuldersSpeed_self vMax kCrit kJam ωA kA).symm.trans (smuldersSpeed_of_lt hk)
/-- Free-flow linear branch `daganzoFlow = vMax * kA` on `[0, kCrit]`. -/
theorem daganzoFlow_of_nonneg_of_le (hk0 : 0 ≤ kA) (hk : kA ≤ kCrit) :
    daganzoFlow vMax ωA kCrit kJam kA = vMax * kA := by
  simpa using smuldersFlow_of_nonneg_of_le (vMax := vMax) (vCrit := vMax)
    (kJam := kJam) (ωA := ωA) hk0 hk
/-- Congested linear branch `daganzoFlow = ωA * (kJam - kA)` (`0 ≤ kCrit < kA`). -/
theorem daganzoFlow_of_lt (hkCrit : 0 ≤ kCrit) (hk : kCrit < kA) :
    daganzoFlow vMax ωA kCrit kJam kA = ωA * (kJam - kA) :=
  (smuldersFlow_self vMax kCrit kJam ωA kA).symm.trans (smuldersFlow_of_lt hkCrit hk)
/-- Daganzo flow at `0 ≤ kCrit` equals `vMax * kCrit`. -/
theorem daganzoFlow_kCrit (hkCrit : 0 ≤ kCrit) :
    daganzoFlow vMax ωA kCrit kJam kCrit = vMax * kCrit :=
  daganzoFlow_of_nonneg_of_le hkCrit le_rfl
/-- Smulders flow is continuous on `Ici 0` iff `ωA = smuldersWaveSpeedParam vCrit kCrit kJam`. -/
theorem continuousOn_smuldersFlow_Ici_iff (vMax vCrit ωA : ℝ) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) :
    ContinuousOn (smuldersFlow vMax vCrit kCrit kJam ωA) (Set.Ici 0) ↔
      ωA = smuldersWaveSpeedParam vCrit kCrit kJam := by
  let f : ℝ → ℝ := fun x ↦ vMax * x - (vMax - vCrit) / kCrit * x ^ 2
  let g : ℝ → ℝ := fun x ↦ ωA * (kJam - x)
  have hcongr : Set.EqOn (smuldersFlow vMax vCrit kCrit kJam ωA)
      (fun x ↦ if 0 ≤ x ∧ x ≤ kCrit then f x else g x) (Set.Ici 0) := fun x hx ↦ by
    dsimp only; split_ifs with hc
    · exact smuldersFlow_of_nonneg_of_le hx hc.2
    · exact smuldersFlow_of_lt hkCrit.le (by linarith [not_and.mp hc hx])
  rw [continuousOn_congr hcongr,
    continuousOn_ite_le_iff (fun _ hx ↦ hx) hkCrit.le (fun _ hx ↦ hkCrit.le.trans hx.le)
      (by fun_prop) (by fun_prop)]
  have hf_kCrit : f kCrit = vCrit * kCrit := by dsimp [f]; field_simp [hkCrit.ne']; ring
  rw [hf_kCrit, smuldersWaveSpeedParam_def]; have hsub := (sub_pos.mpr hkJam).ne'
  exact ⟨fun h ↦ (eq_div_iff hsub).mpr h.symm, fun h ↦ ((eq_div_iff hsub).mp h).symm⟩
/-- Smulders speed is continuous on `Ioi 0` iff `ωA = smuldersWaveSpeedParam vCrit kCrit kJam`. -/
theorem continuousOn_smuldersSpeed_Ioi_iff (vMax vCrit ωA : ℝ) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) :
    ContinuousOn (smuldersSpeed vMax vCrit kCrit kJam ωA) (Set.Ioi 0) ↔
      ωA = smuldersWaveSpeedParam vCrit kCrit kJam := by
  let f : ℝ → ℝ := fun x ↦ vMax - (vMax - vCrit) * x / kCrit
  let g : ℝ → ℝ := fun x ↦ ωA * (kJam / x - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_const.mul ((continuousOn_const.div continuousOn_id
      fun _ (hx : 0 < _) ↦ hx.ne').sub continuousOn_const)
  have hdef : smuldersSpeed vMax vCrit kCrit kJam ωA =
      fun x ↦ if 0 ≤ x ∧ x ≤ kCrit then f x else g x := by ext; rfl
  rw [hdef, continuousOn_ite_le_iff (fun _ hx ↦ le_of_lt hx) hkCrit
    (fun _ hx ↦ hkCrit.trans hx) (by fun_prop) hg_cont]
  have hf_kCrit : f kCrit = vCrit := by dsimp [f]; rw [mul_div_cancel_right₀ _ hkCrit.ne']; ring
  have hg_kCrit : g kCrit = ωA * (kJam - kCrit) / kCrit := by dsimp [g]; field_simp [hkCrit.ne']
  rw [hf_kCrit, hg_kCrit, smuldersWaveSpeedParam_def]; have hsub := (sub_pos.mpr hkJam).ne'
  refine ⟨fun h ↦ (eq_div_iff hsub).mpr ?_, fun h ↦ by rw [h]; field_simp [hkCrit.ne', hsub]⟩
  simpa [div_mul_cancel₀ _ hkCrit.ne'] using (congrArg (· * kCrit) h).symm
/-- Daganzo flow is continuous on `Set.Ici 0` iff `ωA = vMax * kCrit / (kJam - kCrit)`. -/
theorem continuousOn_daganzoFlow_Ici_iff (vMax ωA : ℝ) (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam) :
    ContinuousOn (daganzoFlow vMax ωA kCrit kJam) (Set.Ici 0) ↔
      ωA = vMax * kCrit / (kJam - kCrit) := by
  have hEq : daganzoFlow vMax ωA kCrit kJam = smuldersFlow vMax vMax kCrit kJam ωA := by
    ext x; exact (smuldersFlow_self vMax kCrit kJam ωA x).symm
  rw [hEq, continuousOn_smuldersFlow_Ici_iff vMax vMax ωA hkCrit hkJam, smuldersWaveSpeedParam_def]
/-- Under `0 < vMax`, `0 < kCrit < kJam`, and `ωA = vMax * kCrit / (kJam - kCrit)`, Daganzo flow on
`[0, ∞)` is the minimum of its two affine branches. -/
theorem daganzoFlow_eq_min (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = vMax * kCrit / (kJam - kCrit)) (hkA : 0 ≤ kA) :
    daganzoFlow vMax ωA kCrit kJam kA = min (vMax * kA) (ωA * (kJam - kA)) := by
  have hsub : 0 < kJam - kCrit := sub_pos.mpr hkJam
  have hfac := div_pos (mul_pos hvMax (hkCrit.trans hkJam)) hsub
  have hdiff : ωA * (kJam - kA) - vMax * kA = vMax * kJam / (kJam - kCrit) * (kCrit - kA) := by
    rw [hωA]; field_simp [hsub.ne']; ring
  by_cases hle : kA ≤ kCrit
  · rw [daganzoFlow_of_nonneg_of_le hkA hle, min_eq_left]
    linarith [mul_nonneg hfac.le (sub_nonneg.mpr hle)]
  · rw [daganzoFlow_of_lt hkCrit.le (lt_of_not_ge hle), min_eq_right]
    linarith [mul_neg_of_pos_of_neg hfac (sub_neg.mpr (lt_of_not_ge hle))]
/-- Daganzo flow is concave on `Set.Ici 0` under `0 < vMax`, `0 < kCrit < kJam`, continuous `ωA`. -/
theorem concaveOn_daganzoFlow_Ici (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = vMax * kCrit / (kJam - kCrit)) :
    ConcaveOn ℝ (Set.Ici 0) (daganzoFlow vMax ωA kCrit kJam) := by
  have hlin (a b : ℝ) : ConcaveOn ℝ (Set.Ici 0) (fun x ↦ a * x + b) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ huv ↦ by
      simp only [smul_eq_mul]; linarith [congrArg (· * b) huv]⟩
  refine ((hlin vMax 0).inf (hlin (-ωA) (ωA * kJam))).congr fun x hx ↦ ?_
  rw [Pi.inf_apply, daganzoFlow_eq_min hvMax hkCrit hkJam hωA hx]
  change (vMax * x + 0) ⊓ (-ωA * x + ωA * kJam) = (vMax * x) ⊓ (ωA * (kJam - x)); congr 1 <;> ring
/-- Daganzo flow on `Set.Ici 0` never exceeds `vMax * kCrit` (attained at `kCrit`). -/
theorem daganzoFlow_le_capacity (hvMax : 0 < vMax) (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = vMax * kCrit / (kJam - kCrit)) (hkA : 0 ≤ kA) :
    daganzoFlow vMax ωA kCrit kJam kA ≤ vMax * kCrit := by
  rw [daganzoFlow_eq_min hvMax hkCrit hkJam hωA hkA]; rcases le_or_gt kA kCrit with hle | hgt
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hle hvMax.le)
  · have hsub : 0 < kJam - kCrit := sub_pos.mpr hkJam
    have hωpos : 0 < ωA := hωA ▸ div_pos (mul_pos hvMax hkCrit) hsub
    have hcrit : ωA * (kJam - kCrit) = vMax * kCrit := hωA ▸ div_mul_cancel₀ _ hsub.ne'
    exact (min_le_right _ _).trans
      (by linarith [mul_lt_mul_of_pos_left (by linarith : kJam - kA < kJam - kCrit) hωpos])
/-- Smulders speed is strictly decreasing on `Set.Icc 0 kJam` (`0 < vCrit < vMax`, `0 < kCrit`). -/
theorem strictAntiOn_smuldersSpeed_Icc (hvCrit : 0 < vCrit) (hvMax : vCrit < vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    StrictAntiOn (smuldersSpeed vMax vCrit kCrit kJam ωA) (Set.Icc 0 kJam) := by
  have hsub : 0 < kJam - kCrit := sub_pos.mpr hkJam
  have hωpos : 0 < ωA := hωA ▸ div_pos (mul_pos hvCrit hkCrit) hsub
  have hfree : ∀ {u v : ℝ}, 0 ≤ u → v ≤ kCrit → u < v →
      smuldersSpeed vMax vCrit kCrit kJam ωA v < smuldersSpeed vMax vCrit kCrit kJam ωA u :=
    fun {u v} hu hv huv ↦ by
      rw [smuldersSpeed_of_nonneg_of_le (hu.trans huv.le) hv,
        smuldersSpeed_of_nonneg_of_le hu (huv.le.trans hv)]
      linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv (sub_pos.mpr hvMax)) hkCrit]
  have hcong_val : ∀ {u : ℝ}, kCrit ≤ u →
      smuldersSpeed vMax vCrit kCrit kJam ωA u = ωA * (kJam / u - 1) := fun {u} hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [smuldersSpeed_kCrit hkCrit, hωA, smuldersWaveSpeedParam_def]
      field_simp [hkCrit.ne', hsub.ne']
    · exact smuldersSpeed_of_lt hlt
  have hcong : ∀ {u v : ℝ}, kCrit ≤ u → u < v →
      smuldersSpeed vMax vCrit kCrit kJam ωA v < smuldersSpeed vMax vCrit kCrit kJam ωA u :=
    fun {u v} hu huv ↦ by
      rw [hcong_val (hu.trans huv.le), hcong_val hu]; exact mul_lt_mul_of_pos_left
        (by linarith [div_lt_div_of_pos_left (hkCrit.trans hkJam) (hkCrit.trans_le hu) huv]) hωpos
  intro x hx y _ hxy
  exact if hyc : y ≤ kCrit then hfree hx.1 hyc hxy
    else if hxc : kCrit ≤ x then hcong hxc hxy
    else (hcong le_rfl (lt_of_not_ge hyc)).trans (hfree hx.1 le_rfl (lt_of_not_ge hxc))
private lemma smuldersFlow_of_kCrit_le {u : ℝ} (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hu : kCrit ≤ u) :
    smuldersFlow vMax vCrit kCrit kJam ωA u = ωA * (kJam - u) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [smuldersFlow_kCrit hkCrit, hωA, smuldersWaveSpeedParam_def,
      div_mul_cancel₀ _ (sub_pos.mpr hkJam).ne']
  · exact smuldersFlow_of_lt hkCrit.le hlt
private lemma smuldersFlow_sub_free {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ kCrit) (huv : u ≤ v) :
    smuldersFlow vMax vCrit kCrit kJam ωA v - smuldersFlow vMax vCrit kCrit kJam ωA u =
      (v - u) * (vMax - (vMax - vCrit) / kCrit * (u + v)) := by
  rw [smuldersFlow_of_nonneg_of_le (hu.trans huv) hv,
    smuldersFlow_of_nonneg_of_le hu (huv.trans hv)]; ring
/-- Exact concavity characterization for Smulders flow on `Set.Icc 0 kJam`: concave iff
`-ωA ≤ 2 * vCrit - vMax`. -/
theorem concaveOn_smuldersFlow_Icc_iff (hvMax : vCrit ≤ vMax) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    ConcaveOn ℝ (Set.Icc 0 kJam) (smuldersFlow vMax vCrit kCrit kJam ωA) ↔
      -ωA ≤ 2 * vCrit - vMax := by
  let f := smuldersFlow vMax vCrit kCrit kJam ωA
  have hcoef : 0 ≤ (vMax - vCrit) / kCrit := div_nonneg (sub_nonneg.mpr hvMax) hkCrit.le
  have hsec_free : ∀ {u v : ℝ}, 0 ≤ u → v ≤ kCrit → u < v →
      (f v - f u) / (v - u) = vMax - (vMax - vCrit) / kCrit * (u + v) := fun {u v} hu hv huv ↦ by
    dsimp [f]; rw [smuldersFlow_sub_free hu hv huv.le, mul_div_cancel_left₀ _ (sub_pos.mpr huv).ne']
  have hsec_cong : ∀ {u v : ℝ}, kCrit ≤ u → u < v → (f v - f u) / (v - u) = -ωA :=
    fun {u v} hu huv ↦ by
      dsimp [f]; rw [smuldersFlow_of_kCrit_le hkCrit hkJam hωA (hu.trans huv.le),
        smuldersFlow_of_kCrit_le hkCrit hkJam hωA hu]; field_simp [(sub_pos.mpr huv).ne']; ring
  have hsec_ge : ∀ {u v : ℝ}, 0 ≤ u → v ≤ kCrit → u < v →
      2 * vCrit - vMax ≤ (f v - f u) / (v - u) := fun {u v} hu hv huv ↦ by
    rw [hsec_free hu hv huv]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : u + v ≤ 2 * kCrit) hcoef
    have hsim : (vMax - vCrit) / kCrit * (2 * kCrit) = 2 * (vMax - vCrit) := by
      field_simp [hkCrit.ne']
    linarith
  constructor
  · intro hconc; by_contra hlt; push Not at hlt
    set δ := -ωA - (2 * vCrit - vMax); have hδ : 0 < δ := by dsimp [δ]; linarith
    have hdenom : 0 < 2 * (vMax - vCrit + 1) := by linarith
    set ε := min (kCrit / 2) (δ * kCrit / (2 * (vMax - vCrit + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hkCrit) (div_pos (mul_pos hδ hkCrit) hdenom)
    have hε_lt : ε < kCrit := (min_le_left _ _).trans_lt (half_lt_self hkCrit)
    have hsl := hconc.slope_anti_adjacent ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
      (by linarith : kCrit - ε < kCrit) hkJam
    change (f kJam - f kCrit) / (kJam - kCrit) ≤
      (f kCrit - f (kCrit - ε)) / (kCrit - (kCrit - ε)) at hsl
    rw [hsec_cong le_rfl hkJam, hsec_free (by linarith) le_rfl (by linarith)] at hsl
    have hrhs : vMax - (vMax - vCrit) / kCrit * (kCrit - ε + kCrit) =
        (2 * vCrit - vMax) + (vMax - vCrit) / kCrit * ε := by field_simp [hkCrit.ne']; ring
    have hε_le : ε ≤ δ * kCrit / (2 * (vMax - vCrit + 1)) := min_le_right _ _
    have herr1 := mul_le_mul_of_nonneg_left hε_le hcoef
    have herr2 : (vMax - vCrit) / kCrit * (δ * kCrit / (2 * (vMax - vCrit + 1))) =
        δ * (vMax - vCrit) / (2 * (vMax - vCrit + 1)) := by field_simp [hkCrit.ne']
    have herr3 : δ * (vMax - vCrit) / (2 * (vMax - vCrit + 1)) ≤ δ / 2 :=
      (div_le_div_iff₀ hdenom two_pos).mpr (by nlinarith)
    linarith
  · intro hcond
    refine concaveOn_of_slope_anti_adjacent (convex_Icc 0 kJam) fun {x y z} hx _ hxy hyz ↦ ?_
    rcases le_or_gt z kCrit with hzc | hzc
    · rw [hsec_free (hx.1.trans hxy.le) hzc hyz, hsec_free hx.1 (hyz.le.trans hzc) hxy]; nlinarith
    · rcases le_or_gt kCrit x with hxc | hxc
      · rw [hsec_cong (hxc.trans hxy.le) hyz, hsec_cong hxc hxy]
      · rcases le_or_gt y kCrit with hyc | hyc
        · have hsxy := hcond.trans (hsec_ge hx.1 hyc hxy)
          rcases eq_or_lt_of_le hyc with rfl | hylt
          · rwa [hsec_cong le_rfl hyz]
          · have hd1 := (div_eq_iff (sub_pos.mpr hzc).ne').mp (hsec_cong le_rfl hzc)
            have hs_yk : (f kCrit - f y) / (kCrit - y) ≤ (f y - f x) / (y - x) := by
              rw [hsec_free (hx.1.trans hxy.le) le_rfl hylt, hsec_free hx.1 hyc hxy]; nlinarith
            have hd2 := (div_le_iff₀ (sub_pos.mpr hylt)).mp hs_yk
            have hd1_le := mul_le_mul_of_nonneg_right hsxy (sub_pos.mpr hzc).le
            exact (div_le_iff₀ (sub_pos.mpr hyz)).mpr (by linarith)
        · rw [hsec_cong hyc.le hyz]
          have hd1 := (div_eq_iff (sub_pos.mpr hyc).ne').mp (hsec_cong le_rfl hyc)
          have hd2 := (le_div_iff₀ (sub_pos.mpr hxc)).mp (hcond.trans (hsec_ge hx.1 le_rfl hxc))
          exact (le_div_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)
/-- For `0 < vCrit` and `0 < kCrit`, the Smulders capacity density lies in `Set.Icc 0 kCrit`. -/
theorem smuldersCapacityDensity_mem_Icc (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit) :
    smuldersCapacityDensity vMax vCrit kCrit ∈ Set.Icc 0 kCrit := by
  rw [smuldersCapacityDensity_def]; split_ifs with h; · exact ⟨hkCrit.le, le_rfl⟩
  push Not at h; have hdiff : 0 < 2 * (vMax - vCrit) := by linarith
  exact ⟨(div_pos (mul_pos (by linarith) hkCrit) hdiff).le, (div_le_iff₀ hdiff).mpr (by nlinarith)⟩
/-- At `smuldersCapacityDensity`, `smuldersFlow` attains `smuldersCapacity`. -/
theorem smuldersFlow_smuldersCapacityDensity (vMax kJam ωA : ℝ) (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) :
    smuldersFlow vMax vCrit kCrit kJam ωA (smuldersCapacityDensity vMax vCrit kCrit) =
      smuldersCapacity vMax vCrit kCrit := by
  have hmem := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  rw [smuldersFlow_of_nonneg_of_le hmem.1 hmem.2, smuldersCapacityDensity_def, smuldersCapacity_def]
  split_ifs with h; · field_simp [hkCrit.ne']; ring
  push Not at h; field_simp [hkCrit.ne', (by linarith : 0 < vMax - vCrit).ne']; ring
private lemma smulders_cap_mul_eq (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit) (h : 2 * vCrit < vMax) :
    (vMax - vCrit) / kCrit * (2 * (vMax * kCrit / (2 * (vMax - vCrit)))) = vMax := by
  field_simp [hkCrit.ne', (by linarith : 0 < vMax - vCrit).ne']
/-- Smulders flow is strictly increasing on `[0, smuldersCapacityDensity vMax vCrit kCrit]`. -/
theorem strictMonoOn_smuldersFlow_Icc (kJam ωA : ℝ) (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) :
    StrictMonoOn (smuldersFlow vMax vCrit kCrit kJam ωA)
      (Set.Icc 0 (smuldersCapacityDensity vMax vCrit kCrit)) := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  intro x hx y hy hxy
  have hdiff_eq := smuldersFlow_sub_free (vMax := vMax) (vCrit := vCrit) (kJam := kJam) (ωA := ωA)
    hx.1 (hy.2.trans hcap.2) hxy.le
  suffices hpos : 0 < vMax - (vMax - vCrit) / kCrit * (x + y) by
    linarith [mul_pos (sub_pos.mpr hxy) hpos]
  have hy_cap := hy.2; rw [smuldersCapacityDensity_def] at hy_cap; split_ifs at hy_cap with h
  · rcases eq_or_lt_of_le hvMax with rfl | hstrict; · simp [hvCrit]
    have hlt := mul_lt_mul_of_pos_left (by linarith : x + y < 2 * kCrit)
      (div_pos (sub_pos.mpr hstrict) hkCrit)
    have hsim : (vMax - vCrit) / kCrit * (2 * kCrit) = 2 * (vMax - vCrit) := by
      field_simp [hkCrit.ne']
    linarith
  · push Not at h
    have hlt := mul_lt_mul_of_pos_left
      (by linarith : x + y < 2 * (vMax * kCrit / (2 * (vMax - vCrit))))
      (div_pos (by linarith : 0 < vMax - vCrit) hkCrit)
    linarith [smulders_cap_mul_eq hvCrit hkCrit h]
/-- Smulders flow is strictly decreasing on `[smuldersCapacityDensity vMax vCrit kCrit, kJam]`. -/
theorem strictAntiOn_smuldersFlow_Icc (vMax : ℝ) (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    StrictAntiOn (smuldersFlow vMax vCrit kCrit kJam ωA)
      (Set.Icc (smuldersCapacityDensity vMax vCrit kCrit) kJam) := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  have hωpos : 0 < ωA := hωA ▸ div_pos (mul_pos hvCrit hkCrit) (sub_pos.mpr hkJam)
  have hcong : ∀ {u v : ℝ}, kCrit ≤ u → u < v →
      smuldersFlow vMax vCrit kCrit kJam ωA v < smuldersFlow vMax vCrit kCrit kJam ωA u :=
    fun {u v} hu huv ↦ by
      rw [smuldersFlow_of_kCrit_le hkCrit hkJam hωA (hu.trans huv.le),
        smuldersFlow_of_kCrit_le hkCrit hkJam hωA hu]
      exact mul_lt_mul_of_pos_left (by linarith) hωpos
  have hparab : ∀ {u v : ℝ}, smuldersCapacityDensity vMax vCrit kCrit ≤ u → v ≤ kCrit → u < v →
      smuldersFlow vMax vCrit kCrit kJam ωA v < smuldersFlow vMax vCrit kCrit kJam ωA u :=
    fun {u v} hu hv huv ↦ by
      have hdiff_eq := smuldersFlow_sub_free (vMax := vMax) (vCrit := vCrit) (kJam := kJam)
        (ωA := ωA) (hcap.1.trans hu) hv huv.le
      rw [smuldersCapacityDensity_def] at hu; split_ifs at hu with h; · linarith
      push Not at h
      have hgt := mul_lt_mul_of_pos_left
        (by linarith : 2 * (vMax * kCrit / (2 * (vMax - vCrit))) < u + v)
        (div_pos (by linarith : 0 < vMax - vCrit) hkCrit)
      have hsim := smulders_cap_mul_eq hvCrit hkCrit h
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr huv)
        (by linarith : vMax - (vMax - vCrit) / kCrit * (u + v) < 0)]
  intro x hx y _ hxy
  exact if hyc : y ≤ kCrit then hparab hx.1 hyc hxy
    else if hxc : kCrit ≤ x then hcong hxc hxy
    else (hcong le_rfl (lt_of_not_ge hyc)).trans (hparab hx.1 le_rfl (lt_of_not_ge hxc))
private lemma smuldersFlow_lt_of_ne (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hkA : kA ∈ Set.Icc 0 kJam)
    (hne : kA ≠ smuldersCapacityDensity vMax vCrit kCrit) :
    smuldersFlow vMax vCrit kCrit kJam ωA kA < smuldersCapacity vMax vCrit kCrit := by
  rw [← smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_smuldersFlow_Icc kJam ωA hvCrit hvMax hkCrit
      ⟨hkA.1, hlt.le⟩ ⟨hcap.1, le_rfl⟩ hlt
  · exact strictAntiOn_smuldersFlow_Icc vMax hvCrit hkCrit hkJam hωA
      ⟨le_rfl, hcap.2.trans hkJam.le⟩ ⟨hgt.le, hkA.2⟩ hgt
/-- Smulders flow on `Set.Icc 0 kJam` never exceeds `smuldersCapacity vMax vCrit kCrit`. -/
theorem smuldersFlow_le_smuldersCapacity (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hkA : kA ∈ Set.Icc 0 kJam) :
    smuldersFlow vMax vCrit kCrit kJam ωA kA ≤ smuldersCapacity vMax vCrit kCrit := by
  rcases eq_or_ne kA (smuldersCapacityDensity vMax vCrit kCrit) with rfl | hne
  · exact (smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit).le
  · exact (smuldersFlow_lt_of_ne hvCrit hvMax hkCrit hkJam hωA hkA hne).le
/-- On `Icc 0 kJam`, Smulders flow attains `smuldersCapacity` uniquely at capacity density. -/
theorem smuldersFlow_eq_smuldersCapacity_iff (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hkA : kA ∈ Set.Icc 0 kJam) :
    smuldersFlow vMax vCrit kCrit kJam ωA kA = smuldersCapacity vMax vCrit kCrit ↔
      kA = smuldersCapacityDensity vMax vCrit kCrit :=
  ⟨fun h ↦ by_contra fun hne ↦ (smuldersFlow_lt_of_ne hvCrit hvMax hkCrit hkJam hωA hkA hne).ne h,
    fun h ↦ h ▸ smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit⟩
end TwoRegimeProps
/-! ### Section 3.3: Multi-Class Areal Fundamental Diagrams -/
section MultiClassSum
variable {ι : Type*} [Fintype ι]
/-- Total areal density `∑ i, kClass i` summed across all vehicle classes. -/
def totalArealDensity (kClass : ι → ℝ) : ℝ := ∑ i, kClass i
theorem totalArealDensity_def (k : ι → ℝ) : totalArealDensity k = ∑ i, k i := by rfl
/-- Class-specific areal flow `kClass i * vClass i (totalArealDensity kClass)`. -/
def multiClassFlow (vClass : ι → ℝ → ℝ) (kClass : ι → ℝ) (i : ι) : ℝ :=
  kClass i * vClass i (totalArealDensity kClass)
theorem multiClassFlow_def (v : ι → ℝ → ℝ) (k : ι → ℝ) (i : ι) :
    multiClassFlow v k i = k i * v i (totalArealDensity k) := by rfl
/-- Total multi-class stream areal flow `∑ i, multiClassFlow vClass kClass i`. -/
def multiClassStreamFlow (vClass : ι → ℝ → ℝ) (kClass : ι → ℝ) : ℝ :=
  ∑ i, multiClassFlow vClass kClass i
theorem multiClassStreamFlow_def (v : ι → ℝ → ℝ) (k : ι → ℝ) :
    multiClassStreamFlow v k = ∑ i, multiClassFlow v k i := by rfl
/-- Aggregate multi-class stream areal speed `multiClassStreamFlow / totalArealDensity`. -/
def multiClassStreamSpeed (vClass : ι → ℝ → ℝ) (kClass : ι → ℝ) : ℝ :=
  multiClassStreamFlow vClass kClass / totalArealDensity kClass
theorem multiClassStreamSpeed_def (v : ι → ℝ → ℝ) (k : ι → ℝ) :
    multiClassStreamSpeed v k = multiClassStreamFlow v k / totalArealDensity k := by rfl
/-- Convex-combination decomposition of `multiClassStreamSpeed` when `totalArealDensity ≠ 0`. -/
theorem multiClassStreamSpeed_eq_weighted_sum (vClass : ι → ℝ → ℝ) {kClass : ι → ℝ}
    (hk : totalArealDensity kClass ≠ 0) :
    multiClassStreamSpeed vClass kClass =
        ∑ i, (kClass i / totalArealDensity kClass) * vClass i (totalArealDensity kClass) ∧
      (∑ i, kClass i / totalArealDensity kClass) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [multiClassStreamSpeed_def, multiClassStreamFlow_def, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [multiClassFlow_def, div_eq_mul_inv]; ring
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← totalArealDensity_def]; exact mul_inv_cancel₀ hk
/-- When all classes share speed law `v`, `multiClassStreamFlow` reduces to `k_a * v k_a`. -/
theorem multiClassStreamFlow_of_const_speed {vClass : ι → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : ∀ i, vClass i = v) (kClass : ι → ℝ) :
    multiClassStreamFlow vClass kClass =
      totalArealDensity kClass * v (totalArealDensity kClass) := by
  rw [multiClassStreamFlow_def, totalArealDensity_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [multiClassFlow_def, hv i, totalArealDensity_def]
/-- When all classes share speed law `v` (`k_a ≠ 0`), `multiClassStreamSpeed` reduces to `v k_a`. -/
theorem multiClassStreamSpeed_of_const_speed {vClass : ι → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : ∀ i, vClass i = v) {kClass : ι → ℝ} (hk : totalArealDensity kClass ≠ 0) :
    multiClassStreamSpeed vClass kClass = v (totalArealDensity kClass) := by
  rw [multiClassStreamSpeed_def, multiClassStreamFlow_of_const_speed hv kClass,
    mul_div_cancel_left₀ _ hk]
end MultiClassSum
section MultiClassSmulders
variable {ι : Type*}
/-- Class-specific Smulders congestion wave speed sharing common jam areal density `kJam`. -/
def smuldersClassWaveSpeed (kJam : ℝ) (vCrit kCrit : ι → ℝ) (i : ι) : ℝ :=
  smuldersWaveSpeedParam (vCrit i) (kCrit i) kJam
theorem smuldersClassWaveSpeed_def (kj : ℝ) (vc kc : ι → ℝ) (i : ι) :
    smuldersClassWaveSpeed kj vc kc i = smuldersWaveSpeedParam (vc i) (kc i) kj := by rfl
/-- Class-specific Smulders speed–density function evaluated at total areal density `kA`. -/
def smuldersClassSpeed (kJam : ℝ) (vMax vCrit kCrit ωClass : ι → ℝ) (i : ι) (kA : ℝ) : ℝ :=
  smuldersSpeed (vMax i) (vCrit i) (kCrit i) kJam (ωClass i) kA
theorem smuldersClassSpeed_def (kj : ℝ) (vf vc kc w : ι → ℝ) (i : ι) (k : ℝ) :
    smuldersClassSpeed kj vf vc kc w i k = smuldersSpeed (vf i) (vc i) (kc i) kj (w i) k := by rfl
/-- `smuldersWaveSpeedParam vCrit kCrit kJam` is strictly increasing in `kCrit ∈ Set.Ioo 0 kJam`. -/
theorem strictMonoOn_smuldersWaveSpeedParam {vc kj : ℝ} (hvCrit : 0 < vc) (hkJam : 0 < kj) :
    StrictMonoOn (fun kc ↦ smuldersWaveSpeedParam vc kc kj) (Set.Ioo 0 kj) := by
  intro x hx y hy hxy; dsimp only; rw [smuldersWaveSpeedParam_def, smuldersWaveSpeedParam_def,
    div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
  have hdiff : vc * y * (kj - x) - vc * x * (kj - y) = vc * kj * (y - x) := by ring
  linarith [mul_pos (mul_pos hvCrit hkJam) (sub_pos.mpr hxy)]
end MultiClassSmulders
/-! ### Empirical Three-City and Three-Class Instantiation -/
/-- The three Indian six-lane divided highway study corridors calibrated in the paper. -/
inductive StudyLocation
  /-- Chennai intercity corridor segment. -/ | chennai
  /-- Surat intercity corridor segment. -/ | surat
  /-- Guwahati intercity corridor segment. -/ | guwahati
  deriving DecidableEq, Repr
/-- Exhaustive finite enumeration of `StudyLocation`. -/
instance : Fintype StudyLocation where
  elems := {.chennai, .surat, .guwahati}
  complete loc := by cases loc <;> simp
/-- The three aggregated vehicle classes categorized by physical footprint in mixed traffic. -/
inductive VehicleClass
  /-- Motorized two-wheelers (TWs). -/ | twoWheeler
  /-- Passenger cars. -/ | car
  /-- Heavy vehicles (buses, trucks, and light commercial vehicles). -/ | heavyVehicle
  deriving DecidableEq, Repr
/-- Exhaustive finite enumeration of `VehicleClass`. -/
instance : Fintype VehicleClass where
  elems := {.twoWheeler, .car, .heavyVehicle}
  complete cls := by cases cls <;> simp
/-- Theoretical jam areal density `1000` ($\mathrm{m}^2 / (\mathrm{km} \cdot \mathrm{m})$). -/
def empiricalJamDensity : ℝ := 1000
@[simp, grind =] theorem empiricalJamDensity_def : empiricalJamDensity = 1000 := by rfl
/-- Calibrated single-stream Smulders free-flow speed ($\mathrm{km}/\mathrm{hr}$). -/
def table3VMax : StudyLocation → ℝ | .chennai => 45 | .surat => 43.5 | .guwahati => 44.8
@[simp, grind =] theorem table3VMax_chennai : table3VMax .chennai = 45 := by rfl
@[simp, grind =] theorem table3VMax_surat : table3VMax .surat = 43.5 := by rfl
@[simp, grind =] theorem table3VMax_guwahati : table3VMax .guwahati = 44.8 := by rfl
/-- Calibrated single-stream Smulders critical speed ($\mathrm{km}/\mathrm{hr}$). -/
def table3VCrit : StudyLocation → ℝ | .chennai => 21 | .surat => 21 | .guwahati => 22.6
@[simp, grind =] theorem table3VCrit_chennai : table3VCrit .chennai = 21 := by rfl
@[simp, grind =] theorem table3VCrit_surat : table3VCrit .surat = 21 := by rfl
@[simp, grind =] theorem table3VCrit_guwahati : table3VCrit .guwahati = 22.6 := by rfl
/-- Calibrated single-stream Smulders critical areal density. -/
def table3KCrit : StudyLocation → ℝ | .chennai => 255 | .surat => 200 | .guwahati => 255
@[simp, grind =] theorem table3KCrit_chennai : table3KCrit .chennai = 255 := by rfl
@[simp, grind =] theorem table3KCrit_surat : table3KCrit .surat = 200 := by rfl
@[simp, grind =] theorem table3KCrit_guwahati : table3KCrit .guwahati = 255 := by rfl
/-- Printed single-stream Smulders congestion wave speed ($\mathrm{km}/\mathrm{hr}$). -/
def table3PrintedWaveSpeed : StudyLocation → ℝ | .chennai => 7.5 | .surat => 5.2 | .guwahati => 7.5
@[simp, grind =] theorem table3PrintedWaveSpeed_chennai :
    table3PrintedWaveSpeed .chennai = 7.5 := by rfl
@[simp, grind =] theorem table3PrintedWaveSpeed_surat :
    table3PrintedWaveSpeed .surat = 5.2 := by rfl
@[simp, grind =] theorem table3PrintedWaveSpeed_guwahati :
    table3PrintedWaveSpeed .guwahati = 7.5 := by rfl
/-- Exact single-stream Smulders congestion wave speed across the three study locations. -/
def table3ExactWaveSpeed (loc : StudyLocation) : ℝ :=
  smuldersWaveSpeedParam (table3VCrit loc) (table3KCrit loc) empiricalJamDensity
theorem table3ExactWaveSpeed_def (loc : StudyLocation) :
    table3ExactWaveSpeed loc =
      smuldersWaveSpeedParam (table3VCrit loc) (table3KCrit loc) empiricalJamDensity := by rfl
/-- All three cities satisfy `-ωA ≤ 2 * vCrit - vMax` for both exact and printed wave speeds. -/
theorem table3_concavity_slope_cond (loc : StudyLocation) :
    -table3ExactWaveSpeed loc ≤ 2 * table3VCrit loc - table3VMax loc ∧
      -table3PrintedWaveSpeed loc ≤ 2 * table3VCrit loc - table3VMax loc := by
  cases loc <;> norm_num [table3ExactWaveSpeed, smuldersWaveSpeedParam, empiricalJamDensity]
/-- The continuous single-stream Smulders flow curve is concave on `[0, empiricalJamDensity]`. -/
theorem concaveOn_table3ExactStreamFlow (loc : StudyLocation) :
    ConcaveOn ℝ (Set.Icc 0 empiricalJamDensity) (smuldersFlow (table3VMax loc) (table3VCrit loc)
      (table3KCrit loc) empiricalJamDensity (table3ExactWaveSpeed loc)) := by
  have hvMax : table3VCrit loc ≤ table3VMax loc := by cases loc <;> norm_num
  have hkCrit : 0 < table3KCrit loc := by cases loc <;> norm_num
  have hkJam : table3KCrit loc < empiricalJamDensity := by
    cases loc <;> norm_num [empiricalJamDensity]
  exact (concaveOn_smuldersFlow_Icc_iff hvMax hkCrit hkJam rfl).mpr
    (table3_concavity_slope_cond loc).1
/-- Calibrated class-specific Smulders free-flow speed `v_{f}^i` ($\mathrm{km}/\mathrm{hr}$). -/
def table4VMax : StudyLocation → VehicleClass → ℝ
  | .chennai, .twoWheeler => 49.5 | .surat, .twoWheeler => 48.4 | .guwahati, .twoWheeler => 48.8
  | .chennai, .car => 49 | .surat, .car => 48.8 | .guwahati, .car => 48.8
  | .chennai, .heavyVehicle => 49 | .surat, .heavyVehicle => 48.2
  | .guwahati, .heavyVehicle => 48.65
@[simp, grind =] theorem table4VMax_chennai_twoWheeler :
    table4VMax .chennai .twoWheeler = 49.5 := by rfl
@[simp, grind =] theorem table4VMax_surat_twoWheeler :
    table4VMax .surat .twoWheeler = 48.4 := by rfl
@[simp, grind =] theorem table4VMax_guwahati_twoWheeler :
    table4VMax .guwahati .twoWheeler = 48.8 := by rfl
@[simp, grind =] theorem table4VMax_chennai_car : table4VMax .chennai .car = 49 := by rfl
@[simp, grind =] theorem table4VMax_surat_car : table4VMax .surat .car = 48.8 := by rfl
@[simp, grind =] theorem table4VMax_guwahati_car : table4VMax .guwahati .car = 48.8 := by rfl
@[simp, grind =] theorem table4VMax_chennai_heavyVehicle :
    table4VMax .chennai .heavyVehicle = 49 := by rfl
@[simp, grind =] theorem table4VMax_surat_heavyVehicle :
    table4VMax .surat .heavyVehicle = 48.2 := by rfl
@[simp, grind =] theorem table4VMax_guwahati_heavyVehicle :
    table4VMax .guwahati .heavyVehicle = 48.65 := by rfl
/-- Calibrated class-specific Smulders critical speed `v_{cr}^i` ($\mathrm{km}/\mathrm{hr}$). -/
def table4VCrit : StudyLocation → VehicleClass → ℝ
  | .chennai, .twoWheeler => 29 | .surat, .twoWheeler => 19.5 | .guwahati, .twoWheeler => 29.4
  | .chennai, .car => 25 | .surat, .car => 19.7 | .guwahati, .car => 25.6
  | .chennai, .heavyVehicle => 23 | .surat, .heavyVehicle => 20 | .guwahati, .heavyVehicle => 30
@[simp, grind =] theorem table4VCrit_chennai_twoWheeler :
    table4VCrit .chennai .twoWheeler = 29 := by rfl
@[simp, grind =] theorem table4VCrit_surat_twoWheeler :
    table4VCrit .surat .twoWheeler = 19.5 := by rfl
@[simp, grind =] theorem table4VCrit_guwahati_twoWheeler :
    table4VCrit .guwahati .twoWheeler = 29.4 := by rfl
@[simp, grind =] theorem table4VCrit_chennai_car : table4VCrit .chennai .car = 25 := by rfl
@[simp, grind =] theorem table4VCrit_surat_car : table4VCrit .surat .car = 19.7 := by rfl
@[simp, grind =] theorem table4VCrit_guwahati_car : table4VCrit .guwahati .car = 25.6 := by rfl
@[simp, grind =] theorem table4VCrit_chennai_heavyVehicle :
    table4VCrit .chennai .heavyVehicle = 23 := by rfl
@[simp, grind =] theorem table4VCrit_surat_heavyVehicle :
    table4VCrit .surat .heavyVehicle = 20 := by rfl
@[simp, grind =] theorem table4VCrit_guwahati_heavyVehicle :
    table4VCrit .guwahati .heavyVehicle = 30 := by rfl
/-- Calibrated class-specific Smulders critical areal density `k_{a,cr}^i`. -/
def table4KCrit : StudyLocation → VehicleClass → ℝ
  | .chennai, .twoWheeler => 170 | .surat, .twoWheeler => 193 | .guwahati, .twoWheeler => 170
  | .chennai, .car => 200 | .surat, .car => 195 | .guwahati, .car => 195
  | .chennai, .heavyVehicle => 250 | .surat, .heavyVehicle => 210 | .guwahati, .heavyVehicle => 200
@[simp, grind =] theorem table4KCrit_chennai_twoWheeler :
    table4KCrit .chennai .twoWheeler = 170 := by rfl
@[simp, grind =] theorem table4KCrit_surat_twoWheeler :
    table4KCrit .surat .twoWheeler = 193 := by rfl
@[simp, grind =] theorem table4KCrit_guwahati_twoWheeler :
    table4KCrit .guwahati .twoWheeler = 170 := by rfl
@[simp, grind =] theorem table4KCrit_chennai_car : table4KCrit .chennai .car = 200 := by rfl
@[simp, grind =] theorem table4KCrit_surat_car : table4KCrit .surat .car = 195 := by rfl
@[simp, grind =] theorem table4KCrit_guwahati_car : table4KCrit .guwahati .car = 195 := by rfl
@[simp, grind =] theorem table4KCrit_chennai_heavyVehicle :
    table4KCrit .chennai .heavyVehicle = 250 := by rfl
@[simp, grind =] theorem table4KCrit_surat_heavyVehicle :
    table4KCrit .surat .heavyVehicle = 210 := by rfl
@[simp, grind =] theorem table4KCrit_guwahati_heavyVehicle :
    table4KCrit .guwahati .heavyVehicle = 200 := by rfl
/-- Printed class-specific Smulders congestion wave speed `ω_a^i` ($\mathrm{km}/\mathrm{hr}$). -/
def table4PrintedWaveSpeed : StudyLocation → VehicleClass → ℝ
  | .chennai, .twoWheeler => 5.94 | .surat, .twoWheeler => 4.66 | .guwahati, .twoWheeler => 6.02
  | .chennai, .car => 5.25 | .surat, .car => 4.77 | .guwahati, .car => 6.20
  | .chennai, .heavyVehicle => 7.67 | .surat, .heavyVehicle => 5.32
  | .guwahati, .heavyVehicle => 7.50
@[simp, grind =] theorem table4PrintedWaveSpeed_chennai_twoWheeler :
    table4PrintedWaveSpeed .chennai .twoWheeler = 5.94 := by rfl
@[simp, grind =] theorem table4PrintedWaveSpeed_surat_twoWheeler :
    table4PrintedWaveSpeed .surat .twoWheeler = 4.66 := by rfl
@[simp, grind =] theorem table4PrintedWaveSpeed_guwahati_twoWheeler :
    table4PrintedWaveSpeed .guwahati .twoWheeler = 6.02 := by rfl
/-- The printed table entry for cars in Chennai equals `21 / 4` (`5.25`). -/
@[simp, grind =] theorem table4PrintedWaveSpeed_chennai_car :
    table4PrintedWaveSpeed .chennai .car = 21 / 4 := by norm_num [table4PrintedWaveSpeed]
@[simp, grind =] theorem table4PrintedWaveSpeed_surat_car :
    table4PrintedWaveSpeed .surat .car = 4.77 := by rfl
@[simp, grind =] theorem table4PrintedWaveSpeed_guwahati_car :
    table4PrintedWaveSpeed .guwahati .car = 6.20 := by rfl
@[simp, grind =] theorem table4PrintedWaveSpeed_chennai_heavyVehicle :
    table4PrintedWaveSpeed .chennai .heavyVehicle = 7.67 := by rfl
@[simp, grind =] theorem table4PrintedWaveSpeed_surat_heavyVehicle :
    table4PrintedWaveSpeed .surat .heavyVehicle = 5.32 := by rfl
@[simp, grind =] theorem table4PrintedWaveSpeed_guwahati_heavyVehicle :
    table4PrintedWaveSpeed .guwahati .heavyVehicle = 7.50 := by rfl
/-- Exact class-specific Smulders congestion wave speed with `kJam = 1000`. -/
def table4ExactWaveSpeed (loc : StudyLocation) (cls : VehicleClass) : ℝ :=
  smuldersWaveSpeedParam (table4VCrit loc cls) (table4KCrit loc cls) 1000
theorem table4ExactWaveSpeed_def (loc : StudyLocation) (cls : VehicleClass) :
    table4ExactWaveSpeed loc cls =
      smuldersWaveSpeedParam (table4VCrit loc cls) (table4KCrit loc cls) 1000 := by rfl
/-- Every calibrated `(loc, cls)` pair satisfies `0 < vCrit < vMax` and `0 < kCrit < 1000`. -/
theorem table4_param_bounds (loc : StudyLocation) (cls : VehicleClass) :
    0 < table4VCrit loc cls ∧ table4VCrit loc cls < table4VMax loc cls ∧
      0 < table4KCrit loc cls ∧ table4KCrit loc cls < 1000 := by
  cases loc <;> cases cls <;> norm_num
/-- Critical-density ordering across all three cities: `twoWheeler < car < heavyVehicle`. -/
theorem table4KCrit_strict_order (loc : StudyLocation) :
    table4KCrit loc .twoWheeler < table4KCrit loc .car ∧
      table4KCrit loc .car < table4KCrit loc .heavyVehicle := by cases loc <;> norm_num
/-- Exact wave-speed ordering across all three cities: `twoWheeler < car < heavyVehicle`. -/
theorem table4ExactWaveSpeed_strict_order (loc : StudyLocation) :
    table4ExactWaveSpeed loc .twoWheeler < table4ExactWaveSpeed loc .car ∧
      table4ExactWaveSpeed loc .car < table4ExactWaveSpeed loc .heavyVehicle := by
  cases loc <;> norm_num [table4ExactWaveSpeed, smuldersWaveSpeedParam]
/-- For Chennai cars (`vCrit = 25`, `kCrit = 200`, `kJam = 1000`), exact wave speed is `25 / 4`. -/
theorem table4ExactWaveSpeed_chennai_car : table4ExactWaveSpeed .chennai .car = 25 / 4 := by
  norm_num [table4ExactWaveSpeed, smuldersWaveSpeedParam]
/-- Printed wave-speed entries in Surat and Guwahati satisfy `twoWheeler < car < heavyVehicle`. -/
theorem table4PrintedWaveSpeed_surat_and_guwahati_strict_order :
    (table4PrintedWaveSpeed .surat .twoWheeler < table4PrintedWaveSpeed .surat .car ∧
      table4PrintedWaveSpeed .surat .car < table4PrintedWaveSpeed .surat .heavyVehicle) ∧
    (table4PrintedWaveSpeed .guwahati .twoWheeler < table4PrintedWaveSpeed .guwahati .car ∧
      table4PrintedWaveSpeed .guwahati .car < table4PrintedWaveSpeed .guwahati .heavyVehicle) := by
  norm_num
/-- In Chennai, printed car wave speed (`5.25`) is below printed two-wheeler value (`5.94`). -/
theorem table4PrintedWaveSpeed_chennai_car_lt_twoWheeler :
    table4PrintedWaveSpeed .chennai .car < table4PrintedWaveSpeed .chennai .twoWheeler := by
  norm_num
end ArealContinuumTraffic
end
