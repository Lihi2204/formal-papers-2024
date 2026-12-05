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

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Papers.arxiv_2408_02353.FundamentalDiagrams

/-!
# Single-Stream and Multi-Class Cell Transmission Models for Areal Mixed Traffic

Godunov demand–supply fluxes for the single-stream Smulders fundamental diagram, Daganzo
priority-proportional multi-class merge rules, conservative cell updates on non-uniform highway
meshes, discrete vehicle-area conservation and `[0, kJam]` invariant-domain theorems, and platoon
dispersion / overtaking analysis from Section 4.3 and Section 4.3.1 of Nandan Maiti and Bhargava
Rama Chilukuri, *An areal continuum model for mixed traffic* (`arXiv:2408.02353v1`).

## Main declarations

* Single-stream Smulders CTM: `smuldersDemand`, `smuldersSupply`, `ctmInterfaceFlux`,
  `monotone_smuldersDemand`, `antitone_smuldersSupply`, `smuldersDemand_mem_Icc`,
  `smuldersSupply_mem_Icc`, `min_smuldersSupply_smuldersCapacity_eq_of_le_two_mul`,
  `ctmInterfaceFlux_smulders_self`, `ctmInterfaceFlux_smulders_eq_capacity`,
  `smuldersSupply_le_wave_mul_of_concave`, `conservativeUpdate_ctmInterfaceFlux_mem_Icc`,
  `iterate_conservativeUpdate_ctmInterfaceFlux_mem_Icc`, `printedSmuldersDemSupFlux`,
  `printedSmuldersDemSupFlux_kJam_zero_freeze`, `printedSmuldersDemSupFlux_lt_ctmInterfaceFlux`,
  `printedSmuldersDemSupFlux_chennai_stream`, `printedSmuldersDemSupFlux_table4_calibrated`.
* Multi-class merge & density shares: `IsFeasibleMergeFlow`, `carDensityShare`, `hvDensityShare`,
  `carDensityShare_add_hvDensityShare`, `printedMctmFlowCar`, `printedMctmFlowHV`,
  `printedMctmFlowCar_neg_of_supply_lt_hv_demand`, `printedMctmFlowCar_lt_prop_share`,
  `printedMctmFlow_chennai_platoon_neg`, `daganzoMergeFlowCar`, `daganzoMergeFlowHV`,
  `daganzoMergeFlow_add_eq_min`, `isFeasibleMergeFlow_daganzoMergeFlow_min`,
  `isFeasibleMergeFlow_daganzoMergeFlow`, `daganzoMergeFlow_eq_prop_share_of_unexhausted`,
  `daganzoMergeFlow_eq_spillover_of_car_exhausted`.
* Discrete cell update, conservation & dispersion: `printedMctmStep`, `mctmStep`,
  `mctmTotalDensity`, `printedMctmStep_isolated_platoon_backward`, `printedMctmStep_gt_kJam`,
  `mctmStep_const_length_eq_conservativeUpdate`, `sum_Icc_area_mctmStep`,
  `sum_Icc_area_mctmStep_eq_of_flux_eq`, `sum_Icc_area_mctmTotalDensity_mctmStep`,
  `mctmStep_invariant_domain`, `mctmCoupledStep`, `iterate_mctmCoupledStep_invariant_domain`,
  `carDensityShare_lt_downstream_of_faster`, `carDensityShare_tail_lt_of_faster`,
  `section4_chennai_superimposed_congested`, `section4_car_speed_gt_hv_iff`,
  `section4_chennai_dispersed_platoon_overtaking`.

## Source correspondence

* Staged source: `arXiv:2408.02353v1` (`cas-refs.tex`, lines 590–727).
* Section 4.3 & Section 4.3.1, single-stream CTM flux and `\eqref{eq:dem_sup}` (lines 643–656,
  Figure `\label{fig:godu}`): `smuldersDemand`, `smuldersSupply`, `ctmInterfaceFlux`,
  `monotone_smuldersDemand`, `antitone_smuldersSupply`,
  `min_smuldersSupply_smuldersCapacity_eq_of_le_two_mul`, `ctmInterfaceFlux_smulders_self`,
  `ctmInterfaceFlux_smulders_eq_capacity`, `conservativeUpdate_ctmInterfaceFlux_mem_Icc`,
  `iterate_conservativeUpdate_ctmInterfaceFlux_mem_Icc`, `printedSmuldersDemSupFlux`,
  `printedSmuldersDemSupFlux_lt_ctmInterfaceFlux`, `printedSmuldersDemSupFlux_kJam_zero_freeze`,
  `printedSmuldersDemSupFlux_chennai_stream`, `printedSmuldersDemSupFlux_table4_calibrated`.
* Section 4.3.1, `\eqref{eq:mc_ctm_1}`, `\eqref{eq:mc_ctm3}`, `\eqref{eq:mc_ctm4}` (lines 657–690,
  Figure `\label{fig:mc_ctm}`): `IsFeasibleMergeFlow`, `carDensityShare`, `hvDensityShare`,
  `carDensityShare_add_hvDensityShare`, `printedMctmFlowCar`, `printedMctmFlowHV`,
  `printedMctmFlowCar_neg_of_supply_lt_hv_demand`, `printedMctmFlowHV_neg_of_supply_lt_car_demand`,
  `printedMctmFlowCar_lt_prop_share`, `printedMctmFlowCar_eq_sub_and_lt_prop_share`,
  `printedMctmFlow_chennai_platoon_neg`, `daganzoMergeFlowCar`, `daganzoMergeFlowHV`,
  `daganzoMergeFlow_add_eq_min`, `isFeasibleMergeFlow_daganzoMergeFlow_min`,
  `isFeasibleMergeFlow_daganzoMergeFlow`, `daganzoMergeFlow_eq_prop_share_of_unexhausted`,
  `daganzoMergeFlow_eq_spillover_of_car_exhausted`, `daganzoMergeFlow_eq_spillover_of_hv_exhausted`.
* Section 4.3.1, `\eqref{eq:mc_ctm5}` and platoon dispersion / overtaking (lines 691–726,
  Figure `\label{fig:mc_ctm_exp}`): `printedMctmStep`, `mctmStep`, `mctmTotalDensity`,
  `printedMctmStep_isolated_platoon_backward`, `printedMctmStep_gt_kJam`,
  `mctmStep_const_length_eq_conservativeUpdate`, `sum_Icc_area_mctmStep`,
  `sum_Icc_area_mctmStep_eq_of_flux_eq`, `sum_Icc_area_mctmTotalDensity_mctmStep`,
  `mctmStep_invariant_domain`, `mctmCoupledStep`, `iterate_mctmCoupledStep_invariant_domain`,
  `carDensityShare_lt_downstream_of_faster`, `carDensityShare_tail_lt_of_faster`,
  `section4_chennai_superimposed_congested`, `section4_car_speed_gt_hv_iff`,
  `section4_chennai_dispersed_platoon_overtaking`.

## Formalization Notes

* Statement discrepancy in `\eqref{eq:dem_sup}`: prints raw flow `v(k_{a,j-1}) k_{a,j-1}`
  (`printedSmuldersDemSupFlux`) instead of saturated Figure `\label{fig:godu}` demand
  (`smuldersDemand`), vanishing at `(kJam, 0)` (`printedSmuldersDemSupFlux_kJam_zero_freeze`).
* Statement discrepancy in `\eqref{eq:mc_ctm3}`: prints a four-way `min` (`printedMctmFlowCar`)
  instead of Daganzo's median (`daganzoMergeFlowCar`), yielding negative flow for `μMix < lamHV`
  (`printedMctmFlowCar_neg_of_supply_lt_hv_demand`, `printedMctmFlow_chennai_platoon_neg`).
* Statement discrepancy in `\eqref{eq:mc_ctm5}`a–b: writes `q_{a,j+1} - q_{a,j}`
  (`printedMctmStep`) instead of `q_{a,j-1} - q_{a,j}` (`mctmStep`), shifting isolated platoons
  upstream (`printedMctmStep_isolated_platoon_backward`) and exceeding `kJam`
  (`printedMctmStep_gt_kJam`).
-/

public section
noncomputable section
namespace ArealContinuumTraffic

/-! ### Section 4.3: Single-Stream Smulders Demand–Supply CTM Flux -/

/-- Godunov sending (demand) function for the Smulders fundamental diagram, following
`smuldersFlow` on `[0, smuldersCapacityDensity]` and saturating at `smuldersCapacity` above
capacity density. -/
def smuldersDemand (vMax vCrit kCrit kJam ωA kA : ℝ) : ℝ :=
  if kA ≤ smuldersCapacityDensity vMax vCrit kCrit then
    smuldersFlow vMax vCrit kCrit kJam ωA (max 0 kA)
  else smuldersCapacity vMax vCrit kCrit
theorem smuldersDemand_def (vf vc kc kj w k : ℝ) :
    smuldersDemand vf vc kc kj w k =
      if k ≤ smuldersCapacityDensity vf vc kc then smuldersFlow vf vc kc kj w (max 0 k)
      else smuldersCapacity vf vc kc := by rfl
/-- Godunov receiving (supply) function for the Smulders fundamental diagram, constant at
`smuldersCapacity` up to capacity density and following `smuldersFlow` down to `0` at `kJam` above
capacity density. -/
def smuldersSupply (vMax vCrit kCrit kJam ωA kA : ℝ) : ℝ :=
  if kA ≤ smuldersCapacityDensity vMax vCrit kCrit then smuldersCapacity vMax vCrit kCrit
  else smuldersFlow vMax vCrit kCrit kJam ωA (min kJam kA)
theorem smuldersSupply_def (vf vc kc kj w k : ℝ) :
    smuldersSupply vf vc kc kj w k =
      if k ≤ smuldersCapacityDensity vf vc kc then smuldersCapacity vf vc kc
      else smuldersFlow vf vc kc kj w (min kj k) := by rfl
/-- Cell Transmission Model (Godunov) interface numerical flux
`min (demand kUp) (min (supply kDown) qMax)`. -/
def ctmInterfaceFlux (demand supply : ℝ → ℝ) (qMax kUp kDown : ℝ) : ℝ :=
  min (demand kUp) (min (supply kDown) qMax)
theorem ctmInterfaceFlux_def (d s : ℝ → ℝ) (qm ku kd : ℝ) :
    ctmInterfaceFlux d s qm ku kd = min (d ku) (min (s kd) qm) := by rfl

section SingleStreamCTM
variable {vMax vCrit kCrit kJam ωA kA : ℝ}
@[simp, grind =] theorem le_ctmInterfaceFlux_iff {d s : ℝ → ℝ} {qm ku kd c : ℝ} :
    c ≤ ctmInterfaceFlux d s qm ku kd ↔ c ≤ d ku ∧ c ≤ s kd ∧ c ≤ qm := by
  rw [ctmInterfaceFlux_def, le_min_iff, le_min_iff]
/-- Uncongested formula for `smuldersDemand` up to `smuldersCapacityDensity`. -/
theorem smuldersDemand_of_le (hk : kA ≤ smuldersCapacityDensity vMax vCrit kCrit) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA =
      smuldersFlow vMax vCrit kCrit kJam ωA (max 0 kA) := by
  exact ite_eq_left_iff.mpr fun hc ↦ absurd hk hc
/-- On `[0, smuldersCapacityDensity]`, `smuldersDemand` coincides with `smuldersFlow`. -/
theorem smuldersDemand_of_nonneg_of_le (hk0 : 0 ≤ kA)
    (hk : kA ≤ smuldersCapacityDensity vMax vCrit kCrit) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA = smuldersFlow vMax vCrit kCrit kJam ωA kA := by
  rw [smuldersDemand_of_le hk, max_eq_right hk0]
/-- Above `smuldersCapacityDensity`, `smuldersDemand` saturates at `smuldersCapacity`. -/
theorem smuldersDemand_of_gt (hk : smuldersCapacityDensity vMax vCrit kCrit < kA) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA = smuldersCapacity vMax vCrit kCrit := by
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le_of_gt hk)
private lemma smuldersDemand_eq_flow_clamp (kJam ωA kA : ℝ) (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) : smuldersDemand vMax vCrit kCrit kJam ωA kA =
      smuldersFlow vMax vCrit kCrit kJam ωA
        (min (smuldersCapacityDensity vMax vCrit kCrit) (max 0 kA)) := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  by_cases hk : kA ≤ smuldersCapacityDensity vMax vCrit kCrit
  · rw [smuldersDemand_of_le hk, min_eq_right (max_le hcap.1 hk)]
  · have hgt := lt_of_not_ge hk
    rw [smuldersDemand_of_gt hgt, max_eq_right (hcap.1.trans hgt.le), min_eq_left hgt.le,
      smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
/-- For `smuldersCapacityDensity ≤ kA`, `smuldersDemand` equals `smuldersCapacity`. -/
theorem smuldersDemand_of_ge (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hk : smuldersCapacityDensity vMax vCrit kCrit ≤ kA) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA = smuldersCapacity vMax vCrit kCrit := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  rw [smuldersDemand_eq_flow_clamp kJam ωA kA hvCrit hkCrit, max_eq_right (hcap.1.trans hk),
    min_eq_left hk, smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
/-- Up to `smuldersCapacityDensity`, `smuldersSupply` equals `smuldersCapacity`. -/
theorem smuldersSupply_of_le (hk : kA ≤ smuldersCapacityDensity vMax vCrit kCrit) :
    smuldersSupply vMax vCrit kCrit kJam ωA kA = smuldersCapacity vMax vCrit kCrit := by
  exact ite_eq_left_iff.mpr fun hc ↦ absurd hk hc
/-- Above `smuldersCapacityDensity`, `smuldersSupply` follows `smuldersFlow` clamped at `kJam`. -/
theorem smuldersSupply_of_gt (hk : smuldersCapacityDensity vMax vCrit kCrit < kA) :
    smuldersSupply vMax vCrit kCrit kJam ωA kA =
      smuldersFlow vMax vCrit kCrit kJam ωA (min kJam kA) := by
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le_of_gt hk)
private lemma smuldersSupply_eq_flow_clamp (vMax ωA kA : ℝ) (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam) : smuldersSupply vMax vCrit kCrit kJam ωA kA =
      smuldersFlow vMax vCrit kCrit kJam ωA
        (max (smuldersCapacityDensity vMax vCrit kCrit) (min kJam kA)) := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  by_cases hk : kA ≤ smuldersCapacityDensity vMax vCrit kCrit
  · rw [smuldersSupply_of_le hk, max_eq_left ((min_le_right _ _).trans hk),
      smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
  · have hgt := lt_of_not_ge hk
    rw [smuldersSupply_of_gt hgt, max_eq_right (le_min (hcap.2.trans hkJam.le) hgt.le)]
/-- On `[smuldersCapacityDensity, kJam]`, `smuldersSupply` coincides with `smuldersFlow`. -/
theorem smuldersSupply_of_ge_of_le (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hk1 : smuldersCapacityDensity vMax vCrit kCrit ≤ kA) (hk2 : kA ≤ kJam) :
    smuldersSupply vMax vCrit kCrit kJam ωA kA = smuldersFlow vMax vCrit kCrit kJam ωA kA := by
  rcases eq_or_lt_of_le hk1 with rfl | hlt
  · rw [smuldersSupply_of_le le_rfl,
      ← smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
  · rw [smuldersSupply_of_gt hlt, min_eq_right hk2]
/-- `smuldersDemand` is globally nondecreasing on `ℝ` for `0 < vCrit ≤ vMax` and `0 < kCrit`. -/
theorem monotone_smuldersDemand (kJam ωA : ℝ) (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) : Monotone (smuldersDemand vMax vCrit kCrit kJam ωA) := fun x y hxy ↦ by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  rw [smuldersDemand_eq_flow_clamp kJam ωA x hvCrit hkCrit,
    smuldersDemand_eq_flow_clamp kJam ωA y hvCrit hkCrit]
  exact (strictMonoOn_smuldersFlow_Icc kJam ωA hvCrit hvMax hkCrit).monotoneOn
    ⟨le_min hcap.1 (le_max_left _ _), min_le_left _ _⟩
    ⟨le_min hcap.1 (le_max_left _ _), min_le_left _ _⟩ (min_le_min_left _ (max_le_max_left 0 hxy))
/-- `smuldersSupply` is globally nonincreasing on `ℝ` for continuous Smulders wave speed `ωA`. -/
theorem antitone_smuldersSupply (vMax : ℝ) (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    Antitone (smuldersSupply vMax vCrit kCrit kJam ωA) := fun x y hxy ↦ by
  have hcap_lt := (smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit).2.trans_lt hkJam
  rw [smuldersSupply_eq_flow_clamp vMax ωA x hvCrit hkCrit hkJam,
    smuldersSupply_eq_flow_clamp vMax ωA y hvCrit hkCrit hkJam]
  exact (strictAntiOn_smuldersFlow_Icc vMax hvCrit hkCrit hkJam hωA).antitoneOn
    ⟨le_max_left _ _, max_le hcap_lt.le (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hcap_lt.le (min_le_left _ _)⟩
    (max_le_max_left _ (min_le_min_left kJam hxy))
/-- For every `kA : ℝ`, `smuldersDemand` lies in `[0, smuldersCapacity vMax vCrit kCrit]`. -/
theorem smuldersDemand_mem_Icc (kJam ωA kA : ℝ) (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA ∈
      Set.Icc 0 (smuldersCapacity vMax vCrit kCrit) := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  have hm := (strictMonoOn_smuldersFlow_Icc kJam ωA hvCrit hvMax hkCrit).monotoneOn
  rw [smuldersDemand_eq_flow_clamp kJam ωA kA hvCrit hkCrit]
  have hmem : min (smuldersCapacityDensity vMax vCrit kCrit) (max 0 kA) ∈
      Set.Icc 0 (smuldersCapacityDensity vMax vCrit kCrit) :=
    ⟨le_min hcap.1 (le_max_left _ _), min_le_left _ _⟩
  exact ⟨by simpa [smuldersFlow_zero] using hm ⟨le_rfl, hcap.1⟩ hmem hmem.1, (hm hmem
    ⟨hcap.1, le_rfl⟩ hmem.2).trans_eq (smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit
      hkCrit)⟩
/-- Nonnegativity of `smuldersDemand` (`0 < vCrit ≤ vMax`, `0 < kCrit`). -/
theorem smuldersDemand_nonneg (kJam ωA kA : ℝ) (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) : 0 ≤ smuldersDemand vMax vCrit kCrit kJam ωA kA :=
  (smuldersDemand_mem_Icc kJam ωA kA hvCrit hvMax hkCrit).1
/-- Capacity upper bound for `smuldersDemand` (`0 < vCrit ≤ vMax`, `0 < kCrit`). -/
theorem smuldersDemand_le_smuldersCapacity (kJam ωA kA : ℝ) (hvCrit : 0 < vCrit)
    (hvMax : vCrit ≤ vMax) (hkCrit : 0 < kCrit) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA ≤ smuldersCapacity vMax vCrit kCrit :=
  (smuldersDemand_mem_Icc kJam ωA kA hvCrit hvMax hkCrit).2
/-- For every `kA : ℝ`, `smuldersSupply` lies in `[0, smuldersCapacity vMax vCrit kCrit]`. -/
theorem smuldersSupply_mem_Icc (vMax kA : ℝ) (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    smuldersSupply vMax vCrit kCrit kJam ωA kA ∈
      Set.Icc 0 (smuldersCapacity vMax vCrit kCrit) := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  have ha := (strictAntiOn_smuldersFlow_Icc vMax hvCrit hkCrit hkJam hωA).antitoneOn
  rw [smuldersSupply_eq_flow_clamp vMax ωA kA hvCrit hkCrit hkJam]
  have hmem : max (smuldersCapacityDensity vMax vCrit kCrit) (min kJam kA) ∈
      Set.Icc (smuldersCapacityDensity vMax vCrit kCrit) kJam :=
    ⟨le_max_left _ _, max_le (hcap.2.trans hkJam.le) (min_le_left _ _)⟩
  have hlow := ha hmem ⟨hcap.2.trans hkJam.le, le_rfl⟩ hmem.2
  rw [smuldersFlow_kJam hkCrit.le hkJam] at hlow
  exact ⟨hlow, (ha ⟨le_rfl, hcap.2.trans hkJam.le⟩ hmem hmem.1).trans_eq
    (smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit)⟩
/-- Nonnegativity of `smuldersSupply` for continuous Smulders wave speed `ωA`. -/
theorem smuldersSupply_nonneg (vMax kA : ℝ) (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    0 ≤ smuldersSupply vMax vCrit kCrit kJam ωA kA :=
  (smuldersSupply_mem_Icc vMax kA hvCrit hkCrit hkJam hωA).1
/-- Capacity upper bound for `smuldersSupply` for continuous Smulders wave speed `ωA`. -/
theorem smuldersSupply_le_smuldersCapacity (vMax kA : ℝ) (hvCrit : 0 < vCrit) (hkCrit : 0 < kCrit)
    (hkJam : kCrit < kJam) (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) :
    smuldersSupply vMax vCrit kCrit kJam ωA kA ≤ smuldersCapacity vMax vCrit kCrit :=
  (smuldersSupply_mem_Icc vMax kA hvCrit hkCrit hkJam hωA).2
/-- Supply-cap agreement with `min ((kJam - kA) * ωA) smuldersCapacity` on `[0, kJam]` when
`vMax ≤ 2 * vCrit`. -/
theorem min_smuldersSupply_smuldersCapacity_eq_of_le_two_mul (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (h2 : vMax ≤ 2 * vCrit)
    (hkA : kA ∈ Set.Icc 0 kJam) :
    min (smuldersSupply vMax vCrit kCrit kJam ωA kA) (smuldersCapacity vMax vCrit kCrit) =
      min ((kJam - kA) * ωA) (smuldersCapacity vMax vCrit kCrit) := by
  rw [min_eq_left (smuldersSupply_le_smuldersCapacity vMax kA hvCrit hkCrit hkJam hωA)]
  have hsub : 0 < kJam - kCrit := sub_pos.mpr hkJam
  have hωpos : 0 < ωA := by rw [hωA, smuldersWaveSpeedParam_def]; positivity
  have hcap_den : smuldersCapacityDensity vMax vCrit kCrit = kCrit := by
    rw [smuldersCapacityDensity_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc
  have hcap_val : smuldersCapacity vMax vCrit kCrit = vCrit * kCrit := by
    rw [smuldersCapacity_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc
  have hcrit_prod : (kJam - kCrit) * ωA = vCrit * kCrit := by
    rw [hωA, smuldersWaveSpeedParam_def, mul_div_cancel₀ _ hsub.ne']
  rcases le_or_gt kA kCrit with hle | hgt
  · rw [smuldersSupply_of_le (hcap_den.symm ▸ hle), hcap_val, min_eq_right]; nlinarith [hkA.1]
  · rw [smuldersSupply_of_gt (hcap_den.symm ▸ hgt), min_eq_right hkA.2,
      smuldersFlow_of_lt hkCrit.le hgt, hcap_val, mul_comm ωA, min_eq_left]; nlinarith
/-- Consistency of the Smulders CTM numerical flux on `[0, kJam]`. -/
theorem ctmInterfaceFlux_smulders_self (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hkA : kA ∈ Set.Icc 0 kJam) :
    ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
      (smuldersSupply vMax vCrit kCrit kJam ωA) (smuldersCapacity vMax vCrit kCrit) kA kA =
      smuldersFlow vMax vCrit kCrit kJam ωA kA := by
  have hle_cap := smuldersFlow_le_smuldersCapacity hvCrit hvMax hkCrit hkJam hωA hkA
  rw [ctmInterfaceFlux_def]; by_cases hle : kA ≤ smuldersCapacityDensity vMax vCrit kCrit
  · rw [smuldersDemand_of_nonneg_of_le hkA.1 hle, smuldersSupply_of_le hle, min_self,
      min_eq_left hle_cap]
  · have hgt : smuldersCapacityDensity vMax vCrit kCrit < kA := lt_of_not_ge hle
    rw [smuldersDemand_of_gt hgt, smuldersSupply_of_ge_of_le hvCrit hkCrit hgt.le hkA.2,
      min_eq_left hle_cap, min_eq_right hle_cap]
/-- Queue discharge at full capacity when `kUp ∈ [smuldersCapacityDensity, kJam]` and
`kDown ∈ [0, smuldersCapacityDensity]`. -/
theorem ctmInterfaceFlux_smulders_eq_capacity {kUp kDown : ℝ} (kJam ωA : ℝ) (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) (hkUp : kUp ∈ Set.Icc (smuldersCapacityDensity vMax vCrit kCrit) kJam)
    (hkDown : kDown ∈ Set.Icc 0 (smuldersCapacityDensity vMax vCrit kCrit)) :
    ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
      (smuldersSupply vMax vCrit kCrit kJam ωA) (smuldersCapacity vMax vCrit kCrit) kUp kDown =
      smuldersCapacity vMax vCrit kCrit := by
  rw [ctmInterfaceFlux_def, smuldersDemand_of_ge hvCrit hkCrit hkUp.1,
    smuldersSupply_of_le hkDown.2, min_self, min_self]
/-- Free-flow linear upper bound `smuldersDemand ≤ vMax * kA` for `0 ≤ kA`. -/
theorem smuldersDemand_le_vMax_mul (kJam ωA : ℝ) (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkA : 0 ≤ kA) :
    smuldersDemand vMax vCrit kCrit kJam ωA kA ≤ vMax * kA := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  have hcoef : 0 ≤ (vMax - vCrit) / kCrit := div_nonneg (sub_nonneg.mpr hvMax) hkCrit.le
  rw [smuldersDemand_eq_flow_clamp kJam ωA kA hvCrit hkCrit, max_eq_right hkA]
  set y := min (smuldersCapacityDensity vMax vCrit kCrit) kA
  rw [smuldersFlow_of_nonneg_of_le (le_min hcap.1 hkA) ((min_le_left _ _).trans hcap.2)]
  nlinarith [mul_nonneg hcoef (sq_nonneg y), min_le_right (smuldersCapacityDensity vMax vCrit kCrit)
    kA]
private lemma smuldersFlow_kCrit_sub_free {y : ℝ} (hvMax : vCrit ≤ vMax) (hkCrit : 0 < kCrit)
    (hy0 : 0 ≤ y) (hyc : y ≤ kCrit) :
    smuldersFlow vMax vCrit kCrit kJam ωA kCrit - smuldersFlow vMax vCrit kCrit kJam ωA y =
      (kCrit - y) * (vMax - (vMax - vCrit) / kCrit * (y + kCrit)) ∧
      2 * vCrit - vMax ≤ vMax - (vMax - vCrit) / kCrit * (y + kCrit) := by
  refine ⟨by rw [smuldersFlow_of_nonneg_of_le hkCrit.le le_rfl,
    smuldersFlow_of_nonneg_of_le hy0 hyc]; ring, ?_⟩
  have hcoef : 0 ≤ (vMax - vCrit) / kCrit := div_nonneg (sub_nonneg.mpr hvMax) hkCrit.le
  have hmul := mul_le_mul_of_nonneg_left (by linarith : y + kCrit ≤ 2 * kCrit) hcoef
  have htwo : (vMax - vCrit) / kCrit * (2 * kCrit) = 2 * (vMax - vCrit) := by
    field_simp [hkCrit.ne']
  linarith
private lemma mul_smuldersSupply_le_of_bounds {a : ℝ} {g : ℝ → ℝ} (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) (hg : Antitone g)
    (hfree : ∀ {y}, 0 ≤ y → y ≤ kCrit → a * smuldersFlow vMax vCrit kCrit kJam ωA y ≤ g y)
    (hcong : ∀ {y}, kCrit < y → y ≤ kJam → a * (ωA * (kJam - y)) ≤ g y) (hkJ : kA ≤ kJam) :
    a * smuldersSupply vMax vCrit kCrit kJam ωA kA ≤ g kA := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  by_cases hle : kA ≤ smuldersCapacityDensity vMax vCrit kCrit
  · rw [smuldersSupply_of_le hle, ← smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
    exact (hfree hcap.1 hcap.2).trans (hg hle)
  · have hgt : smuldersCapacityDensity vMax vCrit kCrit < kA := lt_of_not_ge hle
    rw [smuldersSupply_of_ge_of_le hvCrit hkCrit hgt.le hkJ]
    rcases le_or_gt kA kCrit with hyc | hygt
    · exact hfree (hcap.1.trans hgt.le) hyc
    · rw [smuldersFlow_of_lt hkCrit.le hygt]; exact hcong hygt hkJ
/-- Under concavity `-ωA ≤ 2 * vCrit - vMax`, `smuldersSupply ≤ ωA * (kJam - kA)` for
`kA ≤ kJam`. -/
theorem smuldersSupply_le_wave_mul_of_concave (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hconc : -ωA ≤ 2 * vCrit - vMax)
    (hkA : kA ≤ kJam) : smuldersSupply vMax vCrit kCrit kJam ωA kA ≤ ωA * (kJam - kA) := by
  have hsub : 0 < kJam - kCrit := sub_pos.mpr hkJam
  have hωpos : 0 < ωA := by rw [hωA, smuldersWaveSpeedParam_def]; positivity
  have hcrit : smuldersFlow vMax vCrit kCrit kJam ωA kCrit = ωA * (kJam - kCrit) := by
    rw [smuldersFlow_kCrit hkCrit, hωA, smuldersWaveSpeedParam_def, div_mul_cancel₀ _ hsub.ne']
  simpa using mul_smuldersSupply_le_of_bounds (a := 1) (g := fun y ↦ ωA * (kJam - y)) hvCrit hkCrit
    (fun _ _ hxy ↦ by nlinarith)
    (fun {y} hy0 hyc ↦ by
      obtain ⟨hd, hsl⟩ := smuldersFlow_kCrit_sub_free (kJam := kJam) (ωA := ωA) hvMax hkCrit hy0 hyc
      linarith [mul_le_mul_of_nonneg_left (hconc.trans hsl) (sub_nonneg.mpr hyc)])
    (fun {_} _ _ ↦ by linarith) hkA
private lemma add_mul_smuldersSupply_le_kJam {c : ℝ} (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hc0 : 0 ≤ c) (hcv : c * vMax ≤ 1)
    (hcω : c * ωA ≤ 1) (hkA : kA ∈ Set.Icc 0 kJam) :
    kA + c * smuldersSupply vMax vCrit kCrit kJam ωA kA ≤ kJam := by
  have hsub : 0 < kJam - kCrit := sub_pos.mpr hkJam
  have hcrit : smuldersFlow vMax vCrit kCrit kJam ωA kCrit = ωA * (kJam - kCrit) := by
    rw [smuldersFlow_kCrit hkCrit, hωA, smuldersWaveSpeedParam_def, div_mul_cancel₀ _ hsub.ne']
  have hle := mul_smuldersSupply_le_of_bounds (a := c) (g := fun y ↦ kJam - y) hvCrit hkCrit
    (fun _ _ hxy ↦ by linarith)
    (fun {y} hy0 hyc ↦ by
      obtain ⟨hd, hsl⟩ := smuldersFlow_kCrit_sub_free (kJam := kJam) (ωA := ωA) hvMax hkCrit hy0 hyc
      have hf : smuldersFlow vMax vCrit kCrit kJam ωA y -
          smuldersFlow vMax vCrit kCrit kJam ωA kCrit ≤ (kCrit - y) * vMax := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : -vMax ≤ 2 * vCrit - vMax)
          (sub_nonneg.mpr hyc), mul_le_mul_of_nonneg_left hsl (sub_nonneg.mpr hyc)]
      have hcm := mul_le_mul_of_nonneg_left hf hc0
      rw [hcrit] at hcm; nlinarith [mul_le_mul_of_nonneg_right hcv (sub_nonneg.mpr hyc)])
    (fun {y} _ hyJ ↦ by nlinarith) hkA.2
  linarith
private lemma div_mul_le_of_cfl {dt l q v k : ℝ} (hdt : 0 ≤ dt) (hl : 0 < l) (hk : 0 ≤ k)
    (hq : q ≤ v * k) (hcfl : dt * v ≤ l) : dt / l * q ≤ k := by
  have hcv : dt / l * v ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hl]; exact hcfl
  calc dt / l * q ≤ dt / l * (v * k) := mul_le_mul_of_nonneg_left hq (div_nonneg hdt hl.le)
    _ = (dt / l * v) * k := by ring
    _ ≤ 1 * k := mul_le_mul_of_nonneg_right hcv hk
    _ = k := one_mul _
/-- Invariant domain `[0, kJam]` for the single-stream Smulders CTM update under CFL conditions
`dt * vMax ≤ dx` and `dt * ωA ≤ dx`. -/
theorem conservativeUpdate_ctmInterfaceFlux_mem_Icc {dt dx : ℝ} {k : ℤ → ℝ}
    (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax) (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hk : ∀ j, k j ∈ Set.Icc 0 kJam)
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcflV : dt * vMax ≤ dx) (hcflW : dt * ωA ≤ dx) (j : ℤ) :
    NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx k
      (fun i ↦ ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
        (smuldersSupply vMax vCrit kCrit kJam ωA)
        (smuldersCapacity vMax vCrit kCrit) (k i) (k (i + 1))) j ∈ Set.Icc 0 kJam := by
  let F : ℤ → ℝ := fun i ↦ ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
    (smuldersSupply vMax vCrit kCrit kJam ωA) (smuldersCapacity vMax vCrit kCrit) (k i) (k (i + 1))
  have hc0 : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hcv : dt / dx * vMax ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hdx]; exact hcflV
  have hcω : dt / dx * ωA ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hdx]; exact hcflW
  have hF_nonneg : ∀ i, 0 ≤ F i := fun i ↦ by
    dsimp [F]; rw [le_ctmInterfaceFlux_iff]
    exact ⟨smuldersDemand_nonneg kJam ωA (k i) hvCrit hvMax hkCrit,
      smuldersSupply_nonneg vMax (k (i + 1)) hvCrit hkCrit hkJam hωA,
      (smuldersDemand_nonneg kJam ωA 0 hvCrit hvMax hkCrit).trans
        (smuldersDemand_le_smuldersCapacity kJam ωA 0 hvCrit hvMax hkCrit)⟩
  have hF_out : F j ≤ vMax * k j := (min_le_left _ _).trans
    (smuldersDemand_le_vMax_mul kJam ωA hvCrit hvMax hkCrit (hk j).1)
  have hF_in : F (j - 1) ≤ smuldersSupply vMax vCrit kCrit kJam ωA (k j) := by
    dsimp [F]; rw [sub_add_cancel, ctmInterfaceFlux_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  rw [NumericalAnalysis.FiniteVolume.conservativeUpdate_def, smul_eq_mul]
  change k j - dt / dx * (F j - F (j - 1)) ∈ Set.Icc 0 kJam
  refine ⟨by nlinarith [div_mul_le_of_cfl hdt hdx (hk j).1 hF_out hcflV, hF_nonneg (j - 1)], ?_⟩
  nlinarith [(add_le_add_right (mul_le_mul_of_nonneg_left hF_in hc0) _).trans
    (add_mul_smuldersSupply_le_kJam hvCrit hvMax hkCrit hkJam hωA hc0 hcv hcω (hk j)), hF_nonneg j]
/-- Multi-step `[0, kJam]` invariance for `n` iterated single-stream Smulders CTM updates. -/
theorem iterate_conservativeUpdate_ctmInterfaceFlux_mem_Icc {dt dx : ℝ} {k : ℤ → ℝ}
    (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax) (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam) (hk : ∀ j, k j ∈ Set.Icc 0 kJam)
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcflV : dt * vMax ≤ dx) (hcflW : dt * ωA ≤ dx) (n : ℕ) (j : ℤ) :
    ((fun u ↦ NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx u
      (fun i ↦ ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
        (smuldersSupply vMax vCrit kCrit kJam ωA)
        (smuldersCapacity vMax vCrit kCrit) (u i) (u (i + 1))))^[n] k) j ∈ Set.Icc 0 kJam := by
  induction n generalizing j with
  | zero => exact hk j
  | succ n ih =>
    simpa [Function.iterate_succ_apply'] using conservativeUpdate_ctmInterfaceFlux_mem_Icc hvCrit
      hvMax hkCrit hkJam hωA ih hdt hdx hcflV hcflW j
end SingleStreamCTM

/-! ### Statement Discrepancy in `\eqref{eq:dem_sup}`: Literal Printed Smulders Flux -/
/-- Literal printed single-stream demand–supply formula
`min (v(kUp) * kUp) (min ((kJam - kDown) * ωA) qMax)`. -/
def printedSmuldersDemSupFlux (vMax vCrit kCrit kJam ωA qMax kUp kDown : ℝ) : ℝ :=
  min (smuldersSpeed vMax vCrit kCrit kJam ωA kUp * kUp) (min ((kJam - kDown) * ωA) qMax)
theorem printedSmuldersDemSupFlux_def (vf vc kc kj w qm ku kd : ℝ) :
    printedSmuldersDemSupFlux vf vc kc kj w qm ku kd =
      min (smuldersSpeed vf vc kc kj w ku * ku) (min ((kj - kd) * w) qm) := by rfl
section PrintedDemSupDiscrepancy
variable {vMax vCrit kCrit kJam ωA qMax : ℝ}
/-- For `kUp ∈ (kCrit, kJam]` and `kDown ∈ [0, smuldersCapacityDensity]`,
`printedSmuldersDemSupFlux` strictly undercuts `ctmInterfaceFlux`. -/
theorem printedSmuldersDemSupFlux_lt_ctmInterfaceFlux {kUp kDown : ℝ} (hvCrit : 0 < vCrit)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam)
    (hqMax : qMax = smuldersCapacity vMax vCrit kCrit) (hkUp : kUp ∈ Set.Ioc kCrit kJam)
    (hkDown : kDown ∈ Set.Icc 0 (smuldersCapacityDensity vMax vCrit kCrit)) :
    printedSmuldersDemSupFlux vMax vCrit kCrit kJam ωA qMax kUp kDown <
      ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
        (smuldersSupply vMax vCrit kCrit kJam ωA) qMax kUp kDown := by
  have hcap := smuldersCapacityDensity_mem_Icc (vMax := vMax) hvCrit hkCrit
  have hlt_cap : smuldersFlow vMax vCrit kCrit kJam ωA kUp < smuldersCapacity vMax vCrit kCrit := by
    rw [← smuldersFlow_smuldersCapacityDensity vMax kJam ωA hvCrit hkCrit]
    exact strictAntiOn_smuldersFlow_Icc vMax hvCrit hkCrit hkJam hωA
      ⟨le_rfl, hcap.2.trans hkJam.le⟩ ⟨hcap.2.trans hkUp.1.le, hkUp.2⟩ (hcap.2.trans_lt hkUp.1)
  rw [hqMax, ctmInterfaceFlux_smulders_eq_capacity kJam ωA hvCrit hkCrit
    ⟨hcap.2.trans hkUp.1.le, hkUp.2⟩ hkDown, printedSmuldersDemSupFlux_def]
  exact (min_le_left _ _).trans_lt ((by rw [smuldersFlow_def, mul_comm] :
    smuldersSpeed vMax vCrit kCrit kJam ωA kUp * kUp =
      smuldersFlow vMax vCrit kCrit kJam ωA kUp).trans_lt hlt_cap)
/-- At `(kJam, 0)`, `printedSmuldersDemSupFlux = 0` while `0 < ctmInterfaceFlux`. -/
theorem printedSmuldersDemSupFlux_kJam_zero_freeze (hvCrit : 0 < vCrit) (hvMax : vCrit ≤ vMax)
    (hkCrit : 0 < kCrit) (hkJam : kCrit < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCrit kCrit kJam)
    (hqMax : qMax = smuldersCapacity vMax vCrit kCrit) :
    printedSmuldersDemSupFlux vMax vCrit kCrit kJam ωA qMax kJam 0 = 0 ∧
      0 < ctmInterfaceFlux (smuldersDemand vMax vCrit kCrit kJam ωA)
        (smuldersSupply vMax vCrit kCrit kJam ωA) qMax kJam 0 := by
  have hωpos : 0 < ωA := by
    have := sub_pos.mpr hkJam; rw [hωA, smuldersWaveSpeedParam_def]; positivity
  have hq0 : 0 ≤ smuldersCapacity vMax vCrit kCrit :=
    (smuldersDemand_nonneg kJam ωA 0 hvCrit hvMax hkCrit).trans
      (smuldersDemand_le_smuldersCapacity kJam ωA 0 hvCrit hvMax hkCrit)
  have hz : printedSmuldersDemSupFlux vMax vCrit kCrit kJam ωA qMax kJam 0 = 0 := by
    rw [printedSmuldersDemSupFlux_def, smuldersSpeed_kJam hkCrit.le hkJam, zero_mul, hqMax,
      min_eq_left (le_min (by nlinarith) hq0)]
  exact ⟨hz, hz.symm.trans_lt (printedSmuldersDemSupFlux_lt_ctmInterfaceFlux hvCrit hkCrit hkJam
    hωA hqMax ⟨hkJam, le_rfl⟩ ⟨le_rfl, (smuldersCapacityDensity_mem_Icc hvCrit hkCrit).1⟩)⟩
/-- Concrete calibrated Chennai stream witness (`vMax = 45`, `vCrit = 21`, `kCrit = 255`):
`printedSmuldersDemSupFlux` freezes `(kJam, 0)` at `0` vs exact capacity `172125 / 32`. -/
theorem printedSmuldersDemSupFlux_chennai_stream :
    let ω := smuldersWaveSpeedParam 21 255 empiricalJamDensity
    let qMax := smuldersCapacity 45 21 255
    printedSmuldersDemSupFlux 45 21 255 empiricalJamDensity ω qMax empiricalJamDensity 0 = 0 ∧
      ctmInterfaceFlux (smuldersDemand 45 21 255 empiricalJamDensity ω)
        (smuldersSupply 45 21 255 empiricalJamDensity ω) qMax empiricalJamDensity 0 =
        172125 / 32 := by
  dsimp only; have hcap := smuldersCapacityDensity_mem_Icc (vMax := 45) (vCrit := 21) (kCrit := 255)
    (by norm_num) (by norm_num)
  refine ⟨(printedSmuldersDemSupFlux_kJam_zero_freeze (vMax := 45) (vCrit := 21) (kCrit := 255)
    (kJam := empiricalJamDensity) (by norm_num) (by norm_num) (by norm_num)
    (by rw [empiricalJamDensity_def]; norm_num) rfl rfl).1, ?_⟩
  rw [ctmInterfaceFlux_smulders_eq_capacity empiricalJamDensity _ (by norm_num) (by norm_num)
    ⟨hcap.2.trans (by rw [empiricalJamDensity_def]; norm_num), le_rfl⟩ ⟨le_rfl, hcap.1⟩,
    smuldersCapacity_def, ite_eq_right_iff.mpr (by norm_num)]; norm_num
/-- Calibrated `(kJam, 0)` freeze witness across every `(loc, cls)` entry of `table4*`. -/
theorem printedSmuldersDemSupFlux_table4_calibrated (loc : StudyLocation) (cls : VehicleClass) :
    let vf := table4VMax loc cls; let vc := table4VCrit loc cls; let kc := table4KCrit loc cls
    let ω := table4ExactWaveSpeed loc cls; let qMax := smuldersCapacity vf vc kc
    printedSmuldersDemSupFlux vf vc kc empiricalJamDensity ω qMax empiricalJamDensity 0 = 0 ∧
      0 < ctmInterfaceFlux (smuldersDemand vf vc kc empiricalJamDensity ω)
        (smuldersSupply vf vc kc empiricalJamDensity ω) qMax empiricalJamDensity 0 := by
  dsimp only; obtain ⟨hvc, hvMax, hkc, hkJam⟩ := table4_param_bounds loc cls
  exact printedSmuldersDemSupFlux_kJam_zero_freeze hvc hvMax.le hkc
    (by rw [empiricalJamDensity_def]; exact hkJam)
    (by rw [table4ExactWaveSpeed_def, empiricalJamDensity_def]) rfl
end PrintedDemSupDiscrepancy
/-! ### Section 4.3.1: Multi-Class Merge Rules and Density Proportions -/
/-- Feasibility constraints (with physical nonnegativity) for a two-class merge from sending
demands `(lamCar, lamHV)` into receiving supply cap `μMax`. -/
def IsFeasibleMergeFlow (lamCar lamHV μMax qCar qHV : ℝ) : Prop :=
  0 ≤ qCar ∧ 0 ≤ qHV ∧ qCar ≤ lamCar ∧ qHV ≤ lamHV ∧ qCar + qHV ≤ μMax
@[simp, grind =] theorem isFeasibleMergeFlow_iff {lamCar lamHV μMax qCar qHV : ℝ} :
    IsFeasibleMergeFlow lamCar lamHV μMax qCar qHV ↔
      0 ≤ qCar ∧ 0 ≤ qHV ∧ qCar ≤ lamCar ∧ qHV ≤ lamHV ∧ qCar + qHV ≤ μMax := by rfl
/-- Monotonicity of `IsFeasibleMergeFlow` with respect to receiving supply cap `μMax`. -/
theorem IsFeasibleMergeFlow.mono_supply {lamCar lamHV μMax μMax' qCar qHV : ℝ}
    (h : IsFeasibleMergeFlow lamCar lamHV μMax qCar qHV) (hμ : μMax ≤ μMax') :
    IsFeasibleMergeFlow lamCar lamHV μMax' qCar qHV :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hμ⟩
/-- Car areal-density share `kCar / (kCar + kHV)`. -/
def carDensityShare (kCar kHV : ℝ) : ℝ := kCar / (kCar + kHV)
theorem carDensityShare_def (kC kH : ℝ) : carDensityShare kC kH = kC / (kC + kH) := by rfl
/-- Heavy-vehicle areal-density share `kHV / (kCar + kHV)`. -/
def hvDensityShare (kCar kHV : ℝ) : ℝ := kHV / (kCar + kHV)
theorem hvDensityShare_def (kC kH : ℝ) : hvDensityShare kC kH = kH / (kC + kH) := by rfl
section DensityShares
variable {kCar kHV : ℝ}
/-- Nonnegativity of `carDensityShare` for nonnegative class densities. -/
theorem carDensityShare_nonneg (hkCar : 0 ≤ kCar) (hkHV : 0 ≤ kHV) :
    0 ≤ carDensityShare kCar kHV := by exact div_nonneg hkCar (add_nonneg hkCar hkHV)
/-- Nonnegativity of `hvDensityShare` for nonnegative class densities. -/
theorem hvDensityShare_nonneg (hkCar : 0 ≤ kCar) (hkHV : 0 ≤ kHV) :
    0 ≤ hvDensityShare kCar kHV := by exact div_nonneg hkHV (add_nonneg hkCar hkHV)
/-- When `0 < kCar + kHV`, `carDensityShare` and `hvDensityShare` form a nonnegative partition of
unity. -/
theorem carDensityShare_add_hvDensityShare (hkCar : 0 ≤ kCar) (hkHV : 0 ≤ kHV)
    (hpos : 0 < kCar + kHV) :
    0 ≤ carDensityShare kCar kHV ∧ 0 ≤ hvDensityShare kCar kHV ∧
      carDensityShare kCar kHV + hvDensityShare kCar kHV = 1 := by
  refine ⟨carDensityShare_nonneg hkCar hkHV, hvDensityShare_nonneg hkCar hkHV, ?_⟩
  rw [carDensityShare_def, hvDensityShare_def, ← add_div, div_self hpos.ne']
end DensityShares
/-! ### Statement Discrepancy in `\eqref{eq:mc_ctm3}`: Literal Printed Merge Formula -/
/-- Literal printed four-way minimum congested car merge formula. -/
def printedMctmFlowCar (lamCar lamHV μMix pCar qMax : ℝ) : ℝ :=
  min lamCar (min (μMix - lamHV) (min (pCar * μMix) qMax))
theorem printedMctmFlowCar_def (lc lh μ pc qm : ℝ) :
    printedMctmFlowCar lc lh μ pc qm = min lc (min (μ - lh) (min (pc * μ) qm)) := by rfl
/-- Literal printed four-way minimum congested heavy-vehicle merge formula. -/
def printedMctmFlowHV (lamCar lamHV μMix pHV qMax : ℝ) : ℝ :=
  min lamHV (min (μMix - lamCar) (min (pHV * μMix) qMax))
theorem printedMctmFlowHV_def (lc lh μ ph qm : ℝ) :
    printedMctmFlowHV lc lh μ ph qm = min lh (min (μ - lc) (min (ph * μ) qm)) := by rfl
section PrintedMctmDiscrepancy
variable {lamCar lamHV μMix pCar pHV qMax : ℝ}
/-- Whenever `μMix < lamHV`, `printedMctmFlowCar < 0` (violating flow nonnegativity). -/
theorem printedMctmFlowCar_neg_of_supply_lt_hv_demand (lamCar pCar qMax : ℝ) (hlt : μMix < lamHV) :
    printedMctmFlowCar lamCar lamHV μMix pCar qMax < 0 := by
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (sub_neg.mpr hlt)
/-- Symmetric HV negativity: whenever `μMix < lamCar`, `printedMctmFlowHV < 0`. -/
theorem printedMctmFlowHV_neg_of_supply_lt_car_demand (lamHV pHV qMax : ℝ) (hlt : μMix < lamCar) :
    printedMctmFlowHV lamCar lamHV μMix pHV qMax < 0 := by
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (sub_neg.mpr hlt)
/-- Whenever `pCar + pHV = 1` and `pHV * μMix < lamHV`, `printedMctmFlowCar < pCar * μMix`. -/
theorem printedMctmFlowCar_lt_prop_share (lamCar qMax : ℝ) (hpSum : pCar + pHV = 1)
    (hHV : pHV * μMix < lamHV) : printedMctmFlowCar lamCar lamHV μMix pCar qMax < pCar * μMix := by
  have h1 : (pCar + pHV) * μMix = μMix := by rw [hpSum, one_mul]
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
/-- Full unexhausted-regime evaluation of `printedMctmFlowCar` (`pCar * μMix ≤ lamCar`,
`pHV * μMix < lamHV`, `0 < μMix ≤ qMax`). -/
theorem printedMctmFlowCar_eq_sub_and_lt_prop_share (hpCar : 0 ≤ pCar) (hpHV : 0 ≤ pHV)
    (hpSum : pCar + pHV = 1) (hμ : 0 < μMix) (hqMax : μMix ≤ qMax)
    (hCar : pCar * μMix ≤ lamCar) (hHV : pHV * μMix < lamHV) :
    printedMctmFlowCar lamCar lamHV μMix pCar qMax = μMix - lamHV ∧
      printedMctmFlowCar lamCar lamHV μMix pCar qMax < pCar * μMix ∧ 0 ≤ pCar * μMix := by
  have h1 : (pCar + pHV) * μMix = μMix := by rw [hpSum, one_mul]
  have hsub_lt : μMix - lamHV < pCar * μMix := by linarith
  have hmin : min (μMix - lamHV) (min (pCar * μMix) qMax) = μMix - lamHV :=
    min_eq_left (le_min hsub_lt.le (by nlinarith))
  have heq : printedMctmFlowCar lamCar lamHV μMix pCar qMax = μMix - lamHV := by
    rw [printedMctmFlowCar_def, hmin, min_eq_right (hsub_lt.le.trans hCar)]
  exact ⟨heq, heq ▸ hsub_lt, mul_nonneg hpCar hμ.le⟩
/-- Concrete Chennai mixed-platoon counterexample (`kCar = 150`, `kHV = 150`, `lamCar = 3750`,
`lamHV = 3450`, `μMix = 1500`, `qMax = 6000`): both `printedMctmFlowCar` and `printedMctmFlowHV`
are strictly negative. -/
theorem printedMctmFlow_chennai_platoon_neg :
    printedMctmFlowCar 3750 3450 1500 (carDensityShare 150 150) 6000 = -1950 ∧
      printedMctmFlowHV 3750 3450 1500 (hvDensityShare 150 150) 6000 = -2250 ∧
      printedMctmFlowCar 3750 3450 1500 (carDensityShare 150 150) 6000 < 0 ∧
      printedMctmFlowHV 3750 3450 1500 (hvDensityShare 150 150) 6000 < 0 := by
  rw [printedMctmFlowCar_def, printedMctmFlowHV_def, carDensityShare_def, hvDensityShare_def]
  norm_num
end PrintedMctmDiscrepancy
/-! ### Repaired Daganzo (1995) Priority-Proportional Median Merge Rule -/
/-- Repaired Daganzo (1995) priority-proportional advancing car flow across cell interface `j`. -/
def daganzoMergeFlowCar (lamCar lamHV μMix pCar qMax : ℝ) : ℝ :=
  let cap := min μMix qMax
  if lamCar + lamHV ≤ cap then lamCar else min lamCar (max (cap - lamHV) (pCar * cap))
theorem daganzoMergeFlowCar_def (lc lh μ pc qm : ℝ) :
    daganzoMergeFlowCar lc lh μ pc qm =
      if lc + lh ≤ min μ qm then lc else min lc (max (min μ qm - lh) (pc * min μ qm)) := by rfl
/-- Repaired Daganzo (1995) priority-proportional advancing heavy-vehicle flow across cell
interface `j`. -/
def daganzoMergeFlowHV (lamCar lamHV μMix pHV qMax : ℝ) : ℝ :=
  let cap := min μMix qMax
  if lamCar + lamHV ≤ cap then lamHV else min lamHV (max (cap - lamCar) (pHV * cap))
theorem daganzoMergeFlowHV_def (lc lh μ ph qm : ℝ) :
    daganzoMergeFlowHV lc lh μ ph qm =
      if lc + lh ≤ min μ qm then lh else min lh (max (min μ qm - lc) (ph * min μ qm)) := by rfl
section DaganzoMergeRule
variable {lamCar lamHV μMix pCar pHV qMax : ℝ}
/-- Symmetry between `daganzoMergeFlowHV` and `daganzoMergeFlowCar` under swapping demands. -/
theorem daganzoMergeFlowHV_eq_swap (lamCar lamHV μMix pHV qMax : ℝ) :
    daganzoMergeFlowHV lamCar lamHV μMix pHV qMax =
      daganzoMergeFlowCar lamHV lamCar μMix pHV qMax := by
  rw [daganzoMergeFlowHV_def, daganzoMergeFlowCar_def, add_comm lamCar lamHV]
/-- Uncongested branch of `daganzoMergeFlowCar` (`lamCar + lamHV ≤ min μMix qMax`). -/
theorem daganzoMergeFlowCar_of_uncongested (h : lamCar + lamHV ≤ min μMix qMax) (pCar : ℝ) :
    daganzoMergeFlowCar lamCar lamHV μMix pCar qMax = lamCar := by
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc
/-- Uncongested branch of `daganzoMergeFlowHV` (`lamCar + lamHV ≤ min μMix qMax`). -/
theorem daganzoMergeFlowHV_of_uncongested (h : lamCar + lamHV ≤ min μMix qMax) (pHV : ℝ) :
    daganzoMergeFlowHV lamCar lamHV μMix pHV qMax = lamHV := by
  rw [daganzoMergeFlowHV_eq_swap, daganzoMergeFlowCar_of_uncongested (by linarith)]
/-- Supply-constrained median branch of `daganzoMergeFlowCar` (`min μMix qMax < lamCar + lamHV`). -/
theorem daganzoMergeFlowCar_of_congested (h : min μMix qMax < lamCar + lamHV) (pCar : ℝ) :
    daganzoMergeFlowCar lamCar lamHV μMix pCar qMax =
      min lamCar (max (min μMix qMax - lamHV) (pCar * min μMix qMax)) := by
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le_of_gt h)
/-- Supply-constrained median branch of `daganzoMergeFlowHV` (`min μMix qMax < lamCar + lamHV`). -/
theorem daganzoMergeFlowHV_of_congested (h : min μMix qMax < lamCar + lamHV) (pHV : ℝ) :
    daganzoMergeFlowHV lamCar lamHV μMix pHV qMax =
      min lamHV (max (min μMix qMax - lamCar) (pHV * min μMix qMax)) := by
  rw [daganzoMergeFlowHV_eq_swap, daganzoMergeFlowCar_of_congested (by linarith)]
/-- Zero-demand car merge flow equals `0` (`0 ≤ μMix`, `0 ≤ qMax`). -/
theorem daganzoMergeFlowCar_zero_zero (hμ : 0 ≤ μMix) (hq : 0 ≤ qMax) (pCar : ℝ) :
    daganzoMergeFlowCar 0 0 μMix pCar qMax = 0 :=
  daganzoMergeFlowCar_of_uncongested (by simpa using le_min hμ hq) pCar
/-- Zero-demand heavy-vehicle merge flow equals `0` (`0 ≤ μMix`, `0 ≤ qMax`). -/
theorem daganzoMergeFlowHV_zero_zero (hμ : 0 ≤ μMix) (hq : 0 ≤ qMax) (pHV : ℝ) :
    daganzoMergeFlowHV 0 0 μMix pHV qMax = 0 :=
  daganzoMergeFlowHV_of_uncongested (by simpa using le_min hμ hq) pHV
/-- Exact capacity saturation of the Daganzo (1995) median merge rule (`pCar + pHV = 1`). -/
theorem daganzoMergeFlow_add_eq_min (lamCar lamHV μMix qMax : ℝ) (hpSum : pCar + pHV = 1) :
    daganzoMergeFlowCar lamCar lamHV μMix pCar qMax +
        daganzoMergeFlowHV lamCar lamHV μMix pHV qMax = min (lamCar + lamHV) (min μMix qMax) := by
  rcases le_or_gt (lamCar + lamHV) (min μMix qMax) with hle | hgt
  · rw [daganzoMergeFlowCar_of_uncongested hle, daganzoMergeFlowHV_of_uncongested hle,
      min_eq_left hle]
  · rw [daganzoMergeFlowCar_of_congested hgt, daganzoMergeFlowHV_of_congested hgt,
      min_eq_right hgt.le]
    set cap := min μMix qMax
    have hp_cap : pCar * cap + pHV * cap = cap := by
      calc pCar * cap + pHV * cap = (pCar + pHV) * cap := by ring
        _ = cap := by rw [hpSum, one_mul]
    rcases le_or_gt (pCar * cap) (cap - lamHV) with hA | hA
    · rw [max_eq_left hA, max_eq_right (by linarith), min_eq_right (by linarith),
        min_eq_left (by linarith)]; ring
    · rcases le_or_gt (pCar * cap) lamCar with hB | hB
      · rw [max_eq_right hA.le, max_eq_right (by linarith), min_eq_right hB,
          min_eq_right (by linarith), hp_cap]
      · rw [max_eq_right hA.le, max_eq_left (by linarith), min_eq_left hB.le,
          min_eq_right (by linarith)]; ring
private lemma daganzoMergeFlowCar_bounds (hlamCar : 0 ≤ lamCar) (hμ : 0 ≤ μMix) (hq : 0 ≤ qMax)
    (hpCar : 0 ≤ pCar) (lamHV : ℝ) :
    0 ≤ daganzoMergeFlowCar lamCar lamHV μMix pCar qMax ∧
      daganzoMergeFlowCar lamCar lamHV μMix pCar qMax ≤ lamCar := by
  rw [daganzoMergeFlowCar_def]; split_ifs
  · exact ⟨hlamCar, le_rfl⟩
  · exact ⟨le_min hlamCar ((mul_nonneg hpCar (le_min hμ hq)).trans (le_max_right _ _)),
      min_le_left _ _⟩
/-- Unconditional merge feasibility against `min μMix qMax`. -/
theorem isFeasibleMergeFlow_daganzoMergeFlow_min (hlamCar : 0 ≤ lamCar) (hlamHV : 0 ≤ lamHV)
    (hμMix : 0 ≤ μMix) (hqMax : 0 ≤ qMax) (hpCar : 0 ≤ pCar) (hpHV : 0 ≤ pHV)
    (hpSum : pCar + pHV = 1) :
    IsFeasibleMergeFlow lamCar lamHV (min μMix qMax)
      (daganzoMergeFlowCar lamCar lamHV μMix pCar qMax)
      (daganzoMergeFlowHV lamCar lamHV μMix pHV qMax) := by
  have hc := daganzoMergeFlowCar_bounds hlamCar hμMix hqMax hpCar lamHV
  have hh := daganzoMergeFlowHV_eq_swap lamCar lamHV μMix pHV qMax ▸
    daganzoMergeFlowCar_bounds hlamHV hμMix hqMax hpHV lamCar
  refine ⟨hc.1, hh.1, hc.2, hh.2, ?_⟩
  rw [daganzoMergeFlow_add_eq_min lamCar lamHV μMix qMax hpSum]; exact min_le_right _ _
/-- Unconditional merge feasibility against downstream receiving supply `μMix`. -/
theorem isFeasibleMergeFlow_daganzoMergeFlow (hlamCar : 0 ≤ lamCar) (hlamHV : 0 ≤ lamHV)
    (hμMix : 0 ≤ μMix) (hqMax : 0 ≤ qMax) (hpCar : 0 ≤ pCar) (hpHV : 0 ≤ pHV)
    (hpSum : pCar + pHV = 1) :
    IsFeasibleMergeFlow lamCar lamHV μMix
      (daganzoMergeFlowCar lamCar lamHV μMix pCar qMax)
      (daganzoMergeFlowHV lamCar lamHV μMix pHV qMax) :=
  (isFeasibleMergeFlow_daganzoMergeFlow_min hlamCar hlamHV hμMix hqMax hpCar hpHV hpSum).mono_supply
    (min_le_left _ _)
/-- Unexhausted proportional sharing (`min μMix qMax < lamCar + lamHV`, `pCar * cap ≤ lamCar`,
`pHV * cap ≤ lamHV`). -/
theorem daganzoMergeFlow_eq_prop_share_of_unexhausted (hpSum : pCar + pHV = 1)
    (hcong : min μMix qMax < lamCar + lamHV) (hCar : pCar * min μMix qMax ≤ lamCar)
    (hHV : pHV * min μMix qMax ≤ lamHV) :
    daganzoMergeFlowCar lamCar lamHV μMix pCar qMax = pCar * min μMix qMax ∧
      daganzoMergeFlowHV lamCar lamHV μMix pHV qMax = pHV * min μMix qMax := by
  have hp_cap : pCar * min μMix qMax + pHV * min μMix qMax = min μMix qMax := by
    calc pCar * min μMix qMax + pHV * min μMix qMax = (pCar + pHV) * min μMix qMax := by ring
      _ = min μMix qMax := by rw [hpSum, one_mul]
  rw [daganzoMergeFlowCar_of_congested hcong, daganzoMergeFlowHV_of_congested hcong,
    max_eq_right (by linarith), min_eq_right hCar, max_eq_right (by linarith), min_eq_right hHV]
  exact ⟨rfl, rfl⟩
/-- Exhausted-class spillover when `min μMix qMax < lamCar + lamHV` and
`lamCar ≤ pCar * min μMix qMax`. -/
theorem daganzoMergeFlow_eq_spillover_of_car_exhausted (hpSum : pCar + pHV = 1)
    (hcong : min μMix qMax < lamCar + lamHV) (hCar : lamCar ≤ pCar * min μMix qMax) :
    daganzoMergeFlowCar lamCar lamHV μMix pCar qMax = lamCar ∧
      daganzoMergeFlowHV lamCar lamHV μMix pHV qMax = min μMix qMax - lamCar := by
  have hp_cap : pCar * min μMix qMax + pHV * min μMix qMax = min μMix qMax := by
    calc pCar * min μMix qMax + pHV * min μMix qMax = (pCar + pHV) * min μMix qMax := by ring
      _ = min μMix qMax := by rw [hpSum, one_mul]
  rw [daganzoMergeFlowCar_of_congested hcong, daganzoMergeFlowHV_of_congested hcong,
    max_eq_right (by linarith), min_eq_left hCar, max_eq_left (by linarith),
    min_eq_right (by linarith)]
  exact ⟨rfl, rfl⟩
/-- Symmetric HV-exhausted spillover when `min μMix qMax < lamCar + lamHV` and
`lamHV ≤ pHV * min μMix qMax`. -/
theorem daganzoMergeFlow_eq_spillover_of_hv_exhausted (hpSum : pCar + pHV = 1)
    (hcong : min μMix qMax < lamCar + lamHV) (hHV : lamHV ≤ pHV * min μMix qMax) :
    daganzoMergeFlowCar lamCar lamHV μMix pCar qMax = min μMix qMax - lamHV ∧
      daganzoMergeFlowHV lamCar lamHV μMix pHV qMax = lamHV := by
  have hswap := daganzoMergeFlow_eq_spillover_of_car_exhausted (lamCar := lamHV) (lamHV := lamCar)
    (μMix := μMix) (qMax := qMax) (pCar := pHV) (pHV := pCar) (by linarith) (by linarith) hHV
  rw [daganzoMergeFlowHV_eq_swap, ← daganzoMergeFlowHV_eq_swap lamHV lamCar]
  exact ⟨hswap.2, hswap.1⟩
end DaganzoMergeRule
/-! ### Section 4.3.1: Cell Density Propagation, Conservation & Invariant Domain -/
/-- Literal printed discrete cell density update using forward-shifted stencil `q (j + 1) - q j`. -/
def printedMctmStep (dt : ℝ) (l k q : ℤ → ℝ) (j : ℤ) : ℝ := k j + dt / l j * (q (j + 1) - q j)
theorem printedMctmStep_def (dt : ℝ) (l k q : ℤ → ℝ) (j : ℤ) :
    printedMctmStep dt l k q j = k j + dt / l j * (q (j + 1) - q j) := by rfl
/-- Repaired conservative cell density update using `q (j - 1) - q j`. -/
def mctmStep (dt : ℝ) (l k q : ℤ → ℝ) (j : ℤ) : ℝ := k j + dt / l j * (q (j - 1) - q j)
theorem mctmStep_def (dt : ℝ) (l k q : ℤ → ℝ) (j : ℤ) :
    mctmStep dt l k q j = k j + dt / l j * (q (j - 1) - q j) := by rfl
/-- Total cell areal density `kCar j + kHV j`. -/
def mctmTotalDensity (kCar kHV : ℤ → ℝ) (j : ℤ) : ℝ := kCar j + kHV j
theorem mctmTotalDensity_def (kC kH : ℤ → ℝ) (j : ℤ) :
    mctmTotalDensity kC kH j = kC j + kH j := by rfl
@[simp, grind =] theorem printedMctmStep_zero_dt (l k q : ℤ → ℝ) (j : ℤ) :
    printedMctmStep 0 l k q j = k j := by simp [printedMctmStep_def]
@[simp, grind =] theorem mctmStep_zero_dt (l k q : ℤ → ℝ) (j : ℤ) :
    mctmStep 0 l k q j = k j := by simp [mctmStep_def]
section DiscreteMctmProperties
/-- Isolated platoon in cell `j0`: `printedMctmStep` shifts mass upstream into `j0 - 1` leaving
`j0 + 1` empty, whereas `mctmStep` advances mass downstream into `j0 + 1`. -/
theorem printedMctmStep_isolated_platoon_backward {dt : ℝ} {l k q : ℤ → ℝ} {j0 : ℤ}
    (hdt : 0 < dt) (hl : ∀ j, 0 < l j) (hk0 : ∀ j ≠ j0, k j = 0) (hqpos : 0 < q j0)
    (hq0 : ∀ j ≠ j0, q j = 0) :
    printedMctmStep dt l k q (j0 + 1) = 0 ∧ 0 < printedMctmStep dt l k q (j0 - 1) ∧
      0 < mctmStep dt l k q (j0 + 1) ∧ mctmStep dt l k q (j0 - 1) = 0 := by
  have hp : j0 - 1 + 1 = j0 := by omega
  have hs : j0 + 1 - 1 = j0 := by omega
  refine ⟨by rw [printedMctmStep_def, hk0 (j0 + 1) (by omega), hq0 (j0 + 1 + 1) (by omega),
      hq0 (j0 + 1) (by omega)]; ring, ?_, ?_,
    by rw [mctmStep_def, hk0 (j0 - 1) (by omega), hq0 (j0 - 1 - 1) (by omega),
      hq0 (j0 - 1) (by omega)]; ring⟩
  · rw [printedMctmStep_def, hk0 (j0 - 1) (by omega), hp, hq0 (j0 - 1) (by omega), sub_zero,
      zero_add]; exact mul_pos (div_pos hdt (hl (j0 - 1))) hqpos
  · rw [mctmStep_def, hk0 (j0 + 1) (by omega), hs, hq0 (j0 + 1) (by omega), sub_zero, zero_add]
    exact mul_pos (div_pos hdt (hl (j0 + 1))) hqpos
/-- Jam-density overflow of `printedMctmStep` (`k (j0 - 1) = kJam`, `q (j0 - 1) = 0 < q j0`). -/
theorem printedMctmStep_gt_kJam {dt kJam : ℝ} {l k q : ℤ → ℝ} {j0 : ℤ} (hdt : 0 < dt)
    (hl : 0 < l (j0 - 1)) (hk : k (j0 - 1) = kJam) (hq_prev : q (j0 - 1) = 0)
    (hq_pos : 0 < q j0) : kJam < printedMctmStep dt l k q (j0 - 1) := by
  rw [printedMctmStep_def, hk, (by omega : j0 - 1 + 1 = j0), hq_prev, sub_zero]
  linarith [mul_pos (div_pos hdt hl) hq_pos]
/-- Uniform-mesh `mctmStep` coincides with `NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
theorem mctmStep_const_length_eq_conservativeUpdate (dt dx : ℝ) (k q : ℤ → ℝ) (j : ℤ) :
    mctmStep dt (fun _ ↦ dx) k q j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx k q j := by
  rw [mctmStep_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def, smul_eq_mul]; ring
/-- Exact discrete vehicle-area conservation on any non-uniform cell range `[jMin, jMax]`. -/
theorem sum_Icc_area_mctmStep (dt w : ℝ) (l k q : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hl : ∀ j ∈ Finset.Icc jMin jMax, l j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax, l j * w * mctmStep dt l k q j =
      (∑ j ∈ Finset.Icc jMin jMax, l j * w * k j) + dt * w * (q (jMin - 1) - q jMax) := by
  have hterm : ∀ j ∈ Finset.Icc jMin jMax,
      l j * w * mctmStep dt l k q j = l j * w * k j - dt * w * (q j - q (j - 1)) := fun j hj ↦ by
    rw [mctmStep_def]; have hmul : l j * (dt / l j) = dt := mul_div_cancel₀ dt (hl j hj)
    calc l j * w * (k j + dt / l j * (q (j - 1) - q j))
        = l j * w * k j + (l j * (dt / l j)) * w * (q (j - 1) - q j) := by ring
      _ = l j * w * k j - dt * w * (q j - q (j - 1)) := by rw [hmul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int q h]; ring
/-- Total vehicle area on `[jMin, jMax]` is conserved whenever `q (jMin - 1) = q jMax`. -/
theorem sum_Icc_area_mctmStep_eq_of_flux_eq (dt w : ℝ) (l k q : ℤ → ℝ) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) (hl : ∀ j ∈ Finset.Icc jMin jMax, l j ≠ 0) (hq : q (jMin - 1) = q jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, l j * w * mctmStep dt l k q j =
      ∑ j ∈ Finset.Icc jMin jMax, l j * w * k j := by
  rw [sum_Icc_area_mctmStep dt w l k q h hl, hq, sub_self, mul_zero, add_zero]
/-- Multi-class discrete total vehicle-area conservation across `[jMin, jMax]`. -/
theorem sum_Icc_area_mctmTotalDensity_mctmStep (dt w : ℝ) (l kCar kHV qCar qHV : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) (hl : ∀ j ∈ Finset.Icc jMin jMax, l j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        l j * w * mctmTotalDensity (mctmStep dt l kCar qCar) (mctmStep dt l kHV qHV) j =
      (∑ j ∈ Finset.Icc jMin jMax, l j * w * mctmTotalDensity kCar kHV j) +
        dt * w * ((qCar (jMin - 1) + qHV (jMin - 1)) - (qCar jMax + qHV jMax)) := by
  have hsplit : ∀ a b : ℤ → ℝ, (∑ j ∈ Finset.Icc jMin jMax, l j * w * mctmTotalDensity a b j) =
      (∑ j ∈ Finset.Icc jMin jMax, l j * w * a j) +
        ∑ j ∈ Finset.Icc jMin jMax, l j * w * b j := fun a b ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mctmTotalDensity_def]; ring
  rw [hsplit, hsplit, sum_Icc_area_mctmStep dt w l kCar qCar h hl,
    sum_Icc_area_mctmStep dt w l kHV qHV h hl]; ring
/-- Positivity and jam-density invariant domain for the repaired two-class m-CTM update. -/
theorem mctmStep_invariant_domain {dt qMax kJam vMaxCar vMaxHV ωMix : ℝ}
    {l kCar kHV lamCar lamHV μMix pCar pHV : ℤ → ℝ} (hdt : 0 ≤ dt) (hqMax : 0 ≤ qMax)
    (hl : ∀ j, 0 < l j) (hkCar : ∀ j, 0 ≤ kCar j) (hkHV : ∀ j, 0 ≤ kHV j)
    (hkJam : ∀ j, kCar j + kHV j ≤ kJam)
    (hlamCar : ∀ j, 0 ≤ lamCar j ∧ lamCar j ≤ vMaxCar * kCar j)
    (hlamHV : ∀ j, 0 ≤ lamHV j ∧ lamHV j ≤ vMaxHV * kHV j)
    (hμMix : ∀ j, 0 ≤ μMix j ∧ μMix j ≤ ωMix * (kJam - (kCar j + kHV j)))
    (hcflCar : ∀ j, dt * vMaxCar ≤ l j) (hcflHV : ∀ j, dt * vMaxHV ≤ l j)
    (hcflMix : ∀ j, dt * ωMix ≤ l j) (hpCar : ∀ j, 0 ≤ pCar j) (hpHV : ∀ j, 0 ≤ pHV j)
    (hpSum : ∀ j, pCar j + pHV j = 1) (j : ℤ) :
    let qCar := fun i ↦ daganzoMergeFlowCar (lamCar i) (lamHV i) (μMix (i + 1)) (pCar i) qMax
    let qHV := fun i ↦ daganzoMergeFlowHV (lamCar i) (lamHV i) (μMix (i + 1)) (pHV i) qMax
    0 ≤ mctmStep dt l kCar qCar j ∧ 0 ≤ mctmStep dt l kHV qHV j ∧
      mctmTotalDensity (mctmStep dt l kCar qCar) (mctmStep dt l kHV qHV) j ≤ kJam := by
  intro qCar qHV
  have hfeas : ∀ i, IsFeasibleMergeFlow (lamCar i) (lamHV i) (μMix (i + 1)) (qCar i) (qHV i) :=
    fun i ↦ isFeasibleMergeFlow_daganzoMergeFlow (hlamCar i).1 (hlamHV i).1 (hμMix (i + 1)).1 hqMax
      (hpCar i) (hpHV i) (hpSum i)
  have hin_sum : qCar (j - 1) + qHV (j - 1) ≤ ωMix * (kJam - (kCar j + kHV j)) := by
    have hle := (hfeas (j - 1)).2.2.2.2; rw [sub_add_cancel] at hle; exact hle.trans (hμMix j).2
  have hc0 : 0 ≤ dt / l j := div_nonneg hdt (hl j).le
  simp_rw [mctmTotalDensity_def, mctmStep_def]; refine ⟨?_, ?_, ?_⟩
  · nlinarith [div_mul_le_of_cfl hdt (hl j) (hkCar j) ((hfeas j).2.2.1.trans (hlamCar j).2)
      (hcflCar j), (hfeas (j - 1)).1]
  · nlinarith [div_mul_le_of_cfl hdt (hl j) (hkHV j) ((hfeas j).2.2.2.1.trans (hlamHV j).2)
      (hcflHV j), (hfeas (j - 1)).2.1]
  · nlinarith [div_mul_le_of_cfl hdt (hl j) (sub_nonneg.mpr (hkJam j)) hin_sum (hcflMix j),
      (hfeas j).1, (hfeas j).2.1]
/-- Coupled one-step state evolution `(kCar, kHV) ↦ (kCar', kHV')` of the two-class m-CTM scheme. -/
def mctmCoupledStep (dt qMax : ℝ) (l : ℤ → ℝ)
    (lamCarFn lamHVFn μMixFn pCarFn pHVFn : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℝ)
    (state : (ℤ → ℝ) × (ℤ → ℝ)) : (ℤ → ℝ) × (ℤ → ℝ) :=
  (mctmStep dt l state.1 (fun i ↦ daganzoMergeFlowCar (lamCarFn state.1 state.2 i)
      (lamHVFn state.1 state.2 i) (μMixFn state.1 state.2 (i + 1)) (pCarFn state.1 state.2 i) qMax),
    mctmStep dt l state.2 (fun i ↦ daganzoMergeFlowHV (lamCarFn state.1 state.2 i)
      (lamHVFn state.1 state.2 i) (μMixFn state.1 state.2 (i + 1)) (pHVFn state.1 state.2 i) qMax))
theorem mctmCoupledStep_def (dt qm : ℝ) (l : ℤ → ℝ)
    (lc lh μ pc ph : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℝ) (s : (ℤ → ℝ) × (ℤ → ℝ)) :
    mctmCoupledStep dt qm l lc lh μ pc ph s =
      (mctmStep dt l s.1 (fun i ↦ daganzoMergeFlowCar (lc s.1 s.2 i) (lh s.1 s.2 i)
          (μ s.1 s.2 (i + 1)) (pc s.1 s.2 i) qm),
        mctmStep dt l s.2 (fun i ↦ daganzoMergeFlowHV (lc s.1 s.2 i) (lh s.1 s.2 i)
          (μ s.1 s.2 (i + 1)) (ph s.1 s.2 i) qm)) := by rfl
/-- Multi-step `Nat.iterate` positivity and jam-density invariant domain for `mctmCoupledStep`. -/
theorem iterate_mctmCoupledStep_invariant_domain {dt qMax kJam vMaxCar vMaxHV ωMix : ℝ}
    {l kCar0 kHV0 : ℤ → ℝ} {lamCarFn lamHVFn μMixFn pCarFn pHVFn : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℝ}
    (hdt : 0 ≤ dt) (hqMax : 0 ≤ qMax) (hl : ∀ j, 0 < l j)
    (h0 : ∀ j, 0 ≤ kCar0 j ∧ 0 ≤ kHV0 j ∧ kCar0 j + kHV0 j ≤ kJam)
    (hlamCar : ∀ kC kH, (∀ j, 0 ≤ kC j ∧ 0 ≤ kH j ∧ kC j + kH j ≤ kJam) →
      ∀ j, 0 ≤ lamCarFn kC kH j ∧ lamCarFn kC kH j ≤ vMaxCar * kC j)
    (hlamHV : ∀ kC kH, (∀ j, 0 ≤ kC j ∧ 0 ≤ kH j ∧ kC j + kH j ≤ kJam) →
      ∀ j, 0 ≤ lamHVFn kC kH j ∧ lamHVFn kC kH j ≤ vMaxHV * kH j)
    (hμMix : ∀ kC kH, (∀ j, 0 ≤ kC j ∧ 0 ≤ kH j ∧ kC j + kH j ≤ kJam) →
      ∀ j, 0 ≤ μMixFn kC kH j ∧ μMixFn kC kH j ≤ ωMix * (kJam - (kC j + kH j)))
    (hcflCar : ∀ j, dt * vMaxCar ≤ l j) (hcflHV : ∀ j, dt * vMaxHV ≤ l j)
    (hcflMix : ∀ j, dt * ωMix ≤ l j)
    (hp : ∀ kC kH, (∀ j, 0 ≤ kC j ∧ 0 ≤ kH j ∧ kC j + kH j ≤ kJam) →
      ∀ j, 0 ≤ pCarFn kC kH j ∧ 0 ≤ pHVFn kC kH j ∧ pCarFn kC kH j + pHVFn kC kH j = 1)
    (n : ℕ) (j : ℤ) :
    let st := (mctmCoupledStep dt qMax l lamCarFn lamHVFn μMixFn pCarFn pHVFn)^[n] (kCar0, kHV0)
    0 ≤ st.1 j ∧ 0 ≤ st.2 j ∧ mctmTotalDensity st.1 st.2 j ≤ kJam := by
  dsimp only; induction n generalizing j with
  | zero => obtain ⟨h1, h2, h3⟩ := h0 j; exact ⟨h1, h2, by rw [mctmTotalDensity_def]; exact h3⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', mctmCoupledStep_def]
    set st := (mctmCoupledStep dt qMax l lamCarFn lamHVFn μMixFn pCarFn pHVFn)^[n] (kCar0, kHV0)
    have hinv : ∀ i, 0 ≤ st.1 i ∧ 0 ≤ st.2 i ∧ st.1 i + st.2 i ≤ kJam := fun i ↦ by
      obtain ⟨h1, h2, h3⟩ := ih i; rw [mctmTotalDensity_def] at h3; exact ⟨h1, h2, h3⟩
    exact mctmStep_invariant_domain hdt hqMax hl (fun i ↦ (hinv i).1) (fun i ↦ (hinv i).2.1)
      (fun i ↦ (hinv i).2.2) (hlamCar st.1 st.2 hinv) (hlamHV st.1 st.2 hinv)
      (hμMix st.1 st.2 hinv) hcflCar hcflHV hcflMix (fun i ↦ (hp st.1 st.2 hinv i).1)
      (fun i ↦ (hp st.1 st.2 hinv i).2.1) (fun i ↦ (hp st.1 st.2 hinv i).2.2) j
end DiscreteMctmProperties

/-! ### Section 4.3.1: Platoon Dispersion, Fast-Class Overtaking & Chennai Benchmarks -/
section PlatoonDispersion
private lemma carDensityShare_mul_lt_of_lt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (huv : u < v) : carDensityShare (a * u) (b * v) < carDensityShare a b ∧
      carDensityShare a b < carDensityShare (a * v) (b * u) := by
  have hv := hu.trans huv; have hp := mul_pos (mul_pos ha hb) (sub_pos.mpr huv)
  rw [carDensityShare_def, carDensityShare_def, carDensityShare_def,
    div_lt_div_iff₀ (add_pos (mul_pos ha hu) (mul_pos hb hv)) (add_pos ha hb),
    div_lt_div_iff₀ (add_pos ha hb) (add_pos (mul_pos ha hv) (mul_pos hb hu))]
  exact ⟨by nlinarith, by nlinarith⟩
/-- Fast-class overtaking at the leading edge: when cell `j` (`0 < kCar j`, `0 < kHV j`) advances
uncongested at speeds `0 < vHV < vCar` into empty cell `j + 1`, downstream cell `j + 1` acquires a
strictly higher car areal-density share than sending cell `j`. -/
theorem carDensityShare_lt_downstream_of_faster {dt qMax vCar vHV : ℝ}
    {l kCar kHV μMix pCar pHV qCar qHV : ℤ → ℝ} {j : ℤ} (hkCar : 0 < kCar j) (hkHV : 0 < kHV j)
    (hkCar_next : kCar (j + 1) = 0) (hkHV_next : kHV (j + 1) = 0) (hvHV : 0 < vHV)
    (hvlt : vHV < vCar) (hdt : 0 < dt) (hl_next : 0 < l (j + 1))
    (huncong : kCar j * vCar + kHV j * vHV ≤ min (μMix (j + 1)) qMax)
    (hqCar_j : qCar j = daganzoMergeFlowCar (kCar j * vCar) (kHV j * vHV) (μMix (j + 1))
      (pCar j) qMax)
    (hqHV_j : qHV j = daganzoMergeFlowHV (kCar j * vCar) (kHV j * vHV) (μMix (j + 1))
      (pHV j) qMax) (hqCar_next : qCar (j + 1) = 0) (hqHV_next : qHV (j + 1) = 0) :
    carDensityShare (kCar j) (kHV j) <
      carDensityShare (mctmStep dt l kCar qCar (j + 1)) (mctmStep dt l kHV qHV (j + 1)) := by
  have hα : 0 < dt / l (j + 1) := div_pos hdt hl_next
  have hmC : mctmStep dt l kCar qCar (j + 1) = kCar j * (dt / l (j + 1) * vCar) := by
    rw [mctmStep_def, hkCar_next, (by omega : j + 1 - 1 = j), hqCar_j,
      daganzoMergeFlowCar_of_uncongested huncong, hqCar_next]; ring
  have hmH : mctmStep dt l kHV qHV (j + 1) = kHV j * (dt / l (j + 1) * vHV) := by
    rw [mctmStep_def, hkHV_next, (by omega : j + 1 - 1 = j), hqHV_j,
      daganzoMergeFlowHV_of_uncongested huncong, hqHV_next]; ring
  rw [hmC, hmH]
  exact (carDensityShare_mul_lt_of_lt hkCar hkHV (mul_pos hα hvHV)
    (mul_lt_mul_of_pos_left hvlt hα)).2
/-- Slow-class lag at the platoon tail: under strict CFL `dt * vCar < l j` and zero upstream inflow
(`qCar (j - 1) = 0`, `qHV (j - 1) = 0`), remaining cell `j` has strictly smaller car share. -/
theorem carDensityShare_tail_lt_of_faster {dt qMax vCar vHV : ℝ}
    {l kCar kHV μMix pCar pHV qCar qHV : ℤ → ℝ} {j : ℤ} (hkCar : 0 < kCar j) (hkHV : 0 < kHV j)
    (hvlt : vHV < vCar) (hdt : 0 < dt) (hl_j : 0 < l j) (hcfl : dt * vCar < l j)
    (huncong : kCar j * vCar + kHV j * vHV ≤ min (μMix (j + 1)) qMax)
    (hqCar_j : qCar j = daganzoMergeFlowCar (kCar j * vCar) (kHV j * vHV) (μMix (j + 1))
      (pCar j) qMax)
    (hqHV_j : qHV j = daganzoMergeFlowHV (kCar j * vCar) (kHV j * vHV) (μMix (j + 1))
      (pHV j) qMax) (hqCar_prev : qCar (j - 1) = 0) (hqHV_prev : qHV (j - 1) = 0) :
    carDensityShare (mctmStep dt l kCar qCar j) (mctmStep dt l kHV qHV j) <
      carDensityShare (kCar j) (kHV j) := by
  have hmC : mctmStep dt l kCar qCar j = kCar j * (1 - dt * vCar / l j) := by
    rw [mctmStep_def, hqCar_prev, hqCar_j, daganzoMergeFlowCar_of_uncongested huncong]; ring
  have hmH : mctmStep dt l kHV qHV j = kHV j * (1 - dt * vHV / l j) := by
    rw [mctmStep_def, hqHV_prev, hqHV_j, daganzoMergeFlowHV_of_uncongested huncong]; ring
  rw [hmC, hmH]
  exact (carDensityShare_mul_lt_of_lt hkCar hkHV (sub_pos.mpr ((div_lt_one hl_j).mpr hcfl))
    (by linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hvlt hdt) hl_j])).1
/-- Initial superimposed mixed platoon (`kCar = 150`, `kHV = 150`): combined density `300` exceeds
both `kCrit_car = 200` and `kCrit_HV = 250`, placing both classes in congestion. -/
theorem section4_chennai_superimposed_congested :
    let kCar : ℤ → ℝ := fun j ↦ if j = 0 then 150 else 0
    let kHV : ℤ → ℝ := fun j ↦ if j = 0 then 150 else 0
    mctmTotalDensity kCar kHV 0 = 300 ∧ (200 : ℝ) < mctmTotalDensity kCar kHV 0 ∧
      (250 : ℝ) < mctmTotalDensity kCar kHV 0 ∧
      smuldersSpeed 50 25 200 1000 (smuldersWaveSpeedParam 25 200 1000)
        (mctmTotalDensity kCar kHV 0) = 175 / 12 ∧
      smuldersSpeed 45 23 250 1000 (smuldersWaveSpeedParam 23 250 1000)
        (mctmTotalDensity kCar kHV 0) = 161 / 9 := by
  intro kCar kHV; have htot : mctmTotalDensity kCar kHV 0 = 300 := by
    rw [mctmTotalDensity_def]; dsimp [kCar, kHV]; norm_num
  rw [htot, smuldersSpeed_of_lt (by norm_num), smuldersSpeed_of_lt (by norm_num),
    smuldersWaveSpeedParam_def, smuldersWaveSpeedParam_def]; norm_num
/-- Exact free-flow speed crossover for the calibrated Chennai car/HV parameters on `kA ∈ [0, 200]`:
cars move strictly faster than heavy vehicles iff `kA < 5000 / 37`. -/
theorem section4_car_speed_gt_hv_iff {kA : ℝ} (hkA : kA ∈ Set.Icc 0 200) :
    smuldersSpeed 45 23 250 1000 (smuldersWaveSpeedParam 23 250 1000) kA <
        smuldersSpeed 50 25 200 1000 (smuldersWaveSpeedParam 25 200 1000) kA ↔
      kA < 5000 / 37 := by
  rw [smuldersSpeed_of_nonneg_of_le hkA.1 (hkA.2.trans (by norm_num)),
    smuldersSpeed_of_nonneg_of_le hkA.1 hkA.2]; constructor <;> intro h <;> linarith
/-- Concrete Chennai dispersed mixed-platoon overtaking benchmark (`kCar 0 = 50`, `kHV 0 = 50`,
`kA = 100 < 5000 / 37`): one m-CTM step enriches cell `1` and depletes cell `0`. -/
theorem section4_chennai_dispersed_platoon_overtaking :
    let ωCar := smuldersWaveSpeedParam 25 200 1000; let ωHV := smuldersWaveSpeedParam 23 250 1000
    let k0 : ℤ → ℝ := fun j ↦ if j = 0 then 50 else 0
    let vCar := smuldersSpeed 50 25 200 1000 ωCar (mctmTotalDensity k0 k0 0)
    let vHV := smuldersSpeed 45 23 250 1000 ωHV (mctmTotalDensity k0 k0 0)
    let pCar : ℤ → ℝ := fun j ↦ if k0 j + k0 j = 0 then 1 / 2 else carDensityShare (k0 j) (k0 j)
    let pHV : ℤ → ℝ := fun j ↦ if k0 j + k0 j = 0 then 1 / 2 else hvDensityShare (k0 j) (k0 j)
    let qCar : ℤ → ℝ := fun i ↦ daganzoMergeFlowCar (k0 i * vCar) (k0 i * vHV) 6000 (pCar i) 6000
    let qHV : ℤ → ℝ := fun i ↦ daganzoMergeFlowHV (k0 i * vCar) (k0 i * vHV) 6000 (pHV i) 6000
    vHV < vCar ∧ carDensityShare (k0 0) (k0 0) = 1 / 2 ∧
      carDensityShare (k0 0) (k0 0) <
        carDensityShare (mctmStep (1 / 100) (fun _ ↦ 1) k0 qCar 1)
          (mctmStep (1 / 100) (fun _ ↦ 1) k0 qHV 1) ∧
      carDensityShare (mctmStep (1 / 100) (fun _ ↦ 1) k0 qCar 0)
        (mctmStep (1 / 100) (fun _ ↦ 1) k0 qHV 0) < carDensityShare (k0 0) (k0 0) := by
  intro ωCar ωHV k0 vCar vHV pCar pHV qCar qHV
  have htot : mctmTotalDensity k0 k0 0 = 100 := by rw [mctmTotalDensity_def]; dsimp [k0]; norm_num
  have hvC : vCar = 75 / 2 := by
    dsimp [vCar]; rw [htot, smuldersSpeed_of_nonneg_of_le (by norm_num) (by norm_num)]; norm_num
  have hvH : vHV = 181 / 5 := by
    dsimp [vHV]; rw [htot, smuldersSpeed_of_nonneg_of_le (by norm_num) (by norm_num)]; norm_num
  have hvlt : vHV < vCar := by
    dsimp [vHV, vCar]; rw [htot]
    exact (section4_car_speed_gt_hv_iff ⟨by norm_num, by norm_num⟩).mpr (by norm_num)
  have huncong : k0 0 * vCar + k0 0 * vHV ≤ min 6000 6000 := by rw [hvC, hvH]; dsimp [k0]; norm_num
  have hq0 : ∀ i ≠ (0 : ℤ), qCar i = 0 ∧ qHV i = 0 := fun i hi ↦ by
    dsimp [qCar, qHV, k0]; split_ifs with h0; · exact absurd h0 hi
    rw [zero_mul, zero_mul, daganzoMergeFlowCar_zero_zero (by norm_num) (by norm_num),
      daganzoMergeFlowHV_zero_zero (by norm_num) (by norm_num)]; exact ⟨rfl, rfl⟩
  refine ⟨hvlt, by rw [carDensityShare_def]; dsimp [k0]; norm_num, ?_, ?_⟩
  · simpa using carDensityShare_lt_downstream_of_faster (μMix := fun _ ↦ 6000) (pCar := pCar)
      (pHV := pHV) (j := 0) (by dsimp [k0]; norm_num) (by dsimp [k0]; norm_num) (by dsimp [k0])
      (by dsimp [k0]) (by rw [hvH]; norm_num) hvlt (by norm_num) (by norm_num) huncong rfl rfl
      (hq0 (0 + 1) (by omega)).1 (hq0 (0 + 1) (by omega)).2
  · exact carDensityShare_tail_lt_of_faster (μMix := fun _ ↦ 6000) (pCar := pCar) (pHV := pHV)
      (j := 0) (by dsimp [k0]; norm_num) (by dsimp [k0]; norm_num) hvlt (by norm_num) (by norm_num)
      (by rw [hvC]; norm_num) huncong rfl rfl (hq0 (0 - 1) (by omega)).1 (hq0 (0 - 1) (by omega)).2
end PlatoonDispersion
end ArealContinuumTraffic
end
