module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Verleijsdonk, Collin Drent, Stella
   Kapodistria, Willem van Jaarsveld, "Maintenance Optimization for Asset Networks with Unknown
   Degradation Parameters", arXiv:2410.18246, https://arxiv.org/abs/2410.18246. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.WeightedSupSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Underlying Full-Information Multi-Asset Maintenance MDP Model and Transition Kernels

This module formalizes the state space, state-dependent feasible action sets, setup-coupled
maintenance costs, and two-stage compound Poisson Markov transition kernels (including sequential
single-asset processing and permutation invariance) for the full-information ($\mathbf{L}_2$)
multi-asset condition-based maintenance MDP in `arXiv:2410.18246` (2026-04-20 revision).

## Main declarations

* `Papers.arxiv_2410_18246.AssetState`, `Papers.arxiv_2410_18246.DegMoreSevere`: `M`-asset
  full-information state space `∀ m : Fin M, ℝ × ℝ≥0 × Φ m` and degradation-severity preorder.
* `Papers.arxiv_2410_18246.machineActionSet`, `Papers.arxiv_2410_18246.networkActionSet`,
  `Papers.arxiv_2410_18246.networkActionFinset`,
  `Papers.arxiv_2410_18246.networkActionSet_anti`: state-dependent feasible action sets and
  anti-monotonicity in degradation levels.
* `Papers.arxiv_2410_18246.maintenanceCost`,
  `Papers.arxiv_2410_18246.maintenanceCost_mono_deg`,
  `Papers.arxiv_2410_18246.maintenanceCost_sub_eq_of_eq_of_false`,
  `Papers.arxiv_2410_18246.maintenanceCost_or_add_and_le`: setup-coupled preventive and
  corrective maintenance cost, degradation monotonicity, cost-difference preservation, and
  submodularity.
* `Papers.arxiv_2410_18246.cpDamageKernel`,
  `Papers.arxiv_2410_18246.machinePostActionKernel`,
  `Papers.arxiv_2410_18246.machineDegradationKernel`,
  `Papers.arxiv_2410_18246.machineStepKernel`, `Papers.arxiv_2410_18246.piMarkovKernel`,
  `Papers.arxiv_2410_18246.networkPostActionKernel`,
  `Papers.arxiv_2410_18246.networkDegradationKernel`,
  `Papers.arxiv_2410_18246.mdpStepKernel`, `Papers.arxiv_2410_18246.mdpTransitionKernel`,
  `Papers.arxiv_2410_18246.coordPostActionKernel`,
  `Papers.arxiv_2410_18246.seqPostActionPrefixKernel`,
  `Papers.arxiv_2410_18246.seqPostActionKernel`,
  `Papers.arxiv_2410_18246.seqPostActionKernel_eq_networkPostActionKernel`,
  `Papers.arxiv_2410_18246.networkDegradationKernel_comp_seqPostActionKernel`: two-stage compound
  Poisson Markov kernels and permutation invariance of sequential Stage 1 action processing.

## Source correspondence

* `3_model_formulation.tex` (`\label{subsec:pomdpmodel}`, lines
  47–65): `AssetState`, `machineActionSet`, `networkActionSet`, `networkActionFinset`,
  `maintenanceCost`, `mdpStepKernel`, `mdpTransitionKernel`.
* `4_heuristics.tex` (`\label{subsubsec:DCL_details}`, lines
  21–25): `machinePostActionKernel`, `machineDegradationKernel`, `networkPostActionKernel`,
  `networkDegradationKernel`, `coordPostActionKernel`, `seqPostActionPrefixKernel`,
  `seqPostActionKernel`, `seqPostActionKernel_eq_networkPostActionKernel`,
  `networkDegradationKernel_comp_seqPostActionKernel`.
* `appendix.tex` (`\label{app:proofs}`, lines 21, 40–58):
  `DegMoreSevere`, `networkActionSet_anti`, `maintenanceCost_sub_eq_of_eq_of_false`,
  `mdpStepKernel_congr_of_false`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_18246

/-! ### Multi-Asset Full-Information State Space, Feasible Actions, and Costs -/

section StateActionCost

variable {M : ℕ} {Φ : Fin M → Set ℝ}

/-- Full-information state space of an `M`-asset network: each asset `m : Fin M` carries its
degradation level in `ℝ`, shock arrival rate in `ℝ≥0`, and shock-size parameter in `Φ m`. -/
abbrev AssetState {M : ℕ} (Φ : Fin M → Set ℝ) : Type := ∀ m : Fin M, ℝ × ℝ≥0 × Φ m

/-- Componentwise characterization of the product partial order on `AssetState Φ`. -/
theorem assetState_le_iff {h₁ h₂ : AssetState Φ} :
    h₁ ≤ h₂ ↔ ∀ m, (h₁ m).1 ≤ (h₂ m).1 ∧ (h₁ m).2.1 ≤ (h₂ m).2.1 ∧ (h₁ m).2.2 ≤ (h₂ m).2.2 := by
  simp [Pi.le_def, Prod.le_def]

/-- Degradation-only severity preorder on `AssetState Φ`. -/
def DegMoreSevere (x y : AssetState Φ) : Prop :=
  ∀ m, (x m).1 ≤ (y m).1 ∧ (x m).2 = (y m).2

/-- Equational unfolding of `DegMoreSevere`. -/
theorem degMoreSevere_def (x y : AssetState Φ) :
    DegMoreSevere x y = (∀ m, (x m).1 ≤ (y m).1 ∧ (x m).2 = (y m).2) := by rfl

@[simp, grind =]
theorem degMoreSevere_iff {x y : AssetState Φ} :
    DegMoreSevere x y ↔ ∀ m, (x m).1 ≤ (y m).1 ∧ (x m).2 = (y m).2 := by rfl

/-- Reflexivity of `DegMoreSevere`. -/
@[refl] theorem DegMoreSevere.refl (x : AssetState Φ) : DegMoreSevere x x := fun _ ↦ ⟨le_rfl, rfl⟩

/-- Transitivity of `DegMoreSevere`. -/
theorem DegMoreSevere.trans {x y z : AssetState Φ}
    (hxy : DegMoreSevere x y) (hyz : DegMoreSevere y z) : DegMoreSevere x z :=
  fun m ↦ ⟨(hxy m).1.trans (hyz m).1, (hxy m).2.trans (hyz m).2⟩

/-- Antisymmetry of `DegMoreSevere`. -/
theorem DegMoreSevere.antisymm {x y : AssetState Φ}
    (hxy : DegMoreSevere x y) (hyx : DegMoreSevere y x) : x = y := by
  ext m : 1; exact Prod.ext (le_antisymm (hxy m).1 (hyx m).1) (hxy m).2

/-- `DegMoreSevere x y` implies `x ≤ y` in the componentwise order on `AssetState Φ`. -/
theorem DegMoreSevere.le {x y : AssetState Φ} (h : DegMoreSevere x y) : x ≤ y := by
  rw [assetState_le_iff]; intro m; obtain ⟨hd, hp⟩ := h m; exact ⟨hd, by rw [hp], by rw [hp]⟩

/-- State-dependent feasible action set for asset `m`. -/
noncomputable def machineActionSet (ξ : Fin M → ℝ) (h : AssetState Φ) (m : Fin M) : Set Bool :=
  if (h m).1 < ξ m then Set.univ else {true}

/-- Equational unfolding of `machineActionSet`. -/
theorem machineActionSet_def (ξ : Fin M → ℝ) (h : AssetState Φ) (m : Fin M) :
    machineActionSet ξ h m = if (h m).1 < ξ m then Set.univ else {true} := by rfl

/-- Below `ξ m`, both actions are feasible for asset `m`. -/
theorem machineActionSet_of_lt {ξ : Fin M → ℝ} {h : AssetState Φ} {m : Fin M}
    (hlt : (h m).1 < ξ m) : machineActionSet ξ h m = Set.univ := by
  rw [machineActionSet_def, ite_eq_left_iff]; exact fun hnot ↦ absurd hlt hnot

/-- At or above `ξ m`, maintenance (`true`) is the unique feasible action for asset `m`. -/
theorem machineActionSet_of_le {ξ : Fin M → ℝ} {h : AssetState Φ} {m : Fin M}
    (hle : ξ m ≤ (h m).1) : machineActionSet ξ h m = {true} := by
  rw [machineActionSet_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt.mpr hle)

@[simp, grind =]
theorem mem_machineActionSet_iff {ξ : Fin M → ℝ} {h : AssetState Φ} {m : Fin M} {b : Bool} :
    b ∈ machineActionSet ξ h m ↔ (ξ m ≤ (h m).1 → b = true) := by
  rw [machineActionSet_def]
  split_ifs with hlt
  · simp [not_le.mpr hlt]
  · simp [not_lt.mp hlt]

/-- Maintenance (`true`) is always feasible for asset `m`. -/
theorem true_mem_machineActionSet (ξ : Fin M → ℝ) (h : AssetState Φ) (m : Fin M) :
    true ∈ machineActionSet ξ h m := by simp

/-- State-dependent joint action set for the `M`-asset network. -/
def networkActionSet (ξ : Fin M → ℝ) (h : AssetState Φ) : Set (Fin M → Bool) :=
  {a | ∀ m, ξ m ≤ (h m).1 → a m = true}

/-- Equational unfolding of `networkActionSet`. -/
theorem networkActionSet_def (ξ : Fin M → ℝ) (h : AssetState Φ) :
    networkActionSet ξ h = {a | ∀ m, ξ m ≤ (h m).1 → a m = true} := by rfl

@[simp, grind =]
theorem mem_networkActionSet_iff {ξ : Fin M → ℝ} {h : AssetState Φ} {a : Fin M → Bool} :
    a ∈ networkActionSet ξ h ↔ ∀ m, ξ m ≤ (h m).1 → a m = true := by rfl

/-- Coordinatewise characterization of `networkActionSet`. -/
theorem mem_networkActionSet_iff_forall_machineActionSet {ξ : Fin M → ℝ}
    {h : AssetState Φ} {a : Fin M → Bool} :
    a ∈ networkActionSet ξ h ↔ ∀ m, a m ∈ machineActionSet ξ h m := by simp

/-- Cartesian product decomposition `networkActionSet ξ h = Set.univ.pi (machineActionSet ξ h)`. -/
theorem networkActionSet_eq_pi (ξ : Fin M → ℝ) (h : AssetState Φ) :
    networkActionSet ξ h = Set.univ.pi (machineActionSet ξ h) := by ext a; simp

/-- Maintaining all assets (`fun _ ↦ true`) is feasible in every network state. -/
theorem true_mem_networkActionSet (ξ : Fin M → ℝ) (h : AssetState Φ) :
    (fun _ ↦ true) ∈ networkActionSet ξ h := by simp

/-- The feasible network action set is nonempty in every state. -/
theorem networkActionSet_nonempty (ξ : Fin M → ℝ) (h : AssetState Φ) :
    (networkActionSet ξ h).Nonempty := ⟨fun _ ↦ true, true_mem_networkActionSet ξ h⟩

/-- Finite set of feasible joint actions in network state `h`. -/
noncomputable def networkActionFinset (ξ : Fin M → ℝ) (h : AssetState Φ) :
    Finset (Fin M → Bool) :=
  @Finset.filter (Fin M → Bool) (fun a ↦ ∀ m, ξ m ≤ (h m).1 → a m = true)
    (Classical.decPred _) Finset.univ

/-- Equational unfolding of `networkActionFinset`. -/
theorem networkActionFinset_def (ξ : Fin M → ℝ) (h : AssetState Φ) :
    networkActionFinset ξ h =
      @Finset.filter (Fin M → Bool) (fun a ↦ ∀ m, ξ m ≤ (h m).1 → a m = true)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_networkActionFinset_iff {ξ : Fin M → ℝ} {h : AssetState Φ} {a : Fin M → Bool} :
    a ∈ networkActionFinset ξ h ↔ ∀ m, ξ m ≤ (h m).1 → a m = true := by
  simp [networkActionFinset_def]

/-- Coercion from `networkActionFinset ξ h` to `Set (Fin M → Bool)`. -/
@[simp] theorem coe_networkActionFinset (ξ : Fin M → ℝ) (h : AssetState Φ) :
    (networkActionFinset ξ h : Set (Fin M → Bool)) = networkActionSet ξ h := by ext a; simp

/-- Maintaining all assets (`fun _ ↦ true`) belongs to `networkActionFinset ξ h`. -/
theorem true_mem_networkActionFinset (ξ : Fin M → ℝ) (h : AssetState Φ) :
    (fun _ ↦ true) ∈ networkActionFinset ξ h := by simp

/-- `networkActionFinset ξ h` is nonempty for every state `h`. -/
theorem networkActionFinset_nonempty (ξ : Fin M → ℝ) (h : AssetState Φ) :
    (networkActionFinset ξ h).Nonempty := ⟨fun _ ↦ true, true_mem_networkActionFinset ξ h⟩

/-- For every joint action `a`, `{h | a ∈ networkActionSet ξ h}` is Borel measurable. -/
theorem measurableSet_networkActionSet (ξ : Fin M → ℝ) (a : Fin M → Bool) :
    MeasurableSet {h : AssetState Φ | a ∈ networkActionSet ξ h} := by
  have heq : {h : AssetState Φ | a ∈ networkActionSet ξ h} =
      ⋂ m : Fin M, if a m = true then Set.univ
        else (fun h : AssetState Φ ↦ (h m).1) ⁻¹' Set.Iio (ξ m) := by
    ext h; simp only [mem_networkActionSet_iff, mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun m ↦ ?_; cases a m <;> simp [not_le]
  rw [heq]; refine MeasurableSet.iInter fun m ↦ ?_; split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_Iio.preimage (measurable_fst.comp (measurable_pi_apply m))

/-- Action-set anti-monotonicity: more severe degradation levels shrink the feasible action set. -/
theorem networkActionSet_anti {ξ : Fin M → ℝ} {x y : AssetState Φ}
    (hxy : ∀ m, (x m).1 ≤ (y m).1) : networkActionSet ξ y ⊆ networkActionSet ξ x :=
  fun _ ha m hxm ↦ ha m (hxm.trans (hxy m))

/-- Action-set invariance under changes to shock parameters that preserve degradation levels. -/
theorem networkActionSet_congr_deg {ξ : Fin M → ℝ} {x y : AssetState Φ}
    (hxy : ∀ m, (x m).1 = (y m).1) : networkActionSet ξ x = networkActionSet ξ y :=
  Subset.antisymm (networkActionSet_anti fun m ↦ (hxy m).ge)
    (networkActionSet_anti fun m ↦ (hxy m).le)

/-- Finset form of action-set anti-monotonicity in degradation levels. -/
theorem networkActionFinset_anti {ξ : Fin M → ℝ} {x y : AssetState Φ}
    (hxy : ∀ m, (x m).1 ≤ (y m).1) : networkActionFinset ξ y ⊆ networkActionFinset ξ x := by
  rw [← Finset.coe_subset, coe_networkActionFinset, coe_networkActionFinset]
  exact networkActionSet_anti hxy

/-- One-epoch network maintenance and setup cost. -/
noncomputable def maintenanceCost (ξ cPM cCM : Fin M → ℝ) (cST : ℝ)
    (h : AssetState Φ) (a : Fin M → Bool) : ℝ :=
  (if ∃ m, a m = true then cST else 0) +
    ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0

/-- Equational unfolding of `maintenanceCost`. -/
theorem maintenanceCost_def (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) :
    maintenanceCost (Φ := Φ) ξ cPM cCM cST = fun h a ↦
      (if ∃ m, a m = true then cST else 0) +
        ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0 := by rfl

/-- Pointwise formula for `maintenanceCost`. -/
@[simp, grind =]
theorem maintenanceCost_apply (ξ cPM cCM : Fin M → ℝ) (cST : ℝ)
    (h : AssetState Φ) (a : Fin M → Bool) :
    maintenanceCost ξ cPM cCM cST h a =
      (if ∃ m, a m = true then cST else 0) +
        ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0 := by rfl

/-- Postponing maintenance on all assets incurs zero cost. -/
theorem maintenanceCost_false (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) (h : AssetState Φ) :
    maintenanceCost ξ cPM cCM cST h (fun _ ↦ false) = 0 := by simp

/-- For each fixed joint action `a`, `h ↦ maintenanceCost ξ cPM cCM cST h a` is Borel measurable. -/
@[fun_prop]
theorem measurable_maintenanceCost (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) (a : Fin M → Bool) :
    Measurable (fun h : AssetState Φ ↦ maintenanceCost ξ cPM cCM cST h a) := by
  classical
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
  by_cases ha : a m = true
  · simp only [ha, ↓reduceIte]
    have hset : MeasurableSet ((fun h : AssetState Φ ↦ (h m).1) ⁻¹' Set.Ici (ξ m)) :=
      measurableSet_Ici.preimage (measurable_fst.comp (measurable_pi_apply m))
    exact Measurable.ite hset measurable_const measurable_const
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact measurable_const

/-- Joint Borel measurability of `(h, a) ↦ maintenanceCost ξ cPM cCM cST h a`. -/
@[fun_prop]
theorem measurable_maintenanceCost_uncurry (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) :
    Measurable (Function.uncurry (maintenanceCost (Φ := Φ) ξ cPM cCM cST)) := by
  have heq : Function.uncurry (maintenanceCost (Φ := Φ) ξ cPM cCM cST) =
      fun p : AssetState Φ × (Fin M → Bool) ↦
        ∑ a₀ : Fin M → Bool, if p.2 = a₀ then maintenanceCost ξ cPM cCM cST p.1 a₀ else 0 := by
    ext ⟨h, a⟩; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.ite
    ((measurableSet_singleton a₀).preimage measurable_snd)
    ((measurable_maintenanceCost ξ cPM cCM cST a₀).comp measurable_fst) measurable_const

/-- Nonnegativity of `maintenanceCost` under nonnegative setup, preventive, and corrective costs. -/
theorem maintenanceCost_nonneg {ξ cPM cCM : Fin M → ℝ} {cST : ℝ}
    (hcST : 0 ≤ cST) (hcPM : ∀ m, 0 ≤ cPM m) (hcCM : ∀ m, 0 ≤ cCM m)
    (h : AssetState Φ) (a : Fin M → Bool) :
    0 ≤ maintenanceCost ξ cPM cCM cST h a := by
  refine add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs
  · exact hcCM m
  · exact hcPM m
  · exact le_rfl

/-- Uniform absolute bound on `maintenanceCost` across all states and actions. -/
theorem abs_maintenanceCost_le (ξ cPM cCM : Fin M → ℝ) (cST : ℝ)
    (h : AssetState Φ) (a : Fin M → Bool) :
    |maintenanceCost ξ cPM cCM cST h a| ≤ |cST| + ∑ m : Fin M, max |cPM m| |cCM m| := by
  refine (abs_add_le _ _).trans (add_le_add (by split_ifs <;> simp) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _
  · simp

/-- Upper bound `maintenanceCost ≤ cST + ∑ m, cCM m` when `0 ≤ cST`, `0 ≤ cPM`, and `cPM ≤ cCM`. -/
theorem maintenanceCost_le_of_nonneg {ξ cPM cCM : Fin M → ℝ} {cST : ℝ}
    (hcST : 0 ≤ cST) (hcPM : ∀ m, 0 ≤ cPM m) (hcCM : ∀ m, cPM m ≤ cCM m)
    (h : AssetState Φ) (a : Fin M → Bool) :
    maintenanceCost ξ cPM cCM cST h a ≤ cST + ∑ m : Fin M, cCM m := by
  refine add_le_add (by split_ifs <;> linarith) (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact hcCM m
  · exact (hcPM m).trans (hcCM m)

/-- Degradation monotonicity of `maintenanceCost` when `cPM ≤ cCM`. -/
theorem maintenanceCost_mono_deg {ξ cPM cCM : Fin M → ℝ} {cST : ℝ} {h₁ h₂ : AssetState Φ}
    (hdeg : ∀ m, (h₁ m).1 ≤ (h₂ m).1) (hcost : ∀ m, cPM m ≤ cCM m) (a : Fin M → Bool) :
    maintenanceCost ξ cPM cCM cST h₁ a ≤ maintenanceCost ξ cPM cCM cST h₂ a := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs with ha h1 h2 h2'
  · exact le_rfl
  · exact absurd (h1.trans (hdeg m)) h2
  · exact hcost m
  · exact le_rfl
  · exact le_rfl

/-- Parameter invariance of `maintenanceCost`: identical degradation levels incur identical cost. -/
theorem maintenanceCost_congr_deg (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {h₁ h₂ : AssetState Φ}
    (hdeg : ∀ m, (h₁ m).1 = (h₂ m).1) (a : Fin M → Bool) :
    maintenanceCost ξ cPM cCM cST h₁ a = maintenanceCost ξ cPM cCM cST h₂ a := by simp [hdeg]

/-- Exact cost-difference preservation when `y` increases degradation only on machines maintained by
`b` and `a` is feasible in `y`. -/
theorem maintenanceCost_sub_eq_of_eq_of_false {ξ cPM cCM : Fin M → ℝ} (cST : ℝ)
    {x y : AssetState Φ} {a b : Fin M → Bool}
    (hxy : ∀ m, (x m).1 ≤ (y m).1) (hfalse : ∀ m, b m = false → (x m).1 = (y m).1)
    (ha : a ∈ networkActionSet ξ y) :
    maintenanceCost ξ cPM cCM cST y a - maintenanceCost ξ cPM cCM cST y b =
      maintenanceCost ξ cPM cCM cST x a - maintenanceCost ξ cPM cCM cST x b := by
  simp only [maintenanceCost_apply]
  have hsum :
      (∑ m : Fin M, ((if a m = true then if ξ m ≤ (y m).1 then cCM m else cPM m else 0) -
        (if b m = true then if ξ m ≤ (y m).1 then cCM m else cPM m else 0))) =
      (∑ m : Fin M, ((if a m = true then if ξ m ≤ (x m).1 then cCM m else cPM m else 0) -
        (if b m = true then if ξ m ≤ (x m).1 then cCM m else cPM m else 0))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases hb : b m
    · rw [hfalse m hb]
    · cases ha_m : a m
      · have hynot : ¬ ξ m ≤ (y m).1 := fun hy ↦ by have := ha m hy; simp [ha_m] at this
        have hxnot : ¬ ξ m ≤ (x m).1 := fun hx ↦ hynot (hx.trans (hxy m))
        simp [hynot, hxnot]
      · simp
  have hsub_y :
      (∑ m ∈ Finset.univ, (if a m = true then if ξ m ≤ (y m).1 then cCM m else cPM m else 0)) -
        (∑ m ∈ Finset.univ,
          (if b m = true then if ξ m ≤ (y m).1 then cCM m else cPM m else 0)) =
      ∑ m ∈ Finset.univ, ((if a m = true then if ξ m ≤ (y m).1 then cCM m else cPM m else 0) -
        (if b m = true then if ξ m ≤ (y m).1 then cCM m else cPM m else 0)) :=
    (Finset.sum_sub_distrib _ _).symm
  have hsub_x :
      (∑ m ∈ Finset.univ, (if a m = true then if ξ m ≤ (x m).1 then cCM m else cPM m else 0)) -
        (∑ m ∈ Finset.univ,
          (if b m = true then if ξ m ≤ (x m).1 then cCM m else cPM m else 0)) =
      ∑ m ∈ Finset.univ, ((if a m = true then if ξ m ≤ (x m).1 then cCM m else cPM m else 0) -
        (if b m = true then if ξ m ≤ (x m).1 then cCM m else cPM m else 0)) :=
    (Finset.sum_sub_distrib _ _).symm
  linarith

/-- Positive economic dependence (submodularity in the Boolean lattice of joint actions) for
`0 ≤ cST`. -/
theorem maintenanceCost_or_add_and_le (ξ cPM cCM : Fin M → ℝ) {cST : ℝ} (hcST : 0 ≤ cST)
    (h : AssetState Φ) (a b : Fin M → Bool) :
    maintenanceCost ξ cPM cCM cST h (fun m ↦ a m || b m) +
        maintenanceCost ξ cPM cCM cST h (fun m ↦ a m && b m) ≤
      maintenanceCost ξ cPM cCM cST h a + maintenanceCost ξ cPM cCM cST h b := by
  simp only [maintenanceCost_apply]
  have hmach :
      (∑ m : Fin M, if (a m || b m) = true then if ξ m ≤ (h m).1 then cCM m else cPM m else 0) +
        (∑ m : Fin M, if (a m && b m) = true then if ξ m ≤ (h m).1 then cCM m else cPM m else 0) =
      (∑ m : Fin M, if a m = true then if ξ m ≤ (h m).1 then cCM m else cPM m else 0) +
        (∑ m : Fin M, if b m = true then if ξ m ≤ (h m).1 then cCM m else cPM m else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; cases a m <;> cases b m <;> simp [add_comm]
  have hsetup :
      (if ∃ m, (a m || b m) = true then cST else 0) +
        (if ∃ m, (a m && b m) = true then cST else 0) ≤
      (if ∃ m, a m = true then cST else 0) + (if ∃ m, b m = true then cST else 0) := by
    by_cases hand : ∃ m, (a m && b m) = true
    · obtain ⟨m, hm⟩ := hand; rw [Bool.and_eq_true] at hm
      have ha : ∃ m, a m = true := ⟨m, hm.1⟩
      have hb : ∃ m, b m = true := ⟨m, hm.2⟩
      have hor : ∃ m, a m = true ∨ b m = true := ⟨m, Or.inl hm.1⟩
      have hand' : ∃ m, a m = true ∧ b m = true := ⟨m, hm⟩
      simp [ha, hb, hor, hand']
    · have hnot_and : ¬ ∃ m, a m = true ∧ b m = true :=
        fun ⟨m', hm'⟩ ↦ hand ⟨m', by simp [hm'.1, hm'.2]⟩
      by_cases hor : ∃ m, (a m || b m) = true
      · obtain ⟨m, hm⟩ := hor; rw [Bool.or_eq_true] at hm
        rcases hm with hma | hmb
        · have ha : ∃ m, a m = true := ⟨m, hma⟩
          have hor' : ∃ m, a m = true ∨ b m = true := ⟨m, Or.inl hma⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, hor', hnot_and, ha, ↓reduceIte, add_zero]
          split_ifs <;> linarith
        · have hb : ∃ m, b m = true := ⟨m, hmb⟩
          have hor' : ∃ m, a m = true ∨ b m = true := ⟨m, Or.inr hmb⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, hor', hnot_and, hb, ↓reduceIte, add_zero]
          split_ifs <;> linarith
      · have ha : ¬ ∃ m, a m = true := fun ⟨m, hm⟩ ↦ hor ⟨m, by simp [hm]⟩
        have hb : ¬ ∃ m, b m = true := fun ⟨m, hm⟩ ↦ hor ⟨m, by simp [hm]⟩
        have hnot_or : ¬ ∃ m, a m = true ∨ b m = true :=
          fun ⟨m, hm⟩ ↦ hor ⟨m, by rcases hm with hm | hm <;> simp [hm]⟩
        simp [ha, hb, hnot_or, hnot_and]
  linarith

/-- Additive decoupling across assets when the shared setup cost vanishes (`cST = 0`). -/
theorem maintenanceCost_zero_setup (ξ cPM cCM : Fin M → ℝ) (h : AssetState Φ) (a : Fin M → Bool) :
    maintenanceCost ξ cPM cCM 0 h a =
      ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0 := by simp

end StateActionCost

/-! ### Two-Stage Compound Poisson Markov Kernels and Permutation Invariance -/

section TransitionKernels

/-- Compound Poisson shock-damage Markov kernel sending `(r, ϕ)` to
`compoundPoissonMeasure r (κ ϕ)`. -/
noncomputable def cpDamageKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (κ : Kernel Ψ ℝ) [IsMarkovKernel κ] : Kernel (ℝ≥0 × Ψ) ℝ where
  toFun p := TauCeti.Probability.compoundPoissonMeasure p.1 (κ p.2)
  measurable' := by
    have hpair : Measurable (fun p : ℝ≥0 × Ψ ↦ (p.1, κ.probabilityMeasure p.2)) :=
      measurable_fst.prodMk (κ.measurable_probabilityMeasure.comp measurable_snd)
    simpa only [Function.comp_def, Kernel.probabilityMeasure_toMeasure] using
      TauCeti.Probability.measurable_compoundPoissonMeasure_probability.comp hpair

/-- Equational unfolding of `cpDamageKernel`. -/
theorem cpDamageKernel_def {Ψ : Type*} [MeasurableSpace Ψ] (κ : Kernel Ψ ℝ) [IsMarkovKernel κ]
    (p : ℝ≥0 × Ψ) :
    cpDamageKernel κ p = TauCeti.Probability.compoundPoissonMeasure p.1 (κ p.2) := by
  rfl

@[simp, grind =]
theorem cpDamageKernel_apply {Ψ : Type*} [MeasurableSpace Ψ] (κ : Kernel Ψ ℝ) [IsMarkovKernel κ]
    (p : ℝ≥0 × Ψ) :
    cpDamageKernel κ p = TauCeti.Probability.compoundPoissonMeasure p.1 (κ p.2) := by
  rfl

/-- `cpDamageKernel κ` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelCpDamageKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (κ : Kernel Ψ ℝ) [IsMarkovKernel κ] : IsMarkovKernel (cpDamageKernel κ) :=
  ⟨fun p ↦ TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure p.1 (κ p.2)⟩

/-- Single-asset Stage 1 post-action transition kernel. -/
noncomputable def machinePostActionKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) (priorPhi : Measure Ψ) (a_m : Bool) :
    Kernel (ℝ × ℝ≥0 × Ψ) (ℝ × ℝ≥0 × Ψ) :=
  match a_m with
  | false => Kernel.id
  | true => Kernel.const (ℝ × ℝ≥0 × Ψ) ((Measure.dirac (0 : ℝ)).prod (Λ_m.prod priorPhi))

/-- Equational unfolding of `machinePostActionKernel`. -/
theorem machinePostActionKernel_def {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) (priorPhi : Measure Ψ) (a_m : Bool) :
    machinePostActionKernel Λ_m priorPhi a_m = match a_m with
      | false => Kernel.id
      | true => Kernel.const (ℝ × ℝ≥0 × Ψ) ((Measure.dirac (0 : ℝ)).prod (Λ_m.prod priorPhi)) := by
  rfl

@[simp, grind =]
theorem machinePostActionKernel_false {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) (priorPhi : Measure Ψ) :
    machinePostActionKernel Λ_m priorPhi false = Kernel.id := by rfl

@[simp, grind =]
theorem machinePostActionKernel_true {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) (priorPhi : Measure Ψ) :
    machinePostActionKernel Λ_m priorPhi true =
      Kernel.const (ℝ × ℝ≥0 × Ψ) ((Measure.dirac (0 : ℝ)).prod (Λ_m.prod priorPhi)) := by rfl

/-- Pointwise evaluation of `machinePostActionKernel`. -/
theorem machinePostActionKernel_apply {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) (priorPhi : Measure Ψ) (a_m : Bool) (s : ℝ × ℝ≥0 × Ψ) :
    machinePostActionKernel Λ_m priorPhi a_m s =
      if a_m = true then (Measure.dirac (0 : ℝ)).prod (Λ_m.prod priorPhi)
      else Measure.dirac s := by cases a_m <;> simp [Kernel.id_apply]

/-- `machinePostActionKernel` is a Markov kernel when `Λ_m` and `priorPhi` are probability
measures. -/
instance instIsMarkovKernelMachinePostActionKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) [IsProbabilityMeasure Λ_m]
    (priorPhi : Measure Ψ) [IsProbabilityMeasure priorPhi] (a_m : Bool) :
    IsMarkovKernel (machinePostActionKernel Λ_m priorPhi a_m) := by
  cases a_m
  · exact inferInstanceAs (IsMarkovKernel Kernel.id)
  · exact inferInstanceAs (IsMarkovKernel (Kernel.const _ _))

/-- Composition of two single-asset Stage 1 post-action kernels corresponds to Boolean
disjunction. -/
theorem machinePostActionKernel_comp {Ψ : Type*} [MeasurableSpace Ψ]
    (Λ_m : Measure ℝ≥0) [IsProbabilityMeasure Λ_m]
    (priorPhi : Measure Ψ) [IsProbabilityMeasure priorPhi] (b_m a_m : Bool) :
    machinePostActionKernel Λ_m priorPhi b_m ∘ₖ machinePostActionKernel Λ_m priorPhi a_m =
      machinePostActionKernel Λ_m priorPhi (b_m || a_m) := by
  cases b_m <;> cases a_m <;> simp

/-- Single-asset Stage 2 compound Poisson degradation kernel. -/
noncomputable def machineDegradationKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (κ : Kernel Ψ ℝ) [IsMarkovKernel κ] : Kernel (ℝ × ℝ≥0 × Ψ) (ℝ × ℝ≥0 × Ψ) where
  toFun s :=
    (TauCeti.Probability.compoundPoissonMeasure s.2.1 (κ s.2.2)).map (fun z ↦ (s.1 + z, s.2))
  measurable' := by
    let η : Kernel (ℝ × ℝ≥0 × Ψ) (ℝ × ℝ≥0 × Ψ) :=
      (Kernel.id ×ₖ (cpDamageKernel κ).comap Prod.snd measurable_snd).map
        (fun p : (ℝ × ℝ≥0 × Ψ) × ℝ ↦ (p.1.1 + p.2, p.1.2))
    have h_eq : (fun s : ℝ × ℝ≥0 × Ψ ↦
        (TauCeti.Probability.compoundPoissonMeasure s.2.1 (κ s.2.2)).map
          (fun z ↦ (s.1 + z, s.2))) = η := by
      funext s
      have hm1 : Measurable (fun p : (ℝ × ℝ≥0 × Ψ) × ℝ ↦ (p.1.1 + p.2, p.1.2)) :=
        ((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)
      rw [Kernel.map_apply _ hm1, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hm1 measurable_prodMk_left]
      rfl
    rw [h_eq]; exact η.measurable

/-- Equational unfolding of `machineDegradationKernel`. -/
theorem machineDegradationKernel_def {Ψ : Type*} [MeasurableSpace Ψ]
    (κ : Kernel Ψ ℝ) [IsMarkovKernel κ] (s : ℝ × ℝ≥0 × Ψ) :
    machineDegradationKernel κ s =
      (TauCeti.Probability.compoundPoissonMeasure s.2.1 (κ s.2.2)).map
        (fun z ↦ (s.1 + z, s.2)) := by rfl

@[simp, grind =]
theorem machineDegradationKernel_apply {Ψ : Type*} [MeasurableSpace Ψ]
    (κ : Kernel Ψ ℝ) [IsMarkovKernel κ] (s : ℝ × ℝ≥0 × Ψ) :
    machineDegradationKernel κ s =
      (TauCeti.Probability.compoundPoissonMeasure s.2.1 (κ s.2.2)).map
        (fun z ↦ (s.1 + z, s.2)) := by rfl

/-- `machineDegradationKernel κ` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelMachineDegradationKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (κ : Kernel Ψ ℝ) [IsMarkovKernel κ] : IsMarkovKernel (machineDegradationKernel κ) :=
  ⟨fun s ↦ by
    have hm : Measurable (fun z : ℝ ↦ (s.1 + z, s.2)) :=
      (measurable_const.add measurable_id).prodMk measurable_const
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
      (TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure s.2.1 (κ s.2.2))⟩

/-- Composed single-asset one-epoch transition kernel. -/
noncomputable def machineStepKernel {M : ℕ} {Φ : Fin M → Set ℝ}
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (m : Fin M) (a_m : Bool) : Kernel (ℝ × ℝ≥0 × Φ m) (ℝ × ℝ≥0 × Φ m) :=
  machineDegradationKernel (ν m) ∘ₖ machinePostActionKernel (Λ m) (priorPhi m) a_m

/-- Equational unfolding of `machineStepKernel`. -/
theorem machineStepKernel_def {M : ℕ} {Φ : Fin M → Set ℝ}
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m)) (m : Fin M) (a_m : Bool) :
    machineStepKernel ν Λ priorPhi m a_m =
      machineDegradationKernel (ν m) ∘ₖ machinePostActionKernel (Λ m) (priorPhi m) a_m := by rfl

/-- `machineStepKernel` is a Markov kernel when `Λ m` and `priorPhi m` are probability measures. -/
instance instIsMarkovKernelMachineStepKernel {M : ℕ} {Φ : Fin M → Set ℝ}
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
    (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]
    (m : Fin M) (a_m : Bool) : IsMarkovKernel (machineStepKernel ν Λ priorPhi m a_m) := by
  rw [machineStepKernel_def]; infer_instance

/-- Under postponement (`false`), `machineStepKernel` equals `machineDegradationKernel (ν m)`. -/
@[simp, grind =]
theorem machineStepKernel_false {M : ℕ} {Φ : Fin M → Set ℝ}
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m)) (m : Fin M) :
    machineStepKernel ν Λ priorPhi m false = machineDegradationKernel (ν m) := by
  simp [machineStepKernel_def]

/-- Explicit transition measure of `machineStepKernel` under postponement (`a_m = false`). -/
theorem machineStepKernel_apply_false {M : ℕ} {Φ : Fin M → Set ℝ}
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (m : Fin M) (s : ℝ × ℝ≥0 × Φ m) :
    machineStepKernel ν Λ priorPhi m false s =
      (TauCeti.Probability.compoundPoissonMeasure s.2.1 (ν m s.2.2)).map
        (fun z ↦ (s.1 + z, s.2)) := by simp

/-- Explicit transition measure of `machineStepKernel` under replacement (`a_m = true`), independent
of `s`. -/
theorem machineStepKernel_apply_true {M : ℕ} {Φ : Fin M → Set ℝ}
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
    (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]
    (m : Fin M) (s : ℝ × ℝ≥0 × Φ m) :
    machineStepKernel ν Λ priorPhi m true s =
      ((Λ m).prod (priorPhi m)).bind (fun p ↦
        (TauCeti.Probability.compoundPoissonMeasure p.1 (ν m p.2)).map (fun z ↦ (z, p))) := by
  rw [machineStepKernel_def, machinePostActionKernel_true, Kernel.comp_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.bind_map measurable_prodMk_left.aemeasurable
      (machineDegradationKernel (ν m)).measurable.aemeasurable]
  congr 1 with p; simp

private lemma measurable_pi_of_markovKernel {α : Type*} [MeasurableSpace α] :
    ∀ {N : ℕ} {β : Fin N → Type*} [∀ m, MeasurableSpace (β m)]
      (κ : ∀ m, Kernel α (β m)) [∀ m, IsMarkovKernel (κ m)],
      Measurable (fun x : α ↦ Measure.pi (fun m ↦ κ m x))
  | 0, β, _, κ, _ => by
    have hconst : (fun x : α ↦ Measure.pi (fun m ↦ κ m x)) =
        fun _ ↦ Measure.dirac (fun m : Fin 0 ↦ Fin.elim0 m) := by
      funext x; rw [Measure.pi_of_empty]; congr
    rw [hconst]; exact measurable_const
  | N + 1, β, _, κ, _ => by
    let η : Kernel α (∀ j : Fin N, β (Fin.succ j)) :=
      ⟨fun x ↦ Measure.pi (fun j ↦ κ (Fin.succ j) x),
        measurable_pi_of_markovKernel (fun j ↦ κ (Fin.succ j))⟩
    let _ : IsMarkovKernel η := ⟨fun x ↦ Measure.pi.instIsProbabilityMeasure _⟩
    let ζ : Kernel α (∀ m : Fin (N + 1), β m) :=
      (κ 0 ×ₖ η).map (MeasurableEquiv.piFinSuccAbove β 0).symm
    have h_eq : (fun x : α ↦ Measure.pi (fun m ↦ κ m x)) = ζ := by
      funext x
      have hmap : ζ x = ((κ 0 ×ₖ η) x).map (MeasurableEquiv.piFinSuccAbove β 0).symm :=
        Kernel.map_apply _ (MeasurableEquiv.piFinSuccAbove β 0).symm.measurable x
      rw [hmap, Kernel.prod_apply]
      exact ((measurePreserving_piFinSuccAbove (fun m ↦ κ m x) 0).symm).map_eq.symm
    rw [h_eq]; exact ζ.measurable

/-- Independent finite-product Markov kernel `x ↦ Measure.pi (fun m ↦ κ m x)`. -/
noncomputable def piMarkovKernel {α : Type*} [MeasurableSpace α]
    {N : ℕ} {β : Fin N → Type*} [∀ m, MeasurableSpace (β m)]
    (κ : ∀ m, Kernel α (β m)) [∀ m, IsMarkovKernel (κ m)] : Kernel α (∀ m, β m) where
  toFun x := Measure.pi (fun m ↦ κ m x)
  measurable' := measurable_pi_of_markovKernel κ

/-- Equational unfolding of `piMarkovKernel`. -/
theorem piMarkovKernel_def {α : Type*} [MeasurableSpace α]
    {N : ℕ} {β : Fin N → Type*} [∀ m, MeasurableSpace (β m)]
    (κ : ∀ m, Kernel α (β m)) [∀ m, IsMarkovKernel (κ m)] (x : α) :
    piMarkovKernel κ x = Measure.pi (fun m ↦ κ m x) := by rfl

@[simp, grind =]
theorem piMarkovKernel_apply {α : Type*} [MeasurableSpace α]
    {N : ℕ} {β : Fin N → Type*} [∀ m, MeasurableSpace (β m)]
    (κ : ∀ m, Kernel α (β m)) [∀ m, IsMarkovKernel (κ m)] (x : α) :
    piMarkovKernel κ x = Measure.pi (fun m ↦ κ m x) := by rfl

/-- `piMarkovKernel κ` is a Markov kernel whenever every coordinate kernel `κ m` is Markov. -/
instance instIsMarkovKernelPiMarkovKernel {α : Type*} [MeasurableSpace α]
    {N : ℕ} {β : Fin N → Type*} [∀ m, MeasurableSpace (β m)]
    (κ : ∀ m, Kernel α (β m)) [∀ m, IsMarkovKernel (κ m)] :
    IsMarkovKernel (piMarkovKernel κ) :=
  ⟨fun x ↦ by rw [piMarkovKernel_apply]; exact Measure.pi.instIsProbabilityMeasure _⟩

private lemma lintegral_fin_prod_eq_prod :
    ∀ {N : ℕ} {E : Fin N → Type*} [∀ m, MeasurableSpace (E m)]
      (μ : ∀ m, Measure (E m)) [∀ m, SigmaFinite (μ m)]
      (f : ∀ m, E m → ℝ≥0∞), (∀ m, Measurable (f m)) →
      ∫⁻ x : (∀ m, E m), ∏ m, f m (x m) ∂Measure.pi μ = ∏ m, ∫⁻ z, f m z ∂μ m
  | 0, E, _, μ, _, f, _ => by simp [Measure.pi_empty_univ]
  | N + 1, E, _, μ, _, f, hf => by
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hmeas_prod : Measurable (fun x : ∀ m, E m ↦ ∏ m, f m (x m)) :=
      Finset.measurable_prod Finset.univ fun m _ ↦ (hf m).comp (measurable_pi_apply m)
    have hfun : (fun p : E 0 × (∀ j : Fin N, E (Fin.succ j)) ↦
          ∏ m : Fin (N + 1), f m ((MeasurableEquiv.piFinSuccAbove E 0).symm p m)) =
        fun p ↦ f 0 p.1 * ∏ j : Fin N, f (Fin.succ j) (p.2 j) := by
      funext ⟨x₀, xs⟩; rw [Fin.prod_univ_succ]; rfl
    have hpi_sf : SigmaFinite (Measure.pi fun j : Fin N ↦ μ (Fin.succ j)) :=
      Measure.pi.sigmaFinite _
    have hmul :
        ∫⁻ p : E 0 × (∀ j : Fin N, E (Fin.succ j)),
            f 0 p.1 * ∏ j : Fin N, f (Fin.succ j) (p.2 j)
            ∂((μ 0).prod (Measure.pi fun j ↦ μ (Fin.succ j))) =
          (∫⁻ x, f 0 x ∂μ 0) * ∫⁻ xs : ∀ j : Fin N, E (Fin.succ j),
            ∏ j : Fin N, f (Fin.succ j) (xs j) ∂Measure.pi (fun j ↦ μ (Fin.succ j)) :=
      lintegral_prod_mul (hf 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hf (Fin.succ j)).comp (measurable_pi_apply j)).aemeasurable
    rw [← hmp.lintegral_comp hmeas_prod]
    change ∫⁻ p, (fun x : ∀ m, E m ↦ ∏ m, f m (x m))
        ((MeasurableEquiv.piFinSuccAbove E 0).symm p)
        ∂((μ 0).prod (Measure.pi fun j ↦ μ (Fin.succ j))) = ∏ m, ∫⁻ z, f m z ∂μ m
    dsimp only; rw [hfun, hmul, lintegral_fin_prod_eq_prod (fun j ↦ μ (Fin.succ j))
      (fun j ↦ f (Fin.succ j)) (fun j ↦ hf (Fin.succ j)), Fin.prod_univ_succ]

private lemma piMarkovKernel_comp_coord {N : ℕ} {β γ δ : Fin N → Type*}
    [∀ m, MeasurableSpace (β m)] [∀ m, MeasurableSpace (γ m)] [∀ m, MeasurableSpace (δ m)]
    (η : ∀ m, Kernel (γ m) (δ m)) [∀ m, IsMarkovKernel (η m)]
    (κ : ∀ m, Kernel (β m) (γ m)) [∀ m, IsMarkovKernel (κ m)] :
    piMarkovKernel (fun m ↦ (η m).comap (fun y : ∀ i, γ i ↦ y m) (measurable_pi_apply m)) ∘ₖ
        piMarkovKernel (fun m ↦ (κ m).comap (fun x : ∀ i, β i ↦ x m) (measurable_pi_apply m)) =
      piMarkovKernel (fun m ↦
        (η m ∘ₖ κ m).comap (fun x : ∀ i, β i ↦ x m) (measurable_pi_apply m)) := by
  ext x : 1; rw [piMarkovKernel_apply]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Kernel.comp_apply' _ _ _ (MeasurableSet.univ_pi hs)]
  simp only [piMarkovKernel_apply, Kernel.comap_apply, Measure.pi_pi]
  rw [lintegral_fin_prod_eq_prod (fun m ↦ κ m (x m)) (fun m z ↦ η m z (s m))
    (fun m ↦ Kernel.measurable_coe (η m) (hs m))]
  refine Finset.prod_congr rfl fun m _ ↦ ?_; rw [Kernel.comp_apply' _ _ _ (hs m)]

section NetworkKernels

variable {M : ℕ} {Φ : Fin M → Set ℝ}

section Stage1Kernels

section Stage1Basic

variable (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))

private lemma measurable_update_assetState (m : Fin M) :
    Measurable (fun p : AssetState Φ × (ℝ × ℝ≥0 × Φ m) ↦ Function.update p.1 m p.2) := by
  rw [measurable_pi_iff]; intro m'
  by_cases hm : m' = m
  · subst hm; simpa only [Function.update_self] using measurable_snd
  · have heq : (fun p : AssetState Φ × (ℝ × ℝ≥0 × Φ m) ↦ Function.update p.1 m p.2 m') =
        fun p ↦ p.1 m' := funext fun p ↦ Function.update_of_ne hm p.2 p.1
    rw [heq]; exact (measurable_pi_apply m').comp measurable_fst

/-- Single-coordinate Stage 1 kernel updating only asset `m` with action `a_m`. -/
noncomputable def coordPostActionKernel
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (m : Fin M) (a_m : Bool) : Kernel (AssetState Φ) (AssetState Φ) :=
  (Kernel.id ×ₖ
      (machinePostActionKernel (Λ m) (priorPhi m) a_m).comap (fun h : AssetState Φ ↦ h m)
        (measurable_pi_apply m)).map
    (fun p : AssetState Φ × (ℝ × ℝ≥0 × Φ m) ↦ Function.update p.1 m p.2)

/-- Equational unfolding of `coordPostActionKernel`. -/
theorem coordPostActionKernel_def
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (m : Fin M) (a_m : Bool) :
    coordPostActionKernel Λ priorPhi m a_m =
      (Kernel.id ×ₖ
          (machinePostActionKernel (Λ m) (priorPhi m) a_m).comap (fun h : AssetState Φ ↦ h m)
            (measurable_pi_apply m)).map
        (fun p : AssetState Φ × (ℝ × ℝ≥0 × Φ m) ↦ Function.update p.1 m p.2) := by rfl

@[simp, grind =]
theorem coordPostActionKernel_apply
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (m : Fin M) [IsProbabilityMeasure (Λ m)] [IsProbabilityMeasure (priorPhi m)]
    (a_m : Bool) (h : AssetState Φ) :
    coordPostActionKernel Λ priorPhi m a_m h =
      (machinePostActionKernel (Λ m) (priorPhi m) a_m (h m)).map (Function.update h m) := by
  rw [coordPostActionKernel_def, Kernel.map_apply _ (measurable_update_assetState m),
    Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_update_assetState m) measurable_prodMk_left]; rfl

/-- Sequential Stage 1 post-action kernel processing the first `k` assets along `σ`. -/
noncomputable def seqPostActionPrefixKernel
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    ℕ → Kernel (AssetState Φ) (AssetState Φ)
  | 0 => Kernel.id
  | k + 1 =>
    if hk : k < M then
      coordPostActionKernel Λ priorPhi (σ ⟨k, hk⟩) (a (σ ⟨k, hk⟩)) ∘ₖ
        seqPostActionPrefixKernel Λ priorPhi σ a k
    else seqPostActionPrefixKernel Λ priorPhi σ a k

/-- Equational unfolding of `seqPostActionPrefixKernel` at `0`. -/
@[simp, grind =]
theorem seqPostActionPrefixKernel_zero
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    seqPostActionPrefixKernel Λ priorPhi σ a 0 = Kernel.id := by rfl

/-- Equational unfolding of `seqPostActionPrefixKernel` at `k + 1`. -/
theorem seqPostActionPrefixKernel_succ
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) (k : ℕ) :
    seqPostActionPrefixKernel Λ priorPhi σ a (k + 1) =
      if hk : k < M then
        coordPostActionKernel Λ priorPhi (σ ⟨k, hk⟩) (a (σ ⟨k, hk⟩)) ∘ₖ
          seqPostActionPrefixKernel Λ priorPhi σ a k
      else seqPostActionPrefixKernel Λ priorPhi σ a k := by rfl

/-- Sequential Stage 1 network post-action kernel along permutation `σ : Equiv.Perm (Fin M)`. -/
noncomputable def seqPostActionKernel
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    Kernel (AssetState Φ) (AssetState Φ) :=
  seqPostActionPrefixKernel Λ priorPhi σ a M

/-- Equational unfolding of `seqPostActionKernel`. -/
theorem seqPostActionKernel_def
    (Λ : Fin M → Measure ℝ≥0) (priorPhi : ∀ m, Measure (Φ m))
    (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    seqPostActionKernel Λ priorPhi σ a = seqPostActionPrefixKernel Λ priorPhi σ a M := by rfl

end Stage1Basic

section Stage1Markov

variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Network-wide Stage 1 post-action kernel. -/
noncomputable def networkPostActionKernel (a : Fin M → Bool) :
    Kernel (AssetState Φ) (AssetState Φ) :=
  piMarkovKernel fun m ↦
    (machinePostActionKernel (Λ m) (priorPhi m) (a m)).comap (fun h : AssetState Φ ↦ h m)
      (measurable_pi_apply m)

/-- Equational unfolding of `networkPostActionKernel`. -/
theorem networkPostActionKernel_def (a : Fin M → Bool) (h : AssetState Φ) :
    networkPostActionKernel Λ priorPhi a h =
      Measure.pi (fun m ↦ machinePostActionKernel (Λ m) (priorPhi m) (a m) (h m)) := by rfl

@[simp, grind =]
theorem networkPostActionKernel_apply (a : Fin M → Bool) (h : AssetState Φ) :
    networkPostActionKernel Λ priorPhi a h =
      Measure.pi (fun m ↦ machinePostActionKernel (Λ m) (priorPhi m) (a m) (h m)) := by rfl

/-- `networkPostActionKernel Λ priorPhi a` is a Markov kernel. -/
instance instIsMarkovKernelNetworkPostActionKernel (a : Fin M → Bool) :
    IsMarkovKernel (networkPostActionKernel Λ priorPhi a) := by
  unfold networkPostActionKernel; infer_instance

/-- Postponing all assets in Stage 1 acts as the identity kernel on `AssetState Φ`. -/
@[simp] theorem networkPostActionKernel_false :
    networkPostActionKernel Λ priorPhi (fun _ ↦ false) = Kernel.id := by
  ext h : 1; rw [networkPostActionKernel_apply, Kernel.id_apply]
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [machinePostActionKernel_false, Kernel.id_apply]
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hh : ∀ m, h m ∈ s m
  · have hmem : h ∈ Set.univ.pi s := fun m _ ↦ hh m
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    refine (Finset.prod_eq_one (f := fun m ↦ (Measure.dirac (h m)) (s m)) fun m _ ↦ ?_).symm
    rw [Measure.dirac_apply' _ (hs m), Set.indicator_of_mem (hh m), Pi.one_apply]
  · push Not at hh; obtain ⟨m₀, hm₀⟩ := hh
    have hnot : h ∉ Set.univ.pi s := fun hall ↦ hm₀ (hall m₀ (Set.mem_univ _))
    rw [Set.indicator_of_notMem hnot]
    refine (Finset.prod_eq_zero (Finset.mem_univ m₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs m₀), Set.indicator_of_notMem hm₀]

/-- Composing two network Stage 1 post-action kernels corresponds to coordinatewise disjunction. -/
theorem networkPostActionKernel_comp (b a : Fin M → Bool) :
    networkPostActionKernel Λ priorPhi b ∘ₖ networkPostActionKernel Λ priorPhi a =
      networkPostActionKernel Λ priorPhi (fun m ↦ b m || a m) := by
  unfold networkPostActionKernel
  rw [piMarkovKernel_comp_coord]
  simp_rw [machinePostActionKernel_comp]

/-- `coordPostActionKernel Λ priorPhi m a_m` is a Markov kernel. -/
instance instIsMarkovKernelCoordPostActionKernel (m : Fin M) (a_m : Bool) :
    IsMarkovKernel (coordPostActionKernel Λ priorPhi m a_m) :=
  ⟨fun h ↦ by
    rw [coordPostActionKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_update_assetState m).comp measurable_prodMk_left).aemeasurable).mpr
      inferInstance⟩

/-- Updating asset `m` alone via `coordPostActionKernel` coincides with `networkPostActionKernel`
for `Function.update (fun _ ↦ false) m a_m`. -/
theorem coordPostActionKernel_eq_networkPostActionKernel_update (m : Fin M) (a_m : Bool) :
    coordPostActionKernel Λ priorPhi m a_m =
      networkPostActionKernel Λ priorPhi (Function.update (fun _ ↦ false) m a_m) := by
  ext h : 1; rw [coordPostActionKernel_apply, networkPostActionKernel_apply]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas_upd : Measurable (Function.update h m) :=
    (measurable_update_assetState m).comp measurable_prodMk_left
  rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
  by_cases hh : ∀ m' ≠ m, h m' ∈ s m'
  · have hpre : Function.update h m ⁻¹' Set.univ.pi s = s m := by
      ext z; simp only [Set.mem_preimage, Set.mem_univ_pi]
      refine ⟨fun hz ↦ by simpa using hz m, fun hz m' ↦ ?_⟩
      by_cases hm' : m' = m
      · subst hm'; simpa using hz
      · simpa [hm'] using hh m' hm'
    rw [hpre, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have herase : ∏ x ∈ Finset.univ.erase m, machinePostActionKernel (Λ x) (priorPhi x)
        (Function.update (fun _ ↦ false) m a_m x) (h x) (s x) = 1 := by
      refine Finset.prod_eq_one fun m' hm' ↦ ?_
      have hne : m' ≠ m := Finset.ne_of_mem_erase hm'
      simp only [Function.update_of_ne hne, machinePostActionKernel_false, Kernel.id_apply]
      rw [Measure.dirac_apply' _ (hs m'), Set.indicator_of_mem (hh m' hne), Pi.one_apply]
    rw [herase, mul_one, Function.update_self]
  · push Not at hh; obtain ⟨m₀, hm₀_ne, hm₀⟩ := hh
    have hpre : Function.update h m ⁻¹' Set.univ.pi s = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
      intro hall; have := hall m₀; rw [Function.update_of_ne hm₀_ne] at this; exact hm₀ this
    rw [hpre, measure_empty]
    refine (Finset.prod_eq_zero (Finset.mem_univ m₀) ?_).symm
    simp only [Function.update_of_ne hm₀_ne, machinePostActionKernel_false, Kernel.id_apply]
    rw [Measure.dirac_apply' _ (hs m₀), Set.indicator_of_notMem hm₀]

private lemma seqPostActionPrefixKernel_eq_networkPostActionKernel (σ : Equiv.Perm (Fin M))
    (a : Fin M → Bool) :
    ∀ k ≤ M, seqPostActionPrefixKernel Λ priorPhi σ a k =
      networkPostActionKernel Λ priorPhi (fun m ↦ if (σ.symm m).1 < k then a m else false)
  | 0, _ => by simp
  | k + 1, hkM => by
    have hk : k < M := Nat.lt_of_succ_le hkM
    rw [seqPostActionPrefixKernel_succ]; split_ifs
    rw [seqPostActionPrefixKernel_eq_networkPostActionKernel σ a k hk.le,
      coordPostActionKernel_eq_networkPostActionKernel_update, networkPostActionKernel_comp]
    congr 1; funext m
    by_cases hm : m = σ ⟨k, hk⟩
    · subst hm; simp
    · have hne : (σ.symm m).1 ≠ k := fun heq ↦ by
        apply hm
        have h1 : σ.symm m = ⟨k, hk⟩ := Fin.ext heq
        simpa [eq_comm] using congrArg σ h1
      have hlt_iff : (σ.symm m).1 < k + 1 ↔ (σ.symm m).1 < k :=
        ⟨fun hlt ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne, Nat.lt_succ_of_lt⟩
      simp [Function.update_of_ne hm, hlt_iff]

/-- Exact permutation invariance of Stage 1 sequential action processing. -/
@[simp, grind =] theorem seqPostActionKernel_eq_networkPostActionKernel (σ : Equiv.Perm (Fin M))
    (a : Fin M → Bool) :
    seqPostActionKernel Λ priorPhi σ a = networkPostActionKernel Λ priorPhi a := by
  rw [seqPostActionKernel_def,
    seqPostActionPrefixKernel_eq_networkPostActionKernel Λ priorPhi σ a M le_rfl]
  congr 1; funext m; simp [(σ.symm m).2]

/-- `seqPostActionKernel` is a Markov kernel for every permutation `σ`. -/
instance instIsMarkovKernelSeqPostActionKernel (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    IsMarkovKernel (seqPostActionKernel Λ priorPhi σ a) := by
  rw [seqPostActionKernel_eq_networkPostActionKernel]; infer_instance

/-- Any two permutations `σ₁, σ₂ : Equiv.Perm (Fin M)` induce identical Stage 1 kernels. -/
theorem seqPostActionKernel_perm_invariant (σ₁ σ₂ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    seqPostActionKernel Λ priorPhi σ₁ a = seqPostActionKernel Λ priorPhi σ₂ a := by simp

end Stage1Markov

end Stage1Kernels

section FullKernels

variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]

/-- Network-wide Stage 2 compound Poisson degradation kernel. -/
noncomputable def networkDegradationKernel : Kernel (AssetState Φ) (AssetState Φ) :=
  piMarkovKernel fun m ↦
    (machineDegradationKernel (ν m)).comap (fun h : AssetState Φ ↦ h m) (measurable_pi_apply m)

/-- Equational unfolding of `networkDegradationKernel`. -/
theorem networkDegradationKernel_def (h : AssetState Φ) :
    networkDegradationKernel ν h =
      Measure.pi (fun m ↦ machineDegradationKernel (ν m) (h m)) := by rfl

@[simp, grind =] theorem networkDegradationKernel_apply (h : AssetState Φ) :
    networkDegradationKernel ν h =
      Measure.pi (fun m ↦ machineDegradationKernel (ν m) (h m)) := by rfl

/-- `networkDegradationKernel ν` is a Markov kernel. -/
instance instIsMarkovKernelNetworkDegradationKernel :
    IsMarkovKernel (networkDegradationKernel ν) := by
  unfold networkDegradationKernel; infer_instance

variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- One-epoch `M`-asset network Markov transition kernel under joint action `a : Fin M → Bool`. -/
noncomputable def mdpStepKernel (a : Fin M → Bool) : Kernel (AssetState Φ) (AssetState Φ) :=
  piMarkovKernel fun m ↦
    (machineStepKernel ν Λ priorPhi m (a m)).comap (fun h : AssetState Φ ↦ h m)
      (measurable_pi_apply m)

/-- Equational unfolding of `mdpStepKernel`. -/
theorem mdpStepKernel_def (a : Fin M → Bool) (h : AssetState Φ) :
    mdpStepKernel ν Λ priorPhi a h =
      Measure.pi (fun m ↦ machineStepKernel ν Λ priorPhi m (a m) (h m)) := by rfl

@[simp, grind =] theorem mdpStepKernel_apply (a : Fin M → Bool) (h : AssetState Φ) :
    mdpStepKernel ν Λ priorPhi a h =
      Measure.pi (fun m ↦ machineStepKernel ν Λ priorPhi m (a m) (h m)) := by rfl

/-- `mdpStepKernel ν Λ priorPhi a` is a Markov kernel. -/
instance instIsMarkovKernelMdpStepKernel (a : Fin M → Bool) :
    IsMarkovKernel (mdpStepKernel ν Λ priorPhi a) := by unfold mdpStepKernel; infer_instance

/-- Exact two-stage network factorization of `mdpStepKernel`. -/
theorem mdpStepKernel_eq_comp (a : Fin M → Bool) :
    mdpStepKernel ν Λ priorPhi a =
      networkDegradationKernel ν ∘ₖ networkPostActionKernel Λ priorPhi a := by
  unfold mdpStepKernel networkDegradationKernel networkPostActionKernel
  rw [piMarkovKernel_comp_coord]; rfl

/-- Two states `x` and `y` agreeing on unmaintained assets have identical next-state
distributions. -/
theorem mdpStepKernel_congr_of_false {a : Fin M → Bool} {x y : AssetState Φ}
    (hfalse : ∀ m, a m = false → x m = y m) :
    mdpStepKernel ν Λ priorPhi a x = mdpStepKernel ν Λ priorPhi a y := by
  rw [mdpStepKernel_apply, mdpStepKernel_apply]; congr 1 with m
  cases ha : a m
  · rw [hfalse m ha]
  · rw [machineStepKernel_apply_true, machineStepKernel_apply_true]

/-- State-action transition kernel `(h, a) ↦ mdpStepKernel ν Λ priorPhi a h`. -/
noncomputable def mdpTransitionKernel :
    Kernel (AssetState Φ × (Fin M → Bool)) (AssetState Φ) where
  toFun p := mdpStepKernel ν Λ priorPhi p.2 p.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq :
        (fun p : AssetState Φ × (Fin M → Bool) ↦ mdpStepKernel ν Λ priorPhi p.2 p.1 s) =
          fun p ↦ ∑ a₀ : Fin M → Bool,
            if p.2 = a₀ then mdpStepKernel ν Λ priorPhi a₀ p.1 s else 0 := by
      funext ⟨h, a⟩; simp
    rw [heq]; refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.ite
      ((measurableSet_singleton a₀).preimage measurable_snd)
      ((Kernel.measurable_coe (mdpStepKernel ν Λ priorPhi a₀) hs).comp measurable_fst)
      measurable_const

/-- Equational unfolding of `mdpTransitionKernel`. -/
theorem mdpTransitionKernel_def (p : AssetState Φ × (Fin M → Bool)) :
    mdpTransitionKernel ν Λ priorPhi p = mdpStepKernel ν Λ priorPhi p.2 p.1 := by rfl

@[simp, grind =] theorem mdpTransitionKernel_apply (p : AssetState Φ × (Fin M → Bool)) :
    mdpTransitionKernel ν Λ priorPhi p = mdpStepKernel ν Λ priorPhi p.2 p.1 := by rfl

/-- `mdpTransitionKernel ν Λ priorPhi` is a Markov kernel. -/
instance instIsMarkovKernelMdpTransitionKernel :
    IsMarkovKernel (mdpTransitionKernel ν Λ priorPhi) :=
  ⟨fun p ↦ by rw [mdpTransitionKernel_apply]; infer_instance⟩

/-- Composing Stage 2 degradation after sequential Stage 1 processing recovers `mdpStepKernel`. -/
theorem networkDegradationKernel_comp_seqPostActionKernel (σ : Equiv.Perm (Fin M))
    (a : Fin M → Bool) :
    networkDegradationKernel ν ∘ₖ seqPostActionKernel Λ priorPhi σ a =
      mdpStepKernel ν Λ priorPhi a := by
  rw [seqPostActionKernel_eq_networkPostActionKernel, mdpStepKernel_eq_comp]

end FullKernels

end NetworkKernels

end TransitionKernels

end Papers.arxiv_2410_18246
