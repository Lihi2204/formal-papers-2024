module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Álvarez-Miranda, Markus Sinnl,
   Kübra Tanınmış, "Competing for the most profitable tour: The orienteering interdiction game",
   arXiv:2407.02959, https://arxiv.org/abs/2407.02959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02959.Tours
public import Mathlib.Analysis.Convex.Function

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilevel Model, Single-Level Interdiction-Cut Reformulation, and Separation

This module formalizes the bilevel orienteering interdiction game `(OIGB)`, its single-level
interdiction-cut reformulation `(OIGS)`, the exactness theorem (`oigs_models_oig`), structural
properties of the optimal value and follower value function $\Phi(\mathbf{z})$, and the follower
separation problem `(SEP)` from Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra Tanınmış
(`arXiv:2407.02959`).

## Main declarations

- **Leader subset parametrization & `(OIGB)` optimality**: `leaderSetInd`, `leaderSetInd_def`,
  `leaderSetInd_apply`, `isBinaryVec_leaderSetInd`, `sum_leaderSetInd`,
  `OIGInstance.leaderFeasibleSubsets`, `OIGInstance.mem_leaderFeasibleSubsets_iff`,
  `OIGInstance.empty_mem_leaderFeasibleSubsets`, `OIGInstance.leaderFeasible_iff_exists_subset`,
  `OIGInstance.IsOptimalOIGB`, `OIGInstance.optValOIGB`, `OIGInstance.exists_isOptimalOIGB`,
  `OIGInstance.isOptimalOIGB_iff_valueFn_eq_optValOIGB`, `OIGInstance.optValOIGB_le_valueFn`.
- **Single-level interdiction-cut formulation `(OIGS)`**: `OIGInstance.SatisfiesICUT`,
  `OIGInstance.satisfiesICUT_iff_sepBinary`, `OIGInstance.IsFeasibleOIGS`,
  `OIGInstance.IsOptimalOIGS`, `OIGInstance.optValOIGS`,
  `OIGInstance.isFeasibleOIGS_iff_valueFn_le`, `OIGInstance.isLeast_isFeasibleOIGS_valueFn`,
  `OIGInstance.isOptimalOIGS_iff_isOptimalOIGB`, `OIGInstance.exists_isOptimalOIGS`,
  `OIGInstance.optValOIGS_eq_optValOIGB`, `OIGInstance.oigs_models_oig`,
  `OIGInstance.isFeasibleOIGS_forall_of_feasibleTourFinset_eq_empty`.
- **Structural properties**: `OIGInstance.optValOIGB_eq_valueFn_zero_of_leaderBudget_eq_zero`,
  `OIGInstance.optValOIGB_antitone_leaderBudget`, `OIGInstance.optValOIGB_mono_distBudget`,
  `OIGInstance.convexOn_valueFn`.
- **Separation problem `(SEP)`**: `OIGInstance.IsOptimalSEP`,
  `OIGInstance.isOptimalSEP_iff_tourProfit_eq_valueFn`, `OIGInstance.exists_isOptimalSEP`,
  `OIGInstance.not_isFeasibleOIGS_iff_lt_valueFn`,
  `OIGInstance.exists_violated_icut_of_isOptimalSEP`,
  `OIGInstance.isFeasibleOIGS_of_isOptimalSEP_of_le`.
- **Non-vacuity intended-domain witness**: `modelWitnessInst`, `modelWitnessTour`,
  `modelWitnessLeader`, `isOptimalOIGB_modelWitness`, `isOptimalOIGS_modelWitness`,
  `optVal_modelWitness`, `isOptimalSEP_modelWitness`, `exists_oig_model_witnesses`.

## Source correspondence

Corresponds to Section 1 (zero-budget OP reduction) and Section 2 (formulations `OIGB` and `OIGS`,
interdiction cuts `ICUT`, Proposition 1, and separation problem `SEP` in Section 2.2) of
`IOG.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02959

/-! ### Leader subset indicator parametrization -/

section LeaderParametrization

/-- Real `0`/`1` indicator vector of a finite subset `I` of interdicted vertices. -/
@[expose] noncomputable def leaderSetInd {V : Type*} (I : Finset V) (v : V) : ℝ := by
  classical exact if v ∈ I then 1 else 0

lemma leaderSetInd_def {V : Type*} (I : Finset V) (v : V) :
    leaderSetInd I v = by classical exact if v ∈ I then 1 else 0 := rfl

@[simp, grind =]
lemma leaderSetInd_apply {V : Type*} (I : Finset V) (v : V) [Decidable (v ∈ I)] :
    leaderSetInd I v = if v ∈ I then 1 else 0 := by
  classical rw [leaderSetInd_def]; split_ifs <;> rfl

lemma leaderSetInd_eq_one_iff {V : Type*} (I : Finset V) (v : V) :
    leaderSetInd I v = 1 ↔ v ∈ I := by
  classical rw [leaderSetInd_apply]; split_ifs with h <;> simp [h]

lemma leaderSetInd_eq_zero_iff {V : Type*} (I : Finset V) (v : V) :
    leaderSetInd I v = 0 ↔ v ∉ I := by
  classical rw [leaderSetInd_apply]; split_ifs with h <;> simp [h]

lemma leaderSetInd_of_mem {V : Type*} {I : Finset V} {v : V} (hv : v ∈ I) :
    leaderSetInd I v = 1 :=
  (leaderSetInd_eq_one_iff I v).mpr hv

lemma leaderSetInd_of_notMem {V : Type*} {I : Finset V} {v : V} (hv : v ∉ I) :
    leaderSetInd I v = 0 :=
  (leaderSetInd_eq_zero_iff I v).mpr hv

@[simp]
lemma leaderSetInd_empty {V : Type*} : leaderSetInd (∅ : Finset V) = 0 := by
  funext v
  exact leaderSetInd_of_notMem (Finset.notMem_empty v)

/-- The indicator vector of any finite vertex subset is binary. -/
theorem isBinaryVec_leaderSetInd {V : Type*} (I : Finset V) :
    Optimization.IsBinaryVec (leaderSetInd I) := fun v ↦ by
  classical rw [leaderSetInd_apply]; exact Optimization.isBinary_ite (v ∈ I)

/-- The coordinate sum of `leaderSetInd I` over a finite type `V` equals `(I.card : ℝ)`. -/
theorem sum_leaderSetInd {V : Type*} [Fintype V] (I : Finset V) :
    ∑ v : V, leaderSetInd I v = (I.card : ℝ) := by
  classical
  simp_rw [leaderSetInd_apply]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma leaderSetInd_inj {V : Type*} {I₁ I₂ : Finset V}
    (h : leaderSetInd I₁ = leaderSetInd I₂) : I₁ = I₂ := by
  ext v
  rw [← leaderSetInd_eq_one_iff I₁ v, ← leaderSetInd_eq_one_iff I₂ v, h]

end LeaderParametrization

namespace OIGInstance

variable {V : Type*} [Fintype V]

/-! ### Leader-feasible subsets and optimality in `(OIGB)` -/

section OIGB

/-- Finite collection of all interdiction vertex subsets respecting `inst.leaderBudget`. -/
@[expose] noncomputable def leaderFeasibleSubsets (inst : OIGInstance V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter fun I ↦ (I.card : ℝ) ≤ inst.leaderBudget

lemma leaderFeasibleSubsets_def (inst : OIGInstance V) :
    inst.leaderFeasibleSubsets = by
      classical
      exact (Finset.univ : Finset V).powerset.filter fun I ↦ (I.card : ℝ) ≤ inst.leaderBudget :=
  rfl

@[simp, grind =]
lemma mem_leaderFeasibleSubsets_iff (inst : OIGInstance V) (I : Finset V) :
    I ∈ inst.leaderFeasibleSubsets ↔ (I.card : ℝ) ≤ inst.leaderBudget := by
  classical simp [inst.leaderFeasibleSubsets_def]

/-- The empty subset is always leader-feasible since `0 ≤ inst.leaderBudget`. -/
theorem empty_mem_leaderFeasibleSubsets (inst : OIGInstance V) :
    (∅ : Finset V) ∈ inst.leaderFeasibleSubsets := by
  rw [mem_leaderFeasibleSubsets_iff]
  simpa using inst.leaderBudget_nonneg

lemma leaderFeasible_leaderSetInd_iff (inst : OIGInstance V) (I : Finset V) :
    inst.LeaderFeasible (leaderSetInd I) ↔ I ∈ inst.leaderFeasibleSubsets := by
  rw [leaderFeasible_iff, mem_leaderFeasibleSubsets_iff, sum_leaderSetInd]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isBinaryVec_leaderSetInd I, h⟩⟩

/-- Parametrization of `LeaderFeasible` vectors by `leaderFeasibleSubsets` via `leaderSetInd`. -/
theorem leaderFeasible_iff_exists_subset (inst : OIGInstance V) (z : V → ℝ) :
    inst.LeaderFeasible z ↔ ∃ I ∈ inst.leaderFeasibleSubsets, z = leaderSetInd I := by
  classical
  constructor
  · rintro ⟨hz_bin, hz_sum⟩
    let I : Finset V := Finset.univ.filter fun v ↦ z v = 1
    have hz_eq : z = leaderSetInd I := by
      funext v
      rw [leaderSetInd_apply]
      by_cases hv : z v = 1
      · simp [I, hv]
      · simp [I, (hz_bin v).eq_zero_of_ne_one hv]
    refine ⟨I, (inst.mem_leaderFeasibleSubsets_iff I).mpr ?_, hz_eq⟩
    rw [← sum_leaderSetInd I, ← hz_eq]
    exact hz_sum
  · rintro ⟨I, hI, rfl⟩
    exact (inst.leaderFeasible_leaderSetInd_iff I).mpr hI

/-- Optimality predicate for the bilevel orienteering interdiction game `(OIGB)`:
`zStar` is leader-feasible and minimizes `inst.valueFn` over all leader-feasible vectors. -/
@[expose] def IsOptimalOIGB (inst : OIGInstance V) (zStar : V → ℝ) : Prop :=
  inst.LeaderFeasible zStar ∧ ∀ z, inst.LeaderFeasible z → inst.valueFn zStar ≤ inst.valueFn z

lemma isOptimalOIGB_def (inst : OIGInstance V) (zStar : V → ℝ) :
    inst.IsOptimalOIGB zStar =
      (inst.LeaderFeasible zStar ∧
        ∀ z, inst.LeaderFeasible z → inst.valueFn zStar ≤ inst.valueFn z) :=
  rfl

@[grind =]
lemma isOptimalOIGB_iff (inst : OIGInstance V) (zStar : V → ℝ) :
    inst.IsOptimalOIGB zStar ↔
      inst.LeaderFeasible zStar ∧
        ∀ z, inst.LeaderFeasible z → inst.valueFn zStar ≤ inst.valueFn z :=
  Iff.of_eq (inst.isOptimalOIGB_def zStar)

/-- Optimal objective value $\phi^*$ of `(OIGB)`. -/
@[expose] noncomputable def optValOIGB (inst : OIGInstance V) : ℝ :=
  sInf (inst.valueFn '' {z | inst.LeaderFeasible z})

lemma optValOIGB_def (inst : OIGInstance V) :
    inst.optValOIGB = sInf (inst.valueFn '' {z | inst.LeaderFeasible z}) := rfl

/-- Every orienteering interdiction game instance admits an optimal leader strategy for `(OIGB)`. -/
theorem exists_isOptimalOIGB (inst : OIGInstance V) :
    ∃ zStar, inst.IsOptimalOIGB zStar := by
  obtain ⟨I, hI, hmin⟩ := inst.leaderFeasibleSubsets.exists_min_image
    (fun I ↦ inst.valueFn (leaderSetInd I)) ⟨∅, inst.empty_mem_leaderFeasibleSubsets⟩
  refine ⟨leaderSetInd I, (inst.leaderFeasible_leaderSetInd_iff I).mpr hI, fun z hz ↦ ?_⟩
  obtain ⟨J, hJ, rfl⟩ := (inst.leaderFeasible_iff_exists_subset z).mp hz
  exact hmin J hJ

/-- Any `(OIGB)`-optimal leader vector attains `inst.optValOIGB`. -/
theorem IsOptimalOIGB.valueFn_eq_optValOIGB {inst : OIGInstance V} {zStar : V → ℝ}
    (hopt : inst.IsOptimalOIGB zStar) : inst.valueFn zStar = inst.optValOIGB := by
  rw [optValOIGB_def]
  have hmem : inst.valueFn zStar ∈ inst.valueFn '' {z | inst.LeaderFeasible z} :=
    ⟨zStar, hopt.1, rfl⟩
  have hlb : inst.valueFn zStar ∈ lowerBounds (inst.valueFn '' {z | inst.LeaderFeasible z}) := by
    rintro r ⟨z, hz, rfl⟩
    exact hopt.2 z hz
  exact le_antisymm (le_csInf ⟨inst.valueFn zStar, hmem⟩ hlb)
    (csInf_le ⟨inst.valueFn zStar, hlb⟩ hmem)

/-- Every leader-feasible vector has follower value at least `inst.optValOIGB`. -/
theorem optValOIGB_le_valueFn (inst : OIGInstance V) {z : V → ℝ} (hz : inst.LeaderFeasible z) :
    inst.optValOIGB ≤ inst.valueFn z := by
  obtain ⟨zStar, hzStar⟩ := inst.exists_isOptimalOIGB
  rw [← hzStar.valueFn_eq_optValOIGB]
  exact hzStar.2 z hz

/-- Characterization of `(OIGB)` optimality via attainment of `inst.optValOIGB`. -/
theorem isOptimalOIGB_iff_valueFn_eq_optValOIGB (inst : OIGInstance V) (z : V → ℝ) :
    inst.IsOptimalOIGB z ↔ inst.LeaderFeasible z ∧ inst.valueFn z = inst.optValOIGB :=
  ⟨fun h ↦ ⟨h.1, h.valueFn_eq_optValOIGB⟩,
    fun ⟨hz, heq⟩ ↦ ⟨hz, fun _ hz' ↦ heq ▸ inst.optValOIGB_le_valueFn hz'⟩⟩

lemma tourProfit_nonneg_of_le_one (inst : OIGInstance V) {z : V → ℝ} (hz : ∀ v, z v ≤ 1)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) : 0 ≤ inst.tourProfit z γ := by
  rw [tourProfit_def]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (inst.prize_pos v).le (sub_nonneg.mpr (hz v))

lemma valueFn_nonneg_of_le_one (inst : OIGInstance V) {z : V → ℝ} (hz : ∀ v, z v ≤ 1) :
    0 ≤ inst.valueFn z := by
  by_cases hft : inst.feasibleTourFinset.Nonempty
  · obtain ⟨γ, -, hprof⟩ := inst.exists_feasibleTour_tourProfit_eq_valueFn z hft
    rw [← hprof]
    exact inst.tourProfit_nonneg_of_le_one hz γ
  · have hempty : {γ | inst.FeasibleTour γ} = ∅ := by
      ext γ
      rw [Set.mem_ofPred_eq, ← inst.mem_feasibleTourFinset_iff γ]
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmem
      exact hft ⟨γ, hmem⟩
    rw [valueFn_def, hempty, Set.image_empty]
    simp

/-- The optimal `(OIGB)` value is always nonnegative. -/
theorem optValOIGB_nonneg (inst : OIGInstance V) : 0 ≤ inst.optValOIGB := by
  obtain ⟨zStar, hzStar⟩ := inst.exists_isOptimalOIGB
  rw [← hzStar.valueFn_eq_optValOIGB]
  exact inst.valueFn_nonneg_of_le_one fun v ↦ (hzStar.1.1 v).le_one

end OIGB

/-! ### Single-level interdiction-cut formulation `(OIGS)` -/

section OIGS

/-- Interdiction-cut constraints `(ICUT)` over all feasible follower tours:
for every feasible tour `γ`, `∑ v, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t`. -/
@[expose] def SatisfiesICUT (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) : Prop :=
  ∀ γ, inst.FeasibleTour γ → ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t

lemma satisfiesICUT_def (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) :
    inst.SatisfiesICUT t z =
      (∀ γ, inst.FeasibleTour γ → ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t) := rfl

@[grind =]
lemma satisfiesICUT_iff (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) :
    inst.SatisfiesICUT t z ↔
      ∀ γ, inst.FeasibleTour γ → ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t :=
  Iff.of_eq (inst.satisfiesICUT_def t z)

/-- Characterization of `SatisfiesICUT` in terms of `tourProfit`. -/
theorem satisfiesICUT_iff_forall_tourProfit (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) :
    inst.SatisfiesICUT t z ↔ ∀ γ, inst.FeasibleTour γ → inst.tourProfit z γ ≤ t := by
  simp_rw [inst.satisfiesICUT_iff, inst.tourProfit_eq_sum_mul_tourVertInd]

/-- Equivalence between `SatisfiesICUT` over feasible tours and the MIP formulation `(ICUT)` over
all binary pairs `(x, y)` satisfying `SatisfiesSEPBinary`. -/
theorem satisfiesICUT_iff_sepBinary (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) :
    inst.SatisfiesICUT t z ↔
      ∀ x y, inst.SatisfiesSEPBinary x y → ∑ v : V, inst.prize v * (1 - z v) * y v ≤ t := by
  constructor
  · intro hicut x y hsep
    obtain ⟨γ, ⟨hγ, -, hγy⟩, -⟩ := inst.existsUnique_feasibleTour_of_satisfiesSEPBinary hsep
    rw [← hγy]
    exact hicut γ hγ
  · intro hsep γ hγ
    exact hsep (tourEdgeInd γ) (tourVertInd γ) (inst.satisfiesSEPBinary_tourInd hγ)

/-- Feasibility in the single-level interdiction-cut formulation `(OIGS)`:
`z` is leader-feasible and `(t, z)` satisfies all interdiction cuts `(ICUT)`. -/
@[expose] def IsFeasibleOIGS (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) : Prop :=
  inst.LeaderFeasible z ∧ inst.SatisfiesICUT t z

lemma isFeasibleOIGS_def (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) :
    inst.IsFeasibleOIGS t z = (inst.LeaderFeasible z ∧ inst.SatisfiesICUT t z) := rfl

@[grind =]
lemma isFeasibleOIGS_iff (inst : OIGInstance V) (t : ℝ) (z : V → ℝ) :
    inst.IsFeasibleOIGS t z ↔ inst.LeaderFeasible z ∧ inst.SatisfiesICUT t z :=
  Iff.of_eq (inst.isFeasibleOIGS_def t z)

/-- Optimality in the single-level interdiction-cut formulation `(OIGS)`. -/
@[expose] def IsOptimalOIGS (inst : OIGInstance V) (tStar : ℝ) (zStar : V → ℝ) : Prop :=
  inst.IsFeasibleOIGS tStar zStar ∧ ∀ t z, inst.IsFeasibleOIGS t z → tStar ≤ t

lemma isOptimalOIGS_def (inst : OIGInstance V) (tStar : ℝ) (zStar : V → ℝ) :
    inst.IsOptimalOIGS tStar zStar =
      (inst.IsFeasibleOIGS tStar zStar ∧ ∀ t z, inst.IsFeasibleOIGS t z → tStar ≤ t) := rfl

@[grind =]
lemma isOptimalOIGS_iff (inst : OIGInstance V) (tStar : ℝ) (zStar : V → ℝ) :
    inst.IsOptimalOIGS tStar zStar ↔
      inst.IsFeasibleOIGS tStar zStar ∧ ∀ t z, inst.IsFeasibleOIGS t z → tStar ≤ t :=
  Iff.of_eq (inst.isOptimalOIGS_def tStar zStar)

/-- Optimal objective value of `(OIGS)`. -/
@[expose] noncomputable def optValOIGS (inst : OIGInstance V) : ℝ :=
  sInf {t : ℝ | ∃ z, inst.IsFeasibleOIGS t z}

lemma optValOIGS_def (inst : OIGInstance V) :
    inst.optValOIGS = sInf {t : ℝ | ∃ z, inst.IsFeasibleOIGS t z} := rfl

/-- Under a nonempty feasible tour set, `(ICUT)` is equivalent to `inst.valueFn z ≤ t`. -/
theorem satisfiesICUT_iff_valueFn_le (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (t : ℝ) (z : V → ℝ) :
    inst.SatisfiesICUT t z ↔ inst.valueFn z ≤ t := by
  rw [inst.satisfiesICUT_iff_forall_tourProfit, inst.valueFn_le_iff hft]

/-- Under a nonempty feasible tour set, `(OIGS)` feasibility is equivalent to
`inst.LeaderFeasible z ∧ inst.valueFn z ≤ t`. -/
theorem isFeasibleOIGS_iff_valueFn_le (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (t : ℝ) (z : V → ℝ) :
    inst.IsFeasibleOIGS t z ↔ inst.LeaderFeasible z ∧ inst.valueFn z ≤ t := by
  rw [isFeasibleOIGS_iff, inst.satisfiesICUT_iff_valueFn_le hft]

/-- For fixed leader-feasible `z`, the minimum feasible epigraph level `t` in `(OIGS)` is
`inst.valueFn z`. -/
theorem isLeast_isFeasibleOIGS_valueFn (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) {z : V → ℝ} (hz : inst.LeaderFeasible z) :
    IsLeast {t : ℝ | inst.IsFeasibleOIGS t z} (inst.valueFn z) :=
  ⟨(inst.isFeasibleOIGS_iff_valueFn_le hft (inst.valueFn z) z).mpr ⟨hz, le_rfl⟩,
    fun t ht ↦ ((inst.isFeasibleOIGS_iff_valueFn_le hft t z).mp ht).2⟩

/-- Equivalence of optimal solutions between `(OIGS)` and `(OIGB)` when a feasible follower tour
exists. -/
theorem isOptimalOIGS_iff_isOptimalOIGB (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (t : ℝ) (z : V → ℝ) :
    inst.IsOptimalOIGS t z ↔ inst.IsOptimalOIGB z ∧ t = inst.valueFn z := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hz, hvt⟩ := (inst.isFeasibleOIGS_iff_valueFn_le hft t z).mp hfeas
    have htv : t ≤ inst.valueFn z := hmin (inst.valueFn z) z
      ((inst.isFeasibleOIGS_iff_valueFn_le hft (inst.valueFn z) z).mpr ⟨hz, le_rfl⟩)
    have hteq : t = inst.valueFn z := le_antisymm htv hvt
    refine ⟨⟨hz, fun z' hz' ↦ ?_⟩, hteq⟩
    have hfz' : inst.IsFeasibleOIGS (inst.valueFn z') z' :=
      (inst.isFeasibleOIGS_iff_valueFn_le hft (inst.valueFn z') z').mpr ⟨hz', le_rfl⟩
    simpa [hteq] using hmin (inst.valueFn z') z' hfz'
  · rintro ⟨⟨hz, hmin⟩, rfl⟩
    refine ⟨(inst.isFeasibleOIGS_iff_valueFn_le hft (inst.valueFn z) z).mpr ⟨hz, le_rfl⟩, ?_⟩
    intro t' z' ht'
    obtain ⟨hz', hvt'⟩ := (inst.isFeasibleOIGS_iff_valueFn_le hft t' z').mp ht'
    exact (hmin z' hz').trans hvt'

/-- Whenever a feasible follower tour exists, `(OIGS)` attains an optimal solution
`(tStar, zStar)`. -/
theorem exists_isOptimalOIGS (inst : OIGInstance V) (hft : inst.feasibleTourFinset.Nonempty) :
    ∃ tStar zStar, inst.IsOptimalOIGS tStar zStar := by
  obtain ⟨zStar, hzStar⟩ := inst.exists_isOptimalOIGB
  exact ⟨inst.valueFn zStar, zStar,
    (inst.isOptimalOIGS_iff_isOptimalOIGB hft (inst.valueFn zStar) zStar).mpr ⟨hzStar, rfl⟩⟩

/-- Whenever a feasible follower tour exists, `(OIGS)` and `(OIGB)` have the same optimal value. -/
theorem optValOIGS_eq_optValOIGB (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) : inst.optValOIGS = inst.optValOIGB := by
  obtain ⟨zStar, hzStar⟩ := inst.exists_isOptimalOIGB
  let tStar : ℝ := inst.valueFn zStar
  have htStar : inst.IsOptimalOIGS tStar zStar :=
    (inst.isOptimalOIGS_iff_isOptimalOIGB hft tStar zStar).mpr ⟨hzStar, rfl⟩
  have hmem : tStar ∈ {t : ℝ | ∃ z, inst.IsFeasibleOIGS t z} := ⟨zStar, htStar.1⟩
  have hlb : tStar ∈ lowerBounds {t : ℝ | ∃ z, inst.IsFeasibleOIGS t z} := by
    rintro t ⟨z, htz⟩
    exact htStar.2 t z htz
  rw [optValOIGS_def, ← hzStar.valueFn_eq_optValOIGB]
  exact le_antisymm (csInf_le ⟨tStar, hlb⟩ hmem) (le_csInf ⟨tStar, hmem⟩ hlb)

/-- Exact modeling theorem: whenever the follower admits at least one feasible tour, `(OIGS)`
models `(OIGB)` with identical optimal values, epigraph minimization `t = valueFn z`, and optimal
solution correspondence. -/
theorem oigs_models_oig (inst : OIGInstance V) (hft : inst.feasibleTourFinset.Nonempty) :
    inst.optValOIGS = inst.optValOIGB ∧
      (∀ t z, inst.IsOptimalOIGS t z ↔ inst.IsOptimalOIGB z ∧ t = inst.valueFn z) ∧
      (∀ z, inst.LeaderFeasible z → IsLeast {t : ℝ | inst.IsFeasibleOIGS t z} (inst.valueFn z)) :=
  ⟨inst.optValOIGS_eq_optValOIGB hft,
    inst.isOptimalOIGS_iff_isOptimalOIGB hft,
    fun _ hz ↦ inst.isLeast_isFeasibleOIGS_valueFn hft hz⟩

/-- Edge-case behavior when no feasible follower tour exists: `(ICUT)` is vacuous, so `(t, 0)` is
feasible for `(OIGS)` for every real threshold `t`. -/
theorem isFeasibleOIGS_forall_of_feasibleTourFinset_eq_empty (inst : OIGInstance V)
    (hempty : inst.feasibleTourFinset = ∅) :
    ∀ t : ℝ, inst.IsFeasibleOIGS t 0 := by
  intro t
  refine ⟨inst.leaderFeasible_zero, fun γ hγ ↦ ?_⟩
  have hmem : γ ∈ inst.feasibleTourFinset := (inst.mem_feasibleTourFinset_iff γ).mpr hγ
  rw [hempty] at hmem
  exact (Finset.notMem_empty γ hmem).elim

/-- When no feasible follower tour exists, `(OIGS)` is unbounded below and has no optimal
solution. -/
theorem not_exists_isOptimalOIGS_of_feasibleTourFinset_eq_empty (inst : OIGInstance V)
    (hempty : inst.feasibleTourFinset = ∅) :
    ¬ ∃ t z, inst.IsOptimalOIGS t z := by
  rintro ⟨t, z, _, hmin⟩
  have hle : t ≤ t - 1 :=
    hmin (t - 1) 0 (inst.isFeasibleOIGS_forall_of_feasibleTourFinset_eq_empty hempty (t - 1))
  linarith

end OIGS

/-! ### Structural properties of `(OIGB)` and `valueFn` -/

section StructuralProperties

private lemma valueFn_eq_of_data_eq {inst₁ inst₂ : OIGInstance V}
    (hdepot : inst₁.depot = inst₂.depot) (hprize : inst₁.prize = inst₂.prize)
    (hdist : inst₁.dist = inst₂.dist) (hB : inst₁.distBudget = inst₂.distBudget)
    (z : V → ℝ) : inst₁.valueFn z = inst₂.valueFn z := by
  have hft : ∀ γ, inst₁.FeasibleTour γ ↔ inst₂.FeasibleTour γ := fun γ ↦ by
    rw [feasibleTour_iff, feasibleTour_iff, tourDist_def, tourDist_def, hdepot, hdist, hB]
  have hprof : inst₁.tourProfit z = inst₂.tourProfit z := by
    ext γ; rw [tourProfit_def, tourProfit_def, hprize]
  rw [valueFn_def, valueFn_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, hft, hprof]

/-- Zero-interdiction-budget reduction: when `inst.leaderBudget = 0`, `(OIGB)` reduces to the
standard orienteering problem with optimal value `inst.valueFn 0`. -/
theorem optValOIGB_eq_valueFn_zero_of_leaderBudget_eq_zero (inst : OIGInstance V)
    (h0 : inst.leaderBudget = 0) : inst.optValOIGB = inst.valueFn 0 := by
  have hopt : inst.IsOptimalOIGB 0 := by
    refine ⟨inst.leaderFeasible_zero, fun z hz ↦ ?_⟩
    rw [(inst.leaderFeasible_iff_zero_of_leaderBudget_eq_zero h0 z).mp hz]
  exact hopt.valueFn_eq_optValOIGB.symm

/-- Antitonicity of `optValOIGB` with respect to the leader's interdiction budget. -/
theorem optValOIGB_antitone_leaderBudget {inst₁ inst₂ : OIGInstance V}
    (hdepot : inst₁.depot = inst₂.depot) (hprize : inst₁.prize = inst₂.prize)
    (hdist : inst₁.dist = inst₂.dist) (hB : inst₁.distBudget = inst₂.distBudget)
    (hQ : inst₁.leaderBudget ≤ inst₂.leaderBudget) :
    inst₂.optValOIGB ≤ inst₁.optValOIGB := by
  obtain ⟨zStar₁, hzStar₁⟩ := inst₁.exists_isOptimalOIGB
  have hz₂ : inst₂.LeaderFeasible zStar₁ :=
    ⟨hzStar₁.1.1, hzStar₁.1.2.trans hQ⟩
  calc
    inst₂.optValOIGB ≤ inst₂.valueFn zStar₁ := inst₂.optValOIGB_le_valueFn hz₂
    _ = inst₁.valueFn zStar₁ := (valueFn_eq_of_data_eq hdepot hprize hdist hB zStar₁).symm
    _ = inst₁.optValOIGB := hzStar₁.valueFn_eq_optValOIGB

/-- Monotonicity of `optValOIGB` with respect to the follower's distance budget. -/
theorem optValOIGB_mono_distBudget {inst₁ inst₂ : OIGInstance V}
    (hdepot : inst₁.depot = inst₂.depot) (hprize : inst₁.prize = inst₂.prize)
    (hdist : inst₁.dist = inst₂.dist) (hQ : inst₁.leaderBudget = inst₂.leaderBudget)
    (hB : inst₁.distBudget ≤ inst₂.distBudget) :
    inst₁.optValOIGB ≤ inst₂.optValOIGB := by
  obtain ⟨zStar₂, hzStar₂⟩ := inst₂.exists_isOptimalOIGB
  have hz₁ : inst₁.LeaderFeasible zStar₂ :=
    ⟨hzStar₂.1.1, hQ.symm ▸ hzStar₂.1.2⟩
  by_cases hft₁ : inst₁.feasibleTourFinset.Nonempty
  · calc
      inst₁.optValOIGB ≤ inst₁.valueFn zStar₂ := inst₁.optValOIGB_le_valueFn hz₁
      _ ≤ inst₂.valueFn zStar₂ :=
        valueFn_mono_distBudget hdepot hprize hdist hB hft₁ zStar₂
      _ = inst₂.optValOIGB := hzStar₂.valueFn_eq_optValOIGB
  · have hempty : {γ | inst₁.FeasibleTour γ} = ∅ := by
      ext γ
      rw [Set.mem_ofPred_eq, ← inst₁.mem_feasibleTourFinset_iff γ]
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmem
      exact hft₁ ⟨γ, hmem⟩
    have hv0 : inst₁.valueFn zStar₂ = 0 := by
      rw [valueFn_def, hempty, Set.image_empty]
      simp
    calc
      inst₁.optValOIGB ≤ inst₁.valueFn zStar₂ := inst₁.optValOIGB_le_valueFn hz₁
      _ = 0 := hv0
      _ ≤ inst₂.optValOIGB := inst₂.optValOIGB_nonneg

/-- Convexity of the follower value function $\Phi(\mathbf{z})$ on `Set.univ` whenever at least
one feasible follower tour exists. -/
theorem convexOn_valueFn (inst : OIGInstance V) (hft : inst.feasibleTourFinset.Nonempty) :
    ConvexOn ℝ Set.univ inst.valueFn := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, inst.valueFn_le_iff hft]
  intro γ hγ
  have haff :
      inst.tourProfit (a • z₁ + b • z₂) γ =
        a * inst.tourProfit z₁ γ + b * inst.tourProfit z₂ γ := by
    simp only [tourProfit_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : 1 - (a * z₁ v + b * z₂ v) = a * (1 - z₁ v) + b * (1 - z₂ v) := by
      calc
        1 - (a * z₁ v + b * z₂ v) = (a + b) - (a * z₁ v + b * z₂ v) := by rw [hab]
        _ = a * (1 - z₁ v) + b * (1 - z₂ v) := by ring
    rw [h1]
    ring
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (inst.tourProfit_le_valueFn hγ) ha)
    (mul_le_mul_of_nonneg_left (inst.tourProfit_le_valueFn hγ) hb)

end StructuralProperties

/-! ### Separation problem `(SEP)` -/

section Separation

/-- Optimality of a tour `γStar` for the follower separation problem `(SEP)` at leader vector
`z`: `γStar` is feasible and maximizes `inst.tourProfit z` over all feasible tours. -/
@[expose] def IsOptimalSEP (inst : OIGInstance V) (z : V → ℝ)
    (γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) : Prop :=
  inst.FeasibleTour γStar ∧
    ∀ γ, inst.FeasibleTour γ → inst.tourProfit z γ ≤ inst.tourProfit z γStar

lemma isOptimalSEP_def (inst : OIGInstance V) (z : V → ℝ)
    (γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.IsOptimalSEP z γStar =
      (inst.FeasibleTour γStar ∧
        ∀ γ, inst.FeasibleTour γ → inst.tourProfit z γ ≤ inst.tourProfit z γStar) := rfl

@[grind =]
lemma isOptimalSEP_iff (inst : OIGInstance V) (z : V → ℝ)
    (γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.IsOptimalSEP z γStar ↔
      inst.FeasibleTour γStar ∧
        ∀ γ, inst.FeasibleTour γ → inst.tourProfit z γ ≤ inst.tourProfit z γStar :=
  Iff.of_eq (inst.isOptimalSEP_def z γStar)

/-- Characterization of `(SEP)` optimality via attainment of `inst.valueFn z`. -/
theorem isOptimalSEP_iff_tourProfit_eq_valueFn (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (z : V → ℝ)
    (γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.IsOptimalSEP z γStar ↔
      inst.FeasibleTour γStar ∧ inst.tourProfit z γStar = inst.valueFn z := by
  constructor
  · rintro ⟨hγ, hmax⟩
    refine ⟨hγ, le_antisymm (inst.tourProfit_le_valueFn hγ) ?_⟩
    rw [inst.valueFn_le_iff hft]
    exact hmax
  · rintro ⟨hγ, heq⟩
    refine ⟨hγ, fun γ hγ' ↦ ?_⟩
    rw [heq]
    exact inst.tourProfit_le_valueFn hγ'

/-- Whenever a feasible follower tour exists, `(SEP)` admits an optimal tour for every `z`. -/
theorem exists_isOptimalSEP (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (z : V → ℝ) :
    ∃ γStar, inst.IsOptimalSEP z γStar := by
  obtain ⟨γStar, hγStar, hprof⟩ := inst.exists_feasibleTour_tourProfit_eq_valueFn z hft
  exact ⟨γStar, (inst.isOptimalSEP_iff_tourProfit_eq_valueFn hft z γStar).mpr ⟨hγStar, hprof⟩⟩

/-- Violation of `(ICUT)` at `(tBar, zBar)` occurs iff `tBar < inst.valueFn zBar`. -/
theorem not_satisfiesICUT_iff_lt_valueFn (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (tBar : ℝ) (zBar : V → ℝ) :
    ¬ inst.SatisfiesICUT tBar zBar ↔ tBar < inst.valueFn zBar := by
  rw [inst.satisfiesICUT_iff_valueFn_le hft, not_le]

/-- For a leader-feasible point `zBar`, `(tBar, zBar)` is infeasible for `(OIGS)` iff
`tBar < inst.valueFn zBar`. -/
theorem not_isFeasibleOIGS_iff_lt_valueFn (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (tBar : ℝ) {zBar : V → ℝ}
    (hz : inst.LeaderFeasible zBar) :
    ¬ inst.IsFeasibleOIGS tBar zBar ↔ tBar < inst.valueFn zBar := by
  rw [inst.isFeasibleOIGS_iff_valueFn_le hft, not_and, not_le]
  exact ⟨fun h ↦ h hz, fun h _ ↦ h⟩

/-- Any feasible tour whose profit under `zBar` strictly exceeds `tBar` violates `(ICUT)` at
`(tBar, zBar)`. -/
theorem not_satisfiesICUT_of_feasibleTour_of_lt (inst : OIGInstance V) {zBar : V → ℝ}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} {tBar : ℝ}
    (hγ : inst.FeasibleTour γ) (hlt : tBar < inst.tourProfit zBar γ) :
    tBar < ∑ v : V, inst.prize v * (1 - zBar v) * tourVertInd γ v ∧
      ¬ inst.SatisfiesICUT tBar zBar := by
  rw [inst.tourProfit_eq_sum_mul_tourVertInd] at hlt
  exact ⟨hlt, fun hicut ↦ not_lt_of_ge (hicut γ hγ) hlt⟩

/-- If `γStar` is optimal for `(SEP)` at `zBar` and `tBar < inst.tourProfit zBar γStar`, then
`γStar` yields an explicit violated interdiction cut `(ICUT)` at `(tBar, zBar)`. -/
theorem exists_violated_icut_of_isOptimalSEP (inst : OIGInstance V) {zBar : V → ℝ}
    {γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} {tBar : ℝ}
    (hopt : inst.IsOptimalSEP zBar γStar) (hlt : tBar < inst.tourProfit zBar γStar) :
    inst.FeasibleTour γStar ∧
      tBar < ∑ v : V, inst.prize v * (1 - zBar v) * tourVertInd γStar v ∧
      ¬ inst.SatisfiesICUT tBar zBar :=
  ⟨hopt.1, inst.not_satisfiesICUT_of_feasibleTour_of_lt hopt.1 hlt⟩

/-- Conversely, if `zBar` is leader-feasible, `γStar` is optimal for `(SEP)` at `zBar`, and
`inst.tourProfit zBar γStar ≤ tBar`, then `(tBar, zBar)` is feasible for `(OIGS)`. -/
theorem isFeasibleOIGS_of_isOptimalSEP_of_le (inst : OIGInstance V) {zBar : V → ℝ}
    {γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} {tBar : ℝ}
    (hz : inst.LeaderFeasible zBar) (hopt : inst.IsOptimalSEP zBar γStar)
    (hle : inst.tourProfit zBar γStar ≤ tBar) :
    inst.IsFeasibleOIGS tBar zBar := by
  refine ⟨hz, (inst.satisfiesICUT_iff_forall_tourProfit tBar zBar).mpr fun γ hγ ↦ ?_⟩
  exact (hopt.2 γ hγ).trans hle

/-- Exact `(OIGS)` feasibility characterization at a `(SEP)`-optimal tour `γStar`. -/
theorem isFeasibleOIGS_iff_tourProfit_le_of_isOptimalSEP (inst : OIGInstance V) {zBar : V → ℝ}
    {γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} {tBar : ℝ}
    (hz : inst.LeaderFeasible zBar) (hopt : inst.IsOptimalSEP zBar γStar) :
    inst.IsFeasibleOIGS tBar zBar ↔ inst.tourProfit zBar γStar ≤ tBar :=
  ⟨fun hfeas ↦ (inst.satisfiesICUT_iff_forall_tourProfit tBar zBar).mp hfeas.2 γStar hopt.1,
    inst.isFeasibleOIGS_of_isOptimalSEP_of_le hz hopt⟩

end Separation

end OIGInstance

/-! ### Non-vacuity intended-domain witness -/

section NonVacuityWitnesses

private def walk013 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 3)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
        SimpleGraph.Walk.nil))

private lemma isCycle_walk013 : walk013.IsCycle := by
  classical
  exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩

private def walk023 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
        SimpleGraph.Walk.nil))

private lemma isCycle_walk023 : walk023.IsCycle := by
  classical
  exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩

private def cycle013 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk walk013 isCycle_walk013

private def cycle023 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk walk023 isCycle_walk023

/-- Concrete 4-vertex `OIGInstance` with non-uniform prizes `[1, 2, 3, 4]`, unit distances,
interdiction budget `1`, and distance budget `3`. -/
@[expose] def modelWitnessInst : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist _ := 1
  leaderBudget := 1
  distBudget := 3
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

/-- Optimal follower tour `{0, 1, 2}` for `modelWitnessInst` under `modelWitnessLeader`. -/
@[expose] def modelWitnessTour : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0)
          SimpleGraph.Walk.nil)))
    (by
      classical
      exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

/-- Optimal leader interdiction strategy `{3}` for `modelWitnessInst`. -/
@[expose] noncomputable def modelWitnessLeader : Fin 4 → ℝ :=
  leaderSetInd ({3} : Finset (Fin 4))

private lemma tourVertSet_modelWitnessTour :
    tourVertSet modelWitnessTour = ({0, 1, 2} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, modelWitnessTour,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

private lemma tourVertSet_cycle013 :
    tourVertSet cycle013 = ({0, 1, 3} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, cycle013, walk013,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

private lemma tourVertSet_cycle023 :
    tourVertSet cycle023 = ({0, 2, 3} : Finset (Fin 4)) := by
  ext v
  simp only [mem_tourVertSet_iff, cycle023, walk023,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases v <;> decide

private lemma tourDist_modelWitness (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))) :
    modelWitnessInst.tourDist γ = (γ.length : ℝ) := by
  rw [OIGInstance.tourDist_def, SimpleGraph.SimpleCycle.length_def]
  simp [modelWitnessInst]

private lemma feasibleTour_modelWitnessTour : modelWitnessInst.FeasibleTour modelWitnessTour := by
  refine ⟨?_, ?_⟩
  · rw [tourVertSet_modelWitnessTour]; decide
  · rw [tourDist_modelWitness]
    have hlen : modelWitnessTour.length = 3 := by simp [modelWitnessTour]
    rw [hlen]; dsimp [modelWitnessInst]; norm_num

private lemma feasibleTour_cycle013 : modelWitnessInst.FeasibleTour cycle013 := by
  refine ⟨?_, ?_⟩
  · rw [tourVertSet_cycle013]; decide
  · rw [tourDist_modelWitness]
    have hlen : cycle013.length = 3 := by simp [cycle013, walk013]
    rw [hlen]; dsimp [modelWitnessInst]; norm_num

private lemma feasibleTour_cycle023 : modelWitnessInst.FeasibleTour cycle023 := by
  refine ⟨?_, ?_⟩
  · rw [tourVertSet_cycle023]; decide
  · rw [tourDist_modelWitness]
    have hlen : cycle023.length = 3 := by simp [cycle023, walk023]
    rw [hlen]; dsimp [modelWitnessInst]; norm_num

private lemma feasibleTourFinset_nonempty_modelWitness :
    modelWitnessInst.feasibleTourFinset.Nonempty := by
  refine ⟨modelWitnessTour, ?_⟩
  exact (modelWitnessInst.mem_feasibleTourFinset_iff modelWitnessTour).mpr
    feasibleTour_modelWitnessTour

private lemma tourProfit_fin4 (I S : Finset (Fin 4))
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))) (hS : tourVertSet γ = S) :
    modelWitnessInst.tourProfit (leaderSetInd I) γ =
      ∑ v ∈ S, ((v.val : ℝ) + 1) * (if v ∈ I then 0 else 1) := by
  rw [OIGInstance.tourProfit_def, hS]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  classical
  rw [leaderSetInd_apply]
  dsimp [modelWitnessInst]
  split_ifs <;> ring

private lemma valueFn_modelWitnessLeader : modelWitnessInst.valueFn modelWitnessLeader = 6 := by
  have hprof : modelWitnessInst.tourProfit modelWitnessLeader modelWitnessTour = 6 := by
    dsimp only [modelWitnessLeader]
    rw [tourProfit_fin4 {3} {0, 1, 2} modelWitnessTour tourVertSet_modelWitnessTour]
    simp [Finset.sum_insert]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [modelWitnessInst.valueFn_le_iff feasibleTourFinset_nonempty_modelWitness]
    intro γ _
    rw [OIGInstance.tourProfit_def]
    have hle_univ :
        ∑ v ∈ tourVertSet γ, modelWitnessInst.prize v * (1 - modelWitnessLeader v) ≤
          ∑ v : Fin 4, modelWitnessInst.prize v * (1 - modelWitnessLeader v) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ ?_
      exact mul_nonneg (modelWitnessInst.prize_pos v).le
        (sub_nonneg.mpr (isBinaryVec_leaderSetInd _ v).le_one)
    have huniv :
        ∑ v : Fin 4, modelWitnessInst.prize v * (1 - modelWitnessLeader v) = 6 := by
      rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
      classical
      simp [modelWitnessLeader, modelWitnessInst, leaderSetInd_apply, Finset.sum_insert]
      norm_num
    linarith
  · rw [← hprof]
    exact modelWitnessInst.tourProfit_le_valueFn feasibleTour_modelWitnessTour

private lemma six_lt_valueFn_of_ne_modelWitnessLeader {z : Fin 4 → ℝ}
    (hz : modelWitnessInst.LeaderFeasible z) (hne : z ≠ modelWitnessLeader) :
    6 < modelWitnessInst.valueFn z := by
  obtain ⟨I, hI, rfl⟩ := (modelWitnessInst.leaderFeasible_iff_exists_subset z).mp hz
  have hcard : I.card ≤ 1 := by
    have hle := (modelWitnessInst.mem_leaderFeasibleSubsets_iff I).mp hI
    dsimp [modelWitnessInst] at hle
    exact_mod_cast hle
  rcases Nat.eq_zero_or_pos I.card with hc0 | hcpos
  · have hI0 : I = ∅ := Finset.card_eq_zero.mp hc0
    subst hI0
    have hprof :
        modelWitnessInst.tourProfit (leaderSetInd (∅ : Finset (Fin 4))) cycle023 = 8 := by
      rw [tourProfit_fin4 ∅ {0, 2, 3} cycle023 tourVertSet_cycle023]
      simp [Finset.sum_insert]
      norm_num
    linarith [modelWitnessInst.tourProfit_le_valueFn
      (z := leaderSetInd (∅ : Finset (Fin 4))) feasibleTour_cycle023]
  · have hc1 : I.card = 1 := by omega
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc1
    fin_cases k <;> dsimp at *
    · have hprof :
          modelWitnessInst.tourProfit (leaderSetInd ({0} : Finset (Fin 4))) cycle023 = 7 := by
        rw [tourProfit_fin4 {0} {0, 2, 3} cycle023 tourVertSet_cycle023]
        simp [Finset.sum_insert]
        norm_num
      linarith [modelWitnessInst.tourProfit_le_valueFn
        (z := leaderSetInd ({0} : Finset (Fin 4))) feasibleTour_cycle023]
    · have hprof :
          modelWitnessInst.tourProfit (leaderSetInd ({1} : Finset (Fin 4))) cycle023 = 8 := by
        rw [tourProfit_fin4 {1} {0, 2, 3} cycle023 tourVertSet_cycle023]
        simp [Finset.sum_insert]
        norm_num
      linarith [modelWitnessInst.tourProfit_le_valueFn
        (z := leaderSetInd ({1} : Finset (Fin 4))) feasibleTour_cycle023]
    · have hprof :
          modelWitnessInst.tourProfit (leaderSetInd ({2} : Finset (Fin 4))) cycle013 = 7 := by
        rw [tourProfit_fin4 {2} {0, 1, 3} cycle013 tourVertSet_cycle013]
        simp [Finset.sum_insert]
        norm_num
      linarith [modelWitnessInst.tourProfit_le_valueFn
        (z := leaderSetInd ({2} : Finset (Fin 4))) feasibleTour_cycle013]
    · exact (hne rfl).elim

/-- `modelWitnessLeader` (`{3}`) is optimal for `(OIGB)` on `modelWitnessInst`. -/
theorem isOptimalOIGB_modelWitness : modelWitnessInst.IsOptimalOIGB modelWitnessLeader := by
  refine ⟨(modelWitnessInst.leaderFeasible_leaderSetInd_iff {3}).mpr ?_, fun z hz ↦ ?_⟩
  · rw [OIGInstance.mem_leaderFeasibleSubsets_iff]
    dsimp [modelWitnessInst]; norm_num
  · rw [valueFn_modelWitnessLeader]
    by_cases hzeq : z = modelWitnessLeader
    · rw [hzeq, valueFn_modelWitnessLeader]
    · exact (six_lt_valueFn_of_ne_modelWitnessLeader hz hzeq).le

/-- `(6, modelWitnessLeader)` is optimal for `(OIGS)` on `modelWitnessInst`. -/
theorem isOptimalOIGS_modelWitness : modelWitnessInst.IsOptimalOIGS 6 modelWitnessLeader :=
  (modelWitnessInst.isOptimalOIGS_iff_isOptimalOIGB
    feasibleTourFinset_nonempty_modelWitness 6 modelWitnessLeader).mpr
    ⟨isOptimalOIGB_modelWitness, valueFn_modelWitnessLeader.symm⟩

/-- Both `(OIGB)` and `(OIGS)` have exact optimal value `6` on `modelWitnessInst`. -/
theorem optVal_modelWitness :
    modelWitnessInst.optValOIGB = 6 ∧ modelWitnessInst.optValOIGS = 6 := by
  have hB : modelWitnessInst.optValOIGB = 6 := by
    rw [← isOptimalOIGB_modelWitness.valueFn_eq_optValOIGB, valueFn_modelWitnessLeader]
  have hS : modelWitnessInst.optValOIGS = 6 := by
    rw [modelWitnessInst.optValOIGS_eq_optValOIGB feasibleTourFinset_nonempty_modelWitness, hB]
  exact ⟨hB, hS⟩

/-- Tour `modelWitnessTour` (`0-1-2-0`) is optimal for `(SEP)` at `modelWitnessLeader`. -/
theorem isOptimalSEP_modelWitness :
    modelWitnessInst.IsOptimalSEP modelWitnessLeader modelWitnessTour := by
  rw [modelWitnessInst.isOptimalSEP_iff_tourProfit_eq_valueFn
    feasibleTourFinset_nonempty_modelWitness modelWitnessLeader modelWitnessTour]
  refine ⟨feasibleTour_modelWitnessTour, ?_⟩
  rw [valueFn_modelWitnessLeader]
  dsimp only [modelWitnessLeader]
  rw [tourProfit_fin4 {3} {0, 1, 2} modelWitnessTour tourVertSet_modelWitnessTour]
  simp [Finset.sum_insert]
  norm_num

/-- Complete non-vacuity and sharpness witness bundle on the non-uniform 4-vertex instance
`modelWitnessInst`: exact `(OIGB)` and `(OIGS)` optimality, optimal value equality `6`,
`(SEP)` optimality, strict suboptimality of zero interdiction, and `(ICUT)` cut violation at
`tBar = 5`. -/
theorem exists_oig_model_witnesses :
    modelWitnessInst.IsOptimalOIGB modelWitnessLeader ∧
      modelWitnessInst.IsOptimalOIGS 6 modelWitnessLeader ∧
      modelWitnessInst.optValOIGB = 6 ∧
      modelWitnessInst.optValOIGS = 6 ∧
      modelWitnessInst.IsOptimalSEP modelWitnessLeader modelWitnessTour ∧
      ¬ modelWitnessInst.IsOptimalOIGB 0 ∧
      ¬ modelWitnessInst.IsFeasibleOIGS 5 modelWitnessLeader := by
  have hn0 : ¬ modelWitnessInst.IsOptimalOIGB 0 := by
    intro h0
    have hlt := six_lt_valueFn_of_ne_modelWitnessLeader modelWitnessInst.leaderFeasible_zero
      fun heq ↦ by
        have h1 : modelWitnessLeader 3 = 1 := leaderSetInd_of_mem (by decide)
        rw [← heq] at h1
        norm_num at h1
    linarith [h0.2 modelWitnessLeader isOptimalOIGB_modelWitness.1, valueFn_modelWitnessLeader]
  have hn5 : ¬ modelWitnessInst.IsFeasibleOIGS 5 modelWitnessLeader := by
    rw [modelWitnessInst.not_isFeasibleOIGS_iff_lt_valueFn
      feasibleTourFinset_nonempty_modelWitness 5 isOptimalOIGB_modelWitness.1,
      valueFn_modelWitnessLeader]
    norm_num
  exact ⟨isOptimalOIGB_modelWitness, isOptimalOIGS_modelWitness, optVal_modelWitness.1,
    optVal_modelWitness.2, isOptimalSEP_modelWitness, hn0, hn5⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_02959
