module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Silva, Alexandre Moreira, Miguel
   Heleno, Andre Luis Marcato, "Boundary Technology Costs for Economic Viability of
   Long-Duration Energy Storage Systems", arXiv:2401.13163 (v1), https://arxiv.org/abs/2401.13163v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2401_13163.Constraints

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity, General Polyhedral LP Attainment, and Baseline Matrix Representation

This module proves convexity of the baseline constraints, feasible set, and expenditure objective,
establishes general finite-dimensional polyhedral linear programming minimization and maximization
attainment theorems via `PaperLib.Optimization.LinearProgramming.StrongDuality`, and constructs
the explicit matrix representation `{z | baselineMatrix grid *ᵥ z ≤ baselineRhs grid}` of the
baseline LP from Section II-A of Silva, Moreira, Heleno, and Marcato (`arXiv:2401.13163v1`).

## Main declarations

- `Papers.arxiv_2401_13163.convex_balanceFeasible`,
  `Papers.arxiv_2401_13163.convex_reserveMarginFeasible`,
  `Papers.arxiv_2401_13163.convex_storageFeasible`,
  `Papers.arxiv_2401_13163.convex_generatorFeasible`,
  `Papers.arxiv_2401_13163.convex_baselineFeasibleSet`,
  `Papers.arxiv_2401_13163.convexOn_baselineCost`: convexity of the baseline feasible set and
  objective.
- `Papers.arxiv_2401_13163.exists_min_of_polyhedron_bddBelow`,
  `Papers.arxiv_2401_13163.exists_max_of_polyhedron_bddAbove`,
  `Papers.arxiv_2401_13163.linearMap_apply_eq_dotProduct`: polyhedral LP attainment and coordinate
  dot-product representation of linear functionals.
- `Papers.arxiv_2401_13163.BaselineRow`, `Papers.arxiv_2401_13163.baselineRowLM`,
  `Papers.arxiv_2401_13163.baselineRhs`, `Papers.arxiv_2401_13163.baselineMatrix`,
  `Papers.arxiv_2401_13163.baselineMatrix_mulVec_equivPi`,
  `Papers.arxiv_2401_13163.isBaselineFeasible_iff_mulVec_le`: explicit matrix representation of
  baseline feasibility.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-A, `\eqref{BaselineModel_v1_1}`–
  `\eqref{BaselineModel_v1_36}`: convexity and polyhedral linear programming structure of the
  baseline model.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2401_13163

/-! ### Convexity of the baseline feasible set and objective -/

section Convexity
variable {G H : Type*} {T : ℕ}

private lemma comb_ge {a b l x₁ x₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : l ≤ x₁) (hx₂ : l ≤ x₂) : l ≤ a * x₁ + b * x₂ := by
  calc l = (a + b) * l := by rw [hab, one_mul]
    _ = a * l + b * l := add_mul a b l
    _ ≤ a * x₁ + b * x₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)

private lemma comb_le {a b u x₁ x₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : x₁ ≤ u) (hx₂ : x₂ ≤ u) : a * x₁ + b * x₂ ≤ u := by
  calc a * x₁ + b * x₂ ≤ a * u + b * u :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    _ = (a + b) * u := (add_mul a b u).symm
    _ = u := by rw [hab, one_mul]

/-- Convexity of the balance-feasible set. -/
theorem convex_balanceFeasible [Fintype G] [Fintype H] (grid : PowerGrid G H T) :
    Convex ℝ {s : DispatchPlan G H T | IsBalanceFeasible grid s} := by
  rintro s₁ hs₁ s₂ hs₂ a b ha hb hab
  refine isBalanceFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦
    ⟨add_nonneg (mul_nonneg ha (hs₁.deltaNeg_nonneg t)) (mul_nonneg hb (hs₂.deltaNeg_nonneg t)),
     add_nonneg (mul_nonneg ha (hs₁.deltaPos_nonneg t)) (mul_nonneg hb (hs₂.deltaPos_nonneg t))⟩⟩
  simp only [DispatchPlan.add_p, DispatchPlan.smul_p, DispatchPlan.add_pStCh,
    DispatchPlan.smul_pStCh, DispatchPlan.add_pStDis, DispatchPlan.smul_pStDis,
    DispatchPlan.add_deltaNeg, DispatchPlan.smul_deltaNeg, DispatchPlan.add_deltaPos,
    DispatchPlan.smul_deltaPos, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hgen : (∑ g : G, (a * s₁.p g t + b * s₂.p g t)) =
      a * (∑ g : G, s₁.p g t) + b * (∑ g : G, s₂.p g t) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hst : (∑ h : H, (a * s₁.pStCh h t + b * s₂.pStCh h t -
        (a * s₁.pStDis h t + b * s₂.pStDis h t))) =
      a * (∑ h : H, (s₁.pStCh h t - s₁.pStDis h t)) +
        b * (∑ h : H, (s₂.pStCh h t - s₂.pStDis h t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgen, hst]
  linear_combination a * hs₁.power_balance t + b * hs₂.power_balance t + (grid.demand t) * hab

/-- Convexity of the reserve-margin-feasible set. -/
theorem convex_reserveMarginFeasible [Fintype H] (grid : PowerGrid G H T) :
    Convex ℝ {s : DispatchPlan G H T | IsReserveMarginFeasible grid s} := by
  rintro s₁ hs₁ s₂ hs₂ a b ha hb hab
  refine isReserveMarginFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦
    add_nonneg (mul_nonneg ha (hs₁.deltaUpShort_nonneg t))
      (mul_nonneg hb (hs₂.deltaUpShort_nonneg t))⟩
  simp only [DispatchPlan.add_deltaUpShort, DispatchPlan.smul_deltaUpShort, DispatchPlan.add_rUp,
    DispatchPlan.smul_rUp, DispatchPlan.add_rStUp, DispatchPlan.smul_rStUp, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (hs₁.reserve_margin t) ha,
    mul_le_mul_of_nonneg_left (hs₂.reserve_margin t) hb,
    show (a + b) * grid.rUpMin t = grid.rUpMin t by rw [hab, one_mul]]

/-- Convexity of the storage-feasible set. -/
theorem convex_storageFeasible [NeZero T] (grid : PowerGrid G H T) :
    Convex ℝ {s : DispatchPlan G H T | IsStorageFeasible grid s} := by
  rintro s₁ hs₁ s₂ hs₂ a b ha hb hab
  refine isStorageFeasible_iff.mpr ⟨fun h ↦ ?_, fun h t ht ↦ ?_, fun h ↦ ?_, fun h hh t ↦ ?_,
    fun h hh t ↦ ?_, fun h hh t ↦ ?_, fun h hh t ↦ ?_, fun h hh t ↦ ?_, fun h hh t ↦ ?_,
    fun h t ↦ ?_, fun h hh ↦ ?_, fun h hh ↦ ?_, fun h hh ↦ ?_, fun h t ↦ ?_⟩ <;>
    simp only [DispatchPlan.add_v, DispatchPlan.smul_v, DispatchPlan.add_vIni,
      DispatchPlan.smul_vIni, DispatchPlan.add_pStCh, DispatchPlan.smul_pStCh,
      DispatchPlan.add_pStDis, DispatchPlan.smul_pStDis, DispatchPlan.add_rStUp,
      DispatchPlan.smul_rStUp, DispatchPlan.add_xStEnergy, DispatchPlan.smul_xStEnergy,
      DispatchPlan.add_xStPower, DispatchPlan.smul_xStPower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  · linear_combination a * hs₁.soc_zero h + b * hs₂.soc_zero h
  · linear_combination a * hs₁.soc_succ h t ht + b * hs₂.soc_succ h t ht
  · linear_combination a * hs₁.soc_cyclic h + b * hs₂.soc_cyclic h
  · exact ⟨comb_ge ha hb hab (hs₁.v_bounds_fixedSt hh t).1 (hs₂.v_bounds_fixedSt hh t).1,
      comb_le ha hb hab (hs₁.v_bounds_fixedSt hh t).2 (hs₂.v_bounds_fixedSt hh t).2⟩
  · refine ⟨comb_ge ha hb hab (hs₁.v_bounds_candSt hh t).1 (hs₂.v_bounds_candSt hh t).1, ?_⟩
    linarith [mul_le_mul_of_nonneg_left (hs₁.v_bounds_candSt hh t).2 ha,
      mul_le_mul_of_nonneg_left (hs₂.v_bounds_candSt hh t).2 hb,
      show (a + b) * grid.vIniMax h = grid.vIniMax h by rw [hab, one_mul]]
  · exact ⟨add_nonneg (mul_nonneg ha (hs₁.pStCh_bounds_fixedSt hh t).1)
        (mul_nonneg hb (hs₂.pStCh_bounds_fixedSt hh t).1),
      comb_le ha hb hab (hs₁.pStCh_bounds_fixedSt hh t).2 (hs₂.pStCh_bounds_fixedSt hh t).2⟩
  · have h1 := hs₁.pStDis_add_rStUp_bounds_fixedSt hh t
    have h2 := hs₂.pStDis_add_rStUp_bounds_fixedSt hh t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [comb_le ha hb hab h1.2 h2.2]⟩
  · refine ⟨add_nonneg (mul_nonneg ha (hs₁.pStCh_bounds_candSt hh t).1)
        (mul_nonneg hb (hs₂.pStCh_bounds_candSt hh t).1), ?_⟩
    linarith [mul_le_mul_of_nonneg_left (hs₁.pStCh_bounds_candSt hh t).2 ha,
      mul_le_mul_of_nonneg_left (hs₂.pStCh_bounds_candSt hh t).2 hb,
      show (a + b) * grid.pStIni h = grid.pStIni h by rw [hab, one_mul]]
  · have h1 := hs₁.pStDis_add_rStUp_bounds_candSt hh t
    have h2 := hs₂.pStDis_add_rStUp_bounds_candSt hh t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb,
        show (a + b) * grid.pStIni h = grid.pStIni h by rw [hab, one_mul]]⟩
  · linarith [comb_ge ha hb hab (hs₁.soc_reserve_headroom h t) (hs₂.soc_reserve_headroom h t)]
  · linear_combination a * hs₁.xStEnergy_eq_mul_duration hh + b * hs₂.xStEnergy_eq_mul_duration hh
  · exact ⟨add_nonneg (mul_nonneg ha (hs₁.xStPower_bounds hh).1)
        (mul_nonneg hb (hs₂.xStPower_bounds hh).1),
      comb_le ha hb hab (hs₁.xStPower_bounds hh).2 (hs₂.xStPower_bounds hh).2⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hs₁.xStEnergy_bounds hh).1)
        (mul_nonneg hb (hs₂.xStEnergy_bounds hh).1),
      comb_le ha hb hab (hs₁.xStEnergy_bounds hh).2 (hs₂.xStEnergy_bounds hh).2⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hs₁.pStCh_nonneg h t)) (mul_nonneg hb (hs₂.pStCh_nonneg h t)),
      add_nonneg (mul_nonneg ha (hs₁.pStDis_nonneg h t)) (mul_nonneg hb (hs₂.pStDis_nonneg h t)),
      add_nonneg (mul_nonneg ha (hs₁.rStUp_nonneg h t)) (mul_nonneg hb (hs₂.rStUp_nonneg h t))⟩

/-- Convexity of the generator-feasible set. -/
theorem convex_generatorFeasible (grid : PowerGrid G H T) :
    Convex ℝ {s : DispatchPlan G H T | IsGeneratorFeasible grid s} := by
  rintro s₁ hs₁ s₂ hs₂ a b ha hb hab
  refine isGeneratorFeasible_iff.mpr ⟨fun g hg t ↦ ?_, fun g hg hres t ↦ ?_,
    fun g hg hres t ↦ ?_, fun g hg t ↦ ?_, fun g hg hres t ↦ ?_, fun g hg t ↦ ?_,
    fun g hg hres t ↦ ?_, fun g hg hres t ↦ ?_, fun g hg t ↦ ?_, fun g hg hres t ↦ ?_,
    fun g hg ↦ ?_, fun g hg t ht ↦ ?_, fun g hg t ht ↦ ?_, fun g hg t ht ↦ ?_,
    fun g hg t ht ↦ ?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩ <;>
    simp only [DispatchPlan.add_p, DispatchPlan.smul_p, DispatchPlan.add_rUp, DispatchPlan.smul_rUp,
      DispatchPlan.add_pRem, DispatchPlan.smul_pRem, DispatchPlan.add_xInvGen,
      DispatchPlan.smul_xInvGen, DispatchPlan.add_xRetGen, DispatchPlan.smul_xRetGen,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have h1 := hs₁.p_bounds_firmFixedGen hg t; have h2 := hs₂.p_bounds_firmFixedGen hg t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.p_bounds_renewFixedGen_not_res hg hres t
    have h2 := hs₂.p_bounds_renewFixedGen_not_res hg hres t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1], comb_le ha hb hab h1.2 h2.2⟩
  · have h1 := hs₁.p_bounds_renewFixedGen_res hg hres t
    have h2 := hs₂.p_bounds_renewFixedGen_res hg hres t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb,
        show (a + b) * (grid.pMax g * grid.fAvailable g t) = grid.pMax g * grid.fAvailable g t by
          rw [hab, one_mul]]⟩
  · have h1 := hs₁.rUp_bounds_firmFixedGen hg t; have h2 := hs₂.rUp_bounds_firmFixedGen hg t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.rUp_bounds_renewFixedGen_res hg hres t
    have h2 := hs₂.rUp_bounds_renewFixedGen_res hg hres t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1], comb_le ha hb hab h1.2 h2.2⟩
  · have h1 := hs₁.p_bounds_firmCandGen hg t; have h2 := hs₂.p_bounds_firmCandGen hg t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.p_bounds_renewCandGen_not_res hg hres t
    have h2 := hs₂.p_bounds_renewCandGen_not_res hg hres t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.p_bounds_renewCandGen_res hg hres t
    have h2 := hs₂.p_bounds_renewCandGen_res hg hres t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.rUp_bounds_firmCandGen hg t; have h2 := hs₂.rUp_bounds_firmCandGen hg t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.rUp_bounds_renewCandGen_res hg hres t
    have h2 := hs₂.rUp_bounds_renewCandGen_res hg hres t
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1],
      by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]⟩
  · have h1 := hs₁.xInvGen_bounds hg; have h2 := hs₂.xInvGen_bounds hg
    exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1], comb_le ha hb hab h1.2 h2.2⟩
  · linarith [mul_le_mul_of_nonneg_left (hs₁.ramp_up_firmFixedGen hg t ht) ha,
      mul_le_mul_of_nonneg_left (hs₂.ramp_up_firmFixedGen hg t ht) hb]
  · linarith [mul_le_mul_of_nonneg_left (hs₁.ramp_down_firmFixedGen hg t ht) ha,
      mul_le_mul_of_nonneg_left (hs₂.ramp_down_firmFixedGen hg t ht) hb]
  · linarith [mul_le_mul_of_nonneg_left (hs₁.ramp_up_firmCandGen hg t ht) ha,
      mul_le_mul_of_nonneg_left (hs₂.ramp_up_firmCandGen hg t ht) hb]
  · linarith [mul_le_mul_of_nonneg_left (hs₁.ramp_down_firmCandGen hg t ht) ha,
      mul_le_mul_of_nonneg_left (hs₂.ramp_down_firmCandGen hg t ht) hb]
  · linear_combination a * hs₁.pRem_eq hg + b * hs₂.pRem_eq hg + (grid.pMax g) * hab
  · have h1 := hs₁.xRetGen_bounds hg; have h2 := hs₂.xRetGen_bounds hg
    exact ⟨comb_ge ha hb hab h1.1 h2.1, comb_le ha hb hab h1.2 h2.2⟩

/-- Convexity of the baseline feasible set `baselineFeasibleSet grid`. -/
theorem convex_baselineFeasibleSet [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T) :
    Convex ℝ (baselineFeasibleSet grid) := by
  rintro s₁ hs₁ s₂ hs₂ a b ha hb hab
  rw [mem_baselineFeasibleSet_iff] at hs₁ hs₂ ⊢
  exact isBaselineFeasible_iff.mpr
    ⟨convex_balanceFeasible grid hs₁.isBalanceFeasible hs₂.isBalanceFeasible ha hb hab,
     convex_reserveMarginFeasible grid hs₁.isReserveMarginFeasible hs₂.isReserveMarginFeasible ha hb
       hab,
     convex_storageFeasible grid hs₁.isStorageFeasible hs₂.isStorageFeasible ha hb hab,
     convex_generatorFeasible grid hs₁.isGeneratorFeasible hs₂.isGeneratorFeasible ha hb hab⟩

/-- Convexity of `baselineCost grid` on `baselineFeasibleSet grid`. -/
theorem convexOn_baselineCost [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T) :
    ConvexOn ℝ (baselineFeasibleSet grid) (baselineCost grid) := by
  refine ⟨convex_baselineFeasibleSet grid, fun s₁ _ s₂ _ a b _ _ hab ↦ ?_⟩
  have hEq : a • s₁ + b • s₂ = (1 - b) • s₁ + b • s₂ := by rw [← hab, add_sub_cancel_right]
  rw [hEq, baselineCost_combo, smul_eq_mul, smul_eq_mul, show 1 - b = a by linarith]

end Convexity

/-! ### General polyhedral LP attainment and baseline matrix representation -/

section PolyhedralLP
variable {m n : Type*}

/-- Any linear functional `f : (ι → ℝ) →ₗ[ℝ] ℝ` on a finite coordinate space equals dot product
with its basis evaluations `fun c ↦ f (Pi.single c 1)`. -/
theorem linearMap_apply_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) (z : ι → ℝ) :
    f z = (fun c ↦ f (Pi.single c 1)) ⬝ᵥ z := by
  have hz : z = ∑ c : ι, z c • Pi.single c (1 : ℝ) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]; simp [dotProduct, map_smul, smul_eq_mul, mul_comm]

/-- Any linear functional `c ⬝ᵥ x` that is feasible and bounded below on a polyhedron
`{x : n → ℝ | A *ᵥ x ≤ b}` attains its minimum on `{x | A *ᵥ x ≤ b}`. -/
theorem exists_min_of_polyhedron_bddBelow [Finite m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (hfeas : ∃ x : n → ℝ, A *ᵥ x ≤ b)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | A *ᵥ x ≤ b})) :
    ∃ x : n → ℝ, A *ᵥ x ≤ b ∧ ∀ x' : n → ℝ, A *ᵥ x' ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ x' := by
  let _ : Fintype m := Fintype.ofFinite m
  let A' : Matrix m (n ⊕ n) ℝ := Matrix.of fun i k ↦
    match k with | .inl j => -A i j | .inr j => A i j
  let c' : n ⊕ n → ℝ := Sum.elim c (-c)
  have hmul : ∀ z : n ⊕ n → ℝ,
      A' *ᵥ z = -(A *ᵥ fun j ↦ z (.inl j) - z (.inr j)) := fun z ↦ by
    ext i
    simp only [A', Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, neg_mul,
      Finset.sum_neg_distrib, Pi.neg_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hcost : ∀ z : n ⊕ n → ℝ,
      c' ⬝ᵥ z = c ⬝ᵥ fun j ↦ z (.inl j) - z (.inr j) := fun z ↦ by
    simp only [c', dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      mul_sub, Finset.sum_sub_distrib]
    simp [Finset.sum_neg_distrib, sub_eq_add_neg]
  have hpos_neg : ∀ x : n → ℝ, (fun j ↦ max (x j) 0 - max (-x j) 0) = x := fun x ↦ funext fun j ↦ by
    rcases le_total 0 (x j) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hfeas' : ∃ z : n ⊕ n → ℝ, LinearProgramming.IsIneqPrimalFeasible A' (-b) z := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    refine ⟨Sum.elim (fun j ↦ max (x₀ j) 0) (fun j ↦ max (-x₀ j) 0), fun i ↦ ?_,
      Sum.rec (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)⟩
    rw [hmul]; simp only [Sum.elim_inl, Sum.elim_inr, hpos_neg x₀, Pi.neg_apply, neg_le_neg_iff]
    exact hx₀ i
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : BddBelow ((c' ⬝ᵥ ·) ''
      {z : n ⊕ n → ℝ | LinearProgramming.IsIneqPrimalFeasible A' (-b) z}) := by
    refine ⟨δ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change δ ≤ c' ⬝ᵥ z; rw [hcost]
    refine hδ ⟨fun j ↦ z (.inl j) - z (.inr j), fun i ↦ ?_, rfl⟩
    have hi := hz.le_mulVec i; rw [hmul] at hi; exact neg_le_neg_iff.mp hi
  obtain ⟨z, _, hzOpt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas' hbdd'
  refine ⟨fun j ↦ z (.inl j) - z (.inr j), fun i ↦ ?_, fun x' hx' ↦ ?_⟩
  · have hi := hzOpt.isIneqPrimalFeasible.le_mulVec i; rw [hmul] at hi; exact neg_le_neg_iff.mp hi
  · let z' : n ⊕ n → ℝ := Sum.elim (fun j ↦ max (x' j) 0) (fun j ↦ max (-x' j) 0)
    have hz' : LinearProgramming.IsIneqPrimalFeasible A' (-b) z' :=
      ⟨fun i ↦ by rw [hmul]; simp only [z', Sum.elim_inl, Sum.elim_inr, hpos_neg x',
          Pi.neg_apply, neg_le_neg_iff]; exact hx' i,
       Sum.rec (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)⟩
    have hle := hzOpt.le_dotProduct hz'
    rw [hcost, hcost] at hle; simpa [z', hpos_neg x'] using hle

/-- Any linear functional `c ⬝ᵥ x` that is feasible and bounded above on a polyhedron
`{x : n → ℝ | A *ᵥ x ≤ b}` attains its maximum on `{x | A *ᵥ x ≤ b}`. -/
theorem exists_max_of_polyhedron_bddAbove [Finite m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (hfeas : ∃ x : n → ℝ, A *ᵥ x ≤ b)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' {x : n → ℝ | A *ᵥ x ≤ b})) :
    ∃ x : n → ℝ, A *ᵥ x ≤ b ∧ ∀ x' : n → ℝ, A *ᵥ x' ≤ b → c ⬝ᵥ x' ≤ c ⬝ᵥ x := by
  obtain ⟨U, hU⟩ := hbdd
  have hbdd_neg : BddBelow (((-c) ⬝ᵥ ·) '' {x : n → ℝ | A *ᵥ x ≤ b}) := by
    refine ⟨-U, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [neg_dotProduct, neg_le_neg_iff]
    exact hU ⟨x, hx, rfl⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_of_polyhedron_bddBelow A b (-c) hfeas hbdd_neg
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  have h := hmin x' hx'
  simpa only [neg_dotProduct, neg_le_neg_iff] using h

end PolyhedralLP

section BaselinePolyhedron
variable {G H : Type*} {T : ℕ}

/-- Row index type enumerating all scalar linear inequality constraints of the baseline LP. -/
abbrev BaselineRow (G H : Type*) (T : ℕ) :=
  (Fin 6 × Fin T) ⊕ (Fin 10 × H) ⊕ (Fin 16 × H × Fin T) ⊕ (Fin 6 × G) ⊕ (Fin 24 × G × Fin T)

/-- Linear functional on `DispatchPlan G H T` corresponding to row `r : BaselineRow G H T`. -/
def baselineRowLM [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (r : BaselineRow G H T) : DispatchPlan G H T →ₗ[ℝ] ℝ :=
  let proj (c : PlanCoord G H T) : DispatchPlan G H T →ₗ[ℝ] ℝ :=
    (LinearMap.proj c).comp DispatchPlan.equivPi.toLinearMap
  let p (g : G) (t : Fin T) := proj (.inr (.inl (0, g, t)))
  let rUp (g : G) (t : Fin T) := proj (.inr (.inl (1, g, t)))
  let pStCh (h : H) (t : Fin T) := proj (.inr (.inr (.inl (0, h, t))))
  let pStDis (h : H) (t : Fin T) := proj (.inr (.inr (.inl (1, h, t))))
  let rStUp (h : H) (t : Fin T) := proj (.inr (.inr (.inl (2, h, t))))
  let v (h : H) (t : Fin T) := proj (.inr (.inr (.inl (3, h, t))))
  let pRem (g : G) := proj (.inr (.inr (.inr (.inl (0, g)))))
  let xInvGen (g : G) := proj (.inr (.inr (.inr (.inl (1, g)))))
  let xRetGen (g : G) := proj (.inr (.inr (.inr (.inl (2, g)))))
  let vIni (h : H) := proj (.inr (.inr (.inr (.inr (0, h)))))
  let xStEnergy (h : H) := proj (.inr (.inr (.inr (.inr (1, h)))))
  let xStPower (h : H) := proj (.inr (.inr (.inr (.inr (2, h)))))
  let t0 : Fin T := ⟨0, NeZero.pos T⟩
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩
  let tPrev (t : Fin T) : Fin T := ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  let _ := Classical.propDecidable
  match r with
  | .inl (i, t) => match i.val with
    | 0 => (∑ g : G, p g t) - (∑ h : H, (pStCh h t - pStDis h t)) +
        proj (.inl (0, t)) - proj (.inl (1, t))
    | 1 => -((∑ g : G, p g t) - (∑ h : H, (pStCh h t - pStDis h t)) +
        proj (.inl (0, t)) - proj (.inl (1, t)))
    | 2 => -proj (.inl (0, t))
    | 3 => -proj (.inl (1, t))
    | 4 => -proj (.inl (2, t)) - (∑ g ∈ grid.resProviders, rUp g t) - ∑ h : H, rStUp h t
    | _ => -proj (.inl (2, t))
  | .inr (.inl (i, h)) => match i.val with
    | 0 => v h t0 - vIni h - grid.eta h • pStCh h t0 + pStDis h t0
    | 1 => -(v h t0 - vIni h - grid.eta h • pStCh h t0 + pStDis h t0)
    | 2 => vIni h - v h tLast
    | 3 => -(vIni h - v h tLast)
    | 4 => if h ∈ grid.candSt then xStEnergy h - grid.duration h • xStPower h else 0
    | 5 => if h ∈ grid.candSt then -(xStEnergy h - grid.duration h • xStPower h) else 0
    | 6 => if h ∈ grid.candSt then -xStPower h else 0
    | 7 => if h ∈ grid.candSt then xStPower h else 0
    | 8 => if h ∈ grid.candSt then -xStEnergy h else 0
    | _ => if h ∈ grid.candSt then xStEnergy h else 0
  | .inr (.inr (.inl (i, h, t))) => match i.val with
    | 0 => if 1 ≤ (t : ℕ) then v h t - v h (tPrev t) - grid.eta h • pStCh h t + pStDis h t else 0
    | 1 =>
        if 1 ≤ (t : ℕ) then -(v h t - v h (tPrev t) - grid.eta h • pStCh h t + pStDis h t) else 0
    | 2 => if h ∈ grid.fixedSt then -v h t else 0
    | 3 => if h ∈ grid.fixedSt then v h t else 0
    | 4 => if h ∈ grid.candSt then -v h t else 0
    | 5 => if h ∈ grid.candSt then v h t - xStEnergy h else 0
    | 6 => if h ∈ grid.fixedSt then pStCh h t else 0
    | 7 => if h ∈ grid.fixedSt then -(pStDis h t + rStUp h t) else 0
    | 8 => if h ∈ grid.fixedSt then pStDis h t + rStUp h t else 0
    | 9 => if h ∈ grid.candSt then pStCh h t - xStPower h else 0
    | 10 => if h ∈ grid.candSt then -(pStDis h t + rStUp h t) else 0
    | 11 => if h ∈ grid.candSt then pStDis h t + rStUp h t - xStPower h else 0
    | 12 => rStUp h t - v h t
    | 13 => -pStCh h t
    | 14 => -pStDis h t
    | _ => -rStUp h t
  | .inr (.inr (.inr (.inl (i, g)))) => match i.val with
    | 0 => if g ∈ grid.candGen then -xInvGen g else 0
    | 1 => if g ∈ grid.candGen then xInvGen g else 0
    | 2 => if g ∈ grid.firmFixedGen then pRem g + xRetGen g else 0
    | 3 => if g ∈ grid.firmFixedGen then -(pRem g + xRetGen g) else 0
    | 4 => if g ∈ grid.firmFixedGen then -xRetGen g else 0
    | _ => if g ∈ grid.firmFixedGen then xRetGen g else 0
  | .inr (.inr (.inr (.inr (i, g, t)))) => match i.val with
    | 0 => if g ∈ grid.firmFixedGen then -p g t else 0
    | 1 => if g ∈ grid.firmFixedGen then p g t + rUp g t - pRem g else 0
    | 2 => if g ∈ grid.renewFixedGen ∧ g ∉ grid.resProviders then -p g t else 0
    | 3 => if g ∈ grid.renewFixedGen ∧ g ∉ grid.resProviders then p g t else 0
    | 4 => if g ∈ grid.renewFixedGen ∧ g ∈ grid.resProviders then -p g t else 0
    | 5 => if g ∈ grid.renewFixedGen ∧ g ∈ grid.resProviders then p g t + rUp g t else 0
    | 6 => if g ∈ grid.firmFixedGen then -rUp g t else 0
    | 7 => if g ∈ grid.firmFixedGen then rUp g t - grid.rUpFactor g • pRem g else 0
    | 8 => if g ∈ grid.renewFixedGen ∧ g ∈ grid.resProviders then -rUp g t else 0
    | 9 => if g ∈ grid.renewFixedGen ∧ g ∈ grid.resProviders then rUp g t else 0
    | 10 => if g ∈ grid.firmCandGen then -p g t else 0
    | 11 => if g ∈ grid.firmCandGen then p g t + rUp g t - xInvGen g else 0
    | 12 => if g ∈ grid.renewCandGen ∧ g ∉ grid.resProviders then -p g t else 0
    | 13 =>
        if g ∈ grid.renewCandGen ∧ g ∉ grid.resProviders then
          p g t - grid.fAvailable g t • xInvGen g else 0
    | 14 => if g ∈ grid.renewCandGen ∧ g ∈ grid.resProviders then -p g t else 0
    | 15 =>
        if g ∈ grid.renewCandGen ∧ g ∈ grid.resProviders then
          p g t + rUp g t - grid.fAvailable g t • xInvGen g else 0
    | 16 => if g ∈ grid.firmCandGen then -rUp g t else 0
    | 17 => if g ∈ grid.firmCandGen then rUp g t - grid.rUpFactor g • xInvGen g else 0
    | 18 => if g ∈ grid.renewCandGen ∧ g ∈ grid.resProviders then -rUp g t else 0
    | 19 =>
        if g ∈ grid.renewCandGen ∧ g ∈ grid.resProviders then
          rUp g t - (grid.fAvailable g t * grid.rUpFactor g) • xInvGen g else 0
    | 20 =>
        if g ∈ grid.firmFixedGen ∧ 1 ≤ (t : ℕ) then
          p g t - p g (tPrev t) - grid.ruFactor g • pRem g else 0
    | 21 =>
        if g ∈ grid.firmFixedGen ∧ 1 ≤ (t : ℕ) then
          p g (tPrev t) - p g t - grid.rdFactor g • pRem g else 0
    | 22 =>
        if g ∈ grid.firmCandGen ∧ 1 ≤ (t : ℕ) then
          p g t - p g (tPrev t) - grid.ruFactor g • xInvGen g else 0
    | _ =>
        if g ∈ grid.firmCandGen ∧ 1 ≤ (t : ℕ) then
          p g (tPrev t) - p g t - grid.rdFactor g • xInvGen g else 0

/-- Right-hand side vector `baselineRhs grid : BaselineRow G H T → ℝ` of the baseline polyhedron. -/
def baselineRhs (grid : PowerGrid G H T) (r : BaselineRow G H T) : ℝ :=
  let _ := Classical.propDecidable
  match r with
  | .inl (i, t) => match i.val with
    | 0 => grid.demand t | 1 => -grid.demand t | 4 => -grid.rUpMin t | _ => 0
  | .inr (.inl (i, h)) => match i.val with
    | 7 => if h ∈ grid.candSt then grid.xStPowerMax h else 0
    | 9 => if h ∈ grid.candSt then grid.xStEnergyMax h else 0
    | _ => 0
  | .inr (.inr (.inl (i, h, _))) => match i.val with
    | 2 => if h ∈ grid.fixedSt then -grid.vMin h else 0
    | 3 => if h ∈ grid.fixedSt then grid.vMax h else 0
    | 4 => if h ∈ grid.candSt then -grid.vMin h else 0
    | 5 => if h ∈ grid.candSt then grid.vIniMax h else 0
    | 6 => if h ∈ grid.fixedSt then grid.pStMax h else 0
    | 8 => if h ∈ grid.fixedSt then grid.pStMax h else 0
    | 9 => if h ∈ grid.candSt then grid.pStIni h else 0
    | 11 => if h ∈ grid.candSt then grid.pStIni h else 0
    | 12 => -grid.vMin h
    | _ => 0
  | .inr (.inr (.inr (.inl (i, g)))) => match i.val with
    | 1 => if g ∈ grid.candGen then grid.xInvGenMax g else 0
    | 2 => if g ∈ grid.firmFixedGen then grid.pMax g else 0
    | 3 => if g ∈ grid.firmFixedGen then -grid.pMax g else 0
    | 4 => if g ∈ grid.firmFixedGen then -(grid.xRetGenMin g * grid.pMax g) else 0
    | 5 => if g ∈ grid.firmFixedGen then grid.xRetGenMax g * grid.pMax g else 0
    | _ => 0
  | .inr (.inr (.inr (.inr (i, g, t)))) => match i.val with
    | 3 =>
        if g ∈ grid.renewFixedGen ∧ g ∉ grid.resProviders then
          grid.pMax g * grid.fAvailable g t else 0
    | 5 =>
        if g ∈ grid.renewFixedGen ∧ g ∈ grid.resProviders then
          grid.pMax g * grid.fAvailable g t else 0
    | 9 =>
        if g ∈ grid.renewFixedGen ∧ g ∈ grid.resProviders then
          grid.pMax g * grid.fAvailable g t * grid.rUpFactor g else 0
    | _ => 0

private lemma balanceAndReserve_of_row_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hr : ∀ r : BaselineRow G H T, baselineRowLM grid r s ≤ baselineRhs grid r) :
    IsBalanceFeasible grid s ∧ IsReserveMarginFeasible grid s := by
  classical
  refine ⟨isBalanceFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩,
    isReserveMarginFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have ha := hr (.inl (0, t)); have hb := hr (.inl (1, t))
    simp [baselineRowLM, baselineRhs] at ha hb
    rw [Finset.sum_sub_distrib]; linarith
  · have ha := hr (.inl (2, t)); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inl (3, t)); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inl (4, t)); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inl (5, t)); simp [baselineRowLM, baselineRhs] at ha; linarith

private lemma storage_of_row_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hr : ∀ r : BaselineRow G H T, baselineRowLM grid r s ≤ baselineRhs grid r) :
    IsStorageFeasible grid s := by
  classical
  refine isStorageFeasible_iff.mpr ⟨fun h ↦ ?_, fun h t ht ↦ ?_, fun h ↦ ?_,
    fun h hh t ↦ ⟨?_, ?_⟩, fun h hh t ↦ ⟨?_, ?_⟩, fun h hh t ↦ ⟨?_, ?_⟩,
    fun h hh t ↦ ⟨?_, ?_⟩, fun h hh t ↦ ⟨?_, ?_⟩, fun h hh t ↦ ⟨?_, ?_⟩,
    fun h t ↦ ?_, fun h hh ↦ ?_, fun h hh ↦ ⟨?_, ?_⟩, fun h hh ↦ ⟨?_, ?_⟩,
    fun h t ↦ ⟨?_, ?_, ?_⟩⟩
  · have ha := hr (.inr (.inl (0, h))); have hb := hr (.inr (.inl (1, h)))
    simp [baselineRowLM, baselineRhs] at ha hb ⊢; linarith
  · have ha := hr (.inr (.inr (.inl (0, h, t)))); have hb := hr (.inr (.inr (.inl (1, h, t))))
    simp [baselineRowLM, baselineRhs, ht] at ha hb; linarith
  · have ha := hr (.inr (.inl (2, h))); have hb := hr (.inr (.inl (3, h)))
    simp [baselineRowLM, baselineRhs] at ha hb; linarith
  · have ha := hr (.inr (.inr (.inl (2, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (3, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (4, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (5, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (13, h, t)))); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (6, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (7, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (8, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (13, h, t)))); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (9, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (10, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (11, h, t))))
    simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (12, h, t)))); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inr (.inl (4, h))); have hb := hr (.inr (.inl (5, h)))
    simp [baselineRowLM, baselineRhs, hh] at ha hb; linarith
  · have ha := hr (.inr (.inl (6, h))); simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inl (7, h))); simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inl (8, h))); simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inl (9, h))); simp [baselineRowLM, baselineRhs, hh] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (13, h, t)))); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (14, h, t)))); simp [baselineRowLM, baselineRhs] at ha; linarith
  · have ha := hr (.inr (.inr (.inl (15, h, t)))); simp [baselineRowLM, baselineRhs] at ha; linarith

private lemma generator_of_row_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hr : ∀ r : BaselineRow G H T, baselineRowLM grid r s ≤ baselineRhs grid r) :
    IsGeneratorFeasible grid s := by
  classical
  refine isGeneratorFeasible_iff.mpr ⟨fun g hg t ↦ ?_, fun g hg hres t ↦ ?_,
    fun g hg hres t ↦ ?_, fun g hg t ↦ ?_, fun g hg hres t ↦ ?_,
    fun g hg t ↦ ?_, fun g hg hres t ↦ ?_, fun g hg hres t ↦ ?_,
    fun g hg t ↦ ?_, fun g hg hres t ↦ ?_, fun g hg ↦ ⟨?_, ?_⟩,
    fun g hg t ht ↦ ?_, fun g hg t ht ↦ ?_, fun g hg t ht ↦ ?_, fun g hg t ht ↦ ?_,
    fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (0, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (1, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (2, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (3, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, hres] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (4, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (5, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, hres] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (6, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (7, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_renewFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (8, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (9, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, hres] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (10, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (11, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_renewCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (12, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (13, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, hres] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_renewCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (14, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (15, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, hres] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (16, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (17, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2] at ha hb; exact ⟨by linarith, by linarith⟩
  · rcases PowerGrid.mem_renewCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (18, g, t)))))
    have hb := hr (.inr (.inr (.inr (.inr (19, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, hres] at ha hb; exact ⟨by linarith, by linarith⟩
  · have ha := hr (.inr (.inr (.inr (.inl (0, g)))))
    simp [baselineRowLM, baselineRhs, hg] at ha; linarith
  · have ha := hr (.inr (.inr (.inr (.inl (1, g)))))
    simp [baselineRowLM, baselineRhs, hg] at ha; linarith
  · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (20, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, ht] at ha; linarith
  · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (21, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, ht] at ha; linarith
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (22, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, ht] at ha; linarith
  · rcases PowerGrid.mem_firmCandGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inr (23, g, t)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2, ht] at ha; linarith
  · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inl (2, g)))))
    have hb := hr (.inr (.inr (.inr (.inl (3, g)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2] at ha hb; linarith
  · rcases PowerGrid.mem_firmFixedGen.mp hg with ⟨hg1, hg2⟩
    have ha := hr (.inr (.inr (.inr (.inl (4, g)))))
    have hb := hr (.inr (.inr (.inr (.inl (5, g)))))
    simp [baselineRowLM, baselineRhs, hg1, hg2] at ha hb; exact ⟨by linarith, by linarith⟩

private lemma row_le_inl [Fintype G] [Fintype H] [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hBal : IsBalanceFeasible grid s)
    (hRes : IsReserveMarginFeasible grid s) (i : Fin 6) (t : Fin T) :
    baselineRowLM grid (.inl (i, t)) s ≤ baselineRhs grid (.inl (i, t)) := by
  classical
  have hp := hBal.power_balance t; rw [Finset.sum_sub_distrib] at hp
  rcases i with ⟨i, hi⟩; interval_cases i <;> dsimp only [baselineRowLM, baselineRhs] <;> simp
  · linarith
  · linarith
  · linarith [hBal.deltaNeg_nonneg t]
  · linarith [hBal.deltaPos_nonneg t]
  · linarith [hRes.reserve_margin t]
  · linarith [hRes.deltaUpShort_nonneg t]

private lemma row_le_inr_inl [Fintype G] [Fintype H] [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hSt : IsStorageFeasible grid s) (i : Fin 10) (h : H) :
    baselineRowLM grid (.inr (.inl (i, h))) s ≤ baselineRhs grid (.inr (.inl (i, h))) := by
  classical
  have hz := hSt.soc_zero h; simp at hz
  rcases i with ⟨i, hi⟩; interval_cases i <;> dsimp only [baselineRowLM, baselineRhs]
  · simp; linarith
  · simp; linarith
  · simp; linarith [hSt.soc_cyclic h]
  · simp; linarith [hSt.soc_cyclic h]
  · split_ifs with hh <;> simp; linarith [hSt.xStEnergy_eq_mul_duration hh]
  · split_ifs with hh <;> simp; linarith [hSt.xStEnergy_eq_mul_duration hh]
  · split_ifs with hh <;> simp; linarith [(hSt.xStPower_bounds hh).1]
  · split_ifs with hh <;> simp; linarith [(hSt.xStPower_bounds hh).2]
  · split_ifs with hh <;> simp; linarith [(hSt.xStEnergy_bounds hh).1]
  · split_ifs with hh <;> simp; linarith [(hSt.xStEnergy_bounds hh).2]

private lemma row_le_inr_inr_inl [Fintype G] [Fintype H] [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hSt : IsStorageFeasible grid s) (i : Fin 16) (h : H) (t : Fin T) :
    baselineRowLM grid (.inr (.inr (.inl (i, h, t)))) s ≤
      baselineRhs grid (.inr (.inr (.inl (i, h, t)))) := by
  classical
  rcases i with ⟨i, hi⟩; interval_cases i <;> simp only [baselineRowLM, baselineRhs]
  · split_ifs with ht <;> simp; linarith [hSt.soc_succ h t ht]
  · split_ifs with ht <;> simp; linarith [hSt.soc_succ h t ht]
  · split_ifs with hh <;> simp; linarith [(hSt.v_bounds_fixedSt hh t).1]
  · split_ifs with hh <;> simp; linarith [(hSt.v_bounds_fixedSt hh t).2]
  · split_ifs with hh <;> simp; linarith [(hSt.v_bounds_candSt hh t).1]
  · split_ifs with hh <;> simp; linarith [(hSt.v_bounds_candSt hh t).2]
  · split_ifs with hh <;> simp; linarith [(hSt.pStCh_bounds_fixedSt hh t).2]
  · split_ifs with hh <;> simp; linarith [(hSt.pStDis_add_rStUp_bounds_fixedSt hh t).1]
  · split_ifs with hh <;> simp; linarith [(hSt.pStDis_add_rStUp_bounds_fixedSt hh t).2]
  · split_ifs with hh <;> simp; linarith [(hSt.pStCh_bounds_candSt hh t).2]
  · split_ifs with hh <;> simp; linarith [(hSt.pStDis_add_rStUp_bounds_candSt hh t).1]
  · split_ifs with hh <;> simp; linarith [(hSt.pStDis_add_rStUp_bounds_candSt hh t).2]
  · simp; linarith [hSt.soc_reserve_headroom h t]
  · simp; linarith [hSt.pStCh_nonneg h t]
  · simp; linarith [hSt.pStDis_nonneg h t]
  · simp; linarith [hSt.rStUp_nonneg h t]

private lemma row_le_inr_inr_inr_inl [Fintype G] [Fintype H] [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hGen : IsGeneratorFeasible grid s) (i : Fin 6) (g : G) :
    baselineRowLM grid (.inr (.inr (.inr (.inl (i, g))))) s ≤
      baselineRhs grid (.inr (.inr (.inr (.inl (i, g))))) := by
  classical
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp only [baselineRowLM, baselineRhs] <;> split_ifs with hg <;> simp
  · linarith [(hGen.xInvGen_bounds hg).1]
  · linarith [(hGen.xInvGen_bounds hg).2]
  · linarith [hGen.pRem_eq hg]
  · linarith [hGen.pRem_eq hg]
  · linarith [(hGen.xRetGen_bounds hg).1]
  · linarith [(hGen.xRetGen_bounds hg).2]

private lemma row_le_inr_inr_inr_inr [Fintype G] [Fintype H] [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hGen : IsGeneratorFeasible grid s) (i : Fin 24) (g : G) (t : Fin T) :
    baselineRowLM grid (.inr (.inr (.inr (.inr (i, g, t))))) s ≤
      baselineRhs grid (.inr (.inr (.inr (.inr (i, g, t))))) := by
  classical
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp only [baselineRowLM, baselineRhs] <;> split_ifs with hg <;> simp
  · linarith [(hGen.p_bounds_firmFixedGen hg t).1]
  · linarith [(hGen.p_bounds_firmFixedGen hg t).2]
  · linarith [(hGen.p_bounds_renewFixedGen_not_res hg.1 hg.2 t).1]
  · linarith [(hGen.p_bounds_renewFixedGen_not_res hg.1 hg.2 t).2]
  · linarith [(hGen.p_bounds_renewFixedGen_res hg.1 hg.2 t).1]
  · linarith [(hGen.p_bounds_renewFixedGen_res hg.1 hg.2 t).2]
  · linarith [(hGen.rUp_bounds_firmFixedGen hg t).1]
  · linarith [(hGen.rUp_bounds_firmFixedGen hg t).2]
  · linarith [(hGen.rUp_bounds_renewFixedGen_res hg.1 hg.2 t).1]
  · linarith [(hGen.rUp_bounds_renewFixedGen_res hg.1 hg.2 t).2]
  · linarith [(hGen.p_bounds_firmCandGen hg t).1]
  · linarith [(hGen.p_bounds_firmCandGen hg t).2]
  · linarith [(hGen.p_bounds_renewCandGen_not_res hg.1 hg.2 t).1]
  · linarith [(hGen.p_bounds_renewCandGen_not_res hg.1 hg.2 t).2]
  · linarith [(hGen.p_bounds_renewCandGen_res hg.1 hg.2 t).1]
  · linarith [(hGen.p_bounds_renewCandGen_res hg.1 hg.2 t).2]
  · linarith [(hGen.rUp_bounds_firmCandGen hg t).1]
  · linarith [(hGen.rUp_bounds_firmCandGen hg t).2]
  · linarith [(hGen.rUp_bounds_renewCandGen_res hg.1 hg.2 t).1]
  · linarith [(hGen.rUp_bounds_renewCandGen_res hg.1 hg.2 t).2]
  · linarith [hGen.ramp_up_firmFixedGen hg.1 t hg.2]
  · linarith [hGen.ramp_down_firmFixedGen hg.1 t hg.2]
  · linarith [hGen.ramp_up_firmCandGen hg.1 t hg.2]
  · linarith [hGen.ramp_down_firmCandGen hg.1 t hg.2]

private lemma baselineRowLM_le_iff [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) :
    (∀ r : BaselineRow G H T, baselineRowLM grid r s ≤ baselineRhs grid r) ↔
      IsBaselineFeasible grid s := by
  constructor
  · intro hr
    obtain ⟨hBal, hRes⟩ := balanceAndReserve_of_row_le hr
    exact isBaselineFeasible_iff.mpr ⟨hBal, hRes, storage_of_row_le hr, generator_of_row_le hr⟩
  · rintro hs (⟨i, t⟩ | ⟨i, h⟩ | ⟨i, h, t⟩ | ⟨i, g⟩ | ⟨i, g, t⟩)
    · exact row_le_inl hs.isBalanceFeasible hs.isReserveMarginFeasible i t
    · exact row_le_inr_inl hs.isStorageFeasible i h
    · exact row_le_inr_inr_inl hs.isStorageFeasible i h t
    · exact row_le_inr_inr_inr_inl hs.isGeneratorFeasible i g
    · exact row_le_inr_inr_inr_inr hs.isGeneratorFeasible i g t

/-- Explicit constraint matrix `baselineMatrix grid` representing the baseline LP in coordinate
space `PlanCoord G H T → ℝ`. -/
def baselineMatrix [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T) :
    Matrix (BaselineRow G H T) (PlanCoord G H T) ℝ :=
  let _ := Classical.decEq (PlanCoord G H T)
  Matrix.of fun r c ↦ baselineRowLM grid r (DispatchPlan.equivPi.symm (Pi.single c 1))

/-- Matrix-vector product `(baselineMatrix grid *ᵥ DispatchPlan.equivPi s) r` evaluates to
`baselineRowLM grid r s`. -/
theorem baselineMatrix_mulVec_equivPi [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) (r : BaselineRow G H T) :
    (baselineMatrix grid *ᵥ DispatchPlan.equivPi s) r = baselineRowLM grid r s := by
  classical
  let f : (PlanCoord G H T → ℝ) →ₗ[ℝ] ℝ :=
    (baselineRowLM grid r).comp DispatchPlan.equivPi.symm.toLinearMap
  have hf := linearMap_apply_eq_dotProduct f (DispatchPlan.equivPi s)
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    at hf
  exact hf.symm

/-- A dispatch plan `s` is baseline-feasible if and only if its coordinate vector
`DispatchPlan.equivPi s` satisfies
`baselineMatrix grid *ᵥ DispatchPlan.equivPi s ≤ baselineRhs grid`. -/
theorem isBaselineFeasible_iff_mulVec_le [Fintype G] [Fintype H] [NeZero T]
    (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    IsBaselineFeasible grid s ↔
      baselineMatrix grid *ᵥ DispatchPlan.equivPi s ≤ baselineRhs grid := by
  rw [← baselineRowLM_le_iff grid s]
  exact (forall_congr' fun r ↦ by rw [baselineMatrix_mulVec_equivPi]).symm

end BaselinePolyhedron

end Papers.arxiv_2401_13163
