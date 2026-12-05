module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Koronakos, Jose H. Dula, and
   Dimitris K. Despotis, "Competing DEA procedures: analysis, testing, and comparisons",
   arXiv:2407.15585 (2024-07-22), https://arxiv.org/abs/2407.15585. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_15585.Model
public import Papers.arxiv_2407_15585.OutputVrsLP
public import Papers.arxiv_2407_15585.ProcedureBuildHull
public import Papers.arxiv_2407_15585.ProcedureEHD

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# DEA Density, Phase 2 Impact, and Comparative Complexity of EHD and BuildHull

Formalization of the comparative analysis between Procedures `EHD` and `BuildHull` from
Section 2 (density `d`), Section 3.3, Section 4.1–4.2, and Section 5 of Koronakos, Dulá, and
Despotis,
"Competing DEA procedures: analysis, testing, and comparisons" (`arXiv:2407.15585`, 2024):

1. **Dataset density and boundary-to-frame collapse**: `DEA.efficientFinset`, `DEA.density`,
   `DEA.frameDensity`, bounds `DEA.frameDensity_le_density`, and the collapse theorems
   `DEA.efficientFinset_eq_frameFinset_of_frontier_subset_extremePoints` and
   `DEA.ehdStep4_eq_frameFinset_of_frontier_subset_extremePoints` ($\mathcal{B} = \mathcal{F}$
   when every boundary DMU is extreme).
2. **Phase 2 equivalence, LP size, and remaining DMU count**: `DEA.subInputs`, `DEA.subOutputs`,
   exact LP feasibility and optimal score equivalence across `ehdStep4 A A_S`, `frameFinset A`,
   and full `(X, Y)` (`DEA.phase2_ehdStep4_optimal_iff_frameFinset`,
   `DEA.phase2_ehdStep4_optimal_iff_original`,
   `DEA.step3_lp_optimal_iff_original_of_ehdStep3_eq_empty`), together with the Phase 2 LP-size
   versus DMU-count tradeoff (`DEA.frameFinset_card_le_ehdStep4_card`, `DEA.phase2_rem_card_le`).
3. **Phase 1 LP count, LP size, and inner-product comparisons**: exact identity between Steps 2–3
   EHD LPs and BuildHull LPs (`DEA.ehd_steps23_count_eq_buildHull_total`), strict LP-count
   dominance (`DEA.buildHull_totalLPCount_lt_ehd_of_strict_frame`), dimension-sorting speedup
   (`DEA.buildHull_dimSort_totalLPCount_reduction`), LP size bounds relative to Step 4
   (`DEA.buildHull_lp_size_le_ehdStep4Size`), and Observation 7 inner-product bounds.
4. **Benchmarks and standing-assumption Bullet 5 witness**: density/Phase 2 evaluations on
   `benchmarkFinsetLex`, a no-weak-efficiency collapse witness, and a positive-data 5-DMU witness
   (`DEA.bullet5_dimSortFrame_counterexample`) satisfying `F_hat = dimSortFrame A ⊆ A_S` and
   `ehdStep3 A A_S ≠ ∅`.

## Main declarations

- `DEA.efficientFinset`, `DEA.efficientFinset_def`, `DEA.mem_efficientFinset_iff`,
  `DEA.efficientFinset_subset`, `DEA.frameFinset_subset_efficientFinset`,
  `DEA.efficientFinset_subset_frontier`, `DEA.density`, `DEA.density_def`, `DEA.frameDensity`,
  `DEA.frameDensity_def`, `DEA.density_nonneg_and_le_one`, `DEA.frameDensity_le_density`,
  `DEA.efficientFinset_eq_frameFinset_of_frontier_subset_extremePoints`,
  `DEA.frameDensity_eq_density_of_frontier_subset_extremePoints`,
  `DEA.ehdStep4_eq_frameFinset_of_frontier_subset_extremePoints`,
  `DEA.ehdStep4_eq_buildHull_of_frontier_subset_extremePoints`,
  `DEA.frame_card_eq_density_mul_card`.
- `DEA.subInputs`, `DEA.subInputs_def`, `DEA.subInputs_apply`, `DEA.subOutputs`,
  `DEA.subOutputs_def`, `DEA.subOutputs_apply`, `DEA.vrs_ehdStep4_eq_vrs_frameFinset`,
  `DEA.frameFinset_subset_ehdStep4`, `DEA.phase2_isOutputVrsFeasible_iff_mem_hull`,
  `DEA.phase2_ehdStep4_feasible_iff_frameFinset`, `DEA.phase2_ehdStep4_optimal_iff_frameFinset`,
  `DEA.phase2_ehdStep4_optimal_iff_original`,
  `DEA.step3_lp_optimal_iff_original_of_ehdStep3_eq_empty`,
  `DEA.frameFinset_card_le_ehdStep4_card`,
  `DEA.frameFinset_card_lt_ehdStep4_card_iff`, `DEA.phase2_rem_card_le`,
  `DEA.phase2_rem_card_lt_of_exists`.
- `DEA.ehd_steps23_count_eq_buildHull_total`, `DEA.ehd_totalLPCount_eq_buildHull_add_step4`,
  `DEA.buildHull_totalLPCount_le_ehdTotalLPCount`,
  `DEA.buildHull_totalLPCount_add_frame_sub_le_ehd`,
  `DEA.buildHull_totalLPCount_lt_ehd_of_strict_frame`,
  `DEA.buildHull_totalLPCount_lt_ehd_of_step4_gt`,
  `DEA.buildHull_dimSort_totalLPCount_reduction`, `DEA.buildHull_lp_size_le_ehdStep4Size`,
  `DEA.buildHull_lp_size_sum_le`, `DEA.buildHull_innerProduct_count_step`,
  `DEA.buildHull_innerProduct_sum_le`, `DEA.ehd_highDensity_step4_vs_step2_gap`.
- `DEA.benchmark_density_and_phase2`, `DEA.noWeakEfficiency_collapse_witness`,
  `DEA.ehd_benchmark_obviate_step4_boundary_missing`, `DEA.bullet5Inputs`, `DEA.bullet5Outputs`,
  `DEA.bullet5Point`, `DEA.bullet5PointLex`, `DEA.bullet5FinsetLex`, `DEA.bullet5Inputs_pos`,
  `DEA.bullet5Outputs_pos`, `DEA.bullet5_dimSortFrame_counterexample`.

## Source correspondence

- `main.tex`: Section 2 (line 232, density $d$), Section 3.1–3.2
  (lines 455–465, 566–576), Section 3.3 (`\label{section:ImpactPhaseTwo}`, lines 580–586),
  Section 4.1–4.2 (`\label{table:BHImplementations}`, lines 617–650), Section 5 (lines 696–700,
  784–785, 804–809).

## Formalization Notes

- `DEA.bullet5_dimSortFrame_counterexample` provides a 5-DMU positive-data counterexample to
  Bullet 5 of `\label{item:RelationsLPsizeAndNumOfLPs}` (line 461) satisfying every standing
  assumption of the paper (`X > 0`, `Y > 0`, `F_hat = dimSortFrame A ⊆ A_S`, `m̂ = m = 2`,
  `ehdStep3 A A_S ≠ ∅`).
- `DEA.ehd_benchmark_obviate_step4_boundary_missing` complements `DEA.ehd_benchmark_obviate_step4`
  with explicit verification that non-extreme boundary points lie outside `A_S`.
-/

@[expose] public section

namespace Papers.arxiv_2407_15585

open Set PaperLib

namespace DEA

/-! ### 1. Dataset Density and Boundary-to-Frame Collapse -/

section DensityAndCollapse

/-- Subset of `A` consisting of all Pareto-efficient DMUs in `vrs(A)`. -/
noncomputable def efficientFinset {m : Type*} (A : Finset (m → ℝ)) : Finset (m → ℝ) :=
  let _ := Classical.decPred
    (IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
  A.filter (IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))

lemma efficientFinset_def {m : Type*} (A : Finset (m → ℝ)) :
    efficientFinset A =
      let _ := Classical.decPred
        (IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
      A.filter (IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :=
  rfl

@[simp, grind =]
lemma mem_efficientFinset_iff {m : Type*} {A : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ efficientFinset A ↔
      x ∈ A ∧ IsParetoEfficientIn (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) x := by
  classical simp [efficientFinset]

/-- Every Pareto-efficient point in `efficientFinset A` belongs to `A`. -/
lemma efficientFinset_subset {m : Type*} (A : Finset (m → ℝ)) : efficientFinset A ⊆ A :=
  fun _ hx ↦ (mem_efficientFinset_iff.mp hx).1

/-- Every extreme point of `vrs(A)` belongs to `efficientFinset A`. -/
theorem frameFinset_subset_efficientFinset {m : Type*} (A : Finset (m → ℝ)) :
    frameFinset A ⊆ efficientFinset A := fun _ hx ↦
  mem_efficientFinset_iff.mpr ⟨frameFinset_subset A hx,
    extremePoints_freeDisposabilityHull_subset_paretoEfficient (mem_frameFinset_iff.mp hx)⟩

/-- For nonempty coordinate space `m`, every element of `efficientFinset A` lies in
`A ∩ frontier (vrs A)`. -/
theorem efficientFinset_subset_frontier {m : Type*} [Nonempty m] (A : Finset (m → ℝ)) :
    (efficientFinset A : Set (m → ℝ)) ⊆
      (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := by
  intro x hx
  obtain ⟨hxA, hxPar⟩ := mem_efficientFinset_iff.mp (Finset.mem_coe.mp hx)
  exact ⟨Finset.mem_coe.mpr hxA,
    paretoEfficient_freeDisposabilityHull_subset_frontier A.finite_toSet hxPar⟩

/-- Dataset density `d = |efficientFinset A| / |A|`: the proportion of Pareto-efficient DMUs in
`A` (Section 2, line 232). -/
noncomputable def density {m : Type*} (A : Finset (m → ℝ)) : ℝ :=
  (efficientFinset A).card / (A.card : ℝ)

lemma density_def {m : Type*} (A : Finset (m → ℝ)) :
    density A = (efficientFinset A).card / (A.card : ℝ) :=
  rfl

/-- Frame density `|frameFinset A| / |A|`: the proportion of extreme-efficient DMUs in `A`. -/
noncomputable def frameDensity {m : Type*} (A : Finset (m → ℝ)) : ℝ :=
  (frameFinset A).card / (A.card : ℝ)

lemma frameDensity_def {m : Type*} (A : Finset (m → ℝ)) :
    frameDensity A = (frameFinset A).card / (A.card : ℝ) :=
  rfl

/-- For any nonempty dataset `A`, `density A` lies in `[0, 1]`. -/
theorem density_nonneg_and_le_one {m : Type*} {A : Finset (m → ℝ)} (hA : A.Nonempty) :
    0 ≤ density A ∧ density A ≤ 1 := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
  exact Nat.cast_le.mpr (Finset.card_le_card (efficientFinset_subset A))

/-- For any nonempty dataset `A`, `frameDensity A ≤ density A`. -/
theorem frameDensity_le_density {m : Type*} {A : Finset (m → ℝ)} (hA : A.Nonempty) :
    frameDensity A ≤ density A := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [frameDensity_def, density_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (frameFinset_subset_efficientFinset A))) hpos.le

/-- When every boundary DMU in `A` is an extreme point of `vrs(A)` (no weakly efficient or
non-extreme efficient DMUs), `efficientFinset A` collapses to `frameFinset A`. -/
theorem efficientFinset_eq_frameFinset_of_frontier_subset_extremePoints
    {m : Type*} [Nonempty m] {A : Finset (m → ℝ)}
    (hfront : (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    efficientFinset A = frameFinset A := by
  refine Finset.Subset.antisymm ?_ (frameFinset_subset_efficientFinset A)
  intro x hx
  exact mem_frameFinset_iff.mpr (hfront (efficientFinset_subset_frontier A (Finset.mem_coe.mpr hx)))

/-- When every boundary DMU in `A` is extreme, `frameDensity A = density A`. -/
theorem frameDensity_eq_density_of_frontier_subset_extremePoints
    {m : Type*} [Nonempty m] {A : Finset (m → ℝ)}
    (hfront : (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    frameDensity A = density A := by
  rw [frameDensity_def, density_def,
    efficientFinset_eq_frameFinset_of_frontier_subset_extremePoints hfront]

/-- **Section 5 Output Collapse (`B = F`)**: when every boundary DMU in `A` is extreme, Phase 1
of Procedure `EHD` returns the exact frame `frameFinset A` for any initializing subset
`A_S ⊆ A`. -/
theorem ehdStep4_eq_frameFinset_of_frontier_subset_extremePoints
    {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A)
    (hfront : (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    ehdStep4 A A_S = frameFinset A := by
  obtain ⟨hF_sub_B, hB_sub_front, -⟩ := ehdStep4_correct hA_S
  ext x
  rw [mem_frameFinset_iff]
  exact ⟨fun hx ↦ hfront (hB_sub_front (Finset.mem_coe.mpr hx)),
    fun hx ↦ Finset.mem_coe.mp (hF_sub_B hx)⟩

/-- When every boundary DMU in `A` is extreme, Procedure `EHD` and any valid `BuildHull` trace
produce the exact same Phase 1 output set (`ehdStep4 A A_S = (tr T).barF`). -/
theorem ehdStep4_eq_buildHull_of_frontier_subset_extremePoints
    {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m] [Nonempty m]
    {A A_S F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ}
    (hA_S : A_S ⊆ A) (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T)
    (hfront : (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    ehdStep4 A A_S = (tr T).barF := by
  rw [ehdStep4_eq_frameFinset_of_frontier_subset_extremePoints hA_S hfront,
    (isBuildHullTrace_terminates_frame hF_sub hF_ext htrace).2]

/-- When `A` is nonempty and every boundary DMU is extreme, `|F| = d * n`. -/
theorem frame_card_eq_density_mul_card {m : Type*} [Nonempty m] {A : Finset (m → ℝ)}
    (hA : A.Nonempty)
    (hfront : (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    ((frameFinset A).card : ℝ) = density A * (A.card : ℝ) := by
  have hne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [← efficientFinset_eq_frameFinset_of_frontier_subset_extremePoints hfront, density_def,
    div_mul_cancel₀ _ hne]

end DensityAndCollapse

/-! ### 2. Impact on Phase 2: LP Equivalence, LP Size, and Remaining DMU Count -/

section PhaseTwoImpact

/-- Recovers the input vector `X u` from a translated DEA point `u ∈ S ⊆ (m₁ ⊕ m₂ → ℝ)`. -/
def subInputs {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) : S → (m₁ → ℝ) :=
  fun u k ↦ -(u.1 (.inl k))

lemma subInputs_def {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) :
    subInputs S = fun u k ↦ -(u.1 (.inl k)) :=
  rfl

@[simp, grind =]
lemma subInputs_apply {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) (u : S) (k : m₁) :
    subInputs S u k = -(u.1 (.inl k)) :=
  rfl

/-- Recovers the output vector `Y u` from a translated DEA point `u ∈ S ⊆ (m₁ ⊕ m₂ → ℝ)`. -/
def subOutputs {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) : S → (m₂ → ℝ) :=
  fun u r ↦ u.1 (.inr r)

lemma subOutputs_def {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) :
    subOutputs S = fun u r ↦ u.1 (.inr r) :=
  rfl

@[simp, grind =]
lemma subOutputs_apply {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) (u : S) (r : m₂) :
    subOutputs S u r = u.1 (.inr r) :=
  rfl

private lemma range_translated_sub {m₁ m₂ : Type*} (S : Finset (m₁ ⊕ m₂ → ℝ)) :
    (Set.range fun u : S ↦ Sum.elim (-(subInputs S u)) (subOutputs S u)) = (S : Set _) := by
  ext x
  simp only [Set.mem_range, Subtype.exists, Finset.mem_coe]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
  · have heq : Sum.elim (-(subInputs S ⟨y, hy⟩)) (subOutputs S ⟨y, hy⟩) = y := by
      ext (k | r) <;> simp
    rwa [← hyx, heq]
  · ext (k | r) <;> simp

/-- For nonempty `m` and `A_S ⊆ A`, the Phase 1 output `ehdStep4 A A_S` of EHD and the frame
`frameFinset A` of BuildHull generate the exact same VRS hull (equal to `vrs(A)`). -/
theorem vrs_ehdStep4_eq_vrs_frameFinset {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) :
    Convex.freeDisposabilityHull ℝ (ehdStep4 A A_S : Set (m → ℝ)) =
      Convex.freeDisposabilityHull ℝ (frameFinset A : Set (m → ℝ)) := by
  rw [(ehdStep4_correct hA_S).2.2, coe_frameFinset,
    Convex.freeDisposabilityHull_extremePoints A.finite_toSet]

/-- Every extreme point in `frameFinset A` belongs to `ehdStep4 A A_S`. -/
theorem frameFinset_subset_ehdStep4 {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) : frameFinset A ⊆ ehdStep4 A A_S := fun _ hx ↦
  Finset.mem_coe.mp ((ehdStep4_correct hA_S).1 (mem_frameFinset_iff.mp hx))

/-- Output-oriented VRS feasibility at expansion factor `φ` over any finite subset
`S ⊆ (m₁ ⊕ m₂ → ℝ)` holds iff `translatedPoint x₀ (φ • y₀)` lies in `vrs(S)`. -/
theorem phase2_isOutputVrsFeasible_iff_mem_hull {m₁ m₂ : Type*}
    (S : Finset (m₁ ⊕ m₂ → ℝ)) (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam : S → ℝ, IsOutputVrsFeasible (subInputs S) (subOutputs S) x₀ y₀ lam φ) ↔
      translatedPoint x₀ (φ • y₀) ∈ Convex.freeDisposabilityHull ℝ (S : Set (m₁ ⊕ m₂ → ℝ)) := by
  have hfeas : (∃ lam : S → ℝ, IsOutputVrsFeasible (subInputs S) (subOutputs S) x₀ y₀ lam φ) ↔
      ∃ lam : S → ℝ, IsOutputVrsFeasible (subInputs S) (subOutputs S) x₀ (φ • y₀) lam 1 := by
    refine exists_congr fun lam ↦ ?_
    simp only [isOutputVrsFeasible_iff, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [hfeas, ← isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull, range_translated_sub S,
    translatedPoint_def]

private lemma phase2_feasible_iff_of_hull_eq {m₁ m₂ : Type*} {S₁ S₂ : Finset (m₁ ⊕ m₂ → ℝ)}
    (hhull : Convex.freeDisposabilityHull ℝ (S₁ : Set (m₁ ⊕ m₂ → ℝ)) =
      Convex.freeDisposabilityHull ℝ (S₂ : Set (m₁ ⊕ m₂ → ℝ)))
    (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam₁ : S₁ → ℝ, IsOutputVrsFeasible (subInputs S₁) (subOutputs S₁) x₀ y₀ lam₁ φ) ↔
      (∃ lam₂ : S₂ → ℝ, IsOutputVrsFeasible (subInputs S₂) (subOutputs S₂) x₀ y₀ lam₂ φ) := by
  rw [phase2_isOutputVrsFeasible_iff_mem_hull, phase2_isOutputVrsFeasible_iff_mem_hull, hhull]

private lemma phase2_optimal_iff_of_hull_eq {m₁ m₂ : Type*} {S₁ S₂ : Finset (m₁ ⊕ m₂ → ℝ)}
    (hhull : Convex.freeDisposabilityHull ℝ (S₁ : Set (m₁ ⊕ m₂ → ℝ)) =
      Convex.freeDisposabilityHull ℝ (S₂ : Set (m₁ ⊕ m₂ → ℝ)))
    (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam₁ : S₁ → ℝ, IsOutputVrsOptimal (subInputs S₁) (subOutputs S₁) x₀ y₀ lam₁ φ) ↔
      (∃ lam₂ : S₂ → ℝ, IsOutputVrsOptimal (subInputs S₂) (subOutputs S₂) x₀ y₀ lam₂ φ) := by
  refine ⟨fun ⟨lam₁, hopt₁⟩ ↦ ?_, fun ⟨lam₂, hopt₂⟩ ↦ ?_⟩
  · obtain ⟨lam₂, hfeas₂⟩ :=
      (phase2_feasible_iff_of_hull_eq hhull x₀ y₀ φ).mp ⟨lam₁, hopt₁.isFeasible⟩
    refine ⟨lam₂, hfeas₂, fun lam₂' φ' hfeas₂' ↦ ?_⟩
    obtain ⟨lam₁', hfeas₁'⟩ :=
      (phase2_feasible_iff_of_hull_eq hhull x₀ y₀ φ').mpr ⟨lam₂', hfeas₂'⟩
    exact hopt₁.le_of_feasible hfeas₁'
  · obtain ⟨lam₁, hfeas₁⟩ :=
      (phase2_feasible_iff_of_hull_eq hhull x₀ y₀ φ).mpr ⟨lam₂, hopt₂.isFeasible⟩
    refine ⟨lam₁, hfeas₁, fun lam₁' φ' hfeas₁' ↦ ?_⟩
    obtain ⟨lam₂', hfeas₂'⟩ :=
      (phase2_feasible_iff_of_hull_eq hhull x₀ y₀ φ').mp ⟨lam₁', hfeas₁'⟩
    exact hopt₂.le_of_feasible hfeas₂'

/-- **Phase 2 LP Feasibility Equivalence**: for any test unit `(x₀, y₀)` and target expansion `φ`,
the Phase 2 output-VRS LP over EHD's output `ehdStep4 A A_S` is feasible iff it is feasible over
BuildHull's output `frameFinset A`. -/
theorem phase2_ehdStep4_feasible_iff_frameFinset {m₁ m₂ : Type*} [Nonempty (m₁ ⊕ m₂)]
    {A A_S : Finset (m₁ ⊕ m₂ → ℝ)} (hA_S : A_S ⊆ A) (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam₁, IsOutputVrsFeasible (subInputs (ehdStep4 A A_S)) (subOutputs (ehdStep4 A A_S))
        x₀ y₀ lam₁ φ) ↔
      (∃ lam₂, IsOutputVrsFeasible (subInputs (frameFinset A)) (subOutputs (frameFinset A))
        x₀ y₀ lam₂ φ) :=
  phase2_feasible_iff_of_hull_eq (vrs_ehdStep4_eq_vrs_frameFinset hA_S) x₀ y₀ φ

/-- **Phase 2 Optimal Score Equivalence**: for any test unit `(x₀, y₀)` and score `φ`, Phase 2
attains optimal score `φ` over EHD's output `ehdStep4 A A_S` iff it attains `φ` over BuildHull's
output `frameFinset A`. -/
theorem phase2_ehdStep4_optimal_iff_frameFinset {m₁ m₂ : Type*} [Nonempty (m₁ ⊕ m₂)]
    {A A_S : Finset (m₁ ⊕ m₂ → ℝ)} (hA_S : A_S ⊆ A) (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam₁, IsOutputVrsOptimal (subInputs (ehdStep4 A A_S)) (subOutputs (ehdStep4 A A_S))
        x₀ y₀ lam₁ φ) ↔
      (∃ lam₂, IsOutputVrsOptimal (subInputs (frameFinset A)) (subOutputs (frameFinset A))
        x₀ y₀ lam₂ φ) :=
  phase2_optimal_iff_of_hull_eq (vrs_ehdStep4_eq_vrs_frameFinset hA_S) x₀ y₀ φ

private lemma phase2_optimal_A_iff_original {ι m₁ m₂ : Type*} [Fintype ι]
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {A : Finset (m₁ ⊕ m₂ → ℝ)}
    (hA : (A : Set (m₁ ⊕ m₂ → ℝ)) = Set.range fun j ↦ translatedPoint (X j) (Y j))
    (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam₁ : A → ℝ, IsOutputVrsOptimal (subInputs A) (subOutputs A) x₀ y₀ lam₁ φ) ↔
      (∃ lam : ι → ℝ, IsOutputVrsOptimal X Y x₀ y₀ lam φ) := by
  have hfeas_A : ∀ φ',
      (∃ lam₁ : A → ℝ, IsOutputVrsFeasible (subInputs A) (subOutputs A) x₀ y₀ lam₁ φ') ↔
        (∃ lam : ι → ℝ, IsOutputVrsFeasible X Y x₀ y₀ lam φ') := by
    intro φ'
    rw [phase2_isOutputVrsFeasible_iff_mem_hull, hA]
    have h1 : (∃ lam : ι → ℝ, IsOutputVrsFeasible X Y x₀ y₀ lam φ') ↔
        ∃ lam : ι → ℝ, IsOutputVrsFeasible X Y x₀ (φ' • y₀) lam 1 := by
      refine exists_congr fun lam ↦ ?_
      simp only [isOutputVrsFeasible_iff, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [h1, ← isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull]
    simp_rw [translatedPoint_def]
  refine ⟨fun ⟨lam₁, hopt₁⟩ ↦ ?_, fun ⟨lam, hopt⟩ ↦ ?_⟩
  · obtain ⟨lam, hfeas⟩ := (hfeas_A φ).mp ⟨lam₁, hopt₁.isFeasible⟩
    refine ⟨lam, hfeas, fun lam' φ' hfeas' ↦ ?_⟩
    obtain ⟨lam₁', hfeas₁'⟩ := (hfeas_A φ').mpr ⟨lam', hfeas'⟩
    exact hopt₁.le_of_feasible hfeas₁'
  · obtain ⟨lam₁, hfeas₁⟩ := (hfeas_A φ).mpr ⟨lam, hopt.isFeasible⟩
    refine ⟨lam₁, hfeas₁, fun lam₁' φ' hfeas₁' ↦ ?_⟩
    obtain ⟨lam', hfeas'⟩ := (hfeas_A φ').mp ⟨lam₁', hfeas₁'⟩
    exact hopt.le_of_feasible hfeas'

/-- **Full-Dataset Phase 2 Score Correctness**: for DEA data `(X, Y)` with translated finset `A`,
the Phase 2 output-VRS LPs over `ehdStep4 A A_S` and `frameFinset A` both attain the exact same
optimal score `φ` as the full-size output-VRS LP over `(X, Y)`. -/
theorem phase2_ehdStep4_optimal_iff_original {ι m₁ m₂ : Type*} [Fintype ι] [Nonempty (m₁ ⊕ m₂)]
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {A A_S : Finset (m₁ ⊕ m₂ → ℝ)}
    (hA : (A : Set (m₁ ⊕ m₂ → ℝ)) = Set.range fun j ↦ translatedPoint (X j) (Y j))
    (hA_S : A_S ⊆ A) (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    ((∃ lam₁, IsOutputVrsOptimal (subInputs (ehdStep4 A A_S)) (subOutputs (ehdStep4 A A_S))
        x₀ y₀ lam₁ φ) ↔
      (∃ lam, IsOutputVrsOptimal X Y x₀ y₀ lam φ)) ∧
    ((∃ lam₂, IsOutputVrsOptimal (subInputs (frameFinset A)) (subOutputs (frameFinset A))
        x₀ y₀ lam₂ φ) ↔
      (∃ lam, IsOutputVrsOptimal X Y x₀ y₀ lam φ)) := by
  have hopt_A := phase2_optimal_A_iff_original hA x₀ y₀ φ
  have hehd := phase2_optimal_iff_of_hull_eq (ehdStep4_correct hA_S).2.2 x₀ y₀ φ
  have hframe := (phase2_ehdStep4_optimal_iff_frameFinset hA_S x₀ y₀ φ).symm
  exact ⟨hehd.trans hopt_A, hframe.trans (hehd.trans hopt_A)⟩

/-- **Step 3 Score Sufficiency Under Step 4 Obviation**:
whenever `ehdStep3 A A_S = ∅`, the Step 3 reference set `ehdStep2 A_S` already reproduces the exact
full-dataset VRS LP optimal scores over `(X, Y)` (independently of whether non-extreme boundary
DMUs were omitted from `A_S`). -/
theorem step3_lp_optimal_iff_original_of_ehdStep3_eq_empty {ι m₁ m₂ : Type*} [Fintype ι]
    [Nonempty (m₁ ⊕ m₂)] {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {A A_S : Finset (m₁ ⊕ m₂ → ℝ)}
    (hA : (A : Set (m₁ ⊕ m₂ → ℝ)) = Set.range fun j ↦ translatedPoint (X j) (Y j))
    (hA_S : A_S ⊆ A) (h3 : ehdStep3 A A_S = ∅) (x₀ : m₁ → ℝ) (y₀ : m₂ → ℝ) (φ : ℝ) :
    (∃ lam₁, IsOutputVrsOptimal (subInputs (ehdStep2 A_S)) (subOutputs (ehdStep2 A_S))
        x₀ y₀ lam₁ φ) ↔
      (∃ lam, IsOutputVrsOptimal X Y x₀ y₀ lam φ) :=
  (phase2_optimal_iff_of_hull_eq ((ehdStep3_eq_empty_iff_hull_eq hA_S).mp h3) x₀ y₀ φ).trans
    (phase2_optimal_A_iff_original hA x₀ y₀ φ)

/-- **Section 3.3 (line 583)**: Phase 2 LP size after `BuildHull` (`|F|`) is at most Phase 2 LP
size after `EHD` (`|B|`). -/
theorem frameFinset_card_le_ehdStep4_card {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) : (frameFinset A).card ≤ (ehdStep4 A A_S).card :=
  Finset.card_le_card (frameFinset_subset_ehdStep4 hA_S)

/-- **Section 3.3 (line 583)**: Phase 2 LP size after `EHD` strictly exceeds Phase 2 LP size
after `BuildHull` iff `ehdStep4 A A_S` retains at least one non-extreme boundary DMU. -/
theorem frameFinset_card_lt_ehdStep4_card_iff {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) :
    (frameFinset A).card < (ehdStep4 A A_S).card ↔
      ∃ x ∈ ehdStep4 A A_S, x ∉ frameFinset A := by
  have hsub := frameFinset_subset_ehdStep4 hA_S
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hx4, hxF⟩ ↦ ?_⟩
  · exact Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ hlt.ne (congrArg Finset.card heq)⟩)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ hxF (heq ▸ hx4)⟩)

/-- **Section 3.3 (line 585)**: fewer non-boundary DMUs remain to be scored in Phase 2 after
`EHD` than after `BuildHull` (`|A \ B| ≤ |A \ F|`). -/
theorem phase2_rem_card_le {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) :
    A.card - (ehdStep4 A A_S).card ≤ A.card - (frameFinset A).card :=
  Nat.sub_le_sub_left (frameFinset_card_le_ehdStep4_card hA_S) A.card

/-- **Section 3.3 (line 585, strict version)**: whenever `ehdStep4 A A_S` retains a non-extreme
boundary DMU, strictly fewer DMUs remain for Phase 2 after `EHD` than after `BuildHull`. -/
theorem phase2_rem_card_lt_of_exists {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) (hex : ∃ x ∈ ehdStep4 A A_S, x ∉ frameFinset A) :
    A.card - (ehdStep4 A A_S).card < A.card - (frameFinset A).card := by
  have hlt := (frameFinset_card_lt_ehdStep4_card_iff hA_S).mpr hex
  have hle : (ehdStep4 A A_S).card ≤ A.card := Finset.card_le_card (ehdStep4_subset A A_S hA_S)
  omega

end PhaseTwoImpact

/-! ### 3. Phase 1 LP Count, LP Size, and Inner-Product Comparison -/

section PhaseOneComparison

section LPCounts

variable {m : Type*} [Fintype m] [LinearOrder m]

/-- **Table 2, Table 3 & Section 5 (line 804)**: the total number of LPs solved in Steps 2–3 of
`EHD` equals the deterministic total number `T` of LPs solved by `BuildHull` (`n - m̂`). -/
theorem ehd_steps23_count_eq_buildHull_total {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) :
    ehdStep2Count A_S F_hat + ehdStep3Count A A_S = T := by
  rw [ehdStep2Count_add_ehdStep3Count (Finset.card_le_card hF_sub) (Finset.card_le_card hA_S),
    isBuildHullTrace_length_eq (hF_sub.trans hA_S) htrace]

/-- **Section 4.2 (lines 647–649)**: `EHD`'s total Phase 1 LP count equals `BuildHull`'s total LP
count plus the extra Step 4 LPs. -/
theorem ehd_totalLPCount_eq_buildHull_add_step4 {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) :
    ehdTotalLPCount A A_S F_hat = T + ehdStep4Count A A_S F_hat := by
  rw [ehdTotalLPCount_def, ehd_steps23_count_eq_buildHull_total hF_sub hA_S htrace]

/-- `BuildHull` never solves more Phase 1 LPs than `EHD`. -/
theorem buildHull_totalLPCount_le_ehdTotalLPCount {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) :
    T ≤ ehdTotalLPCount A A_S F_hat := by
  rw [ehd_totalLPCount_eq_buildHull_add_step4 hF_sub hA_S htrace]
  exact Nat.le_add_right _ _

/-- When `m` is nonempty, `EHD` solves at least `|F| - m̂` more Phase 1 LPs than `BuildHull`. -/
theorem buildHull_totalLPCount_add_frame_sub_le_ehd [Nonempty m] {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) :
    T + ((frameFinset A).card - F_hat.card) ≤ ehdTotalLPCount A A_S F_hat := by
  rw [ehd_totalLPCount_eq_buildHull_add_step4 hF_sub hA_S htrace]
  exact Nat.add_le_add_left (frame_card_sub_le_ehdStep4Count hA_S) T

/-- Whenever the preprocessor finds strictly fewer than all frame elements (`m̂ < |F|`),
`BuildHull` solves strictly fewer Phase 1 LPs than `EHD`. -/
theorem buildHull_totalLPCount_lt_ehd_of_strict_frame [Nonempty m] {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T)
    (hlt : F_hat.card < (frameFinset A).card) :
    T < ehdTotalLPCount A A_S F_hat := by
  have hle := buildHull_totalLPCount_add_frame_sub_le_ehd hF_sub hA_S htrace
  omega

/-- Whenever `F_hat.card < ehdStep4Size A A_S` (e.g., whenever Step 4 retains any non-frame
candidate), `BuildHull` solves strictly fewer Phase 1 LPs than `EHD`. -/
theorem buildHull_totalLPCount_lt_ehd_of_step4_gt {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T)
    (hlt : F_hat.card < ehdStep4Size A A_S) :
    T < ehdTotalLPCount A A_S F_hat := by
  rw [ehd_totalLPCount_eq_buildHull_add_step4 hF_sub hA_S htrace, ehdStep4Count_def]
  omega

/-- **Section 3.2 Observation 7 (line 566)**: at iteration `t ≤ T` of `BuildHull`, the number of
inner products required if hyperplane translation occurs is `(tr t).barA.card = n - m̂ - t`. -/
theorem buildHull_innerProduct_count_step {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m}
    {T : ℕ} (hF_sub : F_hat ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T)
    {t : ℕ} (ht : t ≤ T) :
    (tr t).barA.card = A.card - F_hat.card - t := by
  have h := isBuildHullTrace_card_barA hF_sub htrace t ht
  omega

end LPCounts

section SizesAndPreprocessing

variable {m : Type*} [Fintype m] [LinearOrder m] [WellFoundedLT m]

/-- **Section 4.2 & Table 3 (line 617)**: initializing `BuildHull` with `dimSortFrame A` reduces
the deterministic LP count from the singleton baseline `n - 1` to `n - m̂`. -/
theorem buildHull_dimSort_totalLPCount_reduction [Nonempty m] {A : Finset (m → ℝ)}
    (hA : A.Nonempty) {x₀ : m → ℝ} (hx₀ : x₀ ∈ A)
    {tr₁ tr₂ : ℕ → BuildHullState m} {T₁ T₂ : ℕ}
    (htr₁ : IsBuildHullTrace A {x₀} tr₁ T₁)
    (htr₂ : IsBuildHullTrace A (dimSortFrame A) tr₂ T₂) :
    T₂ + (dimSortFrame A).card = T₁ + 1 ∧ T₂ ≤ T₁ ∧
      (1 < (dimSortFrame A).card → T₂ < T₁) := by
  have hlen1 : T₁ = A.card - 1 :=
    isBuildHullTrace_length_eq_of_card_eq_one (Finset.singleton_subset_iff.mpr hx₀)
      (Finset.card_singleton _) htr₁
  have hlen2 : T₂ = A.card - (dimSortFrame A).card :=
    isBuildHullTrace_length_eq (dimSortFrame_subset A) htr₂
  have h1 : 1 ≤ (dimSortFrame A).card := one_le_card_dimSortFrame hA inferInstance
  have hle : (dimSortFrame A).card ≤ A.card := Finset.card_le_card (dimSortFrame_subset A)
  have h1A : 1 ≤ A.card := hA.card_pos
  exact ⟨by omega, by omega, fun hgt ↦ by omega⟩

/-- **Section 3.2 (line 574) & Section 5 (lines 805–809)**: every LP solved by `BuildHull` has
size at most `|F|`, which is bounded above by the Step 4 LP size `|B^S ∪ ext_B^S|` of `EHD`. -/
theorem buildHull_lp_size_le_ehdStep4Size [Nonempty m] {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A) (hA_S : A_S ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) :
    ∀ t ≤ T, (tr t).barF.card ≤ (frameFinset A).card ∧
      (frameFinset A).card ≤ ehdStep4Size A A_S := fun t ht ↦
  ⟨(isBuildHullTrace_lp_size_bounds hF_sub hF_ext htrace t ht).2, frame_card_le_ehdStep4Size hA_S⟩

/-- Sum of structural LP sizes across all `T` iterations of `BuildHull` is at most `T * |F|`. -/
theorem buildHull_lp_size_sum_le {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) :
    ∑ t ∈ Finset.range T, (tr t).barF.card ≤ T * (frameFinset A).card := by
  calc
    ∑ t ∈ Finset.range T, (tr t).barF.card
      ≤ ∑ _ ∈ Finset.range T, (frameFinset A).card :=
        Finset.sum_le_sum fun t ht ↦
          (isBuildHullTrace_lp_size_bounds hF_sub hF_ext htrace t
            (Finset.mem_range.mp ht).le).2
    _ = T * (frameFinset A).card := by simp

/-- Total number of inner products performed across all `|F| - m̂` translation iterations of
`BuildHull` is at most `(|F| - m̂) * (n - m̂)`. -/
theorem buildHull_innerProduct_sum_le [DecidableEq (m → ℝ)] {A F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ} (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) :
    ∑ t ∈ (Finset.range T).filter (fun k ↦ (tr k).barF ≠ (tr (k + 1)).barF), (tr t).barA.card ≤
      ((frameFinset A).card - F_hat.card) * (A.card - F_hat.card) := by
  let S := (Finset.range T).filter (fun k ↦ (tr k).barF ≠ (tr (k + 1)).barF)
  calc
    ∑ t ∈ S, (tr t).barA.card
      ≤ ∑ _ ∈ S, (A.card - F_hat.card) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        rw [buildHull_innerProduct_count_step hF_sub htrace ht_lt.le]
        exact Nat.sub_le _ _
    _ = S.card * (A.card - F_hat.card) := by simp
    _ = ((frameFinset A).card - F_hat.card) * (A.card - F_hat.card) := by
        rw [isBuildHullTrace_translation_count hF_sub hF_ext htrace]

end SizesAndPreprocessing

/-- **Section 5 (lines 805–809)**: whenever `p = ehdStep2Size A_S ≤ |F|`, the Step 4 LP size
of `EHD` exceeds the Step 2/3 LP size `p` by at least `|F| - p`. -/
theorem ehd_highDensity_step4_vs_step2_gap {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) :
    (frameFinset A).card - ehdStep2Size A_S ≤ ehdStep4Size A A_S - ehdStep2Size A_S :=
  Nat.sub_le_sub_right (frame_card_le_ehdStep4Size hA_S) (ehdStep2Size A_S)

end PhaseOneComparison

/-! ### 4. Benchmark Witnesses and Standing-Assumption Bullet 5 Counterexample -/

section Witnesses

private lemma fin1Lex_cases {P : Fin 1 ⊕ₗ Fin 1 → Prop}
    (h0 : P (toLex (Sum.inl 0))) (h1 : P (toLex (Sum.inr 0))) (k : Fin 1 ⊕ₗ Fin 1) : P k := by
  cases k using Lex.rec with | _ s =>
    rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0
    · exact h0
    · exact h1

private lemma halfspace_le_hull {S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ)} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ y ∈ S, a * y (toLex (.inl 0)) + b * y (toLex (.inr 0)) ≤ c)
    {z : Fin 1 ⊕ₗ Fin 1 → ℝ} (hz : z ∈ Convex.freeDisposabilityHull ℝ (S : Set _)) :
    a * z (toLex (.inl 0)) + b * z (toLex (.inr 0)) ≤ c := by
  obtain ⟨y, hy, hzy⟩ := Convex.mem_freeDisposabilityHull_iff.mp hz
  let f : (Fin 1 ⊕ₗ Fin 1 → ℝ) →ₗ[ℝ] ℝ :=
    a • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ₗ Fin 1 ↦ ℝ) (toLex (.inl 0)) +
      b • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ₗ Fin 1 ↦ ℝ) (toLex (.inr 0))
  have hy_le : a * y (toLex (.inl 0)) + b * y (toLex (.inr 0)) ≤ c := by
    simpa [f] using convexHull_min (fun u hu ↦ hS u hu) ((convex_Iic c).linear_preimage f) hy
  nlinarith [hzy (toLex (.inl 0)), hzy (toLex (.inr 0))]

private lemma mem_frontier_of_halfspace {S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ)} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hS : ∀ y ∈ S, a * y (toLex (.inl 0)) + b * y (toLex (.inr 0)) ≤ c)
    {x : Fin 1 ⊕ₗ Fin 1 → ℝ} (hxS : x ∈ S)
    (hxeq : a * x (toLex (.inl 0)) + b * x (toLex (.inr 0)) = c) :
    x ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set _)) := by
  refine ⟨subset_closure (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hxS)),
    fun hint ↦ ?_⟩
  let e : Fin 1 ⊕ₗ Fin 1 → ℝ := fun _ ↦ 1
  have hlim : Filter.Tendsto (fun t : ℝ ↦ x + t • e) (nhds 0) (nhds x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.continuousAt.tendsto (x := (0 : ℝ))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (mem_interior_iff_mem_nhds.mp hint))
  have hle := halfspace_le_hull ha hb hS (hδ (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; exact half_lt_self hδ_pos))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one] at hle
  nlinarith [half_pos hδ_pos]

private lemma notMem_hull_of_halfspace {S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ)} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ y ∈ S, a * y (toLex (.inl 0)) + b * y (toLex (.inr 0)) ≤ c)
    {x : Fin 1 ⊕ₗ Fin 1 → ℝ} (hxgt : c < a * x (toLex (.inl 0)) + b * x (toLex (.inr 0))) :
    x ∉ Convex.freeDisposabilityHull ℝ (S : Set _) :=
  fun hx ↦ (halfspace_le_hull ha hb hS hx).not_gt hxgt

private lemma bpLex_inl (i : Fin 5) :
    benchmarkPointLex i (toLex (.inl 0)) =
      match i with | 0 => -1 | 1 => -2 | 2 => -3 | 3 => -(3 / 2 : ℝ) | 4 => -2 := by
  fin_cases i <;> rfl

private lemma bpLex_inr (i : Fin 5) :
    benchmarkPointLex i (toLex (.inr 0)) =
      match i with | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 2 := by
  fin_cases i <;> rfl

private lemma bpLex_inj : Function.Injective benchmarkPointLex := by
  intro i j hij
  have hi := congrFun hij (toLex (.inl 0))
  have hi' := congrFun hij (toLex (.inr 0))
  have h1 := bpLex_inl i; have h2 := bpLex_inl j
  have h3 := bpLex_inr i; have h4 := bpLex_inr j
  fin_cases i <;> fin_cases j <;> simp only at h1 h2 h3 h4 <;> first | rfl | (exfalso; linarith)

private lemma mem_bfl_iff {x : Fin 1 ⊕ₗ Fin 1 → ℝ} :
    x ∈ benchmarkFinsetLex ↔ ∃ i : Fin 5, benchmarkPointLex i = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i, rfl⟩

/-- **Benchmark Evaluation of Density, Phase 2 Impact, and Phase 1 Comparison**:
on `benchmarkFinsetLex`, `efficientFinset` is `{a⁰, a¹, a³}` (`density = 3 / 5`,
`frameDensity = 2 / 5`); with `A_S = {a⁰, a², a⁴}` and `F_hat = {a⁰}`, `BuildHull` solves fewer
Phase 1 LPs (`4 < 8`) and smaller Phase 2 LPs (`2 < 4`), while `EHD` leaves fewer Phase 2 DMUs
(`1 < 3`). -/
theorem benchmark_density_and_phase2 :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A := benchmarkFinsetLex
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
      {benchmarkPointLex 0, benchmarkPointLex 2, benchmarkPointLex 4}
    let F_hat : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 0}
    efficientFinset A = {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 3} ∧
      density A = (3 / 5 : ℝ) ∧ frameDensity A = (2 / 5 : ℝ) ∧
      (frameFinset A).card < (ehdStep4 A A_S).card ∧
      A.card - (ehdStep4 A A_S).card < A.card - (frameFinset A).card ∧
      ∀ prescore : (Fin 1 ⊕ₗ Fin 1 → ℝ) → ℝ,
        ∃ T, IsBuildHullTrace A F_hat (buildHullPrescoreTrace A F_hat prescore) T ∧
          T < ehdTotalLPCount A A_S F_hat := by
  intro decEq A A_S F_hat
  have hmem (i : Fin 5) : benchmarkPointLex i ∈ A := mem_bfl_iff.mpr ⟨i, rfl⟩
  have hpareto3 : IsParetoEfficientIn
      (Convex.freeDisposabilityHull ℝ (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) (benchmarkPointLex 3) := by
    refine ⟨Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr (hmem 3)), ?_⟩
    intro z hz hle
    have h2z : 2 * z (toLex (.inl 0)) + 1 * z (toLex (.inr 0)) ≤ -1 := by
      refine halfspace_le_hull (a := 2) (b := 1) (c := -1) (by norm_num) (by norm_num)
        (fun y hy ↦ ?_) hz
      obtain ⟨j, rfl⟩ := mem_bfl_iff.mp hy
      have h1 := bpLex_inl j; have h2 := bpLex_inr j
      fin_cases j <;> simp only at h1 h2 <;> linarith
    have hzinl : -(3 / 2 : ℝ) ≤ z (toLex (.inl 0)) := hle (toLex (.inl 0))
    have hzinr : (2 : ℝ) ≤ z (toLex (.inr 0)) := hle (toLex (.inr 0))
    ext k
    exact fin1Lex_cases (P := fun t ↦ z t = benchmarkPointLex 3 t)
      (by have := bpLex_inl 3; norm_num at this; linarith)
      (by have := bpLex_inr 3; norm_num at this; linarith) k
  have hnotpar2 : ¬ IsParetoEfficientIn
      (Convex.freeDisposabilityHull ℝ (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) (benchmarkPointLex 2) := by
    intro hpar
    have hle : benchmarkPointLex 2 ≤ benchmarkPointLex 1 := fin1Lex_cases
      (by norm_num [bpLex_inl 2, bpLex_inl 1])
      (by norm_num [bpLex_inr 2, bpLex_inr 1])
    have heq := hpar.eq_of_le
      (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr (hmem 1))) hle
    exact bpLex_inj.ne (by decide : (1 : Fin 5) ≠ 2) heq
  have hnotpar4 : ¬ IsParetoEfficientIn
      (Convex.freeDisposabilityHull ℝ (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) (benchmarkPointLex 4) := by
    intro hpar
    have hle : benchmarkPointLex 4 ≤ benchmarkPointLex 1 := fin1Lex_cases
      (by norm_num [bpLex_inl 4, bpLex_inl 1])
      (by norm_num [bpLex_inr 4, bpLex_inr 1])
    have heq := hpar.eq_of_le
      (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr (hmem 1))) hle
    exact bpLex_inj.ne (by decide : (1 : Fin 5) ≠ 4) heq
  have heff :
      efficientFinset A = {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 3} := by
    ext x
    simp only [mem_efficientFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, hxPar⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := mem_bfl_iff.mp hxA
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact absurd hxPar hnotpar2 | exact absurd hxPar hnotpar4
    · rcases h with rfl | rfl | rfl
      · exact mem_efficientFinset_iff.mp (frameFinset_subset_efficientFinset A
          (by rw [frameFinset_benchmark.2.1]; simp))
      · exact mem_efficientFinset_iff.mp (frameFinset_subset_efficientFinset A
          (by rw [frameFinset_benchmark.2.1]; simp))
      · exact ⟨hmem 3, hpareto3⟩
  have hcard3 : (efficientFinset A).card = 3 := by
    rw [heff, Finset.card_insert_of_notMem (by simp [bpLex_inj.eq_iff]),
      Finset.card_pair (bpLex_inj.ne (by decide))]
  have hdens : density A = 3 / 5 := by
    rw [density_def, hcard3, frameFinset_benchmark.1]; norm_num
  have hfdens : frameDensity A = 2 / 5 := by
    rw [frameDensity_def, frameFinset_benchmark.2.2, frameFinset_benchmark.1]; norm_num
  have hwit := ehd_benchmark_witness_024
  have hAS_sub : A_S ⊆ A := fun x hx ↦ by
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hmem _
  have hlt_phase2 : (frameFinset A).card < (ehdStep4 A A_S).card := by
    have h4 : ehdStep4 A A_S =
        {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 2, benchmarkPointLex 3} :=
      hwit.2.2.1
    have hne : benchmarkPointLex 2 ∉ frameFinset A := by
      rw [frameFinset_benchmark.2.1]; simp [bpLex_inj.eq_iff]
    exact (frameFinset_card_lt_ehdStep4_card_iff hAS_sub).mpr
      ⟨benchmarkPointLex 2, h4 ▸ by simp, hne⟩
  have hlt_rem : A.card - (ehdStep4 A A_S).card < A.card - (frameFinset A).card := by
    have h4 : ehdStep4 A A_S =
        {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 2, benchmarkPointLex 3} :=
      hwit.2.2.1
    have hne : benchmarkPointLex 2 ∉ frameFinset A := by
      rw [frameFinset_benchmark.2.1]; simp [bpLex_inj.eq_iff]
    exact phase2_rem_card_lt_of_exists hAS_sub ⟨benchmarkPointLex 2, h4 ▸ by simp, hne⟩
  refine ⟨heff, hdens, hfdens, hlt_phase2, hlt_rem, fun prescore ↦ ?_⟩
  obtain ⟨htr, -, -⟩ := buildHull_benchmark_singleton prescore
  exact ⟨4, htr, by rw [hwit.2.2.2.2.2.2.2.2.2.1]; norm_num⟩

/-- **No-Weak-Efficiency Collapse Witness (`B = F`)**: on the 3-DMU positive dataset
`{a⁰, a¹, a⁴}`, every boundary point is extreme, so `efficientFinset = frameFinset`,
`frameDensity = density = 2 / 3`, and `ehdStep4` returns `frameFinset`. -/
theorem noWeakEfficiency_collapse_witness :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
      {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 4}
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 0, benchmarkPointLex 4}
    efficientFinset A = frameFinset A ∧
      frameDensity A = density A ∧ density A = (2 / 3 : ℝ) ∧
      ehdStep4 A A_S = frameFinset A := by
  intro decEq A A_S
  have hsubA : A ⊆ benchmarkFinsetLex := fun _ hx ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_bfl_iff.mpr ⟨_, rfl⟩
  have hAS_sub : A_S ⊆ A := fun _ hx ↦ by
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [A]
  have h4_int : benchmarkPointLex 4 ∈ interior (Convex.freeDisposabilityHull ℝ (A : Set _)) := by
    let U : Set (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
      {z | z (toLex (.inl 0)) < -(7 / 4 : ℝ) ∧ z (toLex (.inr 0)) < (5 / 2 : ℝ)}
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_apply (toLex (Sum.inl (0 : Fin 1)))) continuous_const).inter
        (isOpen_lt (continuous_apply (toLex (Sum.inr (0 : Fin 1)))) continuous_const)
    have hU_sub : U ⊆ Convex.freeDisposabilityHull ℝ (A : Set _) := by
      rintro z ⟨hz0, hz1⟩
      let mid := (1 / 4 : ℝ) • benchmarkPointLex 0 + (3 / 4 : ℝ) • benchmarkPointLex 1
      refine ⟨mid, (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [A]))
        (subset_convexHull ℝ _ (by simp [A])) (by norm_num) (by norm_num) (by norm_num),
        fin1Lex_cases ?_ ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid, bpLex_inl 0, bpLex_inl 1]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid, bpLex_inr 0, bpLex_inr 1]
        linarith
    exact interior_maximal hU_sub hU_open ⟨by norm_num [bpLex_inl 4], by norm_num [bpLex_inr 4]⟩
  have h0_ext :
      benchmarkPointLex 0 ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set _)) :=
    Convex.extremePoints_freeDisposabilityHull_subset_of_subset (Finset.coe_subset.mpr hsubA)
      (Finset.mem_coe.mpr (by simp [A]))
      (mem_frameFinset_iff.mp (by rw [frameFinset_benchmark.2.1]; simp))
  have h1_ext :
      benchmarkPointLex 1 ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set _)) :=
    Convex.extremePoints_freeDisposabilityHull_subset_of_subset (Finset.coe_subset.mpr hsubA)
      (Finset.mem_coe.mpr (by simp [A]))
      (mem_frameFinset_iff.mp (by rw [frameFinset_benchmark.2.1]; simp))
  have hfront : (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) ∩
      frontier (Convex.freeDisposabilityHull ℝ (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) := by
    rintro x ⟨hxA, hxF⟩
    simp only [Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl
    · exact h0_ext
    · exact h1_ext
    · exact absurd h4_int hxF.2
  have hframe : frameFinset A = {benchmarkPointLex 0, benchmarkPointLex 1} := by
    ext x
    simp only [mem_frameFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ h0_ext) (fun e ↦ e ▸ h1_ext)⟩
    have hxA := frameFinset_subset A (mem_frameFinset_iff.mpr hx)
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h4_int
        (Convex.extremePoints_freeDisposabilityHull_subset_frontier A.finite_toSet hx).2
  have hcardA : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [bpLex_inj.eq_iff]),
      Finset.card_pair (bpLex_inj.ne (by decide))]
  have hcardF : (frameFinset A).card = 2 := by
    rw [hframe, Finset.card_pair (bpLex_inj.ne (by decide))]
  refine ⟨efficientFinset_eq_frameFinset_of_frontier_subset_extremePoints hfront,
    frameDensity_eq_density_of_frontier_subset_extremePoints hfront, ?_,
    ehdStep4_eq_frameFinset_of_frontier_subset_extremePoints hAS_sub hfront⟩
  rw [← frameDensity_eq_density_of_frontier_subset_extremePoints hfront, frameDensity_def, hcardF,
    hcardA]
  norm_num

/-- Explicit verification for `\label{item:Obviate4thStepOfKZCT}`: in
`ehd_benchmark_obviate_step4`, the initializing set `A_S = {a⁰, a¹}` omits genuine boundary points
`a², a³ ∈ frontier (vrs A)`, yet `ehdStep3 A A_S = ∅`, `ehdStep4 A A_S = ehdStep2 A_S`, and
`vrs (ehdStep2 A_S) = vrs A`. -/
theorem ehd_benchmark_obviate_step4_boundary_missing :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A := benchmarkFinsetLex
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 0, benchmarkPointLex 1}
    A_S = dimSortFrame A ∧ A_S ⊆ A ∧
      benchmarkPointLex 2 ∈ frontier (Convex.freeDisposabilityHull ℝ (A : Set _)) ∧
      benchmarkPointLex 2 ∉ A_S ∧
      benchmarkPointLex 3 ∈ frontier (Convex.freeDisposabilityHull ℝ (A : Set _)) ∧
      benchmarkPointLex 3 ∉ A_S ∧
      ehdStep3 A A_S = ∅ ∧ ehdStep4 A A_S = ehdStep2 A_S ∧
      Convex.freeDisposabilityHull ℝ (ehdStep2 A_S : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) =
        Convex.freeDisposabilityHull ℝ (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) := by
  intro decEq A A_S
  have hds := dimSortFrame_benchmark
  have hsub : A_S ⊆ A := fun _ hx ↦ by
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_bfl_iff.mpr ⟨_, rfl⟩
  have hfront2 : benchmarkPointLex 2 ∈ frontier (Convex.freeDisposabilityHull ℝ (A : Set _)) := by
    refine mem_frontier_of_halfspace (a := 0) (b := 1) (c := 3) (by norm_num) (by norm_num)
      (by norm_num) (fun y hy ↦ ?_) (mem_bfl_iff.mpr ⟨2, rfl⟩) (by norm_num [bpLex_inr 2])
    obtain ⟨j, rfl⟩ := mem_bfl_iff.mp hy
    have hv := bpLex_inr j
    fin_cases j <;> simp only at hv <;> linarith
  have hfront3 : benchmarkPointLex 3 ∈ frontier (Convex.freeDisposabilityHull ℝ (A : Set _)) := by
    refine mem_frontier_of_halfspace (a := 2) (b := 1) (c := -1) (by norm_num) (by norm_num)
      (by norm_num) (fun y hy ↦ ?_) (mem_bfl_iff.mpr ⟨3, rfl⟩)
      (by norm_num [bpLex_inl 3, bpLex_inr 3])
    obtain ⟨j, rfl⟩ := mem_bfl_iff.mp hy
    have hv1 := bpLex_inl j; have hv2 := bpLex_inr j
    fin_cases j <;> simp only at hv1 hv2 <;> linarith
  have hobv := ehd_benchmark_obviate_step4
  refine ⟨by dsimp only [A, A_S]; rw [hds.2.2.1]; ext x; simp, hsub, hfront2,
    by simp [A_S, bpLex_inj.eq_iff], hfront3, by simp [A_S, bpLex_inj.eq_iff],
    hobv.1, hobv.2, (ehdStep3_eq_empty_iff_hull_eq hsub).mp hobv.1⟩

/-- Positive single-input data `X : Fin 5 → (Fin 1 → ℝ)` for the standing-assumption Bullet 5
counterexample: `X₀ = 1`, `X₁ = 4`, `X₂ = 5`, `X₃ = 2`, `X₄ = 3`. -/
def bullet5Inputs : Fin 5 → (Fin 1 → ℝ)
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 4
  | 2 => fun _ ↦ 5
  | 3 => fun _ ↦ 2
  | 4 => fun _ ↦ 3

/-- Positive single-output data `Y : Fin 5 → (Fin 1 → ℝ)` for the standing-assumption Bullet 5
counterexample: `Y₀ = 1`, `Y₁ = 4`, `Y₂ = 4`, `Y₃ = 3`, `Y₄ = 2`. -/
def bullet5Outputs : Fin 5 → (Fin 1 → ℝ)
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 4
  | 2 => fun _ ↦ 4
  | 3 => fun _ ↦ 3
  | 4 => fun _ ↦ 2

/-- Translated 2-dimensional DEA points `(-Xᵢ, Yᵢ)` for the Bullet 5 counterexample. -/
def bullet5Point (i : Fin 5) : Fin 1 ⊕ Fin 1 → ℝ :=
  translatedPoint (bullet5Inputs i) (bullet5Outputs i)

/-- Ordered-coordinate DEA points over `Fin 1 ⊕ₗ Fin 1` for the Bullet 5 counterexample. -/
def bullet5PointLex (i : Fin 5) : Fin 1 ⊕ₗ Fin 1 → ℝ :=
  fun k ↦ bullet5Point i (ofLex k)

/-- Finite 5-DMU dataset `{-1,1}, {-4,4}, {-5,4}, {-2,3}, {-3,2}` for the Bullet 5 counterexample.
-/
noncomputable def bullet5FinsetLex : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
  let _ := Classical.decEq ℝ
  Finset.univ.image bullet5PointLex

/-- All inputs of `bullet5Inputs` are strictly positive. -/
theorem bullet5Inputs_pos (i : Fin 5) (k : Fin 1) : 0 < bullet5Inputs i k := by
  fin_cases i <;> norm_num [bullet5Inputs]

/-- All outputs of `bullet5Outputs` are strictly positive. -/
theorem bullet5Outputs_pos (i : Fin 5) (r : Fin 1) : 0 < bullet5Outputs i r := by
  fin_cases i <;> norm_num [bullet5Outputs]

private lemma b5Lex_inl (i : Fin 5) :
    bullet5PointLex i (toLex (.inl 0)) =
      match i with | 0 => -1 | 1 => -4 | 2 => -5 | 3 => -2 | 4 => -3 := by
  fin_cases i <;> rfl

private lemma b5Lex_inr (i : Fin 5) :
    bullet5PointLex i (toLex (.inr 0)) =
      match i with | 0 => 1 | 1 => 4 | 2 => 4 | 3 => 3 | 4 => 2 := by
  fin_cases i <;> rfl

private lemma b5Lex_inj : Function.Injective bullet5PointLex := by
  intro i j hij
  have hi := congrFun hij (toLex (.inl 0))
  have hvi := b5Lex_inl i
  have hvj := b5Lex_inl j
  fin_cases i <;> fin_cases j <;> simp only at hvi hvj <;> first | rfl | (exfalso; linarith)

private lemma mem_b5_iff {x : Fin 1 ⊕ₗ Fin 1 → ℝ} :
    x ∈ bullet5FinsetLex ↔ ∃ i : Fin 5, bullet5PointLex i = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i, rfl⟩

private lemma b5_mem (i : Fin 5) : bullet5PointLex i ∈ bullet5FinsetLex := mem_b5_iff.mpr ⟨i, rfl⟩

private lemma b5_halfspace_full {a b c : ℝ}
    (hS : ∀ i : Fin 5, a * bullet5PointLex i (toLex (.inl 0)) +
      b * bullet5PointLex i (toLex (.inr 0)) ≤ c) :
    ∀ y ∈ bullet5FinsetLex, a * y (toLex (.inl 0)) + b * y (toLex (.inr 0)) ≤ c := by
  intro y hy
  obtain ⟨i, rfl⟩ := mem_b5_iff.mp hy
  exact hS i

private lemma b5_four_interior_01 :
    bullet5PointLex 4 ∈ interior (Convex.freeDisposabilityHull ℝ
      ({bullet5PointLex 0, bullet5PointLex 1} : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) := by
  let U : Set (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
    {z | z (toLex (.inl 0)) < -(5 / 2 : ℝ) ∧ z (toLex (.inr 0)) < (5 / 2 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_apply (toLex (Sum.inl (0 : Fin 1)))) continuous_const).inter
      (isOpen_lt (continuous_apply (toLex (Sum.inr (0 : Fin 1)))) continuous_const)
  have hU_sub :
      U ⊆ Convex.freeDisposabilityHull ℝ ({bullet5PointLex 0, bullet5PointLex 1} : Set _) := by
    rintro z ⟨hz0, hz1⟩
    let mid := (1 / 2 : ℝ) • bullet5PointLex 0 + (1 / 2 : ℝ) • bullet5PointLex 1
    refine ⟨mid, (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num),
      fin1Lex_cases ?_ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid, b5Lex_inl 0, b5Lex_inl 1]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid, b5Lex_inr 0, b5Lex_inr 1]
      linarith
  exact interior_maximal hU_sub hU_open ⟨by norm_num [b5Lex_inl 4], by norm_num [b5Lex_inr 4]⟩

/-- **Standing-Assumption Counterexample to Observation 10 Bullet 5**: on the strictly positive
5-DMU dataset `bullet5FinsetLex` with `A_S = {b⁰, b¹, b⁴}` and `F_hat = dimSortFrame A = {b⁰, b¹}`
(`F_hat ⊆ A_S ⊆ A`, `m̂ = m = 2`, `ehdStep3 A A_S = {b³} ≠ ∅`), the interior productivity of
`vrs(A_S)` is `1`, whereas `n - ehdStep4Size = 2` (due to `b² ∈ frontier (vrs A_S) ∩ (A \ A_S)`)
and `n - ehdStep4Count = 4` (differing by `F_hat.card = 2`). -/
theorem bullet5_dimSortFrame_counterexample :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A := bullet5FinsetLex
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
      {bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 4}
    let F_hat := dimSortFrame A
    F_hat = {bullet5PointLex 0, bullet5PointLex 1} ∧
      F_hat ⊆ A_S ∧ A_S ⊆ A ∧
      ehdStep2 A_S = {bullet5PointLex 0, bullet5PointLex 1} ∧
      ehdStep3 A A_S = {bullet5PointLex 3} ∧
      ehdStep4 A A_S = {bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} ∧
      ehdStep4Size A A_S = 3 ∧
      ehdStep4Count A A_S F_hat = 1 ∧
      (@Finset.filter _ (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)))
        (Classical.decPred _) A).card = 1 ∧
      A.card - ehdStep4Size A A_S = 2 ∧
      A.card - ehdStep4Count A A_S F_hat = 4 := by
  intro decEq A A_S F_hat
  have hA_ne : A.Nonempty := ⟨bullet5PointLex 0, b5_mem 0⟩
  have hcardA : A.card = 5 := by
    have hEq : A = Finset.univ.image bullet5PointLex := by ext x; simp [A, mem_b5_iff]
    rw [hEq, Finset.card_image_of_injective _ b5Lex_inj, Finset.card_fin]
  have hd0 : dimSortPoint A hA_ne (toLex (.inl 0)) = bullet5PointLex 0 := by
    refine dimSortPoint_eq_of_max_of_lex hA_ne (b5_mem 0) ?_ ?_
    · rintro y hy; obtain ⟨i, rfl⟩ := mem_b5_iff.mp hy
      have hv := b5Lex_inl i
      fin_cases i <;> simp only at hv <;> linarith [b5Lex_inl 0]
    · rintro y hy hy_eq; obtain ⟨i, rfl⟩ := mem_b5_iff.mp hy
      have hv := b5Lex_inl i; have hv0 := b5Lex_inl 0
      fin_cases i
      · exact le_rfl
      all_goals (exfalso; linarith)
  have hd1 : dimSortPoint A hA_ne (toLex (.inr 0)) = bullet5PointLex 1 := by
    refine dimSortPoint_eq_of_max_of_lex hA_ne (b5_mem 1) ?_ ?_
    · rintro y hy; obtain ⟨i, rfl⟩ := mem_b5_iff.mp hy
      have hv := b5Lex_inr i
      fin_cases i <;> simp only at hv <;> linarith [b5Lex_inr 1]
    · rintro y hy hy_eq; obtain ⟨i, rfl⟩ := mem_b5_iff.mp hy
      have hv1 := b5Lex_inr 1; have hvi2 := b5Lex_inr i
      fin_cases i
      · exfalso; linarith
      · exact le_rfl
      · refine le_of_lt ⟨toLex (.inl 0), fun j hj ↦ ?_,
          by norm_num [b5Lex_inl 2, b5Lex_inl 1]⟩
        cases j using Lex.rec with | _ s =>
          rcases s with k | r
          · obtain rfl : k = 0 := Subsingleton.elim k 0
            exact absurd (Sum.Lex.inl_lt_inl_iff.mp hj) (lt_irrefl _)
          · exact absurd hj Sum.Lex.not_inr_lt_inl
      · exfalso; linarith
      · exfalso; linarith
  have hF_eq : F_hat = {bullet5PointLex 0, bullet5PointLex 1} := by
    ext x
    simp only [F_hat, mem_dimSortFrame_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hA', k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hk' : dimSortPoint A hA_ne k = x := hk
      exact fin1Lex_cases (P := fun t ↦ dimSortPoint A hA_ne t = x → _)
        (fun e ↦ Or.inl (e.symm.trans hd0)) (fun e ↦ Or.inr (e.symm.trans hd1)) k hk'
    · rcases h with rfl | rfl
      · exact ⟨hA_ne, toLex (.inl 0), hd0⟩
      · exact ⟨hA_ne, toLex (.inr 0), hd1⟩
  have hF_sub : F_hat ⊆ A_S := by
    rw [hF_eq]
    intro x hx
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hAS_sub : A_S ⊆ A := fun x hx ↦ by
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact b5_mem _
  have hAS_bnd1 :
      ∀ y ∈ A_S, (1 : ℝ) * y (toLex (.inl 0)) + (0 : ℝ) * y (toLex (.inr 0)) ≤ -1 := by
    intro y hy; simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;>
      simp only [b5Lex_inl 0, b5Lex_inl 1, b5Lex_inl 4] <;> norm_num
  have hAS_bnd2 :
      ∀ y ∈ A_S, (0 : ℝ) * y (toLex (.inl 0)) + (1 : ℝ) * y (toLex (.inr 0)) ≤ 4 := by
    intro y hy; simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;>
      simp only [b5Lex_inr 0, b5Lex_inr 1, b5Lex_inr 4] <;> norm_num
  have h4_int_AS :
      bullet5PointLex 4 ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)) :=
    interior_freeDisposabilityHull_mono (by
      rintro z (rfl | rfl) <;> exact Finset.mem_coe.mpr (by simp [A_S])) b5_four_interior_01
  have hstep2 : ehdStep2 A_S = {bullet5PointLex 0, bullet5PointLex 1} := by
    ext x; simp only [mem_ehdStep2_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hxF⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h4_int_AS hxF.2
    · rcases h with rfl | rfl
      · exact ⟨by simp [A_S], mem_frontier_of_halfspace (a := 1) (b := 0) (c := -1)
          (by norm_num) (by norm_num) (by norm_num) hAS_bnd1 (by simp [A_S])
          (by norm_num [b5Lex_inl 0])⟩
      · exact ⟨by simp [A_S], mem_frontier_of_halfspace (a := 0) (b := 1) (c := 4)
          (by norm_num) (by norm_num) (by norm_num) hAS_bnd2 (by simp [A_S])
          (by norm_num [b5Lex_inr 1])⟩
  have h01_sum : ∀ y ∈ ({bullet5PointLex 0, bullet5PointLex 1} : Finset _),
      (1 : ℝ) * y (toLex (.inl 0)) + (1 : ℝ) * y (toLex (.inr 0)) ≤ 0 := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;>
      norm_num [b5Lex_inl 0, b5Lex_inr 0, b5Lex_inl 1, b5Lex_inr 1]
  have hstep3 : ehdStep3 A A_S = {bullet5PointLex 3} := by
    ext x; simp only [mem_ehdStep3_iff, hstep2, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, hxNotS, hxNotH⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := mem_b5_iff.mp hxA
      fin_cases i
      · exact absurd (by simp [A_S]) hxNotS
      · exact absurd (by simp [A_S]) hxNotS
      · exfalso; refine hxNotH (Convex.mem_freeDisposabilityHull_of_le
          (Convex.mem_freeDisposabilityHull_of_mem
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          (fin1Lex_cases (by norm_num [b5Lex_inl 2, b5Lex_inl 1])
            (by norm_num [b5Lex_inr 2, b5Lex_inr 1])))
      · rfl
      · exact absurd (by simp [A_S]) hxNotS
    · subst hx
      exact ⟨b5_mem 3, by simp [A_S, b5Lex_inj.eq_iff], notMem_hull_of_halfspace (a := 1) (b := 1)
        (c := 0) (by norm_num) (by norm_num) h01_sum
        (by norm_num [b5Lex_inl 3, b5Lex_inr 3])⟩
  have hstep4 : ehdStep4 A A_S = {bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} := by
    have h4 :
        ehdStep4 A A_S = ehdFrontier {bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} := by
      rw [ehdStep4_def]
      refine congrArg ehdFrontier ?_
      rw [hstep2, hstep3]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [h4]
    have hU_bnd0 : ∀ y ∈ ({bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} : Finset _),
        (1 : ℝ) * y (toLex (.inl 0)) + (0 : ℝ) * y (toLex (.inr 0)) ≤ -1 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp only [b5Lex_inl 0, b5Lex_inl 1, b5Lex_inl 3] <;> norm_num
    have hU_bnd1 : ∀ y ∈ ({bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} : Finset _),
        (0 : ℝ) * y (toLex (.inl 0)) + (1 : ℝ) * y (toLex (.inr 0)) ≤ 4 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp only [b5Lex_inr 0, b5Lex_inr 1, b5Lex_inr 3] <;> norm_num
    have hU_bnd3 : ∀ y ∈ ({bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} : Finset _),
        (1 : ℝ) * y (toLex (.inl 0)) + (1 : ℝ) * y (toLex (.inr 0)) ≤ 1 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;>
        norm_num [b5Lex_inl 0, b5Lex_inr 0, b5Lex_inl 1, b5Lex_inr 1, b5Lex_inl 3, b5Lex_inr 3]
    ext x; simp only [mem_ehdFrontier_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxU, _⟩ ↦ hxU, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, mem_frontier_of_halfspace (a := 1) (b := 0) (c := -1)
        (by norm_num) (by norm_num) (by norm_num) hU_bnd0 (by simp)
        (by norm_num [b5Lex_inl 0])⟩
    · exact ⟨Or.inr (Or.inl rfl), mem_frontier_of_halfspace (a := 0) (b := 1) (c := 4)
        (by norm_num) (by norm_num) (by norm_num) hU_bnd1 (by simp)
        (by norm_num [b5Lex_inr 1])⟩
    · exact ⟨Or.inr (Or.inr rfl), mem_frontier_of_halfspace (a := 1) (b := 1) (c := 1)
        (by norm_num) (by norm_num) (by norm_num) hU_bnd3 (by simp)
        (by norm_num [b5Lex_inl 3, b5Lex_inr 3])⟩
  have hstep4Size : ehdStep4Size A A_S = 3 := by
    rw [ehdStep4Size_def]
    have hU : (let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
        ehdStep2 A_S ∪ ehdStep3 A A_S) =
        {bullet5PointLex 0, bullet5PointLex 1, bullet5PointLex 3} := by
      rw [hstep2, hstep3]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    change (let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
      ehdStep2 A_S ∪ ehdStep3 A A_S).card = 3
    rw [hU, Finset.card_insert_of_notMem (by simp [b5Lex_inj.eq_iff]),
      Finset.card_pair (b5Lex_inj.ne (by decide))]
  have hF_card : F_hat.card = 2 := by
    rw [hF_eq, Finset.card_pair (b5Lex_inj.ne (by decide))]
  have hstep4Count : ehdStep4Count A A_S F_hat = 1 := by
    rw [ehdStep4Count_def, hstep4Size, hF_card]
  have hInt : (@Finset.filter _ (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)))
      (Classical.decPred _) A).card = 1 := by
    have hfilt : @Finset.filter _ (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)))
        (Classical.decPred _) A = {bullet5PointLex 4} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hxA, hxInt⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨b5_mem 4, h4_int_AS⟩⟩
      obtain ⟨i, rfl⟩ := mem_b5_iff.mp hxA
      fin_cases i
      · exact absurd hxInt (mem_frontier_of_halfspace (a := 1) (b := 0) (c := -1)
          (by norm_num) (by norm_num) (by norm_num) hAS_bnd1 (by simp [A_S])
          (by norm_num [b5Lex_inl 0])).2
      · exact absurd hxInt (mem_frontier_of_halfspace (a := 0) (b := 1) (c := 4)
          (by norm_num) (by norm_num) (by norm_num) hAS_bnd2 (by simp [A_S])
          (by norm_num [b5Lex_inr 1])).2
      · exfalso
        have hfull := interior_freeDisposabilityHull_mono (Finset.coe_subset.mpr hAS_sub) hxInt
        have h2_front :
            bullet5PointLex 2 ∈ frontier (Convex.freeDisposabilityHull ℝ (A : Set _)) := by
          refine mem_frontier_of_halfspace (a := 0) (b := 1) (c := 4) (by norm_num) (by norm_num)
            (by norm_num) (b5_halfspace_full fun j ↦ by
              fin_cases j
              · norm_num [b5Lex_inr 0]
              · norm_num [b5Lex_inr 1]
              · norm_num [b5Lex_inr 2]
              · norm_num [b5Lex_inr 3]
              · norm_num [b5Lex_inr 4])
            (b5_mem 2) (by norm_num [b5Lex_inr 2])
        exact h2_front.2 hfull
      · exfalso
        exact notMem_hull_of_halfspace (a := 1) (b := 1) (c := 0) (by norm_num) (by norm_num)
          (fun y hy ↦ by
            simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> norm_num [b5Lex_inl 0, b5Lex_inr 0,
              b5Lex_inl 1, b5Lex_inr 1, b5Lex_inl 4, b5Lex_inr 4])
          (by norm_num [b5Lex_inl 3, b5Lex_inr 3]) (interior_subset hxInt)
      · rfl
    rw [hfilt, Finset.card_singleton]
  exact ⟨hF_eq, hF_sub, hAS_sub, hstep2, hstep3, hstep4, hstep4Size, hstep4Count, hInt,
    by rw [hcardA, hstep4Size], by rw [hcardA, hstep4Count]⟩

end Witnesses

end DEA

end Papers.arxiv_2407_15585
