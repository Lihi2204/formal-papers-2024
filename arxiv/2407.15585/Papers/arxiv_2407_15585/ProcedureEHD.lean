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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Procedure EHD (Enhanced Hierarchical Decomposition), LP Bridge, and Complexity Counts

Formalization of Phase 1 of Procedure EHD from
Gregory Koronakos, José H. Dulá, and Dimitris K. Despotis,
"Competing DEA procedures: analysis, testing, and comparisons" (`arXiv:2407.15585`, 2024):
1. **EHD Algorithm Definitions (Steps 2–4)**: `DEA.ehdFrontier`, `DEA.ehdExterior`,
   `DEA.ehdStep2`, `DEA.ehdStep3`, `DEA.ehdStep4` with `_def`, `@[simp, grind =]`, and subset APIs.
2. **Hull Preservation, Frame Capture, and Table 1 LP Bridge**:
   `DEA.extremePoints_subset_ehdFrontier`, `DEA.freeDisposabilityHull_ehdFrontier`,
   `DEA.sdiff_ehdFrontier_subset_interior`, general frame capture
   (`DEA.extremePoints_subset_union_ehdExterior`), Steps 2–4 correctness (`DEA.ehdStep4_correct`),
   and Table 1 LP bridges (`DEA.ehdLpBoundary`, `DEA.mem_ehdExterior_iff_outputVrsLP`).
3. **Step 4 Obviation**: `DEA.ehdStep3_eq_empty_iff`, `DEA.ehdStep3_eq_empty_iff_hull_eq`,
   `DEA.ehdStep4_eq_ehdStep2_of_ehdStep3_eq_empty`.
4. **Table 2 & Observation 10**: `DEA.ehdStep2Size`, `DEA.ehdStep2Count`, `DEA.ehdStep3Size`,
   `DEA.ehdStep3Count`, `DEA.ehdStep4Size`, `DEA.ehdStep4Count`, `DEA.ehdTotalLPCount`, and all
   six size/count relations (including repaired Bullet 5 and Bullet 6).
5. **Concrete 5-DMU Benchmark Witnesses**: `DEA.ehd_benchmark_witness_024`,
   `DEA.ehd_benchmark_witness_134`, `DEA.ehd_benchmark_obviate_step4`.

## Main declarations

- `DEA.ehdFrontier`, `DEA.ehdExterior`, `DEA.ehdStep2`, `DEA.ehdStep3`, `DEA.ehdStep4`,
  `DEA.extremePoints_subset_ehdFrontier`, `DEA.freeDisposabilityHull_ehdFrontier`,
  `DEA.ehdStep2_hull_eq`, `DEA.sdiff_ehdFrontier_subset_interior`,
  `DEA.extremePoints_subset_union_ehdExterior`, `DEA.freeDisposabilityHull_union_ehdExterior_eq`,
  `DEA.extremePoints_subset_ehdStep2_union_ehdStep3`, `DEA.ehdStep2_union_ehdStep3_hull_eq`,
  `DEA.ehdStep4_correct`, `DEA.ehdStep3_discarded_notMem_extremePoints`,
  `DEA.ehdLpBoundary`, `DEA.extremePoints_subset_ehdLpBoundary`,
  `DEA.ehdLpBoundary_subset_frontier`, `DEA.freeDisposabilityHull_ehdLpBoundary`,
  `DEA.ehdLpBoundary_subset_ehdFrontier`, `DEA.mem_ehdExterior_iff_outputVrsLP`,
  `DEA.mem_ehdStep3_iff_outputVrsLP`, `DEA.ehdStep3_eq_empty_iff`,
  `DEA.ehdStep3_eq_empty_iff_hull_eq`, `DEA.ehdStep4_eq_ehdStep2_of_ehdStep3_eq_empty`,
  `DEA.ehdStep2Size`, `DEA.ehdStep2Count`, `DEA.ehdStep3Size`, `DEA.ehdStep3Count`,
  `DEA.ehdStep4Size`, `DEA.ehdStep4Count`, `DEA.ehdTotalLPCount`,
  `DEA.ehdStep2Count_add_ehdStep3Count`, `DEA.ehdStep3Size_le_ehdStep2Size`,
  `DEA.ehdStep2Size_sub_ehdStep3Size`, `DEA.ehdStep4Size_sub_ehdStep4Count`,
  `DEA.ehd_card_sub_step4Size_eq`, `DEA.ehd_productivity_eq_card_sub_step4Size`,
  `DEA.ehd_card_sub_step4Count_eq`, `DEA.frame_card_le_ehdStep4Size`,
  `DEA.frame_card_sub_le_ehdStep4Count`, `DEA.ehd_benchmark_witness_024`,
  `DEA.ehd_benchmark_witness_134`, `DEA.ehd_benchmark_obviate_step4`.

## Source correspondence

- `main.tex`: `\label{section:ProcedureKZCT}`, Algorithm
  `Procedure EHD (Phase 1)` (lines 274–296), `\label{table:LPmodelsinKZCT19}` (lines 304–321),
  `\label{table:LPcharacteristicsOfKZCT19}` (lines 329–345), Observations 1–10
  (`\label{item:Obviate4thStepOfKZCT}`, lines 348–468).

## Formalization Notes

- In `main.tex` (`\label{item:RelationsLPsizeAndNumOfLPs}`,
  line 461, Bullet 5), `n` minus the number of Step 4 LPs is equated with the interior
  productivity of `vrs(A^S)`. In fact, `A.card - ehdStep4Count A A_S F_hat` exceeds
  `A.card - ehdStep4Size A A_S` by `F_hat.card` when `F_hat ⊆ A_S` consists of extreme points
  of `vrs(A)` (`DEA.ehd_card_sub_step4Count_eq`), and `A.card - ehdStep4Size A A_S` counts
  `A ∩ (vrs(A^S) \ B^S)`, matching interior productivity only when no point of `A \ A^S` lies on
  `frontier (vrs A^S)` (`DEA.ehd_card_sub_step4Size_eq`,
  `DEA.ehd_productivity_eq_card_sub_step4Size`, `DEA.ehd_benchmark_witness_134`).
- In `main.tex` (`\label{item:Obviate4thStepOfKZCT}`,
  lines 444–450), Step 4 obviation (`ehdStep3 A A_S = ∅`) requires only that `A^S` contain
  `extremePoints ℝ (vrs A)` rather than every boundary point of `vrs A`
  (`DEA.ehdStep3_eq_empty_iff`, `DEA.ehd_benchmark_obviate_step4`).
-/

@[expose] public section

namespace Papers.arxiv_2407_15585

open Set PaperLib

namespace DEA

/-! ### 1. EHD Algorithm Definitions (Phase 1, Steps 2–4) -/

section AlgorithmDefs

/-- Subset of `S` lying on `frontier (Convex.freeDisposabilityHull ℝ S)`. -/
noncomputable def ehdFrontier {m : Type*} (S : Finset (m → ℝ)) : Finset (m → ℝ) :=
  let _ := Classical.decPred
    (fun x ↦ x ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ))))
  S.filter (· ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ))))

lemma ehdFrontier_def {m : Type*} (S : Finset (m → ℝ)) : ehdFrontier S =
    let _ := Classical.decPred
      (fun x ↦ x ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ))))
    S.filter (· ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ)))) := rfl

@[simp, grind =] lemma mem_ehdFrontier_iff {m : Type*} {S : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ ehdFrontier S ↔
      x ∈ S ∧ x ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ))) := by
  classical simp [ehdFrontier]

lemma ehdFrontier_subset {m : Type*} (S : Finset (m → ℝ)) : ehdFrontier S ⊆ S :=
  fun _ hx ↦ (mem_ehdFrontier_iff.mp hx).1

@[simp] lemma ehdFrontier_empty {m : Type*} : ehdFrontier (∅ : Finset (m → ℝ)) = ∅ := by
  ext x; simp

/-- Points in `A \ A_S` exterior to the partial VRS hull generated by `B_S`. -/
noncomputable def ehdExterior {m : Type*} (A A_S B_S : Finset (m → ℝ)) : Finset (m → ℝ) :=
  let _ := Classical.decEq (m → ℝ)
  let _ := Classical.decPred (fun x ↦ x ∉ Convex.freeDisposabilityHull ℝ (B_S : Set (m → ℝ)))
  (A \ A_S).filter (· ∉ Convex.freeDisposabilityHull ℝ (B_S : Set (m → ℝ)))

lemma ehdExterior_def {m : Type*} (A A_S B_S : Finset (m → ℝ)) : ehdExterior A A_S B_S =
    let _ := Classical.decEq (m → ℝ)
    let _ := Classical.decPred (fun x ↦ x ∉ Convex.freeDisposabilityHull ℝ (B_S : Set (m → ℝ)))
    (A \ A_S).filter (· ∉ Convex.freeDisposabilityHull ℝ (B_S : Set (m → ℝ))) := rfl

@[simp, grind =] lemma mem_ehdExterior_iff {m : Type*} {A A_S B_S : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ ehdExterior A A_S B_S ↔
      x ∈ A ∧ x ∉ A_S ∧ x ∉ Convex.freeDisposabilityHull ℝ (B_S : Set (m → ℝ)) := by
  classical simp [ehdExterior, and_assoc]

lemma ehdExterior_subset {m : Type*} (A A_S B_S : Finset (m → ℝ)) :
    ehdExterior A A_S B_S ⊆ A := fun _ hx ↦ (mem_ehdExterior_iff.mp hx).1

lemma ehdExterior_subset_sdiff {m : Type*} [DecidableEq (m → ℝ)] (A A_S B_S : Finset (m → ℝ)) :
    ehdExterior A A_S B_S ⊆ A \ A_S := fun _ hx ↦
  let h := mem_ehdExterior_iff.mp hx; Finset.mem_sdiff.mpr ⟨h.1, h.2.1⟩

lemma disjoint_ehdExterior {m : Type*} (A A_S B_S : Finset (m → ℝ)) :
    Disjoint A_S (ehdExterior A A_S B_S) :=
  Finset.disjoint_left.mpr fun _ hxAS hxExt ↦ (mem_ehdExterior_iff.mp hxExt).2.1 hxAS

/-- Step 2 of Procedure EHD: boundary subset `B^S` of `A_S` on `frontier (vrs A_S)`. -/
noncomputable def ehdStep2 {m : Type*} (A_S : Finset (m → ℝ)) : Finset (m → ℝ) := ehdFrontier A_S

lemma ehdStep2_def {m : Type*} (A_S : Finset (m → ℝ)) : ehdStep2 A_S = ehdFrontier A_S := rfl

@[simp, grind =] lemma mem_ehdStep2_iff {m : Type*} {A_S : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ ehdStep2 A_S ↔
      x ∈ A_S ∧ x ∈ frontier (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) :=
  mem_ehdFrontier_iff

lemma ehdStep2_subset {m : Type*} (A_S : Finset (m → ℝ)) : ehdStep2 A_S ⊆ A_S :=
  ehdFrontier_subset A_S

/-- Step 3 of Procedure EHD: exterior points `ext_B^S` in `A \ A_S` outside `vrs(B^S)`. -/
noncomputable def ehdStep3 {m : Type*} (A A_S : Finset (m → ℝ)) : Finset (m → ℝ) :=
  ehdExterior A A_S (ehdStep2 A_S)

lemma ehdStep3_def {m : Type*} (A A_S : Finset (m → ℝ)) :
    ehdStep3 A A_S = ehdExterior A A_S (ehdStep2 A_S) := rfl

@[simp, grind =] lemma mem_ehdStep3_iff {m : Type*} {A A_S : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ ehdStep3 A A_S ↔ x ∈ A ∧ x ∉ A_S ∧
      x ∉ Convex.freeDisposabilityHull ℝ (ehdStep2 A_S : Set (m → ℝ)) := mem_ehdExterior_iff

lemma ehdStep3_subset {m : Type*} (A A_S : Finset (m → ℝ)) : ehdStep3 A A_S ⊆ A :=
  ehdExterior_subset A A_S (ehdStep2 A_S)

lemma ehdStep3_subset_sdiff {m : Type*} [DecidableEq (m → ℝ)] (A A_S : Finset (m → ℝ)) :
    ehdStep3 A A_S ⊆ A \ A_S := ehdExterior_subset_sdiff A A_S (ehdStep2 A_S)

lemma disjoint_ehdStep3 {m : Type*} (A A_S : Finset (m → ℝ)) :
    Disjoint A_S (ehdStep3 A A_S) := disjoint_ehdExterior A A_S (ehdStep2 A_S)

lemma disjoint_ehdStep2_ehdStep3 {m : Type*} (A A_S : Finset (m → ℝ)) :
    Disjoint (ehdStep2 A_S) (ehdStep3 A A_S) :=
  (disjoint_ehdStep3 A A_S).mono_left (ehdStep2_subset A_S)

/-- Step 4 of Procedure EHD: boundary subset `B` of `B^S ∪ ext_B^S` on
`frontier (vrs(B^S ∪ ext_B^S))`. -/
noncomputable def ehdStep4 {m : Type*} (A A_S : Finset (m → ℝ)) : Finset (m → ℝ) :=
  let _ := Classical.decEq (m → ℝ)
  ehdFrontier (ehdStep2 A_S ∪ ehdStep3 A A_S)

lemma ehdStep4_def {m : Type*} (A A_S : Finset (m → ℝ)) : ehdStep4 A A_S =
    let _ := Classical.decEq (m → ℝ)
    ehdFrontier (ehdStep2 A_S ∪ ehdStep3 A A_S) := rfl

@[simp, grind =] lemma mem_ehdStep4_iff {m : Type*} {A A_S : Finset (m → ℝ)} {x : m → ℝ} :
    x ∈ ehdStep4 A A_S ↔ (x ∈ ehdStep2 A_S ∨ x ∈ ehdStep3 A A_S) ∧
      x ∈ frontier (Convex.freeDisposabilityHull ℝ
        ((ehdStep2 A_S : Set (m → ℝ)) ∪ (ehdStep3 A A_S : Set (m → ℝ)))) := by
  classical simp [ehdStep4, Finset.coe_union]

lemma ehdStep4_subset {m : Type*} (A A_S : Finset (m → ℝ)) (hA_S : A_S ⊆ A) :
    ehdStep4 A A_S ⊆ A := fun _ hx ↦
  (mem_ehdStep4_iff.mp hx).1.elim (fun h2 ↦ hA_S (ehdStep2_subset A_S h2))
    (fun h3 ↦ ehdStep3_subset A A_S h3)

end AlgorithmDefs

/-! ### 2. Hull Preservation, Frame Capture, and Table 1 Output-VRS LP Bridge -/

section HullAndFrame

/-- Every extreme point of `vrs(S)` lies in `ehdFrontier S` when `m` is nonempty. -/
theorem extremePoints_subset_ehdFrontier {m : Type*} [Nonempty m] (S : Finset (m → ℝ)) :
    extremePoints ℝ (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ))) ⊆
      (ehdFrontier S : Set (m → ℝ)) := fun _ hx ↦ Finset.mem_coe.mpr (mem_ehdFrontier_iff.mpr
  ⟨Finset.mem_coe.mp (Convex.extremePoints_freeDisposabilityHull_subset _ hx),
    Convex.extremePoints_freeDisposabilityHull_subset_frontier S.finite_toSet hx⟩)

/-- Filtering `S` to `ehdFrontier S` preserves `vrs(S)` when `m` is nonempty. -/
theorem freeDisposabilityHull_ehdFrontier {m : Type*} [Nonempty m] (S : Finset (m → ℝ)) :
    Convex.freeDisposabilityHull ℝ (ehdFrontier S : Set (m → ℝ)) =
      Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ)) := by
  refine Subset.antisymm (Convex.freeDisposabilityHull_mono (Finset.coe_subset.mpr
    (ehdFrontier_subset S))) ?_
  rw [← Convex.freeDisposabilityHull_extremePoints S.finite_toSet]
  exact Convex.freeDisposabilityHull_mono (extremePoints_subset_ehdFrontier S)

/-- Step 2 preserves the partial VRS free-disposability hull when `m` is nonempty:
`vrs(B^S) = vrs(A^S)`. -/
theorem ehdStep2_hull_eq {m : Type*} [Nonempty m] (A_S : Finset (m → ℝ)) :
    Convex.freeDisposabilityHull ℝ (ehdStep2 A_S : Set (m → ℝ)) =
      Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ)) :=
  freeDisposabilityHull_ehdFrontier A_S

/-- Any point discarded from `S` in forming `ehdFrontier S` lies in `interior (vrs S)`. -/
theorem sdiff_ehdFrontier_subset_interior {m : Type*} [DecidableEq (m → ℝ)]
    {S : Finset (m → ℝ)} {x : m → ℝ} (hx : x ∈ S \ ehdFrontier S) :
    x ∈ interior (Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ))) := by
  obtain ⟨hxS, hxNot⟩ := Finset.mem_sdiff.mp hx
  exact ((freeDisposabilityHull_eq_interior_union_frontier S.finite_toSet).subset
    (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hxS))).resolve_right
    fun hxFront ↦ hxNot (mem_ehdFrontier_iff.mpr ⟨hxS, hxFront⟩)

/-- Any point discarded from `S ⊆ A` by `ehdFrontier` lies in `interior (vrs A)`. -/
theorem sdiff_ehdFrontier_subset_interior_of_subset {m : Type*} [DecidableEq (m → ℝ)]
    {S A : Finset (m → ℝ)} (hSA : S ⊆ A) {x : m → ℝ} (hx : x ∈ S \ ehdFrontier S) :
    x ∈ interior (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) :=
  interior_freeDisposabilityHull_mono (Finset.coe_subset.mpr hSA)
    (sdiff_ehdFrontier_subset_interior hx)

/-- Any `B_S ⊆ A_S` containing `extremePoints ℝ (vrs A_S)` generates the same VRS hull as `A_S`.
-/
theorem freeDisposabilityHull_eq_of_extremePoints_subset {m : Type*}
    {A_S B_S : Finset (m → ℝ)} (hBA : B_S ⊆ A_S)
    (hExt : extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) ⊆
      (B_S : Set (m → ℝ))) :
    Convex.freeDisposabilityHull ℝ (B_S : Set (m → ℝ)) =
      Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ)) := by
  refine Subset.antisymm (Convex.freeDisposabilityHull_mono (Finset.coe_subset.mpr hBA)) ?_
  rw [← Convex.freeDisposabilityHull_extremePoints A_S.finite_toSet]
  exact Convex.freeDisposabilityHull_mono hExt

/-- General frame-capture theorem: for `A_S ⊆ A` and `B_S ⊆ A_S` capturing
`extremePoints ℝ (vrs A_S)`, every extreme point of `vrs(A)` belongs to
`B_S ∪ ehdExterior A A_S B_S`. -/
theorem extremePoints_subset_union_ehdExterior {m : Type*}
    {A A_S B_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) (hBA : B_S ⊆ A_S)
    (hExt : extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) ⊆
      (B_S : Set (m → ℝ))) :
    extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      (B_S : Set (m → ℝ)) ∪ (ehdExterior A A_S B_S : Set (m → ℝ)) := by
  intro x hx
  have hxA : x ∈ A := Finset.mem_coe.mp (Convex.extremePoints_freeDisposabilityHull_subset _ hx)
  by_cases hxAS : x ∈ A_S
  · exact Or.inl (hExt (Convex.extremePoints_freeDisposabilityHull_subset_of_subset
      (Finset.coe_subset.mpr hA_S) (Finset.mem_coe.mpr hxAS) hx))
  · refine Or.inr (Finset.mem_coe.mpr (mem_ehdExterior_iff.mpr ⟨hxA, hxAS, fun hxHull ↦ ?_⟩))
    refine ((Convex.mem_extremePoints_freeDisposabilityHull_iff).mp hx).2
      (Convex.freeDisposabilityHull_mono ?_
        (Convex.freeDisposabilityHull_mono (Finset.coe_subset.mpr hBA) hxHull))
    exact fun y hy ↦ ⟨Finset.coe_subset.mpr hA_S hy,
      fun hyx ↦ hxAS (Set.mem_singleton_iff.mp hyx ▸ hy)⟩

/-- General hull invariance for `A_S ⊆ A` and `B_S ⊆ A_S` capturing `extremePoints ℝ (vrs A_S)`.
-/
theorem freeDisposabilityHull_union_ehdExterior_eq {m : Type*}
    {A A_S B_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) (hBA : B_S ⊆ A_S)
    (hExt : extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))) ⊆
      (B_S : Set (m → ℝ))) :
    Convex.freeDisposabilityHull ℝ
        ((B_S : Set (m → ℝ)) ∪ (ehdExterior A A_S B_S : Set (m → ℝ))) =
      Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)) := by
  refine Subset.antisymm (Convex.freeDisposabilityHull_mono (union_subset
    (Finset.coe_subset.mpr (hBA.trans hA_S))
    (Finset.coe_subset.mpr (ehdExterior_subset A A_S B_S)))) ?_
  rw [← Convex.freeDisposabilityHull_extremePoints A.finite_toSet]
  exact Convex.freeDisposabilityHull_mono (extremePoints_subset_union_ehdExterior hA_S hBA hExt)

/-- Steps 2 and 3 capture `extremePoints ℝ (vrs A)` in `ehdStep2 A_S ∪ ehdStep3 A A_S` when
`A_S ⊆ A` and `m` is nonempty. -/
theorem extremePoints_subset_ehdStep2_union_ehdStep3 {m : Type*} [Nonempty m]
    [DecidableEq (m → ℝ)] {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) :
    extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      ((ehdStep2 A_S ∪ ehdStep3 A A_S : Finset (m → ℝ)) : Set (m → ℝ)) := by
  rw [Finset.coe_union]
  exact extremePoints_subset_union_ehdExterior hA_S (ehdStep2_subset A_S)
    (extremePoints_subset_ehdFrontier A_S)

/-- `ehdStep2 A_S ∪ ehdStep3 A A_S` preserves `vrs(A)` when `A_S ⊆ A` and `m` is nonempty. -/
theorem ehdStep2_union_ehdStep3_hull_eq {m : Type*} [Nonempty m] [DecidableEq (m → ℝ)]
    {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) :
    Convex.freeDisposabilityHull ℝ
        ((ehdStep2 A_S ∪ ehdStep3 A A_S : Finset (m → ℝ)) : Set (m → ℝ)) =
      Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)) := by
  rw [Finset.coe_union]
  exact freeDisposabilityHull_union_ehdExterior_eq hA_S (ehdStep2_subset A_S)
    (extremePoints_subset_ehdFrontier A_S)

/-- **Phase 1 Correctness of Procedure EHD**: when `A_S ⊆ A` and `m` is nonempty, `ehdStep4 A A_S`
contains `extremePoints ℝ (vrs A)`, lies in `A ∩ frontier (vrs A)`, and generates `vrs(A)`. -/
theorem ehdStep4_correct {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) :
    extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
        (ehdStep4 A A_S : Set (m → ℝ)) ∧
      (ehdStep4 A A_S : Set (m → ℝ)) ⊆
        (A : Set (m → ℝ)) ∩ frontier (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ∧
      Convex.freeDisposabilityHull ℝ (ehdStep4 A A_S : Set (m → ℝ)) =
        Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)) := by
  classical
  let U : Finset (m → ℝ) := ehdStep2 A_S ∪ ehdStep3 A A_S
  have hU_hull := ehdStep2_union_ehdStep3_hull_eq hA_S
  have h4_eq : ehdStep4 A A_S = ehdFrontier U := by rw [ehdStep4_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [h4_eq, ← hU_hull]; exact extremePoints_subset_ehdFrontier U
  · intro x hx; rw [h4_eq, Finset.mem_coe, mem_ehdFrontier_iff, hU_hull] at hx
    exact ⟨Finset.mem_coe.mpr ((Finset.mem_union.mp hx.1).elim
      (fun h2 ↦ hA_S (ehdStep2_subset A_S h2)) (fun h3 ↦ ehdStep3_subset A A_S h3)), hx.2⟩
  · rw [h4_eq, freeDisposabilityHull_ehdFrontier U, hU_hull]

/-- When `A_S ⊆ A`, any point in `A \ A_S` discarded by Step 3 is not an extreme point of `vrs(A)`.
-/
theorem ehdStep3_discarded_notMem_extremePoints {m : Type*} [DecidableEq (m → ℝ)]
    {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A) {x : m → ℝ}
    (hx : x ∈ (A \ A_S) \ ehdStep3 A A_S) :
    x ∉ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := by
  obtain ⟨hxDiff, hxNot3⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxA, hxAS⟩ := Finset.mem_sdiff.mp hxDiff
  intro hxExt
  have hxHull2 : x ∈ Convex.freeDisposabilityHull ℝ (ehdStep2 A_S : Set (m → ℝ)) := by
    by_contra hxNotHull; exact hxNot3 (mem_ehdStep3_iff.mpr ⟨hxA, hxAS, hxNotHull⟩)
  refine ((Convex.mem_extremePoints_freeDisposabilityHull_iff).mp hxExt).2
    (Convex.freeDisposabilityHull_mono ?_
      (Convex.freeDisposabilityHull_mono (Finset.coe_subset.mpr (ehdStep2_subset A_S)) hxHull2))
  exact fun y hy ↦ ⟨Finset.coe_subset.mpr hA_S hy,
    fun hyx ↦ hxAS (Set.mem_singleton_iff.mp hyx ▸ hy)⟩

/-! #### Table 1 Output-VRS LP Bridge -/

/-- Translated DMU points `translatedPoint (X j) (Y j)` attaining optimal output-VRS factor
`φ* = 1`. -/
noncomputable def ehdLpBoundary {ι m₁ m₂ : Type*} [Fintype ι]
    (X : ι → (m₁ → ℝ)) (Y : ι → (m₂ → ℝ)) : Finset (m₁ ⊕ m₂ → ℝ) :=
  let _ := Classical.decEq (m₁ ⊕ m₂ → ℝ)
  let _ := Classical.decPred
    (fun j : ι ↦ ∃ lam : ι → ℝ, IsOutputVrsOptimal X Y (X j) (Y j) lam 1)
  (Finset.univ.filter fun j ↦ ∃ lam, IsOutputVrsOptimal X Y (X j) (Y j) lam 1).image
    fun j ↦ translatedPoint (X j) (Y j)

lemma ehdLpBoundary_def {ι m₁ m₂ : Type*} [Fintype ι] (X : ι → (m₁ → ℝ)) (Y : ι → (m₂ → ℝ)) :
    ehdLpBoundary X Y = let _ := Classical.decEq (m₁ ⊕ m₂ → ℝ)
      let _ := Classical.decPred
        (fun j : ι ↦ ∃ lam : ι → ℝ, IsOutputVrsOptimal X Y (X j) (Y j) lam 1)
      (Finset.univ.filter fun j ↦ ∃ lam, IsOutputVrsOptimal X Y (X j) (Y j) lam 1).image
        fun j ↦ translatedPoint (X j) (Y j) := rfl

@[simp, grind =] lemma mem_ehdLpBoundary_iff {ι m₁ m₂ : Type*} [Fintype ι]
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {z : m₁ ⊕ m₂ → ℝ} :
    z ∈ ehdLpBoundary X Y ↔ ∃ j, (∃ lam, IsOutputVrsOptimal X Y (X j) (Y j) lam 1) ∧
      translatedPoint (X j) (Y j) = z := by classical simp [ehdLpBoundary]

lemma ehdLpBoundary_subset_range {ι m₁ m₂ : Type*} [Fintype ι]
    (X : ι → (m₁ → ℝ)) (Y : ι → (m₂ → ℝ)) :
    (ehdLpBoundary X Y : Set (m₁ ⊕ m₂ → ℝ)) ⊆
      Set.range fun j ↦ translatedPoint (X j) (Y j) := fun _ hz ↦
  let ⟨j, _, hj⟩ := mem_ehdLpBoundary_iff.mp (Finset.mem_coe.mp hz); hj ▸ Set.mem_range_self j

/-- Every point in `ehdLpBoundary X Y` lies on `frontier (vrs range)`. -/
theorem ehdLpBoundary_subset_frontier {ι m₁ m₂ : Type*} [Fintype ι]
    (X : ι → (m₁ → ℝ)) (Y : ι → (m₂ → ℝ)) :
    (ehdLpBoundary X Y : Set (m₁ ⊕ m₂ → ℝ)) ⊆
      frontier (Convex.freeDisposabilityHull ℝ
        (Set.range fun j ↦ translatedPoint (X j) (Y j))) := by
  intro _ hz; obtain ⟨j, ⟨_, hopt⟩, rfl⟩ := mem_ehdLpBoundary_iff.mp (Finset.mem_coe.mp hz)
  simp_rw [translatedPoint_def]; exact isOutputVrsOptimal_eq_one_imp_mem_frontier hopt

/-- Every point in `ehdLpBoundary X Y` belongs to `ehdFrontier` of the full translated set. -/
theorem ehdLpBoundary_subset_ehdFrontier {ι m₁ m₂ : Type*} [Fintype ι]
    (X : ι → (m₁ → ℝ)) (Y : ι → (m₂ → ℝ)) :
    ehdLpBoundary X Y ⊆
      ehdFrontier (let _ := Classical.decEq (m₁ ⊕ m₂ → ℝ)
        Finset.univ.image fun j ↦ translatedPoint (X j) (Y j)) := by
  classical
  intro z hz
  have hrange : ((let _ := Classical.decEq (m₁ ⊕ m₂ → ℝ)
      Finset.univ.image fun j ↦ translatedPoint (X j) (Y j) : Finset _) : Set _) =
      Set.range fun j ↦ translatedPoint (X j) (Y j) := by ext y; simp
  refine mem_ehdFrontier_iff.mpr ⟨?_, ?_⟩
  · rw [← Finset.mem_coe, hrange]; exact ehdLpBoundary_subset_range X Y (Finset.mem_coe.mpr hz)
  · rw [hrange]; exact ehdLpBoundary_subset_frontier X Y (Finset.mem_coe.mpr hz)

/-- When `m₁, m₂` are finite and `∀ j, 0 ≤ Y j ∧ Y j ≠ 0`, every extreme point of
`vrs(range (translatedPoint X Y))` attains `φ* = 1` and belongs to `ehdLpBoundary X Y`. -/
theorem extremePoints_subset_ehdLpBoundary {ι m₁ m₂ : Type*} [Fintype ι]
    [Finite m₁] [Finite m₂] {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)}
    (hy : ∀ j, 0 ≤ Y j ∧ Y j ≠ 0) :
    extremePoints ℝ (Convex.freeDisposabilityHull ℝ
        (Set.range fun j ↦ translatedPoint (X j) (Y j))) ⊆
      (ehdLpBoundary X Y : Set (m₁ ⊕ m₂ → ℝ)) := by
  classical
  intro z hz
  obtain ⟨j, rfl⟩ := Convex.extremePoints_freeDisposabilityHull_subset _ hz
  obtain ⟨lam, φ, hopt⟩ := exists_isOutputVrsOptimal (hy j).1 (hy j).2
    ⟨Pi.single j 1, 1, isOutputVrsFeasible_self X Y j⟩
  have h1_le : 1 ≤ φ := hopt.le_of_feasible (isOutputVrsFeasible_self X Y j)
  have h_le_1 : φ ≤ 1 := by
    by_contra hgt; have hz' := hz; simp_rw [translatedPoint_def] at hz'
    exact notMem_extremePoints_of_one_lt_isOutputVrsFeasible (hy j).1 (hy j).2
      hopt.isFeasible (lt_of_not_ge hgt) hz'
  exact Finset.mem_coe.mpr (mem_ehdLpBoundary_iff.mpr
    ⟨j, ⟨lam, (le_antisymm h_le_1 h1_le) ▸ hopt⟩, rfl⟩)

/-- Under finite dimensions and nonnegative nonzero outputs, `ehdLpBoundary X Y` generates the
full VRS free-disposability hull. -/
theorem freeDisposabilityHull_ehdLpBoundary {ι m₁ m₂ : Type*} [Fintype ι]
    [Finite m₁] [Finite m₂] {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)}
    (hy : ∀ j, 0 ≤ Y j ∧ Y j ≠ 0) :
    Convex.freeDisposabilityHull ℝ (ehdLpBoundary X Y : Set (m₁ ⊕ m₂ → ℝ)) =
      Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ translatedPoint (X j) (Y j)) := by
  refine Subset.antisymm (Convex.freeDisposabilityHull_mono (ehdLpBoundary_subset_range X Y)) ?_
  rw [← Convex.freeDisposabilityHull_extremePoints (Set.finite_range _)]
  exact Convex.freeDisposabilityHull_mono (extremePoints_subset_ehdLpBoundary hy)

/-- **Step 3 Deleted-Domain LP Equivalence**: for `translatedPoint x₀ y₀ ∈ A \ A_S` with
`0 ≤ y₀` and `y₀ ≠ 0`, when `B_S` coincides with the range of `(X, Y)`, membership in
`ehdExterior A A_S B_S` holds iff the output-VRS LP against `(X, Y)` is infeasible or attains
`φ* < 1`. -/
theorem mem_ehdExterior_iff_outputVrsLP {ι m₁ m₂ : Type*} [Fintype ι]
    [Finite m₁] [Finite m₂] {A A_S B_S : Finset (m₁ ⊕ m₂ → ℝ)}
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {x₀ : m₁ → ℝ} {y₀ : m₂ → ℝ}
    (hB : (B_S : Set (m₁ ⊕ m₂ → ℝ)) = Set.range fun j ↦ translatedPoint (X j) (Y j))
    (hxA : translatedPoint x₀ y₀ ∈ A) (hxAS : translatedPoint x₀ y₀ ∉ A_S)
    (hy₀ : 0 ≤ y₀) (hy₀_ne : y₀ ≠ 0) :
    translatedPoint x₀ y₀ ∈ ehdExterior A A_S B_S ↔
      (¬ ∃ lam φ, IsOutputVrsFeasible X Y x₀ y₀ lam φ) ∨
        (∃ lam φ, IsOutputVrsOptimal X Y x₀ y₀ lam φ ∧ φ < 1) := by
  rw [mem_ehdExterior_iff, hB]
  simp only [hxA, hxAS, not_false_eq_true, true_and]
  simp_rw [translatedPoint_def]
  constructor
  · intro hnot
    by_cases hfeas : ∃ lam φ, IsOutputVrsFeasible X Y x₀ y₀ lam φ
    · obtain ⟨lam, φ, hopt⟩ := exists_isOutputVrsOptimal hy₀ hy₀_ne hfeas
      exact Or.inr ⟨lam, φ, hopt, (isOutputVrsOptimal_lt_one_iff hy₀ hopt).mpr hnot⟩
    · exact Or.inl hfeas
  · rintro (hinf | ⟨lam, φ, hopt, hlt⟩)
    · rw [isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull]
      exact fun ⟨lam, h1⟩ ↦ hinf ⟨lam, 1, h1⟩
    · exact (isOutputVrsOptimal_lt_one_iff hy₀ hopt).mp hlt

/-- **Step 3 LP Equivalence**: specialization of `DEA.mem_ehdExterior_iff_outputVrsLP` to
`ehdStep3 A A_S` when `B^S = ehdStep2 A_S` is indexed by `(X, Y)`. -/
theorem mem_ehdStep3_iff_outputVrsLP {ι m₁ m₂ : Type*} [Fintype ι]
    [Finite m₁] [Finite m₂] {A A_S : Finset (m₁ ⊕ m₂ → ℝ)}
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {x₀ : m₁ → ℝ} {y₀ : m₂ → ℝ}
    (hB : (ehdStep2 A_S : Set (m₁ ⊕ m₂ → ℝ)) = Set.range fun j ↦ translatedPoint (X j) (Y j))
    (hxA : translatedPoint x₀ y₀ ∈ A) (hxAS : translatedPoint x₀ y₀ ∉ A_S)
    (hy₀ : 0 ≤ y₀) (hy₀_ne : y₀ ≠ 0) :
    translatedPoint x₀ y₀ ∈ ehdStep3 A A_S ↔
      (¬ ∃ lam φ, IsOutputVrsFeasible X Y x₀ y₀ lam φ) ∨
        (∃ lam φ, IsOutputVrsOptimal X Y x₀ y₀ lam φ ∧ φ < 1) :=
  mem_ehdExterior_iff_outputVrsLP hB hxA hxAS hy₀ hy₀_ne

end HullAndFrame

/-! ### 3. Step 4 Obviation -/

section Obviation

private lemma hull_ehdStep2_eq_of_ext {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A)
    (hExt : extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
      (A_S : Set (m → ℝ))) :
    Convex.freeDisposabilityHull ℝ (ehdStep2 A_S : Set (m → ℝ)) =
      Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)) := by
  refine Subset.antisymm (Convex.freeDisposabilityHull_mono
    (Finset.coe_subset.mpr ((ehdStep2_subset A_S).trans hA_S))) ?_
  rw [← Convex.freeDisposabilityHull_extremePoints A.finite_toSet, ehdStep2_hull_eq]
  exact Convex.freeDisposabilityHull_mono hExt

/-- For `A_S ⊆ A` and nonempty `m`, `ehdStep3 A A_S = ∅` iff `A_S` contains every extreme point of
`vrs(A)`. -/
theorem ehdStep3_eq_empty_iff {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) :
    ehdStep3 A A_S = ∅ ↔
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ⊆
        (A_S : Set (m → ℝ)) := by
  classical
  refine ⟨fun h3 x hx ↦ ?_, fun hExt ↦ ?_⟩
  · have hmem := extremePoints_subset_ehdStep2_union_ehdStep3 hA_S hx
    rw [h3, Finset.union_empty, Finset.mem_coe] at hmem
    exact Finset.mem_coe.mpr (ehdStep2_subset A_S hmem)
  · have hhull := hull_ehdStep2_eq_of_ext hA_S hExt
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx3; obtain ⟨hxA, -, hxNot⟩ := mem_ehdStep3_iff.mp hx3
    exact hxNot (hhull ▸ Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hxA))

/-- For `A_S ⊆ A` and nonempty `m`, `ehdStep3 A A_S = ∅` iff `vrs(B^S) = vrs(A)`. -/
theorem ehdStep3_eq_empty_iff_hull_eq {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) :
    ehdStep3 A A_S = ∅ ↔
      Convex.freeDisposabilityHull ℝ (ehdStep2 A_S : Set (m → ℝ)) =
        Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)) := by
  rw [ehdStep3_eq_empty_iff hA_S]
  exact ⟨hull_ehdStep2_eq_of_ext hA_S, fun hhull x hx ↦ by
    rw [← hhull, ehdStep2_hull_eq] at hx
    exact Convex.extremePoints_freeDisposabilityHull_subset _ hx⟩

private lemma ehdFrontier_idem {m : Type*} (S : Finset (m → ℝ)) :
    ehdFrontier (ehdFrontier S) = ehdFrontier S := by
  by_cases hm : Nonempty m
  · ext x; simp only [mem_ehdFrontier_iff, freeDisposabilityHull_ehdFrontier, and_assoc, and_self]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    by_cases hS : S.Nonempty
    · have hEq : Convex.freeDisposabilityHull ℝ (S : Set (m → ℝ)) = Set.univ := by
        ext z; simp only [Set.mem_univ, iff_true]; obtain ⟨y, hy⟩ := hS
        exact Convex.mem_freeDisposabilityHull_of_le
          (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hy))
          fun k ↦ (IsEmpty.false k).elim
      ext x; simp [mem_ehdFrontier_iff, hEq]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- When `ehdStep3 A A_S = ∅`, Step 4 collapses to Step 2: `ehdStep4 A A_S = ehdStep2 A_S`. -/
theorem ehdStep4_eq_ehdStep2_of_ehdStep3_eq_empty {m : Type*} {A A_S : Finset (m → ℝ)}
    (h3 : ehdStep3 A A_S = ∅) : ehdStep4 A A_S = ehdStep2 A_S := by
  classical
  have hU : ehdStep2 A_S ∪ ehdStep3 A A_S = ehdStep2 A_S := by ext x; simp [h3]
  have h4 : ehdStep4 A A_S = ehdFrontier (ehdStep2 A_S ∪ ehdStep3 A A_S) := by rw [ehdStep4_def]
  rw [h4, hU, ehdStep2_def, ehdFrontier_idem]

end Obviation

/-! ### 4. Table 2 LP Characteristics & Observation 10 -/

section ComplexityAndCounts

/-- Step 2 LP size (number of structural variables): `p = |A^S|`. -/
def ehdStep2Size {m : Type*} (A_S : Finset (m → ℝ)) : ℕ := A_S.card

lemma ehdStep2Size_def {m : Type*} (A_S : Finset (m → ℝ)) : ehdStep2Size A_S = A_S.card := rfl

/-- Number of LPs solved in Step 2: `p - m̂ = |A^S| - |F_hat|`. -/
def ehdStep2Count {m : Type*} (A_S F_hat : Finset (m → ℝ)) : ℕ := A_S.card - F_hat.card

lemma ehdStep2Count_def {m : Type*} (A_S F_hat : Finset (m → ℝ)) :
    ehdStep2Count A_S F_hat = A_S.card - F_hat.card := rfl

/-- Step 3 LP size (number of structural variables): `|B^S|`. -/
noncomputable def ehdStep3Size {m : Type*} (A_S : Finset (m → ℝ)) : ℕ := (ehdStep2 A_S).card

lemma ehdStep3Size_def {m : Type*} (A_S : Finset (m → ℝ)) :
    ehdStep3Size A_S = (ehdStep2 A_S).card := rfl

/-- Number of LPs solved in Step 3: `n - p = |A| - |A^S|`. -/
def ehdStep3Count {m : Type*} (A A_S : Finset (m → ℝ)) : ℕ := A.card - A_S.card

lemma ehdStep3Count_def {m : Type*} (A A_S : Finset (m → ℝ)) :
    ehdStep3Count A A_S = A.card - A_S.card := rfl

/-- Step 4 LP size (number of structural variables): `|B^S ∪ ext_B^S|`. -/
noncomputable def ehdStep4Size {m : Type*} (A A_S : Finset (m → ℝ)) : ℕ :=
  let _ := Classical.decEq (m → ℝ)
  (ehdStep2 A_S ∪ ehdStep3 A A_S).card

lemma ehdStep4Size_def {m : Type*} (A A_S : Finset (m → ℝ)) : ehdStep4Size A A_S =
    let _ := Classical.decEq (m → ℝ)
    (ehdStep2 A_S ∪ ehdStep3 A A_S).card := rfl

/-- Number of LPs solved in Step 4: `|B^S ∪ ext_B^S| - m̂`. -/
noncomputable def ehdStep4Count {m : Type*} (A A_S F_hat : Finset (m → ℝ)) : ℕ :=
  ehdStep4Size A A_S - F_hat.card

lemma ehdStep4Count_def {m : Type*} (A A_S F_hat : Finset (m → ℝ)) :
    ehdStep4Count A A_S F_hat = ehdStep4Size A A_S - F_hat.card := rfl

/-- Total number of LPs solved in Phase 1 of Procedure EHD across Steps 2, 3, and 4. -/
noncomputable def ehdTotalLPCount {m : Type*} (A A_S F_hat : Finset (m → ℝ)) : ℕ :=
  ehdStep2Count A_S F_hat + ehdStep3Count A A_S + ehdStep4Count A A_S F_hat

lemma ehdTotalLPCount_def {m : Type*} (A A_S F_hat : Finset (m → ℝ)) :
    ehdTotalLPCount A A_S F_hat =
      ehdStep2Count A_S F_hat + ehdStep3Count A A_S + ehdStep4Count A A_S F_hat := rfl

lemma ehdStep4Size_eq_add {m : Type*} (A A_S : Finset (m → ℝ)) :
    ehdStep4Size A A_S = (ehdStep2 A_S).card + (ehdStep3 A A_S).card := by
  classical
  have hU : ehdStep4Size A A_S = (ehdStep2 A_S ∪ ehdStep3 A A_S).card := by rw [ehdStep4Size_def]
  rw [hU, Finset.card_union_of_disjoint (disjoint_ehdStep2_ehdStep3 A A_S)]

/-- Observation 10 (Bullet 1): `ehdStep2Count A_S F_hat + ehdStep3Count A A_S` equals
`A.card - F_hat.card` when `F_hat.card ≤ A_S.card ≤ A.card`. -/
theorem ehdStep2Count_add_ehdStep3Count {m : Type*} {A A_S F_hat : Finset (m → ℝ)}
    (hF : F_hat.card ≤ A_S.card) (hA : A_S.card ≤ A.card) :
    ehdStep2Count A_S F_hat + ehdStep3Count A A_S = A.card - F_hat.card := by
  rw [ehdStep2Count_def, ehdStep3Count_def]; omega

/-- Observation 10 (Bullet 2): `p = |A^S|` bounds the Step 3 LP size `|B^S|`. -/
theorem ehdStep3Size_le_ehdStep2Size {m : Type*} (A_S : Finset (m → ℝ)) :
    ehdStep3Size A_S ≤ ehdStep2Size A_S := Finset.card_le_card (ehdStep2_subset A_S)

/-- Observation 10 (Bullet 3): `p - |B^S|` equals both `(A_S \ ehdStep2 A_S).card` and the
number of points of `A_S` lying in `interior (vrs A_S)`. -/
theorem ehdStep2Size_sub_ehdStep3Size {m : Type*} [DecidableEq (m → ℝ)] (A_S : Finset (m → ℝ)) :
    ehdStep2Size A_S - ehdStep3Size A_S = (A_S \ ehdStep2 A_S).card ∧
      ehdStep2Size A_S - ehdStep3Size A_S = (@Finset.filter (m → ℝ)
        (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))))
        (Classical.decPred _) A_S).card := by
  rw [ehdStep2Size_def, ehdStep3Size_def]
  have h1 : A_S.card - (ehdStep2 A_S).card = (A_S \ ehdStep2 A_S).card :=
    (Finset.card_sdiff_of_subset (ehdStep2_subset A_S)).symm
  refine ⟨h1, h1.trans ?_⟩
  congr 1; ext x; simp only [Finset.mem_sdiff, mem_ehdStep2_iff, Finset.mem_filter]
  refine ⟨fun ⟨hxAS, hxNot⟩ ↦ ⟨hxAS,
    ((freeDisposabilityHull_eq_interior_union_frontier A_S.finite_toSet).subset
      (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hxAS))).resolve_right
      fun hxFront ↦ hxNot ⟨hxAS, hxFront⟩⟩,
    fun ⟨hxAS, hxInt⟩ ↦ ⟨hxAS, fun ⟨_, hxFront⟩ ↦ hxFront.2 hxInt⟩⟩

/-- Observation 10 (Bullet 4, cardinality bound): when `m` is nonempty and `A_S ⊆ A`, any
`F_hat ⊆ A_S` of extreme points of `vrs(A)` satisfies `F_hat.card ≤ ehdStep4Size A A_S`. -/
theorem card_le_ehdStep4Size_of_subset_extremePoints {m : Type*} [Nonempty m]
    {A A_S F_hat : Finset (m → ℝ)} (hF : F_hat ⊆ A_S) (hA_S : A_S ⊆ A)
    (hExt : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    F_hat.card ≤ ehdStep4Size A A_S := by
  have hpart := (extremePoints_freeDisposabilityHull_subset_partial hF hA_S hExt).1
  have hsub : F_hat ⊆ ehdStep2 A_S := fun x hx ↦
    Finset.mem_coe.mp (extremePoints_subset_ehdFrontier A_S (hpart (Finset.mem_coe.mpr hx)))
  rw [ehdStep4Size_eq_add]; exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)

/-- Observation 10 (Bullet 4): when `m` is nonempty, `F_hat ⊆ A_S ⊆ A`, and `F_hat` consists of
extreme points of `vrs(A)`, `ehdStep4Size A A_S - ehdStep4Count A A_S F_hat = F_hat.card`. -/
theorem ehdStep4Size_sub_ehdStep4Count {m : Type*} [Nonempty m]
    {A A_S F_hat : Finset (m → ℝ)} (hF : F_hat ⊆ A_S) (hA_S : A_S ⊆ A)
    (hExt : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    ehdStep4Size A A_S - ehdStep4Count A A_S F_hat = F_hat.card := by
  have hle := card_le_ehdStep4Size_of_subset_extremePoints hF hA_S hExt
  rw [ehdStep4Count_def]; omega

/-- Observation 10 (Repaired Bullet 5, Step 4 size): when `m` is nonempty and `A_S ⊆ A`,
`n - |B^S ∪ ext_B^S|` equals the number of points in `A` lying in `vrs(A_S) \ B^S`. -/
theorem ehd_card_sub_step4Size_eq {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) : A.card - ehdStep4Size A A_S = (@Finset.filter (m → ℝ)
      (fun x ↦ x ∈ Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ)) ∧ x ∉ ehdStep2 A_S)
      (Classical.decPred _) A).card := by
  classical
  let U : Finset (m → ℝ) := ehdStep2 A_S ∪ ehdStep3 A A_S
  have hU_sub : U ⊆ A :=
    Finset.union_subset ((ehdStep2_subset A_S).trans hA_S) (ehdStep3_subset A A_S)
  have hU_size : ehdStep4Size A A_S = U.card := by rw [ehdStep4Size_def]
  rw [hU_size, ← Finset.card_sdiff_of_subset hU_sub]
  congr 1; ext x
  simp only [Finset.mem_sdiff, U, Finset.mem_union, not_or, Finset.mem_filter,
    mem_ehdStep3_iff, ehdStep2_hull_eq]
  refine ⟨fun ⟨hxA, hxNot2, hxNot3⟩ ↦ ⟨hxA, ?_, hxNot2⟩,
    fun ⟨hxA, hxHull, hxNot2⟩ ↦ ⟨hxA, hxNot2, fun h ↦ h.2.2 hxHull⟩⟩
  by_cases hxAS : x ∈ A_S
  · exact Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hxAS)
  · by_contra hxNotHull; exact hxNot3 ⟨hxA, hxAS, hxNotHull⟩

/-- Observation 10 (Repaired Bullet 5, productivity): when `m` is nonempty, `A_S ⊆ A`, and no
point of `A \ A_S` lies on `frontier (vrs A_S)`,
`(A.filter (· ∈ interior (vrs A_S))).card = n - |B^S ∪ ext_B^S|`. -/
theorem ehd_productivity_eq_card_sub_step4Size {m : Type*} [Nonempty m]
    {A A_S : Finset (m → ℝ)} (hA_S : A_S ⊆ A)
    (hfront : ∀ x ∈ A, x ∉ A_S →
      x ∉ frontier (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ)))) :
    (@Finset.filter (m → ℝ)
        (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ))))
        (Classical.decPred _) A).card = A.card - ehdStep4Size A A_S := by
  rw [ehd_card_sub_step4Size_eq hA_S]
  congr 1; ext x; simp only [Finset.mem_filter, mem_ehdStep2_iff]
  refine ⟨fun ⟨hxA, hxInt⟩ ↦ ⟨hxA, interior_subset hxInt, fun ⟨_, hxF⟩ ↦ hxF.2 hxInt⟩,
    fun ⟨hxA, hxHull, hxNot2⟩ ↦ ⟨hxA,
      ((freeDisposabilityHull_eq_interior_union_frontier A_S.finite_toSet).subset
        hxHull).resolve_right fun hxFront ↦ ?_⟩⟩
  by_cases hxAS : x ∈ A_S
  · exact hxNot2 ⟨hxAS, hxFront⟩
  · exact hfront x hxA hxAS hxFront

/-- Observation 10 (Repaired Bullet 5, Step 4 count offset): when `m` is nonempty,
`F_hat ⊆ A_S ⊆ A`, and `F_hat` consists of extreme points of `vrs(A)`, `n` minus the number of
Step 4 LPs exceeds `(A.filter (fun x ↦ x ∈ vrs A_S ∧ x ∉ ehdStep2 A_S)).card` by `F_hat.card`. -/
theorem ehd_card_sub_step4Count_eq {m : Type*} [Nonempty m] {A A_S F_hat : Finset (m → ℝ)}
    (hF : F_hat ⊆ A_S) (hA_S : A_S ⊆ A)
    (hExt : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    A.card - ehdStep4Count A A_S F_hat = (@Finset.filter (m → ℝ)
      (fun x ↦ x ∈ Convex.freeDisposabilityHull ℝ (A_S : Set (m → ℝ)) ∧ x ∉ ehdStep2 A_S)
      (Classical.decPred _) A).card + F_hat.card := by
  have hle1 := card_le_ehdStep4Size_of_subset_extremePoints hF hA_S hExt
  have hle2 : ehdStep4Size A A_S ≤ A.card := by
    classical
    have hU : ehdStep4Size A A_S = (ehdStep2 A_S ∪ ehdStep3 A A_S).card := by rw [ehdStep4Size_def]
    rw [hU]
    exact Finset.card_le_card (Finset.union_subset ((ehdStep2_subset A_S).trans hA_S)
      (ehdStep3_subset A A_S))
  rw [ehdStep4Count_def, ← ehd_card_sub_step4Size_eq hA_S]; omega

/-- Observation 10 (Bullet 6, size lower bound): when `m` is nonempty and `A_S ⊆ A`,
`|F| ≤ |B^S ∪ ext_B^S|`. -/
theorem frame_card_le_ehdStep4Size {m : Type*} [Nonempty m] {A A_S : Finset (m → ℝ)}
    (hA_S : A_S ⊆ A) : (frameFinset A).card ≤ ehdStep4Size A A_S := by
  classical
  have hsub : frameFinset A ⊆ ehdStep2 A_S ∪ ehdStep3 A A_S := fun _ hx ↦
    Finset.mem_coe.mp (extremePoints_subset_ehdStep2_union_ehdStep3 hA_S
      (mem_frameFinset_iff.mp hx))
  simpa [ehdStep4Size_eq_add, Finset.card_union_of_disjoint (disjoint_ehdStep2_ehdStep3 A A_S)]
    using Finset.card_le_card hsub

/-- Observation 10 (Bullet 6, count lower bound): when `m` is nonempty and `A_S ⊆ A`,
`|F| - m̂ ≤ |B^S ∪ ext_B^S| - m̂`. -/
theorem frame_card_sub_le_ehdStep4Count {m : Type*} [Nonempty m]
    {A A_S F_hat : Finset (m → ℝ)} (hA_S : A_S ⊆ A) :
    (frameFinset A).card - F_hat.card ≤ ehdStep4Count A A_S F_hat := by
  rw [ehdStep4Count_def]; exact Nat.sub_le_sub_right (frame_card_le_ehdStep4Size hA_S) F_hat.card

end ComplexityAndCounts

/-! ### 5. Concrete 5-DMU Benchmark Witnesses -/

section BenchmarkWitness

private lemma bp0_inl : benchmarkPointLex 0 (toLex (.inl 0)) = -1 := rfl
private lemma bp0_inr : benchmarkPointLex 0 (toLex (.inr 0)) = 1 := rfl
private lemma bp1_inl : benchmarkPointLex 1 (toLex (.inl 0)) = -2 := rfl
private lemma bp1_inr : benchmarkPointLex 1 (toLex (.inr 0)) = 3 := rfl
private lemma bp2_inl : benchmarkPointLex 2 (toLex (.inl 0)) = -3 := rfl
private lemma bp2_inr : benchmarkPointLex 2 (toLex (.inr 0)) = 3 := rfl
private lemma bp3_inl : benchmarkPointLex 3 (toLex (.inl 0)) = -(3 / 2 : ℝ) := rfl
private lemma bp3_inr : benchmarkPointLex 3 (toLex (.inr 0)) = 2 := rfl
private lemma bp4_inl : benchmarkPointLex 4 (toLex (.inl 0)) = -2 := rfl
private lemma bp4_inr : benchmarkPointLex 4 (toLex (.inr 0)) = 2 := rfl

private lemma fin1Lex_cases {P : Fin 1 ⊕ₗ Fin 1 → Prop}
    (h0 : P (toLex (Sum.inl 0))) (h1 : P (toLex (Sum.inr 0))) (k : Fin 1 ⊕ₗ Fin 1) : P k := by
  cases k using Lex.rec with | _ s =>
    rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0
    · exact h0
    · exact h1

private lemma benchmarkPointLex_inj : Function.Injective benchmarkPointLex := by
  intro i j hij
  have hv : ∀ k : Fin 5,
      benchmarkPointLex k (toLex (.inl 0)) + 2 * benchmarkPointLex k (toLex (.inr 0)) =
        match k with | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 5 / 2 | 4 => 2 := by
    intro k; fin_cases k <;> norm_num [bp0_inl, bp0_inr, bp1_inl, bp1_inr, bp2_inl, bp2_inr,
      bp3_inl, bp3_inr, bp4_inl, bp4_inr]
  have h :
      benchmarkPointLex i (toLex (.inl 0)) + 2 * benchmarkPointLex i (toLex (.inr 0)) =
        benchmarkPointLex j (toLex (.inl 0)) + 2 * benchmarkPointLex j (toLex (.inr 0)) := by
    rw [hij]
  rw [hv i, hv j] at h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

private lemma bp_eq_iff {i j : Fin 5} : benchmarkPointLex i = benchmarkPointLex j ↔ i = j :=
  benchmarkPointLex_inj.eq_iff

private lemma mem_benchmarkFinsetLex_iff {x : Fin 1 ⊕ₗ Fin 1 → ℝ} :
    x ∈ benchmarkFinsetLex ↔ ∃ i : Fin 5, benchmarkPointLex i = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩

private lemma bp_mem (i : Fin 5) : benchmarkPointLex i ∈ benchmarkFinsetLex :=
  mem_benchmarkFinsetLex_iff.mpr ⟨i, rfl⟩

private lemma benchmarkFinsetLex_card : benchmarkFinsetLex.card = 5 := by
  classical
  have hEq : benchmarkFinsetLex = Finset.univ.image benchmarkPointLex := by
    ext x; simp [mem_benchmarkFinsetLex_iff]
  rw [hEq, Finset.card_image_of_injective _ benchmarkPointLex_inj, Finset.card_fin]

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

private lemma bp4_mem_interior_13 :
    benchmarkPointLex 4 ∈ interior (Convex.freeDisposabilityHull ℝ
      ({benchmarkPointLex 1, benchmarkPointLex 3} : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) := by
  let U : Set (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
    {z | z (toLex (.inl 0)) < -(7 / 4 : ℝ) ∧ z (toLex (.inr 0)) < (5 / 2 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_apply (toLex (Sum.inl (0 : Fin 1)))) continuous_const).inter
      (isOpen_lt (continuous_apply (toLex (Sum.inr (0 : Fin 1)))) continuous_const)
  have hU_sub : U ⊆ Convex.freeDisposabilityHull ℝ
      ({benchmarkPointLex 1, benchmarkPointLex 3} : Set _) := by
    rintro z ⟨hz0, hz1⟩
    let mid := (1 / 2 : ℝ) • benchmarkPointLex 1 + (1 / 2 : ℝ) • benchmarkPointLex 3
    refine ⟨mid, (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num),
      fin1Lex_cases ?_ ?_⟩
    · norm_num [mid, bp1_inl, bp3_inl]; linarith
    · norm_num [mid, bp1_inr, bp3_inr]; linarith
  exact interior_maximal hU_sub hU_open ⟨by norm_num [bp4_inl], by norm_num [bp4_inr]⟩

private lemma bp4_mem_interior_full :
    benchmarkPointLex 4 ∈ interior (Convex.freeDisposabilityHull ℝ
      (benchmarkFinsetLex : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) :=
  interior_freeDisposabilityHull_mono (by
    rintro z (rfl | rfl) <;> exact Finset.mem_coe.mpr (bp_mem _)) bp4_mem_interior_13

private lemma bp_mem_frontier_full {i : Fin 5} (hi : i ≠ 4) :
    benchmarkPointLex i ∈ frontier (Convex.freeDisposabilityHull ℝ
      (benchmarkFinsetLex : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) := by
  fin_cases i
  · refine mem_frontier_of_halfspace (a := 1) (b := 0) (c := -1) (by norm_num) (by norm_num)
      (by norm_num) (fun y hy ↦ ?_) (bp_mem 0) (by norm_num [bp0_inl])
    obtain ⟨j, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hy
    fin_cases j <;> norm_num [bp0_inl, bp1_inl, bp2_inl, bp3_inl, bp4_inl]
  · refine mem_frontier_of_halfspace (a := 2) (b := 1) (c := -1) (by norm_num) (by norm_num)
      (by norm_num) (fun y hy ↦ ?_) (bp_mem 1) (by norm_num [bp1_inl, bp1_inr])
    obtain ⟨j, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hy
    fin_cases j <;> norm_num [bp0_inl, bp0_inr, bp1_inl, bp1_inr, bp2_inl, bp2_inr,
      bp3_inl, bp3_inr, bp4_inl, bp4_inr]
  · refine mem_frontier_of_halfspace (a := 0) (b := 1) (c := 3) (by norm_num) (by norm_num)
      (by norm_num) (fun y hy ↦ ?_) (bp_mem 2) (by norm_num [bp2_inr])
    obtain ⟨j, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hy
    fin_cases j <;> norm_num [bp0_inr, bp1_inr, bp2_inr, bp3_inr, bp4_inr]
  · refine mem_frontier_of_halfspace (a := 2) (b := 1) (c := -1) (by norm_num) (by norm_num)
      (by norm_num) (fun y hy ↦ ?_) (bp_mem 3) (by norm_num [bp3_inl, bp3_inr])
    obtain ⟨j, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hy
    fin_cases j <;> norm_num [bp0_inl, bp0_inr, bp1_inl, bp1_inr, bp2_inl, bp2_inr,
      bp3_inl, bp3_inr, bp4_inl, bp4_inr]
  · exact absurd rfl hi

private lemma bp_mem_frontier_sub {S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ)}
    (hS : S ⊆ benchmarkFinsetLex) {i : Fin 5} (hi : i ≠ 4) (hx : benchmarkPointLex i ∈ S) :
    benchmarkPointLex i ∈ frontier (Convex.freeDisposabilityHull ℝ (S : Set _)) :=
  ⟨subset_closure (Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hx)),
    fun hint ↦ (bp_mem_frontier_full hi).2 (interior_freeDisposabilityHull_mono
      (Finset.coe_subset.mpr hS) hint)⟩

private lemma ehdStep4_eq_of_union {m : Type*} [DecidableEq (m → ℝ)]
    {A A_S T : Finset (m → ℝ)} (h : ehdStep2 A_S ∪ ehdStep3 A A_S = T) :
    ehdStep4 A A_S = ehdFrontier T ∧ ehdStep4Size A A_S = T.card :=
  ⟨by rw [ehdStep4_def]; refine congrArg ehdFrontier ?_; rw [← h]; exact Finset.ext fun _ ↦ by simp,
   by rw [ehdStep4Size_def]; refine congrArg Finset.card ?_
      rw [← h]; exact Finset.ext fun _ ↦ by simp⟩

private lemma frameFinset_benchmark :
    frameFinset benchmarkFinsetLex =
      (let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
      {benchmarkPointLex 0, benchmarkPointLex 1}) := by
  classical
  have hds := dimSortFrame_benchmark
  have hext (i : Fin 5) (hm : benchmarkPointLex i ∈ dimSortFrame benchmarkFinsetLex) :
      benchmarkPointLex i ∈ frameFinset benchmarkFinsetLex :=
    mem_frameFinset_iff.mpr (dimSortFrame_subset_extremePoints benchmarkFinsetLex
      (Finset.mem_coe.mpr hm))
  have hnot2 : benchmarkPointLex 2 ∉ frameFinset benchmarkFinsetLex := by
    rw [mem_frameFinset_iff, Convex.mem_extremePoints_freeDisposabilityHull_iff]
    rintro ⟨_, hdom⟩; apply hdom
    refine Convex.mem_freeDisposabilityHull_of_le (Convex.mem_freeDisposabilityHull_of_mem
      ⟨Finset.mem_coe.mpr (bp_mem 1), fun h ↦ by
        have := congrFun (Set.mem_singleton_iff.mp h) (toLex (.inl 0))
        norm_num [bp1_inl, bp2_inl] at this⟩)
      (fin1Lex_cases (by norm_num [bp1_inl, bp2_inl]) (by norm_num [bp1_inr, bp2_inr]))
  have hnot3 : benchmarkPointLex 3 ∉ frameFinset benchmarkFinsetLex := by
    rw [mem_frameFinset_iff]; intro hext3
    have ha (i : Fin 5) : benchmarkPointLex i ∈ Convex.freeDisposabilityHull ℝ
        (benchmarkFinsetLex : Set _) :=
      Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr (bp_mem i))
    have hseg :
        benchmarkPointLex 3 ∈ openSegment ℝ (benchmarkPointLex 0) (benchmarkPointLex 1) := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
      ext k; exact fin1Lex_cases (P := fun t ↦ _ = benchmarkPointLex 3 t)
        (by norm_num [bp0_inl, bp1_inl, bp3_inl]) (by norm_num [bp0_inr, bp1_inr, bp3_inr]) k
    have h0 := congrFun (hext3.2 (ha 0) (ha 1) hseg) (toLex (.inl 0))
    norm_num [bp0_inl, bp3_inl] at h0
  have hnot4 : benchmarkPointLex 4 ∉ frameFinset benchmarkFinsetLex := by
    rw [mem_frameFinset_iff]; intro hext4
    exact (Convex.extremePoints_freeDisposabilityHull_subset_frontier
      benchmarkFinsetLex.finite_toSet hext4).2 bp4_mem_interior_full
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hext 0 hds.1) (fun e ↦ e ▸ hext 1 hds.2.1)⟩
  obtain ⟨i, rfl⟩ := mem_benchmarkFinsetLex_iff.mp (frameFinset_subset _ hx)
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl |
    exact absurd hx hnot2 | exact absurd hx hnot3 | exact absurd hx hnot4

/-- Concrete 5-DMU witness running Procedure EHD on `benchmarkFinsetLex` with initializing set
`A_S = {a⁰, a², a⁴}` (`p = 3`) and `F_hat = {a⁰}` (`m̂ = 1`): since `a⁴ = (a⁰ + a²)/2` lies on
`frontier (vrs A_S)`, Step 2 keeps `A_S`, Step 3 detects `{a¹, a³}`, and Step 4 outputs
`{a⁰, a¹, a², a³}`, verifying all Table 2 counts. -/
theorem ehd_benchmark_witness_024 :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A := benchmarkFinsetLex
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
      {benchmarkPointLex 0, benchmarkPointLex 2, benchmarkPointLex 4}
    let F_hat : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 0}
    ehdStep2 A_S = A_S ∧
      ehdStep3 A A_S = {benchmarkPointLex 1, benchmarkPointLex 3} ∧
      ehdStep4 A A_S = {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 2,
        benchmarkPointLex 3} ∧
      ehdStep2Size A_S = 3 ∧ ehdStep2Count A_S F_hat = 2 ∧
      ehdStep3Size A_S = 3 ∧ ehdStep3Count A A_S = 2 ∧
      ehdStep4Size A A_S = 5 ∧ ehdStep4Count A A_S F_hat = 4 ∧
      ehdTotalLPCount A A_S F_hat = 8 ∧ (frameFinset A).card = 2 := by
  intro decEq A A_S F_hat
  have hS_eq : ∀ y ∈ A_S, (1 : ℝ) * y (toLex (.inl 0)) + (1 : ℝ) * y (toLex (.inr 0)) ≤ 0 := by
    intro y hy; simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;>
      norm_num [bp0_inl, bp0_inr, bp2_inl, bp2_inr, bp4_inl, bp4_inr]
  have hstep2 : ehdStep2 A_S = A_S := by
    ext x; simp only [mem_ehdStep2_iff, and_iff_left_iff_imp]; intro hx
    refine mem_frontier_of_halfspace (a := 1) (b := 1) (c := 0) (by norm_num) (by norm_num)
      (by norm_num) hS_eq hx ?_
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      norm_num [bp0_inl, bp0_inr, bp2_inl, bp2_inr, bp4_inl, bp4_inr]
  have hstep3 : ehdStep3 A A_S = {benchmarkPointLex 1, benchmarkPointLex 3} := by
    ext x; simp only [mem_ehdStep3_iff, hstep2, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, hxNotS, _⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ ?_) (fun e ↦ e ▸ ?_)⟩
    · obtain ⟨i, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hxA
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl |
        exact absurd (by simp [A_S]) hxNotS
    · exact ⟨bp_mem 1, by simp [A_S, bp_eq_iff],
        notMem_hull_of_halfspace (by norm_num) (by norm_num) hS_eq (by norm_num [bp1_inl, bp1_inr])⟩
    · exact ⟨bp_mem 3, by simp [A_S, bp_eq_iff],
        notMem_hull_of_halfspace (by norm_num) (by norm_num) hS_eq (by norm_num [bp3_inl, bp3_inr])⟩
  have hU : ehdStep2 A_S ∪ ehdStep3 A A_S = A := by
    rw [hstep2, hstep3]; ext x
    simp only [A_S, A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_benchmarkFinsetLex_iff]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun e ↦ ⟨0, e.symm⟩) (fun h'' ↦ h''.elim
      (fun e ↦ ⟨2, e.symm⟩) (fun e ↦ ⟨4, e.symm⟩))) (fun h' ↦ h'.elim (fun e ↦ ⟨1, e.symm⟩)
      (fun e ↦ ⟨3, e.symm⟩)), fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  obtain ⟨h4_eq, h4_sz⟩ := ehdStep4_eq_of_union hU
  have hstep4 : ehdStep4 A A_S =
      {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 2, benchmarkPointLex 3} := by
    rw [h4_eq]; ext x; simp only [mem_ehdFrontier_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, hxF⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hxA
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
        exact absurd bp4_mem_interior_full hxF.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨bp_mem 0, bp_mem_frontier_full (by decide)⟩
      · exact ⟨bp_mem 1, bp_mem_frontier_full (by decide)⟩
      · exact ⟨bp_mem 2, bp_mem_frontier_full (by decide)⟩
      · exact ⟨bp_mem 3, bp_mem_frontier_full (by decide)⟩
  have hAS_card : A_S.card = 3 := by simp [A_S, bp_eq_iff]
  have hF_card : F_hat.card = 1 := Finset.card_singleton _
  have hS4 : ehdStep4Size A A_S = 5 := h4_sz.trans benchmarkFinsetLex_card
  have hFrame : (frameFinset A).card = 2 := by
    dsimp only [A]; rw [frameFinset_benchmark]
    convert Finset.card_pair (benchmarkPointLex_inj.ne (by decide : (0 : Fin 5) ≠ 1))
  refine ⟨hstep2, hstep3, hstep4, by simp [ehdStep2Size_def, hAS_card],
    by simp [ehdStep2Count_def, hAS_card, hF_card],
    by simp [ehdStep3Size_def, hstep2, hAS_card],
    by simp [ehdStep3Count_def, A, benchmarkFinsetLex_card, hAS_card], hS4,
    by simp [ehdStep4Count_def, hS4, hF_card], by simp [ehdTotalLPCount_def, ehdStep2Count_def,
      ehdStep3Count_def, ehdStep4Count_def, A, benchmarkFinsetLex_card, hAS_card, hF_card, hS4],
    hFrame⟩

/-- Concrete 5-DMU witness demonstrating Step 2 interior pruning, Step 3 frontier discarding, and
Repaired Bullet 5 sharpness: for `A_S = {a¹, a³, a⁴}` (`p = 3`) and `F_hat = {a¹}` (`m̂ = 1`),
Step 2 discards `a⁴ ∈ interior(vrs A_S)` leaving `B^S = {a¹, a³}`, Step 3 discards
`a² ∈ frontier(vrs A_S)` leaving `ext_B^S = {a⁰}`, and Step 4 outputs `{a⁰, a¹, a³}`. Thus
`n - ehdStep4Size = 2`, `(A.filter (· ∈ interior (vrs A_S))).card = 1`, and
`n - ehdStep4Count = 3`. -/
theorem ehd_benchmark_witness_134 :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A := benchmarkFinsetLex
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) :=
      {benchmarkPointLex 1, benchmarkPointLex 3, benchmarkPointLex 4}
    let F_hat : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 1}
    ehdStep2 A_S = {benchmarkPointLex 1, benchmarkPointLex 3} ∧
      ehdStep3 A A_S = {benchmarkPointLex 0} ∧
      ehdStep4 A A_S = {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 3} ∧
      ehdStep2Size A_S = 3 ∧ ehdStep2Count A_S F_hat = 2 ∧
      ehdStep3Size A_S = 2 ∧ ehdStep3Count A A_S = 2 ∧
      ehdStep4Size A A_S = 3 ∧ ehdStep4Count A A_S F_hat = 2 ∧
      A.card - ehdStep4Size A A_S = 2 ∧
      (@Finset.filter _ (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)))
        (Classical.decPred _) A).card = 1 ∧
      A.card - ehdStep4Count A A_S F_hat = 3 := by
  intro decEq A A_S F_hat
  have hAS_sub : A_S ⊆ benchmarkFinsetLex := fun _ hx ↦ by
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact bp_mem _
  have h13_sub : ({benchmarkPointLex 1, benchmarkPointLex 3} : Set _) ⊆ (A_S : Set _) := by
    rintro z (rfl | rfl) <;> exact Finset.mem_coe.mpr (by simp [A_S])
  have h4_int : benchmarkPointLex 4 ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)) :=
    interior_freeDisposabilityHull_mono h13_sub bp4_mem_interior_13
  have hstep2 : ehdStep2 A_S = {benchmarkPointLex 1, benchmarkPointLex 3} := by
    ext x; simp only [mem_ehdStep2_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hxF⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h4_int hxF.2
    · rcases h with rfl | rfl
      · exact ⟨by simp [A_S], bp_mem_frontier_sub hAS_sub (by decide) (by simp [A_S])⟩
      · exact ⟨by simp [A_S], bp_mem_frontier_sub hAS_sub (by decide) (by simp [A_S])⟩
  have hstep3 : ehdStep3 A A_S = {benchmarkPointLex 0} := by
    ext x; simp only [mem_ehdStep3_iff, hstep2, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, hxNotS, hxNotH⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hxA
      fin_cases i
      · rfl
      · exact absurd (by simp [A_S]) hxNotS
      · exfalso; refine hxNotH (Convex.mem_freeDisposabilityHull_of_le
          (Convex.mem_freeDisposabilityHull_of_mem
            (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
          (fin1Lex_cases (by norm_num [bp1_inl, bp2_inl]) (by norm_num [bp1_inr, bp2_inr])))
      · exact absurd (by simp [A_S]) hxNotS
      · exact absurd (by simp [A_S]) hxNotS
    · subst hx
      refine ⟨bp_mem 0, by simp [A_S, bp_eq_iff], ?_⟩
      refine notMem_hull_of_halfspace (a := 1) (b := 0) (c := -(3 / 2 : ℝ))
        (by norm_num) (by norm_num) (fun y hy ↦ ?_) (by norm_num [bp0_inl])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> norm_num [bp1_inl, bp3_inl]
  have hU : ehdStep2 A_S ∪ ehdStep3 A A_S =
      {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 3} := by
    rw [hstep2, hstep3]; ext x; simp [or_left_comm, or_comm]
  obtain ⟨h4_eq, _⟩ := ehdStep4_eq_of_union hU
  have hU_sub : ({benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 3} : Finset _) ⊆
      benchmarkFinsetLex := fun _ h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> exact bp_mem _
  have hstep4 : ehdStep4 A A_S =
      {benchmarkPointLex 0, benchmarkPointLex 1, benchmarkPointLex 3} := by
    rw [h4_eq]; ext x; simp only [mem_ehdFrontier_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxU, _⟩ ↦ hxU, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, bp_mem_frontier_sub hU_sub (by decide) (by simp)⟩
    · exact ⟨Or.inr (Or.inl rfl), bp_mem_frontier_sub hU_sub (by decide) (by simp)⟩
    · exact ⟨Or.inr (Or.inr rfl), bp_mem_frontier_sub hU_sub (by decide) (by simp)⟩
  have hAS_card : A_S.card = 3 := by simp [A_S, bp_eq_iff]
  have h2_card : (ehdStep2 A_S).card = 2 := by
    rw [hstep2]; exact Finset.card_pair (benchmarkPointLex_inj.ne (by decide))
  have h3_card : (ehdStep3 A A_S).card = 1 := by rw [hstep3]; exact Finset.card_singleton _
  have hS4 : ehdStep4Size A A_S = 3 := by rw [ehdStep4Size_eq_add, h2_card, h3_card]
  have hIntFilter : (@Finset.filter _
      (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)))
      (Classical.decPred _) A).card = 1 := by
    have hfilt : @Finset.filter _
        (· ∈ interior (Convex.freeDisposabilityHull ℝ (A_S : Set _)))
        (Classical.decPred _) A = {benchmarkPointLex 4} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hxA, hxInt⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨bp_mem 4, h4_int⟩⟩
      obtain ⟨i, rfl⟩ := mem_benchmarkFinsetLex_iff.mp hxA
      fin_cases i <;> first | rfl | exact absurd (interior_freeDisposabilityHull_mono
        (Finset.coe_subset.mpr hAS_sub) hxInt) (bp_mem_frontier_full (by decide)).2
    rw [hfilt, Finset.card_singleton]
  have hF_card : F_hat.card = 1 := Finset.card_singleton _
  refine ⟨hstep2, hstep3, hstep4, by simp [ehdStep2Size_def, hAS_card],
    by simp [ehdStep2Count_def, hAS_card, hF_card], by simp [ehdStep3Size_def, h2_card],
    by simp [ehdStep3Count_def, A, benchmarkFinsetLex_card, hAS_card], hS4,
    by simp [ehdStep4Count_def, hS4, hF_card], by simp [A, benchmarkFinsetLex_card, hS4],
    hIntFilter, by simp [A, benchmarkFinsetLex_card, ehdStep4Count_def, hS4, hF_card]⟩

/-- Concrete 5-DMU Step 4 obviation witness: initializing EHD with `A_S = {a⁰, a¹}` (the frame
of `benchmarkFinsetLex`) yields `ehdStep3 = ∅` and `ehdStep4 = ehdStep2 = {a⁰, a¹}` even though
the non-extreme boundary points `a²` and `a³` lie outside `A_S`. -/
theorem ehd_benchmark_obviate_step4 :
    let _ := Classical.decEq (Fin 1 ⊕ₗ Fin 1 → ℝ)
    let A := benchmarkFinsetLex
    let A_S : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 0, benchmarkPointLex 1}
    ehdStep3 A A_S = ∅ ∧ ehdStep4 A A_S = ehdStep2 A_S := by
  intro decEq A A_S
  have hsub : A_S ⊆ A := fun _ hx ↦ by
    simp only [A_S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact bp_mem _
  have hframe : frameFinset A = A_S := by
    dsimp only [A, A_S]; rw [frameFinset_benchmark]
  have hExt : extremePoints ℝ (Convex.freeDisposabilityHull ℝ
      (A : Set (Fin 1 ⊕ₗ Fin 1 → ℝ))) ⊆ (A_S : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) := by
    rw [← coe_frameFinset A, hframe]
  have h3 := (ehdStep3_eq_empty_iff hsub).mpr hExt
  exact ⟨h3, ehdStep4_eq_ehdStep2_of_ehdStep3_eq_empty h3⟩

end BenchmarkWitness

end DEA

end Papers.arxiv_2407_15585
