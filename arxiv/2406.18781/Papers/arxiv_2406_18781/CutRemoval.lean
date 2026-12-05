module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pol Puigdemont, Stratis Skoulakis,
   Grigorios Chrysos, Volkan Cevher, "Learning to Remove Cuts in Integer Linear Programming",
   arXiv:2406.18781, https://arxiv.org/abs/2406.18781. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18781.CuttingPlane

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cutting Plane Method with Cut Removal

Formalization of Algorithm 2 (Cutting Plane method with Cut Removal), Corollary 3.1 (invariance
of the optimal integral solution set under arbitrary cut removal when paired with the objective
floor inequality `cᵀ x ≥ ⌈cᵀ x*_k⌉`), monotonic fractional LP bound improvement, greedy look-ahead
removal scores, normalized cutpool quality metrics, and an explicit non-degenerate 2-variable
instantiation from Section 3 and Appendices B.3 and E of Pol Puigdemont, Stratis Skoulakis,
Grigorios Chrysos, and Volkan Cevher, *"Learning to Remove Cuts in Integer Linear Programming"*
(`arXiv:2406.18781`).

## Main declarations

* `Papers.arxiv_2406_18781.objectiveFloorCut`: the integer half-space `(-c, -⌈v⌉)` encoding
  `cᵀ x ≥ ⌈v⌉`.
* `Papers.arxiv_2406_18781.AlgCP2Trace`: execution trace of Algorithm 2 (`alg:CP2`) with full
  cutpool incorporation, cut subset removal `P̂_{k+1} ⊆ P_k ∪ C_k`, and objective floor cut
  insertion.
* `Papers.arxiv_2406_18781.algCP2_fullCutpool_integralOptSet_eq`,
  `Papers.arxiv_2406_18781.algCP2_fullCutpool_ge_singleCut`: full cutpool integral optimality
  invariance and single-cut LP lower bound dominance.
* `Papers.arxiv_2406_18781.algCP2_integralOptSet_eq`,
  `Papers.arxiv_2406_18781.algCP2_integralOptSet_succ_eq`: **Corollary 3.1 (`c:1`)**, proving
  `argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H ∪ P_{k+1}} = argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}` for all `k`.
* `Papers.arxiv_2406_18781.algCP2_fractionalOpt_monotone`: monotonic non-decrease of the
  fractional LP relaxation bound across cut-removal iterations.
* `Papers.arxiv_2406_18781.removalScore`, `Papers.arxiv_2406_18781.normalizedPoolQuality`,
  `Papers.arxiv_2406_18781.normalizedViolation`: greedy removal score (`eq:1`), normalized
  cutpool quality (`M2`), and normalized cut violation (`tab:cut_features`).
* `Papers.arxiv_2406_18781.exists_nondegenerate_algCP2Trace`: concrete 2-variable fractional
  ILP witness demonstrating positive integrality gap, Gomory cut closure, cut removal, and
  preservation of the optimal integral solution.

## Source correspondence

* `tex/sections/3_methodology.tex` (`alg:CP2`, `c:1`, `eq:1`): `objectiveFloorCut`,
  `AlgCP2Trace`, `algCP2_fullCutpool_integralOptSet_eq`, `algCP2_fullCutpool_ge_singleCut`,
  `algCP2_integralOptSet_eq`, `algCP2_fractionalOpt_monotone`, `removalScore`.
* `tex/sections/6_appendix.tex` (`tab:cut_features`, `app:E`): `normalizedViolation`,
  `normalizedPoolQuality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18781

open Matrix

section FloorCutDef

/-- The integer half-space `(-c, -⌈v⌉)` representing the linear lower bound `cᵀ x ≥ ⌈v⌉`
(Algorithm 2, Step 7). -/
noncomputable def objectiveFloorCut {n : Type*} (c : n → ℤ) (v : ℝ) : IntHalfspace n :=
  (-c, -⌈v⌉)

lemma objectiveFloorCut_def {n : Type*} (c : n → ℤ) (v : ℝ) :
    objectiveFloorCut c v = (-c, -⌈v⌉) :=
  rfl

end FloorCutDef

section CutRemovalAlgorithm

variable {n : Type*} [Fintype n]

/-- Membership in `halfspaceSet (objectiveFloorCut c v)` is equivalent to `(⌈v⌉ : ℝ) ≤ c_ℝ ⬝ᵥ x`. -/
lemma mem_halfspaceSet_objectiveFloorCut_iff {c : n → ℤ} {v : ℝ} {x : n → ℝ} :
    x ∈ halfspaceSet (objectiveFloorCut c v) ↔ (⌈v⌉ : ℝ) ≤ intVecToReal c ⬝ᵥ x := by
  have hneg : intVecToReal (-c) ⬝ᵥ x = -(intVecToReal c ⬝ᵥ x) := by
    simp [intVecToReal_apply, dotProduct, Finset.sum_neg_distrib]
  simp only [objectiveFloorCut, mem_halfspaceSet_iff, hneg, Int.cast_neg]
  constructor <;> intro h <;> linarith

/-- Execution trace of the Cutting Plane method with Cut Removal (Algorithm 2, `alg:CP2`), indexed
by iteration `k : ℕ` (`k = 0` corresponds to `P_1 = ∅`). -/
structure AlgCP2Trace (H : Set (IntHalfspace n)) (c : n → ℤ) where
  /-- Active cut pool `P_k` at iteration `k`, starting with `P 0 = ∅`. -/
  P : ℕ → Finset (IntHalfspace n)
  /-- Generated cutpool `C_k` for `(H ∪ P_k, c)` at iteration `k`. -/
  C : ℕ → Finset (IntHalfspace n)
  /-- Fractional LP optimum `x*_k` of `(H ∪ P_k ∪ C_k, c)` at iteration `k`. -/
  xStar : ℕ → (n → ℝ)
  /-- Retained subset `P̂_{k+1} ⊆ P_k ∪ C_k` after cut removal at iteration `k`. -/
  PHat : ℕ → Finset (IntHalfspace n)
  /-- Initial empty cut set `P 0 = ∅`. -/
  P_zero : P 0 = ∅
  /-- Every cut in `C k` is integer-valid for `H ∪ P k`. -/
  C_valid : ∀ k, ∀ cut ∈ C k, IsValidCut (H ∪ (P k : Set (IntHalfspace n))) cut
  /-- `xStar k` is a fractional optimal solution of `(H ∪ P_k ∪ C_k, c)`. -/
  xStar_opt :
    ∀ k,
      IsFractionalOptimal
        (H ∪ (P k : Set (IntHalfspace n)) ∪ (C k : Set (IntHalfspace n))) c (xStar k)
  /-- Cut removal selects a subset `PHat k ⊆ P k ∪ C k`. -/
  PHat_subset : ∀ k, PHat k ⊆ P k ∪ C k
  /-- Next-iteration cut set `P (k + 1) = insert (objectiveFloorCut c (cᵀ xStar k)) (PHat k)`. -/
  P_succ : ∀ k, P (k + 1) = insert (objectiveFloorCut c (intVecToReal c ⬝ᵥ xStar k)) (PHat k)

/-- Incorporating the entire cutpool `C_k` preserves the integer feasible set of `H ∪ P_k`. -/
theorem algCP2_fullCutpool_intFeasibleSet_step {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) :
    intFeasibleSet (H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n))) =
      intFeasibleSet (H ∪ (tr.P k : Set (IntHalfspace n))) := by
  ext x
  simp only [mem_intFeasibleSet_iff, polyhedronOfCuts_union, Set.mem_inter_iff]
  refine ⟨fun ⟨⟨hxHP, _⟩, hxZ⟩ ↦ ⟨hxHP, hxZ⟩, fun ⟨hxHP, hxZ⟩ ↦ ⟨⟨hxHP, ?_⟩, hxZ⟩⟩
  intro cut hcut
  have hxHP' : x ∈ polyhedronOfCuts (H ∪ (tr.P k : Set (IntHalfspace n))) := by
    rw [polyhedronOfCuts_union]
    exact hxHP
  exact tr.C_valid k cut (Finset.mem_coe.mp hcut) x ⟨hxHP', hxZ⟩

/-- Single-step dominance over single-cut addition (`tex/sections/3_methodology.tex:57`):
`min_{x ∈ ℝⁿ} {cᵀ x : x ∈ H ∪ P_k ∪ C_k} ≥ min_{x ∈ ℝⁿ} {cᵀ x : x ∈ H ∪ P_k ∪ {cut}}`
for every `cut ∈ C_k`. -/
theorem algCP2_fullCutpool_ge_singleCut {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) {cut : IntHalfspace n} (hcut : cut ∈ tr.C k)
    {xSingle : n → ℝ}
    (hSingle : IsFractionalOptimal (insert cut (H ∪ (tr.P k : Set (IntHalfspace n)))) c xSingle) :
    intVecToReal c ⬝ᵥ xSingle ≤ intVecToReal c ⬝ᵥ tr.xStar k := by
  have hsub :
      insert cut (H ∪ (tr.P k : Set (IntHalfspace n))) ⊆
        H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n)) := by
    intro h hh
    rcases Set.mem_insert_iff.mp hh with rfl | hhHP
    · exact Or.inr (Finset.mem_coe.mpr hcut)
    · exact Or.inl hhHP
  exact hSingle.2 (tr.xStar k) (polyhedronOfCuts_anti hsub (tr.xStar_opt k).1)

/-- The objective floor cut `cᵀ x ≥ ⌈cᵀ x*_k⌉` is valid for every integer point in
`H ∪ P_k ∪ C_k`. -/
theorem algCP2_objectiveFloorCut_valid_step {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) :
    IsValidCut
      (H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n)))
      (objectiveFloorCut c (intVecToReal c ⬝ᵥ tr.xStar k)) := by
  rintro x ⟨hxHPC, z, rfl⟩
  rw [mem_halfspaceSet_objectiveFloorCut_iff, intVecToReal_dotProduct_intCast, Int.cast_le,
    Int.ceil_le]
  have hle := (tr.xStar_opt k).2 (Pi.intCastAddMonoidHom n z) hxHPC
  rwa [intVecToReal_dotProduct_intCast] at hle

/-- **Corollary 3.1 (`c:1`) — Integer feasible set invariance under cut removal**: at every
iteration `k` of Algorithm 2, `intFeasibleSet (H ∪ P_k) = intFeasibleSet H`. -/
theorem algCP2_intFeasibleSet_eq {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) :
    intFeasibleSet (H ∪ (tr.P k : Set (IntHalfspace n))) = intFeasibleSet H := by
  induction k with
  | zero =>
    simp [tr.P_zero]
  | succ k ih =>
    have hHPC_eq_H :
        intFeasibleSet
          (H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n))) =
          intFeasibleSet H := by
      rw [algCP2_fullCutpool_intFeasibleSet_step tr k, ih]
    have hPHat_sub :
        H ∪ ((tr.PHat k : Finset (IntHalfspace n)) : Set (IntHalfspace n)) ⊆
          H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n)) := by
      intro h hh
      rcases hh with hhH | hhP
      · exact Or.inl (Or.inl hhH)
      · rcases Finset.mem_union.mp (tr.PHat_subset k (Finset.mem_coe.mp hhP)) with hP | hC
        · exact Or.inl (Or.inr (Finset.mem_coe.mpr hP))
        · exact Or.inr (Finset.mem_coe.mpr hC)
    have hPHat_eq_H :
        intFeasibleSet (H ∪ ((tr.PHat k : Finset (IntHalfspace n)) : Set (IntHalfspace n))) =
          intFeasibleSet H := by
      refine Set.Subset.antisymm ?_ ?_
      · exact intFeasibleSet_anti Set.subset_union_left
      · rw [← hHPC_eq_H]
        exact intFeasibleSet_anti hPHat_sub
    have hPsucc :
        H ∪ ((tr.P (k + 1) : Finset (IntHalfspace n)) : Set (IntHalfspace n)) =
          insert (objectiveFloorCut c (intVecToReal c ⬝ᵥ tr.xStar k))
            (H ∪ ((tr.PHat k : Finset (IntHalfspace n)) : Set (IntHalfspace n))) := by
      rw [tr.P_succ k, Finset.coe_insert, Set.union_insert]
    rw [hPsucc]
    ext x
    simp only [mem_intFeasibleSet_iff, mem_polyhedronOfCuts_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨hx, hxZ⟩ ↦ ?_, fun hxH ↦ ?_⟩
    · have hxPHat :
          x ∈ intFeasibleSet
            (H ∪ ((tr.PHat k : Finset (IntHalfspace n)) : Set (IntHalfspace n))) :=
        ⟨fun h hh ↦ hx h (Or.inr hh), hxZ⟩
      rwa [hPHat_eq_H] at hxPHat
    · have hxPHat :
          x ∈ intFeasibleSet
            (H ∪ ((tr.PHat k : Finset (IntHalfspace n)) : Set (IntHalfspace n))) :=
        hPHat_eq_H ▸ hxH
      have hxHPC :
          x ∈ intFeasibleSet
            (H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n))) :=
        hHPC_eq_H ▸ hxH
      refine ⟨?_, hxH.2⟩
      rintro h (rfl | hh)
      · exact algCP2_objectiveFloorCut_valid_step tr k x hxHPC
      · exact hxPHat.1 h hh

/-- **Corollary 3.1 (`c:1`)**: at every iteration `k` of Algorithm 2,
`argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H ∪ P_k} = argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}`. -/
theorem algCP2_integralOptSet_eq {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) :
    integralOptSet (H ∪ (tr.P k : Set (IntHalfspace n))) c = integralOptSet H c :=
  integralOptSet_eq_of_intFeasibleSet_eq c (algCP2_intFeasibleSet_eq tr k)

/-- **Corollary 3.1 (`c:1`, successor form)**:
`argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H ∪ P_{k+1}} = argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}`. -/
theorem algCP2_integralOptSet_succ_eq {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) :
    integralOptSet (H ∪ (tr.P (k + 1) : Set (IntHalfspace n))) c = integralOptSet H c :=
  algCP2_integralOptSet_eq tr (k + 1)

/-- Full cutpool `argmin` invariance (`tex/sections/3_methodology.tex:53`):
`argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H ∪ P_k ∪ C_k} = argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}`. -/
theorem algCP2_fullCutpool_integralOptSet_eq {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) :
    integralOptSet
      (H ∪ (tr.P k : Set (IntHalfspace n)) ∪ (tr.C k : Set (IntHalfspace n))) c =
      integralOptSet H c := by
  refine integralOptSet_eq_of_intFeasibleSet_eq c ?_
  rw [algCP2_fullCutpool_intFeasibleSet_step tr k, algCP2_intFeasibleSet_eq tr k]

/-- **Monotonic LP bound improvement under cut removal** (`tex/sections/3_methodology.tex:64`):
if `xLP_k` and `xLP_{k+1}` are fractional LP optima of `(H ∪ P_k, c)` and `(H ∪ P_{k+1}, c)`,
then `cᵀ xLP_k ≤ cᵀ x*_k ≤ ⌈cᵀ x*_k⌉ ≤ cᵀ xLP_{k+1}`, so `cᵀ xLP_k ≤ cᵀ xLP_{k+1}` even when
cuts from `P_k` are removed in `P̂_{k+1}`. -/
theorem algCP2_fractionalOpt_monotone {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) {xLP_k xLP_next : n → ℝ}
    (hLP_k : IsFractionalOptimal (H ∪ (tr.P k : Set (IntHalfspace n))) c xLP_k)
    (hLP_next : IsFractionalOptimal (H ∪ (tr.P (k + 1) : Set (IntHalfspace n))) c xLP_next) :
    intVecToReal c ⬝ᵥ xLP_k ≤ intVecToReal c ⬝ᵥ tr.xStar k ∧
      (⌈intVecToReal c ⬝ᵥ tr.xStar k⌉ : ℝ) ≤ intVecToReal c ⬝ᵥ xLP_next ∧
      intVecToReal c ⬝ᵥ xLP_k ≤ intVecToReal c ⬝ᵥ xLP_next := by
  have h1 : intVecToReal c ⬝ᵥ xLP_k ≤ intVecToReal c ⬝ᵥ tr.xStar k :=
    hLP_k.2 (tr.xStar k) (polyhedronOfCuts_anti Set.subset_union_left (tr.xStar_opt k).1)
  have hmem_floor :
      objectiveFloorCut c (intVecToReal c ⬝ᵥ tr.xStar k) ∈
        H ∪ ((tr.P (k + 1) : Finset (IntHalfspace n)) : Set (IntHalfspace n)) := by
    rw [tr.P_succ k, Finset.coe_insert]
    exact Or.inr (Set.mem_insert _ _)
  have h2 : (⌈intVecToReal c ⬝ᵥ tr.xStar k⌉ : ℝ) ≤ intVecToReal c ⬝ᵥ xLP_next := by
    rw [← mem_halfspaceSet_objectiveFloorCut_iff]
    exact hLP_next.1 _ hmem_floor
  have hceil : intVecToReal c ⬝ᵥ tr.xStar k ≤ (⌈intVecToReal c ⬝ᵥ tr.xStar k⌉ : ℝ) :=
    Int.le_ceil _
  exact ⟨h1, h2, by linarith⟩

/-- Termination soundness of Algorithm 2 (Step 6): whenever `xStar k ∈ intPoints n`, `xStar k` is
an exact optimal integral solution of the original ILP `(H, c)`. -/
theorem algCP2_optimal_of_mem_intPoints {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) {k : ℕ} (hxInt : tr.xStar k ∈ intPoints n) :
    IsIntegralOptimal H c (tr.xStar k) := by
  have hopt := isIntegralOptimal_of_isFractionalOptimal_of_mem_intPoints (tr.xStar_opt k) hxInt
  have hmem : tr.xStar k ∈ integralOptSet H c := by
    rw [← algCP2_fullCutpool_integralOptSet_eq tr k]
    exact hopt
  exact hmem

/-- Linear constraint budget (`tex/sections/3_methodology.tex:33-38, 62`): if at most `k + 1` cuts
are retained in `PHat k`, then `P (k + 1)` contains at most `k + 2` cuts. -/
theorem algCP2_card_le {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCP2Trace H c) (k : ℕ) (hbudget : (tr.PHat k).card ≤ k + 1) :
    (tr.P (k + 1)).card ≤ k + 2 := by
  classical
  rw [tr.P_succ k]
  exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hbudget)

end CutRemovalAlgorithm

section CutScoringMetrics

/-- Greedy look-ahead removal score `SC(α, β)` (Section 3.1, Eq. `eq:1`): difference between the
LP relaxation value with all cuts `H ∪ P_k ∪ C_k` and with `(α, β)` removed. -/
noncomputable def removalScore (vFull vWithout : ℝ) : ℝ :=
  vFull - vWithout

lemma removalScore_def (vFull vWithout : ℝ) :
    removalScore vFull vWithout = vFull - vWithout :=
  rfl

/-- Removing a single cut enlarges the feasible polyhedron, so `vWithout ≤ vFull` and
`SC(α, β) ≥ 0`. -/
theorem removalScore_nonneg {vFull vWithout : ℝ} (hle : vWithout ≤ vFull) :
    0 ≤ removalScore vFull vWithout :=
  sub_nonneg.mpr hle

/-- Normalized cutpool quality metric `M2` (Appendix E, `tex/sections/6_appendix.tex:215`):
ratio of a cut's bound improvement to the maximum bound improvement across the cutpool. -/
noncomputable def normalizedPoolQuality (vWith vBase vMax : ℝ) : ℝ :=
  (vWith - vBase) / (vMax - vBase)

lemma normalizedPoolQuality_def (vWith vBase vMax : ℝ) :
    normalizedPoolQuality vWith vBase vMax = (vWith - vBase) / (vMax - vBase) :=
  rfl

/-- Whenever `vBase ≤ vWith ≤ vMax` and `vBase < vMax`, the normalized cutpool quality metric `M2`
lies in `[0, 1]`. -/
theorem normalizedPoolQuality_mem_Icc {vWith vBase vMax : ℝ}
    (hlo : vBase ≤ vWith) (hhi : vWith ≤ vMax) (hpos : vBase < vMax) :
    normalizedPoolQuality vWith vBase vMax ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < vMax - vBase := sub_pos.mpr hpos
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, ?_⟩
  rw [normalizedPoolQuality, div_le_one hden]
  linarith

/-- Normalized violation of a cut `(α, β)` at LP solution `x*`:
`max(0, (αᵀ x* - β) / |β|)` (Appendix B.3, Table 1). -/
noncomputable def normalizedViolation {n : Type*} [Fintype n]
    (α : n → ℝ) (β : ℝ) (x : n → ℝ) : ℝ :=
  max 0 ((α ⬝ᵥ x - β) / |β|)

theorem normalizedViolation_nonneg {n : Type*} [Fintype n] (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    0 ≤ normalizedViolation α β x :=
  le_max_left 0 _

end CutScoringMetrics

section NonDegenerateWitness

/-- Concrete 2-variable fractional ILP constraint set:
`x₀ + x₁ ≤ 1`, `x₀ - x₁ ≤ 0`, `-x₀ ≤ 0`, `-x₁ ≤ 0`. -/
def demoConstraints : Finset (IntHalfspace (Fin 2)) :=
  { (![1, 1], 1), (![1, -1], 0), (![-1, 0], 0), (![0, -1], 0) }

/-- Objective vector `c = (-2, -1)` for `demoConstraints`. -/
def demoObjective : Fin 2 → ℤ := ![-2, -1]

/-- Fractional LP optimum `x*_frac = (1/2, 1/2)` of `(demoConstraints, demoObjective)` with
objective value `-3/2`. -/
noncomputable def demoFracOpt : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Integer optimal solution `x*_int = (0, 1)` of `(demoConstraints, demoObjective)` with
objective value `-1`. -/
def demoIntOpt : Fin 2 → ℝ := ![0, 1]

/-- Gomory fractional cut `x₀ ≤ 0` generated from `(1/2)(x₀ + x₁) + (1/2)(x₀ - x₁) = x₀ ≤ 1/2`. -/
def demoGomoryCut : IntHalfspace (Fin 2) := (![1, 0], 0)

private lemma demoFracOpt_notMem_intPoints : demoFracOpt ∉ intPoints (Fin 2) := by
  rw [mem_intPoints_iff]
  push Not
  refine ⟨0, fun z hz ↦ ?_⟩
  have hz0 : (z : ℝ) = 1 / 2 := by simpa [demoFracOpt] using hz
  have hlt1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
  have hgt0 : ((0 : ℤ) : ℝ) < (z : ℝ) := by simp only [Int.cast_zero]; linarith
  have h1 : z < 1 := Int.cast_lt.mp hlt1
  have h0 : 0 < z := Int.cast_lt.mp hgt0
  omega

private lemma demoFracOpt_isFractionalOptimal :
    IsFractionalOptimal
      (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective demoFracOpt := by
  refine ⟨?_, ?_⟩
  · intro h hh
    simp only [demoConstraints, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hh
    rcases hh with rfl | rfl | rfl | rfl <;>
      simp [demoFracOpt, intVecToReal_apply, dotProduct, Fin.sum_univ_two]; norm_num
  · intro y hy
    have hy1 : y 0 + y 1 ≤ 1 := by
      simpa [demoConstraints, intVecToReal_apply, dotProduct, Fin.sum_univ_two] using
        hy (![1, 1], 1) (by simp [demoConstraints])
    have hy2 : y 0 - y 1 ≤ 0 := by
      simpa [demoConstraints, intVecToReal_apply, dotProduct, Fin.sum_univ_two] using
        hy (![1, -1], 0) (by simp [demoConstraints])
    simp only [demoObjective, demoFracOpt, intVecToReal_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg,
      Int.cast_ofNat, Int.cast_one]
    linarith

private lemma demoGomoryCut_isValidCut :
    IsValidCut (demoConstraints : Set (IntHalfspace (Fin 2))) demoGomoryCut := by
  rintro x ⟨hxH, z, rfl⟩
  have hy1 : (z 0 : ℝ) + (z 1 : ℝ) ≤ 1 := by
    simpa [demoConstraints, intVecToReal_apply, dotProduct, Fin.sum_univ_two] using
      hxH (![1, 1], 1) (by simp [demoConstraints])
  have hy2 : (z 0 : ℝ) - (z 1 : ℝ) ≤ 0 := by
    simpa [demoConstraints, intVecToReal_apply, dotProduct, Fin.sum_univ_two] using
      hxH (![1, -1], 0) (by simp [demoConstraints])
  have hz0 : z 0 ≤ 0 := by
    have hlt1 : (z 0 : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
    have hlt1Z : z 0 < 1 := Int.cast_lt.mp hlt1
    omega
  simp only [demoGomoryCut, mem_halfspaceSet_iff, intVecToReal_apply, dotProduct, Fin.sum_univ_two,
    Pi.intCastAddMonoidHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero,
    Int.cast_nonpos]
  exact hz0

private lemma demoIntOpt_isFractionalOptimal_withCut :
    IsFractionalOptimal
      ((demoConstraints : Set (IntHalfspace (Fin 2))) ∪ ∅ ∪
        (({demoGomoryCut} : Finset (IntHalfspace (Fin 2))) : Set _))
      demoObjective demoIntOpt := by
  refine ⟨?_, ?_⟩
  · intro h hh
    simp only [Set.union_empty, Set.mem_union, Finset.mem_coe, demoConstraints,
      Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with (rfl | rfl | rfl | rfl) | rfl <;>
      simp [demoIntOpt, demoGomoryCut, intVecToReal_apply, dotProduct, Fin.sum_univ_two]
  · intro y hy
    have hy1 : y 0 + y 1 ≤ 1 := by
      have hmem : (![1, 1], 1) ∈
          (demoConstraints : Set (IntHalfspace (Fin 2))) ∪ ∅ ∪
            (({demoGomoryCut} : Finset (IntHalfspace (Fin 2))) : Set _) := by
        simp [demoConstraints]
      simpa [intVecToReal_apply, dotProduct, Fin.sum_univ_two] using hy (![1, 1], 1) hmem
    have hyCut : y 0 ≤ 0 := by
      have hmem : demoGomoryCut ∈
          (demoConstraints : Set (IntHalfspace (Fin 2))) ∪ ∅ ∪
            (({demoGomoryCut} : Finset (IntHalfspace (Fin 2))) : Set _) := by
        simp
      simpa [demoGomoryCut, intVecToReal_apply, dotProduct, Fin.sum_univ_two] using
        hy demoGomoryCut hmem
    simp only [demoObjective, demoIntOpt, intVecToReal_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg,
      Int.cast_ofNat, Int.cast_one, mul_zero, mul_one, zero_add]
    linarith

private lemma demoIntOpt_isIntegralOptimal :
    IsIntegralOptimal (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective demoIntOpt := by
  have h1 := demoIntOpt_isFractionalOptimal_withCut
  have h2 :
      IsFractionalOptimal
        (insert demoGomoryCut (demoConstraints : Set (IntHalfspace (Fin 2))))
        demoObjective demoIntOpt := by
    convert h1 using 1
    ext h
    simp
  have hopt :=
    isIntegralOptimal_of_isFractionalOptimal_of_mem_intPoints h2
      ⟨![0, 1], by ext i; fin_cases i <;> simp [demoIntOpt]⟩
  have hmem :
      demoIntOpt ∈ integralOptSet (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective := by
    rw [← integralOptSet_insert_eq_of_isValidCut demoObjective demoGomoryCut_isValidCut]
    exact hopt
  exact hmem

/-- **Non-degenerate intended-domain sanity witness**: on the 2-variable fractional ILP
`(demoConstraints, demoObjective)`, the initial LP optimum `(1/2, 1/2)` is non-integral with
strictly positive integrality gap `1/2 > 0`, the Gomory cut `x₀ ≤ 0` closes the gap (`IGC = 1`),
and a valid `AlgCP2Trace` exists in which the Gomory cut is removed (`PHat k = ∅`) and replaced
solely by the objective floor cut `objectiveFloorCut demoObjective (-1)`, preserving the exact
integral optimal solution `(0, 1)` across all iterations. -/
theorem exists_nondegenerate_algCP2Trace :
    ∃ (tr : AlgCP2Trace (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective),
      demoFracOpt ∉ intPoints (Fin 2) ∧
      IsFractionalOptimal (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective demoFracOpt ∧
      IsIntegralOptimal (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective demoIntOpt ∧
      integralityGap demoObjective demoIntOpt demoFracOpt = 1 / 2 ∧
      integralityGapClosure demoObjective demoIntOpt demoFracOpt demoIntOpt = 1 ∧
      ∀ k,
        tr.PHat k = ∅ ∧
        integralOptSet
          ((demoConstraints : Set (IntHalfspace (Fin 2))) ∪ (tr.P (k + 1) : Set _))
          demoObjective =
          integralOptSet (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective := by
  let Pseq : ℕ → Finset (IntHalfspace (Fin 2))
    | 0 => ∅
    | _ + 1 => {objectiveFloorCut demoObjective (intVecToReal demoObjective ⬝ᵥ demoIntOpt)}
  let tr : AlgCP2Trace (demoConstraints : Set (IntHalfspace (Fin 2))) demoObjective :=
    { P := Pseq
      C := fun _ ↦ {demoGomoryCut}
      xStar := fun _ ↦ demoIntOpt
      PHat := fun _ ↦ ∅
      P_zero := rfl
      C_valid := by
        intro k cut hcut
        rw [Finset.mem_singleton] at hcut
        subst hcut
        exact fun x hx ↦
          demoGomoryCut_isValidCut x (intFeasibleSet_anti Set.subset_union_left hx)
      xStar_opt := by
        intro k
        refine ⟨?_, ?_⟩
        · intro h hh
          rcases hh with (hhH | hhP) | hhC
          · exact demoIntOpt_isFractionalOptimal_withCut.1 h (Or.inl (Or.inl hhH))
          · cases k with
            | zero => simp [Pseq] at hhP
            | succ k =>
              simp only [Pseq, Finset.coe_singleton, Set.mem_singleton_iff] at hhP
              subst hhP
              rw [mem_halfspaceSet_objectiveFloorCut_iff]
              have hval : intVecToReal demoObjective ⬝ᵥ demoIntOpt = -1 := by
                simp [demoObjective, demoIntOpt, intVecToReal_apply, dotProduct, Fin.sum_univ_two]
              rw [hval]
              norm_num
          · exact demoIntOpt_isFractionalOptimal_withCut.1 h (Or.inr hhC)
        · intro y hy
          refine demoIntOpt_isFractionalOptimal_withCut.2 y ?_
          intro h hh
          rcases hh with (hhH | hhP) | hhC
          · exact hy h (Or.inl (Or.inl hhH))
          · simp at hhP
          · exact hy h (Or.inr hhC)
      PHat_subset := fun _ ↦ Finset.empty_subset _
      P_succ := fun _ ↦ rfl }
  have hgap : integralityGap demoObjective demoIntOpt demoFracOpt = 1 / 2 := by
    simp [integralityGap_def, demoObjective, demoIntOpt, demoFracOpt, intVecToReal_apply,
      dotProduct, Fin.sum_univ_two]
  have higc : integralityGapClosure demoObjective demoIntOpt demoFracOpt demoIntOpt = 1 := by
    have hgap0 : integralityGap demoObjective demoIntOpt demoIntOpt = 0 := sub_self _
    rw [integralityGapClosure_def, hgap0, sub_zero, div_self]
    rw [hgap]
    norm_num
  exact ⟨tr, demoFracOpt_notMem_intPoints, demoFracOpt_isFractionalOptimal,
    demoIntOpt_isIntegralOptimal, hgap, higc,
    fun k ↦ ⟨rfl, algCP2_integralOptSet_succ_eq tr k⟩⟩

end NonDegenerateWitness

end Papers.arxiv_2406_18781
