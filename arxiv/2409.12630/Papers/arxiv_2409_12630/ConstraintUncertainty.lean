module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Constraint Uncertainty in Robust $K$-Adaptability

Formalization of Section 4 (before Section 4.1) of Jannis Kurtz, *"Bounding the Optimal Number
of Policies for Robust K-Adaptability"*, `arXiv:2409.12630v2`
(`main.tex`, lines 305--491).

## Main declarations

- **Order and feasibility bridges (`OrderAndFeasibility`)**:
  `twoStageConstrInnerVal_le_kAdaptConstrInnerVal`, `kAdaptConstrInnerVal_le_of_le`,
  `kAdaptConstrInnerVal_antitone`, `twoStageConstrOptVal_le_kAdaptConstrOptVal`,
  `kAdaptConstrOptVal_le_of_le`, `kAdaptConstrOptVal_antitone`,
  `twoStageConstrInnerVal_eq_top_iff_not_isConstrFeasible`,
  `kAdaptConstrInnerVal_eq_top_iff_not_isKAdaptConstrFeasible`,
  `isFeasible_closure_of_mem_feasibleSecondStageOn`,
  `mem_feasibleSecondStageOn_of_exists_isFeasible`,
  `feasibleSecondStageOn_nonempty_of_isRecourseStable`.
- **General recourse-stable cover bound (`thm:num_policies_generalcover`)**:
  `twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_cover`,
  `twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible`,
  `twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover`,
  `isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible`,
  `isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover`.
- **Uncertainty-independent objective (`rem:objective_independent_of_uncertainty`)**:
  `twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_obj_indep`,
  `twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible`,
  `twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep`,
  `isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep_feasible`,
  `isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep`.
- **Constraint-wise uncertainty and fixed recourse (Corollary, `main.tex:471-490`)**:
  `ConstrWiseSystem`, `constrWiseObj`, `constrWiseTwoStageInnerVal`, `constrWiseTwoStageOptVal`,
  `constrWiseKAdaptInnerVal`, `constrWiseKAdaptOptVal`, `IsConstrWiseTwoStageOptimal`,
  `IsConstrWiseKAdaptOptimal`, `exists_worstCase_constrWise`,
  `constrWiseTwoStageInnerVal_eq_deterministic`, `constrWiseKAdaptInnerVal_eq_deterministic`,
  `constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_one`,
  `constrWiseTwoStageOptVal_eq_kAdaptOptVal_one`,
  `isConstrWiseTwoStageOptimal_iff_isConstrWiseKAdaptOptimal_one`, `ConstrWiseSystem.ofAffine`,
  `isConstrWiseTwoStageOptimal_ofAffine_iff_kAdapt_one`.

## Source correspondence

- `main.tex:305-348`: `(2RO-C)`, `(k-ARO-C)`, infeasibility (`⊤`), and recourse stability.
- `main.tex:349-442`: closure feasibility, sequence
  approximation on boundary scenarios `ξ ∈ closure (D i) \ D i`, epigraph Helly support
  reduction via `exists_subset_isMinOn_concave_epigraph`, and the `min (R * (n_ξ + 1)) |Y₀|`
  threshold. Notice that `Convex ℝ (D i)` inside `IsRecourseStable` already provides convexity
  of each `closure (D i)` without explicitly invoking convexity of `U`.
- `main.tex:446-453`: single-policy
  selection per recourse-stable region when `g` is independent of `ξ`, tightening the threshold
  to `min R |Y₀|`.
- `main.tex:471-490` (Corollary): constraint-wise uncertainty with fixed recourse reduces to a
  deterministic worst-case scenario `ξ̄` per first-stage `x`, yielding `k = 1` equivalence.

## Formalization Notes

None for the results in this section.
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace
open Filter Topology

/-! ### 1. `EReal` Order, Monotonicity, and Feasibility Bridges -/

section OrderAndFeasibility

/-- For any uncertainty set `U`, second-stage set `Yx`, objective `f`, and policy count `k`,
the two-stage `(2RO-C)` inner value never exceeds the `k`-adaptability `(k-ARO-C)` inner value.
-/
theorem twoStageConstrInnerVal_le_kAdaptConstrInnerVal {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal) (k : ℕ) :
    twoStageConstrInnerVal U Yx f ≤ kAdaptConstrInnerVal U Yx f k := by
  rw [twoStageConstrInnerVal_def, kAdaptConstrInnerVal_def]
  refine le_iInf₂ fun y hy ↦ iSup₂_le fun ξ hξ ↦ le_iSup₂_of_le ξ hξ ?_
  exact le_iInf fun i ↦ iInf₂_le (y i) (hy i)

/-- Monotonicity of `kAdaptConstrInnerVal` in `k` when `1 ≤ s ≤ k`. -/
theorem kAdaptConstrInnerVal_le_of_le {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal)
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    kAdaptConstrInnerVal U Yx f k ≤ kAdaptConstrInnerVal U Yx f s := by
  rw [kAdaptConstrInnerVal_def, kAdaptConstrInnerVal_def]
  refine le_iInf₂ fun y hy ↦ ?_
  let idx0 : Fin s := ⟨0, hs⟩
  let y' : Fin k → Y := fun j ↦ if hj : j.1 < s then y ⟨j.1, hj⟩ else y idx0
  have hy' : ∀ j : Fin k, y' j ∈ Yx := fun j ↦ by
    dsimp only [y']
    split_ifs
    · exact hy _
    · exact hy idx0
  refine iInf₂_le_of_le y' hy' (iSup₂_le fun ξ hξ ↦ le_iSup₂_of_le ξ hξ ?_)
  refine le_iInf fun i ↦ ?_
  have hik : i.1 < k := lt_of_lt_of_le i.2 hsk
  have hval : y' ⟨i.1, hik⟩ = y i := by
    dsimp only [y']
    simp [i.2]
  exact hval ▸ iInf_le (fun j : Fin k ↦ f (y' j) ξ) ⟨i.1, hik⟩

/-- Antitonicity of `kAdaptConstrInnerVal` for all `s ≤ k` when `U` is nonempty (note that
when `U = ∅`, `Yx = ∅`, and `s = 0 < k`, `kAdaptConstrInnerVal ∅ ∅ f 0 = ⊥ < ⊤`). -/
theorem kAdaptConstrInnerVal_antitone {Y : Type*} {n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU : U.Nonempty) (Yx : Set Y)
    (f : Y → EuclidVec n_ξ → EReal) {s k : ℕ} (hsk : s ≤ k) :
    kAdaptConstrInnerVal U Yx f k ≤ kAdaptConstrInnerVal U Yx f s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have htop : kAdaptConstrInnerVal U Yx f 0 = ⊤ := by
      rw [kAdaptConstrInnerVal_def]
      obtain ⟨ξ₀, hξ₀⟩ := hU
      refine eq_top_iff.mpr (le_iInf₂ fun y _ ↦ le_iSup₂_of_le ξ₀ hξ₀ ?_)
      simp
    exact htop ▸ le_top
  · exact kAdaptConstrInnerVal_le_of_le U Yx f hs hsk

/-- The optimal value of `(2RO-C)` is at most the optimal value of `(k-ARO-C)`. -/
theorem twoStageConstrOptVal_le_kAdaptConstrOptVal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (k : ℕ) :
    twoStageConstrOptVal X U Yset f ≤ kAdaptConstrOptVal X U Yset f k := by
  rw [twoStageConstrOptVal_def, kAdaptConstrOptVal_def]
  exact le_iInf₂ fun x hx ↦
    iInf₂_le_of_le x hx (twoStageConstrInnerVal_le_kAdaptConstrInnerVal U (Yset x) (f x) k)

/-- Monotonicity of `kAdaptConstrOptVal` in `k` when `1 ≤ s ≤ k`. -/
theorem kAdaptConstrOptVal_le_of_le {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    kAdaptConstrOptVal X U Yset f k ≤ kAdaptConstrOptVal X U Yset f s := by
  rw [kAdaptConstrOptVal_def, kAdaptConstrOptVal_def]
  exact le_iInf₂ fun x hx ↦
    iInf₂_le_of_le x hx (kAdaptConstrInnerVal_le_of_le U (Yset x) (f x) hs hsk)

/-- Antitonicity of `kAdaptConstrOptVal` for all `s ≤ k` when `U` is nonempty. -/
theorem kAdaptConstrOptVal_antitone {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) {U : Set (EuclidVec n_ξ)} (hU : U.Nonempty) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) {s k : ℕ} (hsk : s ≤ k) :
    kAdaptConstrOptVal X U Yset f k ≤ kAdaptConstrOptVal X U Yset f s := by
  rw [kAdaptConstrOptVal_def, kAdaptConstrOptVal_def]
  exact le_iInf₂ fun x hx ↦
    iInf₂_le_of_le x hx (kAdaptConstrInnerVal_antitone hU (Yset x) (f x) hsk)

/-- Infeasibility of `x` in `(2RO-C)` forces the inner worst-case value to equal `⊤`. -/
theorem twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    (hinf : ¬ IsConstrFeasible sys U Yset x) :
    twoStageConstrInnerVal U (Yset x) (constrObj g sys x) = ⊤ := by
  rw [isConstrFeasible_iff] at hinf
  push Not at hinf
  obtain ⟨ξ, hξU, hno⟩ := hinf
  rw [twoStageConstrInnerVal_def]
  refine eq_top_iff.mpr (le_iSup₂_of_le ξ hξU (le_iInf₂ fun y hy ↦ ?_))
  rw [constrObj_of_not_isFeasible (hno y hy)]

/-- When `Yset x` is finite and `g x y` is bounded above on `U` for each `y ∈ Yset x`,
feasibility of `x` in `(2RO-C)` implies a strict upper bound `< ⊤` on the inner value. -/
theorem twoStageConstrInnerVal_lt_top_of_isConstrFeasible {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    (hY_fin : (Yset x).Finite) (hbdd : ∀ y ∈ Yset x, BddAbove ((g x y) '' U))
    (hfeas : IsConstrFeasible sys U Yset x) :
    twoStageConstrInnerVal U (Yset x) (constrObj g sys x) < ⊤ := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨ξ₀, hξ₀⟩
  · simp [twoStageConstrInnerVal_def]
  · obtain ⟨y₀, hy₀, -⟩ := isConstrFeasible_iff.mp hfeas ξ₀ hξ₀
    have hY_ne : hY_fin.toFinset.Nonempty := (hY_fin.toFinset_nonempty).mpr ⟨y₀, hy₀⟩
    let M : ℝ := hY_fin.toFinset.sup' hY_ne (fun y ↦ sSup ((g x y) '' U))
    have hM_bound : ∀ y ∈ Yset x, ∀ ξ ∈ U, g x y ξ ≤ M := by
      intro y hy ξ hξ
      have hy_fin : y ∈ hY_fin.toFinset := hY_fin.mem_toFinset.mpr hy
      have h1 : g x y ξ ≤ sSup ((g x y) '' U) :=
        le_csSup (hbdd y hy) ⟨ξ, hξ, rfl⟩
      have h2 : sSup ((g x y) '' U) ≤ M :=
        Finset.le_sup' (fun w ↦ sSup ((g x w) '' U)) hy_fin
      exact h1.trans h2
    have hle : twoStageConstrInnerVal U (Yset x) (constrObj g sys x) ≤ (M : EReal) := by
      rw [twoStageConstrInnerVal_def]
      refine iSup₂_le fun ξ hξ ↦ ?_
      obtain ⟨y, hy, hyf⟩ := isConstrFeasible_iff.mp hfeas ξ hξ
      refine iInf₂_le_of_le y hy ?_
      rw [constrObj_of_isFeasible hyf, EReal.coe_le_coe_iff]
      exact hM_bound y hy ξ hξ
    exact lt_of_le_of_lt hle (EReal.coe_lt_top M)

/-- Exact characterization of `(2RO-C)` inner infeasibility via `⊤` under compactness of `U`,
finiteness of `Y(x)`, and continuity of `g`. -/
theorem twoStageConstrInnerVal_eq_top_iff_not_isConstrFeasible {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    (hU_comp : IsCompact U) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    (hY_fin : (Yset x).Finite) (hg : ∀ y ∈ Yset x, ContinuousOn (g x y) U) :
    twoStageConstrInnerVal U (Yset x) (constrObj g sys x) = ⊤ ↔
      ¬ IsConstrFeasible sys U Yset x := by
  constructor
  · intro htop hfeas
    have hlt := twoStageConstrInnerVal_lt_top_of_isConstrFeasible g hY_fin
      (fun y hy ↦ (hU_comp.image_of_continuousOn (hg y hy)).bddAbove) hfeas
    exact hlt.ne htop
  · exact twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible g

/-- Infeasibility of `x` in `(k-ARO-C)` forces the `k`-adaptability inner value to equal `⊤`. -/
theorem kAdaptConstrInnerVal_eq_top_of_not_isKAdaptConstrFeasible {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {k : ℕ} {x : EuclidVec n_x}
    (hinf : ¬ IsKAdaptConstrFeasible sys U Yset k x) :
    kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) k = ⊤ := by
  rw [isKAdaptConstrFeasible_iff] at hinf
  push Not at hinf
  rw [kAdaptConstrInnerVal_def]
  refine eq_top_iff.mpr (le_iInf₂ fun y hy ↦ ?_)
  obtain ⟨ξ, hξU, hno⟩ := hinf y hy
  refine le_iSup₂_of_le ξ hξU (le_iInf fun i ↦ ?_)
  rw [constrObj_of_not_isFeasible (hno i)]

/-- Exact characterization of `(k-ARO-C)` inner infeasibility via `⊤` under compactness of `U`
and continuity of `g`. -/
theorem kAdaptConstrInnerVal_eq_top_iff_not_isKAdaptConstrFeasible {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    (hU_comp : IsCompact U) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {k : ℕ} {x : EuclidVec n_x}
    (hg : ∀ y ∈ Yset x, ContinuousOn (g x y) U) :
    kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) k = ⊤ ↔
      ¬ IsKAdaptConstrFeasible sys U Yset k x := by
  constructor
  · intro htop hfeas
    rw [isKAdaptConstrFeasible_iff] at hfeas
    obtain ⟨y, hy_mem, hy_cov⟩ := hfeas
    rcases U.eq_empty_or_nonempty with rfl | hU_ne
    · have hle : kAdaptConstrInnerVal ∅ (Yset x) (constrObj g sys x) k ≤ ⊥ := by
        rw [kAdaptConstrInnerVal_def]
        exact iInf₂_le_of_le y hy_mem (by simp)
      rw [htop] at hle
      exact absurd hle (by simp)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨ξ₀, hξ₀⟩ := hU_ne
        obtain ⟨i₀, -⟩ := hy_cov ξ₀ hξ₀
        exact Fin.elim0 i₀
      · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        let M : ℝ := (Finset.univ : Finset (Fin k)).sup' Finset.univ_nonempty
          fun i ↦ sSup ((g x (y i)) '' U)
        have hle : kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) k ≤ (M : EReal) := by
          rw [kAdaptConstrInnerVal_def]
          refine iInf₂_le_of_le y hy_mem (iSup₂_le fun ξ hξ ↦ ?_)
          obtain ⟨i, hi⟩ := hy_cov ξ hξ
          refine iInf_le_of_le i ?_
          rw [constrObj_of_isFeasible hi, EReal.coe_le_coe_iff]
          have hbdd := (hU_comp.image_of_continuousOn (hg (y i) (hy_mem i))).bddAbove
          exact (le_csSup hbdd ⟨ξ, hξ, rfl⟩).trans
            (Finset.le_sup' (fun j ↦ sSup ((g x (y j)) '' U)) (Finset.mem_univ i))
        have hlt := lt_of_le_of_lt hle (EReal.coe_lt_top M)
        exact hlt.ne htop
  · exact kAdaptConstrInnerVal_eq_top_of_not_isKAdaptConstrFeasible g

/-- Every second-stage decision `y ∈ Y_D(x)` remains feasible on the closure `closure D`. -/
theorem isFeasible_closure_of_mem_feasibleSecondStageOn {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x}
    {D : Set (EuclidVec n_ξ)} {y : Fin n_y → ℤ}
    (hy : y ∈ feasibleSecondStageOn sys Yset x D) :
    ∀ ξ ∈ closure D, sys.IsFeasible x y ξ := by
  have hsub : D ⊆ {ξ : EuclidVec n_ξ | sys.IsFeasible x y ξ} := fun ξ hξ ↦
    (mem_feasibleSecondStageOn_iff.mp hy).2 ξ hξ
  exact closure_minimal hsub (sys.isClosed_isFeasible x y)

/-- Under recourse stability on `D`, feasibility of `y ∈ Y(x)` at a single scenario `ξ ∈ D`
places `y` in `Y_D(x) = feasibleSecondStageOn sys Yset x D`. -/
theorem mem_feasibleSecondStageOn_of_exists_isFeasible {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x}
    {D : Set (EuclidVec n_ξ)} (hD : IsRecourseStable sys U Yset x D)
    {y : Fin n_y → ℤ} (hy : y ∈ Yset x) {ξ : EuclidVec n_ξ} (hξ : ξ ∈ D)
    (hfeas : sys.IsFeasible x y ξ) :
    y ∈ feasibleSecondStageOn sys Yset x D := by
  have hmem : y ∈ {w ∈ Yset x | ∃ ξ' ∈ D, sys.IsFeasible x w ξ'} := ⟨hy, ξ, hξ, hfeas⟩
  rw [(isRecourseStable_iff.mp hD).2.2] at hmem
  exact mem_feasibleSecondStageOn_iff.mpr hmem

/-- If `x` is feasible for `(2RO-C)` and `D` is nonempty and recourse-stable, then `Y_D(x)` is
nonempty. -/
theorem feasibleSecondStageOn_nonempty_of_isRecourseStable {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x}
    {D : Set (EuclidVec n_ξ)} (hx : IsConstrFeasible sys U Yset x)
    (hD_ne : D.Nonempty) (hD_stab : IsRecourseStable sys U Yset x D) :
    (feasibleSecondStageOn sys Yset x D).Nonempty := by
  obtain ⟨ξ, hξD⟩ := hD_ne
  have hξU : ξ ∈ U := (isRecourseStable_iff.mp hD_stab).1 hξD
  obtain ⟨y, hy, hfeas⟩ := isConstrFeasible_iff.mp hx ξ hξU
  exact ⟨y, mem_feasibleSecondStageOn_of_exists_isFeasible hD_stab hy hξD hfeas⟩

/-- When `U` is closed and each `D i` is recourse-stable (hence `D i ⊆ U`), covering `U` by
`⋃ i, closure (D i)` is equivalent to `⋃ i, closure (D i) = U`. -/
theorem iUnion_closure_eq_of_isRecourseStable {n_x n_y n_ξ m R : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    (hU_closed : IsClosed U) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x}
    {D : Fin R → Set (EuclidVec n_ξ)} (hD : ∀ i, IsRecourseStable sys U Yset x (D i))
    (hcov : U ⊆ ⋃ i, closure (D i)) :
    (⋃ i, closure (D i)) = U := by
  refine Set.Subset.antisymm ?_ hcov
  exact Set.iUnion_subset fun i ↦ closure_minimal (isRecourseStable_iff.mp (hD i)).1 hU_closed

end OrderAndFeasibility

/-! ### 2. General Recourse-Stable Cover Bound (`thm:num_policies_generalcover`) -/

section GeneralCoverTheorem

private lemma continuousOn_finset_inf' {n : ℕ} {α : Type*}
    (W : Finset α) (hW : W.Nonempty) (φ : α → EuclidVec n → ℝ)
    {C : Set (EuclidVec n)} (hφ : ∀ y ∈ W, ContinuousOn (φ y) C) :
    ContinuousOn (fun ξ ↦ W.inf' hW (fun y ↦ φ y ξ)) C := by
  have hfun : (fun ξ ↦ W.inf' hW (fun y ↦ φ y ξ)) =
      W.inf' hW (fun y ξ ↦ φ y ξ) := by
    ext ξ
    exact (Finset.inf'_apply hW (fun y ξ' ↦ φ y ξ') ξ).symm
  rw [hfun]
  exact Finset.inf'_induction (p := fun g ↦ ContinuousOn g C) hW (fun y ξ ↦ φ y ξ)
    (fun _ hf _ hg ↦ ContinuousOn.inf hf hg) hφ

private lemma kAdaptConstrInnerVal_le_twoStageConstrInnerVal_of_card_le {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) {Yx : Set Y} (hYx_fin : Yx.Finite) (hYx_ne : Yx.Nonempty)
    (f : Y → EuclidVec n_ξ → EReal) {k : ℕ} (hk : hYx_fin.toFinset.card ≤ k) :
    kAdaptConstrInnerVal U Yx f k ≤ twoStageConstrInnerVal U Yx f := by
  classical
  let W : Finset Y := hYx_fin.toFinset
  have hW_ne : W.Nonempty := hYx_fin.toFinset_nonempty.mpr hYx_ne
  let e : Fin W.card ≃ W := W.equivFin.symm
  obtain ⟨y₀, hy₀⟩ := hW_ne
  let yBar : Fin k → Y := fun j ↦
    if hj : j.1 < W.card then (e ⟨j.1, hj⟩).1 else y₀
  have hyBar_Yx : ∀ j : Fin k, yBar j ∈ Yx := fun j ↦ by
    dsimp only [yBar]
    split_ifs
    · exact hYx_fin.mem_toFinset.mp (e _).2
    · exact hYx_fin.mem_toFinset.mp hy₀
  have hyBar_surj : ∀ y ∈ Yx, ∃ j : Fin k, yBar j = y := fun y hy ↦ by
    let idx := e.symm ⟨y, hYx_fin.mem_toFinset.mpr hy⟩
    have hjk : idx.1 < k := lt_of_lt_of_le idx.2 hk
    refine ⟨⟨idx.1, hjk⟩, ?_⟩
    dsimp only [yBar]
    simp [idx.2, idx]
  rw [kAdaptConstrInnerVal_def, twoStageConstrInnerVal_def]
  refine iInf₂_le_of_le yBar hyBar_Yx (iSup₂_le fun ξ hξU ↦ le_iSup₂_of_le ξ hξU ?_)
  refine le_iInf₂ fun y hyYx ↦ ?_
  obtain ⟨j, rfl⟩ := hyBar_surj y hyYx
  exact iInf_le (fun j' : Fin k ↦ f (yBar j') ξ) j

private lemma kAdaptConstrInnerVal_le_of_finset_cover {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    {k : ℕ} {I : Finset (Fin n_y → ℤ)} (hI_sub : (I : Set (Fin n_y → ℤ)) ⊆ Yset x)
    (hI_ne : I.Nonempty) (hI_card : I.card ≤ k) {V : EReal}
    (hcov : ∀ ξ ∈ U, ∃ y ∈ I, constrObj g sys x y ξ ≤ V) :
    kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) k ≤ V := by
  classical
  let e : Fin I.card ≃ I := I.equivFin.symm
  obtain ⟨y₀, hy₀⟩ := hI_ne
  let yBar : Fin k → (Fin n_y → ℤ) := fun j ↦
    if hj : j.1 < I.card then (e ⟨j.1, hj⟩).1 else y₀
  have hyBar_I : ∀ j : Fin k, yBar j ∈ I := fun j ↦ by
    dsimp only [yBar]
    split_ifs
    · exact (e _).2
    · exact hy₀
  have hyBar_surj : ∀ y ∈ I, ∃ j : Fin k, yBar j = y := fun y hy ↦ by
    let idx := e.symm ⟨y, hy⟩
    have hjk : idx.1 < k := lt_of_lt_of_le idx.2 hI_card
    refine ⟨⟨idx.1, hjk⟩, ?_⟩
    dsimp only [yBar]
    simp [idx.2, idx]
  rw [kAdaptConstrInnerVal_def]
  refine iInf₂_le_of_le yBar (fun j ↦ hI_sub (hyBar_I j)) (iSup₂_le fun ξ hξ ↦ ?_)
  obtain ⟨y, hyI, hyV⟩ := hcov ξ hξ
  obtain ⟨j, rfl⟩ := hyBar_surj y hyI
  exact (iInf_le (fun j' : Fin k ↦ constrObj g sys x (yBar j') ξ) j).trans hyV

private lemma closure_region_support_bound {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    (hU_comp : IsCompact U) {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    (hY_fin : (Yset x).Finite)
    (hg_cont : ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    (hx_feas : IsConstrFeasible sys U Yset x)
    {D : Set (EuclidVec n_ξ)} (hD_ne : D.Nonempty) (hD_stab : IsRecourseStable sys U Yset x D) :
    ∃ I₀ : Finset (Fin n_y → ℤ),
      (I₀ : Set (Fin n_y → ℤ)) ⊆ feasibleSecondStageOn sys Yset x D ∧
      I₀.Nonempty ∧ I₀.card ≤ n_ξ + 1 ∧
      ∀ ξ ∈ closure D, ∃ y ∈ I₀,
        constrObj g sys x y ξ ≤ twoStageConstrInnerVal U (Yset x) (constrObj g sys x) := by
  let C : Set (EuclidVec n_ξ) := closure D
  have hD_sub : D ⊆ U := (isRecourseStable_iff.mp hD_stab).1
  have hD_conv : Convex ℝ D := (isRecourseStable_iff.mp hD_stab).2.1
  have hC_sub : C ⊆ U := closure_minimal hD_sub hU_comp.isClosed
  have hC_comp : IsCompact C := hU_comp.of_isClosed_subset isClosed_closure hC_sub
  have hC_conv : Convex ℝ C := hD_conv.closure
  have hC_ne : C.Nonempty := hD_ne.closure
  have hYD_fin : (feasibleSecondStageOn sys Yset x D).Finite :=
    hY_fin.subset fun y hy ↦ (mem_feasibleSecondStageOn_iff.mp hy).1
  have hYD_ne : (feasibleSecondStageOn sys Yset x D).Nonempty :=
    feasibleSecondStageOn_nonempty_of_isRecourseStable hx_feas hD_ne hD_stab
  let W : Finset (Fin n_y → ℤ) := hYD_fin.toFinset
  have hW_ne : W.Nonempty := hYD_fin.toFinset_nonempty.mpr hYD_ne
  have hW_sub_YD : (W : Set (Fin n_y → ℤ)) ⊆ feasibleSecondStageOn sys Yset x D := by
    intro y hy
    exact hYD_fin.mem_toFinset.mp (Finset.mem_coe.mp hy)
  have hW_sub_Yx : ∀ y ∈ W, y ∈ Yset x := fun y hy ↦
    (mem_feasibleSecondStageOn_iff.mp (hYD_fin.mem_toFinset.mp hy)).1
  let ψ : EuclidVec n_ξ → ℝ := fun ξ ↦ W.inf' hW_ne (fun y ↦ g x y ξ)
  have hψ_cont : ContinuousOn ψ C :=
    continuousOn_finset_inf' W hW_ne (g x) fun y hy ↦
      (hg_cont y (hW_sub_Yx y hy)).mono hC_sub
  obtain ⟨ξStar, hξStar_C, hξStar_max⟩ := hC_comp.exists_isMaxOn hC_ne hψ_cont
  let zStar : ℝ := ψ ξStar
  have hz_le : ∀ y ∈ W, zStar ≤ g x y ξStar := fun y hy ↦
    Finset.inf'_le (fun w ↦ g x w ξStar) hy
  have hz_max : ∀ ξ ∈ C, ∀ z : ℝ, (∀ y ∈ W, z ≤ g x y ξ) → z ≤ zStar := by
    intro ξ hξC z hzW
    exact (Finset.le_inf'_iff hW_ne (fun w ↦ g x w ξ)).mpr hzW |>.trans (hξStar_max hξC)
  have hz_val_le :
      (zStar : EReal) ≤ twoStageConstrInnerVal U (Yset x) (constrObj g sys x) := by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hξStar_C
    have hV_lt_top : twoStageConstrInnerVal U (Yset x) (constrObj g sys x) < ⊤ :=
      twoStageConstrInnerVal_lt_top_of_isConstrFeasible g hY_fin
        (fun y hy ↦ (hU_comp.image_of_continuousOn (hg_cont y hy)).bddAbove) hx_feas
    have hu_bound : ∀ t : ℕ,
        (ψ (u t) : EReal) ≤ twoStageConstrInnerVal U (Yset x) (constrObj g sys x) := by
      intro t
      rw [twoStageConstrInnerVal_def]
      refine le_iSup₂_of_le (u t) (hD_sub (hu_mem t)) (le_iInf₂ fun y hy ↦ ?_)
      by_cases hfeas : sys.IsFeasible x y (u t)
      · have hyW : y ∈ W := hYD_fin.mem_toFinset.mpr
          (mem_feasibleSecondStageOn_of_exists_isFeasible hD_stab hy (hu_mem t) hfeas)
        rw [constrObj_of_isFeasible hfeas, EReal.coe_le_coe_iff]
        exact Finset.inf'_le (fun w ↦ g x w (u t)) hyW
      · rw [constrObj_of_not_isFeasible hfeas]
        exact le_top
    have hbot_lt_V : ⊥ < twoStageConstrInnerVal U (Yset x) (constrObj g sys x) :=
      (EReal.bot_lt_coe (ψ (u 0))).trans_le (hu_bound 0)
    have hV_coe :
        ((twoStageConstrInnerVal U (Yset x) (constrObj g sys x)).toReal : EReal) =
          twoStageConstrInnerVal U (Yset x) (constrObj g sys x) :=
      EReal.coe_toReal hV_lt_top.ne hbot_lt_V.ne'
    have hu_real : ∀ t : ℕ,
        ψ (u t) ≤ (twoStageConstrInnerVal U (Yset x) (constrObj g sys x)).toReal := by
      intro t
      have h := hu_bound t
      rw [← hV_coe, EReal.coe_le_coe_iff] at h
      exact h
    have hψ_tendsto : Tendsto (fun t ↦ ψ (u t)) atTop (𝓝 zStar) :=
      (hψ_cont.continuousWithinAt hξStar_C).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
          (Eventually.of_forall fun t ↦ subset_closure (hu_mem t)))
    have hz_real : zStar ≤ (twoStageConstrInnerVal U (Yset x) (constrObj g sys x)).toReal :=
      le_of_tendsto hψ_tendsto (Eventually.of_forall hu_real)
    rw [← hV_coe, EReal.coe_le_coe_iff]
    exact hz_real
  obtain ⟨I₀, hI₀W, hI₀_ne, hI₀_card, hI₀_sup⟩ :=
    exists_subset_isMinOn_concave_epigraph hC_conv W (g x)
      (fun y hy ↦ (hg_conc y (hW_sub_Yx y hy)).subset hC_sub hC_conv)
      hξStar_C hz_le hz_max
  refine ⟨I₀, (Finset.coe_subset.mpr hI₀W).trans hW_sub_YD, hI₀_ne, hI₀_card, fun ξ hξC ↦ ?_⟩
  let zξ : ℝ := I₀.inf' hI₀_ne (fun y ↦ g x y ξ)
  have hzξ_le : zξ ≤ zStar := hI₀_sup ξ hξC zξ fun y hy ↦ Finset.inf'_le (fun w ↦ g x w ξ) hy
  obtain ⟨y, hyI₀, hy_eq⟩ := Finset.exists_mem_eq_inf' hI₀_ne (fun w ↦ g x w ξ)
  have hyYD : y ∈ feasibleSecondStageOn sys Yset x D :=
    hW_sub_YD (Finset.mem_coe.mpr (hI₀W hyI₀))
  have hy_feas : sys.IsFeasible x y ξ :=
    isFeasible_closure_of_mem_feasibleSecondStageOn hyYD ξ hξC
  refine ⟨y, hyI₀, ?_⟩
  rw [constrObj_of_isFeasible hy_feas]
  have hgy : (g x y ξ : EReal) ≤ (zStar : EReal) :=
    EReal.coe_le_coe_iff.mpr (hy_eq ▸ hzξ_le)
  exact hgy.trans hz_val_le

/-- **Theorem (`\label{thm:num_policies_generalcover}`, inner equality)**: for a fixed
first-stage decision `x` covered by `R` recourse-stable regions `D i` (`U ⊆ ⋃ i, closure (D i)`),
`k ≥ min (R * (n_ξ + 1)) Y₀.ncard` ensures exact equality of the `(2RO-C)` and `(k-ARO-C)` inner
values. -/
theorem twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_cover {n_x n_y n_ξ m R : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    (hYx : Yset x ⊆ Y₀)
    (hg_cont : ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    (D : Fin R → Set (EuclidVec n_ξ))
    (hD : ∀ i : Fin R, IsRecourseStable sys U Yset x (D i))
    (hcov : U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min (R * (n_ξ + 1)) Y₀.ncard ≤ k) :
    twoStageConstrInnerVal U (Yset x) (constrObj g sys x) =
      kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) k := by
  classical
  refine le_antisymm (twoStageConstrInnerVal_le_kAdaptConstrInnerVal U (Yset x) _ k) ?_
  by_cases hx_feas : IsConstrFeasible sys U Yset x
  · have hY₀_fin : Y₀.Finite := finite_of_isBounded_intToEuclid hY₀
    have hYx_fin : (Yset x).Finite := hY₀_fin.subset hYx
    obtain ⟨ξ₀, hξ₀U⟩ := hU_ne
    obtain ⟨y₀, hy₀, -⟩ := isConstrFeasible_iff.mp hx_feas ξ₀ hξ₀U
    have hYx_ne : (Yset x).Nonempty := ⟨y₀, hy₀⟩
    rcases le_total Y₀.ncard (R * (n_ξ + 1)) with hY_le | hR_le
    · have hkY : Y₀.ncard ≤ k := (min_eq_right hY_le) ▸ hk
      have hkYx : hYx_fin.toFinset.card ≤ k := by
        rw [← Set.ncard_eq_toFinset_card (Yset x) hYx_fin]
        exact (Set.ncard_le_ncard hYx hY₀_fin).trans hkY
      exact kAdaptConstrInnerVal_le_twoStageConstrInnerVal_of_card_le U hYx_fin hYx_ne _ hkYx
    · have hkR : R * (n_ξ + 1) ≤ k := (min_eq_left hR_le) ▸ hk
      let hEx : ∀ i : Fin R, (D i).Nonempty →
          ∃ I₀ : Finset (Fin n_y → ℤ),
            (I₀ : Set (Fin n_y → ℤ)) ⊆ feasibleSecondStageOn sys Yset x (D i) ∧
            I₀.Nonempty ∧ I₀.card ≤ n_ξ + 1 ∧
            ∀ ξ ∈ closure (D i), ∃ y ∈ I₀,
              constrObj g sys x y ξ ≤ twoStageConstrInnerVal U (Yset x) (constrObj g sys x) :=
        fun i hDi ↦ closure_region_support_bound hU_comp g hYx_fin hg_cont hg_conc hx_feas hDi
          (hD i)
      let I_fun : Fin R → Finset (Fin n_y → ℤ) := fun i ↦
        if hDi : (D i).Nonempty then (hEx i hDi).choose else ∅
      let I_all : Finset (Fin n_y → ℤ) := Finset.univ.biUnion I_fun
      have hI_all_sub : (I_all : Set (Fin n_y → ℤ)) ⊆ Yset x := by
        intro y hy
        simp only [I_all, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ,
          Set.mem_iUnion, exists_true_left] at hy
        obtain ⟨i, hyi⟩ := hy
        by_cases hDi : (D i).Nonempty
        · have hsub := (hEx i hDi).choose_spec.1
          have hyi' : y ∈ I_fun i := hyi
          simp only [I_fun, hDi, ↓reduceDIte] at hyi'
          exact (mem_feasibleSecondStageOn_iff.mp (hsub hyi')).1
        · simp [I_fun, hDi] at hyi
      have hI_all_card : I_all.card ≤ k := by
        calc
          I_all.card ≤ ∑ i : Fin R, (I_fun i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin R, (n_ξ + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hDi : (D i).Nonempty
              · simpa [I_fun, hDi] using (hEx i hDi).choose_spec.2.2.1
              · simp [I_fun, hDi]
          _ = R * (n_ξ + 1) := by simp
          _ ≤ k := hkR
      have hI_all_ne : I_all.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hξ₀U)
        have hDi₀ : (D i₀).Nonempty := by
          by_contra hnot
          rw [Set.not_nonempty_iff_eq_empty] at hnot
          simp [hnot] at hi₀
        obtain ⟨y, hy⟩ := (hEx i₀ hDi₀).choose_spec.2.1
        refine ⟨y, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
        simpa [I_fun, hDi₀] using hy
      refine kAdaptConstrInnerVal_le_of_finset_cover g hI_all_sub hI_all_ne hI_all_card ?_
      intro ξ hξU
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hξU)
      have hDi : (D i).Nonempty := by
        by_contra hnot
        rw [Set.not_nonempty_iff_eq_empty] at hnot
        simp [hnot] at hi
      obtain ⟨y, hyi, hy_le⟩ := (hEx i hDi).choose_spec.2.2.2 ξ hi
      refine ⟨y, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩, hy_le⟩
      simpa [I_fun, hDi] using hyi
  · rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible g hx_feas]
    exact le_top

/-- Optimal value equality for `(2RO-C)` and `(k-ARO-C)` when every `(2RO-C)`-feasible
first-stage decision `x ∈ X` admits an `R`-element recourse-stable cover. -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible {n_x n_y n_ξ m R : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    (hcover : ∀ x ∈ X, IsConstrFeasible sys U Yset x →
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min (R * (n_ξ + 1)) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj g sys) =
      kAdaptConstrOptVal X U Yset (constrObj g sys) k := by
  refine le_antisymm (twoStageConstrOptVal_le_kAdaptConstrOptVal X U Yset _ k) ?_
  rw [kAdaptConstrOptVal_def, twoStageConstrOptVal_def]
  refine le_iInf₂ fun x hx ↦ iInf₂_le_of_le x hx ?_
  by_cases hx_feas : IsConstrFeasible sys U Yset x
  · obtain ⟨D, hD, hcov⟩ := hcover x hx hx_feas
    exact (twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_cover hU_ne hU_comp hY₀ g
      (hYx x hx) (hg_cont x hx) (hg_conc x hx) D hD hcov hk).ge
  · rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible g hx_feas]
    exact le_top

/-- **Theorem (`\label{thm:num_policies_generalcover}`, optimal value)**: equality of `(2RO-C)`
and `(k-ARO-C)` optimal values when every `x ∈ X` admits an `R`-element recourse-stable cover
and `k ≥ min (R * (n_ξ + 1)) Y₀.ncard`. -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover {n_x n_y n_ξ m R : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    (hcover : ∀ x ∈ X, ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min (R * (n_ξ + 1)) Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj g sys) =
      kAdaptConstrOptVal X U Yset (constrObj g sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx
    hg_cont hg_conc (fun x hx _ ↦ hcover x hx) hk

/-- Equivalence of optimal first-stage solutions between `(2RO-C)` and `(k-ARO-C)` when every
`(2RO-C)`-feasible `x ∈ X` admits an `R`-element recourse-stable cover. -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible {n_x n_y n_ξ m R : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    (hcover : ∀ x ∈ X, IsConstrFeasible sys U Yset x →
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min (R * (n_ξ + 1)) Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj g sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj g sys) k x := by
  have hopt := twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible X hU_ne hU_comp hY₀ g
    hYx hg_cont hg_conc hcover hk
  simp only [isTwoStageConstrOptimal_iff, isKAdaptConstrOptimal_iff]
  refine and_congr_right fun hx ↦ ?_
  have hinner : twoStageConstrInnerVal U (Yset x) (constrObj g sys x) =
      kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) k := by
    by_cases hx_feas : IsConstrFeasible sys U Yset x
    · obtain ⟨D, hD, hcov⟩ := hcover x hx hx_feas
      exact twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_cover hU_ne hU_comp hY₀ g
        (hYx x hx) (hg_cont x hx) (hg_conc x hx) D hD hcov hk
    · refine le_antisymm (twoStageConstrInnerVal_le_kAdaptConstrInnerVal U (Yset x) _ k) ?_
      rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible g hx_feas]
      exact le_top
  rw [hinner, hopt]

/-- **Theorem**: for `k ≥ min (R * (n_ξ + 1)) Y₀.ncard`,
a first-stage decision `x` is optimal for `(2RO-C)` if and only if it is optimal for `(k-ARO-C)`.
-/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover {n_x n_y n_ξ m R : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    (hcover : ∀ x ∈ X, ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min (R * (n_ξ + 1)) Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj g sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj g sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible X hU_ne hU_comp hY₀ g hYx
    hg_cont hg_conc (fun x hx _ ↦ hcover x hx) hk x

end GeneralCoverTheorem

/-! ### 3. Uncertainty-Independent Objective (`rem:objective_independent_of_uncertainty`) -/

section ObjectiveIndependent

/-- **Remark (`\label{rem:objective_independent_of_uncertainty}`, inner equality)**: when `g` is
independent of `ξ`, each nonempty recourse-stable region `D i` requires only a single minimizer
of `gBar x` over `Y_{D_i}(x)`, tightening the threshold to `k ≥ min R Y₀.ncard`. -/
theorem twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_obj_indep {n_x n_y n_ξ m R : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) {x : EuclidVec n_x}
    (hYx : Yset x ⊆ Y₀)
    (D : Fin R → Set (EuclidVec n_ξ))
    (hD : ∀ i : Fin R, IsRecourseStable sys U Yset x (D i))
    (hcov : U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min R Y₀.ncard ≤ k) :
    twoStageConstrInnerVal U (Yset x) (constrObj (fun x y _ ↦ gBar x y) sys x) =
      kAdaptConstrInnerVal U (Yset x) (constrObj (fun x y _ ↦ gBar x y) sys x) k := by
  classical
  let g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ := fun x' y _ ↦ gBar x' y
  refine le_antisymm (twoStageConstrInnerVal_le_kAdaptConstrInnerVal U (Yset x) _ k) ?_
  by_cases hx_feas : IsConstrFeasible sys U Yset x
  · have hY₀_fin : Y₀.Finite := finite_of_isBounded_intToEuclid hY₀
    have hYx_fin : (Yset x).Finite := hY₀_fin.subset hYx
    obtain ⟨ξ₀, hξ₀U⟩ := hU_ne
    obtain ⟨y₀, hy₀, -⟩ := isConstrFeasible_iff.mp hx_feas ξ₀ hξ₀U
    have hYx_ne : (Yset x).Nonempty := ⟨y₀, hy₀⟩
    rcases le_total Y₀.ncard R with hY_le | hR_le
    · have hkY : Y₀.ncard ≤ k := (min_eq_right hY_le) ▸ hk
      have hkYx : hYx_fin.toFinset.card ≤ k := by
        rw [← Set.ncard_eq_toFinset_card (Yset x) hYx_fin]
        exact (Set.ncard_le_ncard hYx hY₀_fin).trans hkY
      exact kAdaptConstrInnerVal_le_twoStageConstrInnerVal_of_card_le U hYx_fin hYx_ne _ hkYx
    · have hkR : R ≤ k := (min_eq_left hR_le) ▸ hk
      have hEx : ∀ i : Fin R, (D i).Nonempty →
          ∃ y_i : Fin n_y → ℤ,
            y_i ∈ feasibleSecondStageOn sys Yset x (D i) ∧
            ∀ ξ ∈ closure (D i),
              constrObj g sys x y_i ξ ≤ twoStageConstrInnerVal U (Yset x) (constrObj g sys x) := by
        intro i hDi
        have hYD_fin : (feasibleSecondStageOn sys Yset x (D i)).Finite :=
          hYx_fin.subset fun y hy ↦ (mem_feasibleSecondStageOn_iff.mp hy).1
        have hYD_ne : (feasibleSecondStageOn sys Yset x (D i)).Nonempty :=
          feasibleSecondStageOn_nonempty_of_isRecourseStable hx_feas hDi (hD i)
        let Wi : Finset (Fin n_y → ℤ) := hYD_fin.toFinset
        have hWi_ne : Wi.Nonempty := hYD_fin.toFinset_nonempty.mpr hYD_ne
        obtain ⟨y_i, hy_i_mem, hy_i_min⟩ := Wi.exists_min_image (gBar x) hWi_ne
        have hy_i_YD : y_i ∈ feasibleSecondStageOn sys Yset x (D i) :=
          hYD_fin.mem_toFinset.mp hy_i_mem
        obtain ⟨ξ_i, hξ_iD⟩ := hDi
        have hξ_iU : ξ_i ∈ U := (isRecourseStable_iff.mp (hD i)).1 hξ_iD
        have hval_le :
            (gBar x y_i : EReal) ≤ twoStageConstrInnerVal U (Yset x) (constrObj g sys x) := by
          rw [twoStageConstrInnerVal_def]
          refine le_iSup₂_of_le ξ_i hξ_iU (le_iInf₂ fun y hyYx ↦ ?_)
          by_cases hfeas : sys.IsFeasible x y ξ_i
          · have hyWi : y ∈ Wi := hYD_fin.mem_toFinset.mpr
              (mem_feasibleSecondStageOn_of_exists_isFeasible (hD i) hyYx hξ_iD hfeas)
            rw [constrObj_of_isFeasible hfeas, EReal.coe_le_coe_iff]
            exact hy_i_min y hyWi
          · rw [constrObj_of_not_isFeasible hfeas]
            exact le_top
        refine ⟨y_i, hy_i_YD, fun ξ hξC ↦ ?_⟩
        have hy_feas : sys.IsFeasible x y_i ξ :=
          isFeasible_closure_of_mem_feasibleSecondStageOn hy_i_YD ξ hξC
        rw [constrObj_of_isFeasible hy_feas]
        exact hval_le
      let I_fun : Fin R → Finset (Fin n_y → ℤ) := fun i ↦
        if hDi : (D i).Nonempty then {(hEx i hDi).choose} else ∅
      let I_all : Finset (Fin n_y → ℤ) := Finset.univ.biUnion I_fun
      have hI_all_sub : (I_all : Set (Fin n_y → ℤ)) ⊆ Yset x := by
        intro y hy
        simp only [I_all, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ,
          Set.mem_iUnion, exists_true_left] at hy
        obtain ⟨i, hyi⟩ := hy
        by_cases hDi : (D i).Nonempty
        · simp only [I_fun, hDi, ↓reduceDIte, Finset.mem_singleton] at hyi
          rw [hyi]
          exact (mem_feasibleSecondStageOn_iff.mp (hEx i hDi).choose_spec.1).1
        · simp [I_fun, hDi] at hyi
      have hI_all_card : I_all.card ≤ k := by
        calc
          I_all.card ≤ ∑ i : Fin R, (I_fun i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin R, 1 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hDi : (D i).Nonempty
              · simp [I_fun, hDi]
              · simp [I_fun, hDi]
          _ = R := by simp
          _ ≤ k := hkR
      have hI_all_ne : I_all.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hξ₀U)
        have hDi₀ : (D i₀).Nonempty := by
          by_contra hnot
          rw [Set.not_nonempty_iff_eq_empty] at hnot
          simp [hnot] at hi₀
        refine ⟨(hEx i₀ hDi₀).choose, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
        simp [I_fun, hDi₀]
      refine kAdaptConstrInnerVal_le_of_finset_cover g hI_all_sub hI_all_ne hI_all_card ?_
      intro ξ hξU
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hξU)
      have hDi : (D i).Nonempty := by
        by_contra hnot
        rw [Set.not_nonempty_iff_eq_empty] at hnot
        simp [hnot] at hi
      refine ⟨(hEx i hDi).choose, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩,
        (hEx i hDi).choose_spec.2 ξ hi⟩
      simp [I_fun, hDi]
  · rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible g hx_feas]
    exact le_top

/-- Optimal value equality for uncertainty-independent objectives when every `(2RO-C)`-feasible
`x ∈ X` admits an `R`-element recourse-stable cover and `k ≥ min R Y₀.ncard`. -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible {n_x n_y n_ξ m R : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hcover : ∀ x ∈ X, IsConstrFeasible sys U Yset x →
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min R Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) =
      kAdaptConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k := by
  refine le_antisymm (twoStageConstrOptVal_le_kAdaptConstrOptVal X U Yset _ k) ?_
  rw [kAdaptConstrOptVal_def, twoStageConstrOptVal_def]
  refine le_iInf₂ fun x hx ↦ iInf₂_le_of_le x hx ?_
  by_cases hx_feas : IsConstrFeasible sys U Yset x
  · obtain ⟨D, hD, hcov⟩ := hcover x hx hx_feas
    exact (twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_obj_indep hU_ne hY₀ gBar
      (hYx x hx) D hD hcov hk).ge
  · rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible _ hx_feas]
    exact le_top

/-- Optimal value equality for uncertainty-independent objectives under a general cover
(`k ≥ min R Y₀.ncard`). -/
theorem twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep {n_x n_y n_ξ m R : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hcover : ∀ x ∈ X, ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min R Y₀.ncard ≤ k) :
    twoStageConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) =
      kAdaptConstrOptVal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun x hx _ ↦ hcover x hx) hk

/-- Optimality equivalence for uncertainty-independent objectives when every `(2RO-C)`-feasible
`x ∈ X` admits an `R`-element recourse-stable cover and `k ≥ min R Y₀.ncard`. -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep_feasible
    {n_x n_y n_ξ m R : ℕ} (X : Set (EuclidVec n_x))
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hcover : ∀ x ∈ X, IsConstrFeasible sys U Yset x →
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min R Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k x := by
  have hopt := twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible X hU_ne hY₀ gBar
    hYx hcover hk
  simp only [isTwoStageConstrOptimal_iff, isKAdaptConstrOptimal_iff]
  refine and_congr_right fun hx ↦ ?_
  have hinner :
      twoStageConstrInnerVal U (Yset x) (constrObj (fun x y _ ↦ gBar x y) sys x) =
        kAdaptConstrInnerVal U (Yset x) (constrObj (fun x y _ ↦ gBar x y) sys x) k := by
    by_cases hx_feas : IsConstrFeasible sys U Yset x
    · obtain ⟨D, hD, hcov⟩ := hcover x hx hx_feas
      exact twoStageConstrInnerVal_eq_kAdaptConstrInnerVal_of_obj_indep hU_ne hY₀ gBar
        (hYx x hx) D hD hcov hk
    · refine le_antisymm (twoStageConstrInnerVal_le_kAdaptConstrInnerVal U (Yset x) _ k) ?_
      rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible _ hx_feas]
      exact le_top
  rw [hinner, hopt]

/-- **Remark**: when `g` is independent of
`ξ`, `k ≥ min R Y₀.ncard` ensures optimality equivalence between `(2RO-C)` and `(k-ARO-C)`. -/
theorem isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep
    {n_x n_y n_ξ m R : ℕ} (X : Set (EuclidVec n_x))
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hcover : ∀ x ∈ X, ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ i : Fin R, IsRecourseStable sys U Yset x (D i)) ∧ U ⊆ ⋃ i : Fin R, closure (D i))
    {k : ℕ} (hk : min R Y₀.ncard ≤ k) (x : EuclidVec n_x) :
    IsTwoStageConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) x ↔
      IsKAdaptConstrOptimal X U Yset (constrObj (fun x y _ ↦ gBar x y) sys) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep_feasible X hU_ne hY₀ gBar hYx
    (fun x hx _ ↦ hcover x hx) hk x

end ObjectiveIndependent

/-! ### 4. Constraint-Wise Uncertainty and Fixed-Recourse Corollary (`main.tex:471-490`) -/

section ConstraintWiseFixedRecourse

/-- Constraint-wise uncertain fixed-recourse constraint system
`⟪a_i(ξ^i), x⟫ + ⟪b_i, y⟫ ≥ h_i(ξ^i)` for `i : Fin m`, where each constraint `i` has an
independent uncertainty vector `ξ^i ∈ U₀ ⊆ EuclidVec d`. -/
@[ext]
structure ConstrWiseSystem (n_x n_y d m : ℕ) where
  /-- First-stage coefficient vector `a_i(ξ^i) ∈ ℝ^{n_x}` for each constraint `i`. -/
  a : Fin m → EuclidVec d → EuclidVec n_x
  /-- Fixed-recourse second-stage vector `b_i ∈ ℝ^{n_y}` for each constraint `i`. -/
  b : Fin m → EuclidVec n_y
  /-- Right-hand side `h_i(ξ^i) ∈ ℝ` for each constraint `i`. -/
  h : Fin m → EuclidVec d → ℝ

namespace ConstrWiseSystem

variable {n_x n_y d m : ℕ}

/-- Second-stage feasibility of `(x, y)` under constraint-wise scenarios `ξ : Fin m → EuclidVec d`:
`a_i(ξ^i)^⊤ x + b_i^⊤ y ≥ h_i(ξ^i)` for all `i : Fin m`. -/
def IsFeasible (cw : ConstrWiseSystem n_x n_y d m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : Fin m → EuclidVec d) : Prop :=
  ∀ i : Fin m, cw.h i (ξ i) ≤ ⟪cw.a i (ξ i), x⟫ + ⟪cw.b i, intToEuclid y⟫

lemma isFeasible_def (cw : ConstrWiseSystem n_x n_y d m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : Fin m → EuclidVec d) :
    cw.IsFeasible x y ξ =
      (∀ i : Fin m, cw.h i (ξ i) ≤ ⟪cw.a i (ξ i), x⟫ + ⟪cw.b i, intToEuclid y⟫) := by
  simp only [IsFeasible]

@[simp]
lemma isFeasible_iff (cw : ConstrWiseSystem n_x n_y d m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : Fin m → EuclidVec d) :
    cw.IsFeasible x y ξ ↔
      ∀ i : Fin m, cw.h i (ξ i) ≤ ⟪cw.a i (ξ i), x⟫ + ⟪cw.b i, intToEuclid y⟫ :=
  isFeasible_def cw x y ξ ▸ Iff.rfl

/-- Construct a `ConstrWiseSystem` from an `AffineConstrSystem` with fixed recourse by letting
each constraint `i` take its own uncertain vector `ξ^i ∈ EuclidVec d`. -/
noncomputable def ofAffine (sys : AffineConstrSystem n_x n_y d m) :
    ConstrWiseSystem n_x n_y d m where
  a i ξ := WithLp.toLp 2 (fun j ↦ sys.evalA ξ i j)
  b i := WithLp.toLp 2 (fun j ↦ sys.B0 i j)
  h i ξ := sys.evalH ξ i

lemma ofAffine_def (sys : AffineConstrSystem n_x n_y d m) :
    ofAffine sys = {
      a := fun i ξ ↦ WithLp.toLp 2 (fun j ↦ sys.evalA ξ i j),
      b := fun i ↦ WithLp.toLp 2 (fun j ↦ sys.B0 i j),
      h := fun i ξ ↦ sys.evalH ξ i
    } := by
  simp only [ofAffine]

@[simp]
lemma ofAffine_a_apply (sys : AffineConstrSystem n_x n_y d m)
    (i : Fin m) (ξ : EuclidVec d) (j : Fin n_x) :
    (ofAffine sys).a i ξ j = sys.evalA ξ i j := by
  simp only [ofAffine]

@[simp]
lemma ofAffine_b_apply (sys : AffineConstrSystem n_x n_y d m)
    (i : Fin m) (j : Fin n_y) :
    (ofAffine sys).b i j = sys.B0 i j := by
  simp only [ofAffine]

@[simp]
lemma ofAffine_h_apply (sys : AffineConstrSystem n_x n_y d m)
    (i : Fin m) (ξ : EuclidVec d) :
    (ofAffine sys).h i ξ = sys.evalH ξ i := by
  simp only [ofAffine]

theorem ofAffine_isFeasible_iff (sys : AffineConstrSystem n_x n_y d m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : Fin m → EuclidVec d) :
    (ofAffine sys).IsFeasible x y ξ ↔
      ∀ l : Fin m, sys.evalH (ξ l) l ≤
        (sys.evalA (ξ l) *ᵥ x.ofLp) l + (sys.B0 *ᵥ (intToEuclid y).ofLp) l := by
  rw [isFeasible_iff]
  refine forall_congr' fun l ↦ ?_
  rw [ofAffine_h_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    ofAffine_a_apply, ofAffine_b_apply]
  have hA : (∑ j : Fin n_x, x.ofLp j * sys.evalA (ξ l) l j) =
      ∑ j : Fin n_x, sys.evalA (ξ l) l j * x.ofLp j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hB : (∑ j : Fin n_y, (intToEuclid y).ofLp j * sys.B0 l j) =
      ∑ j : Fin n_y, sys.B0 l j * (intToEuclid y).ofLp j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hA, hB]

theorem ofAffine_isFeasible_iff_of_isFixedRecourse {sys : AffineConstrSystem n_x n_y d m}
    (hfr : sys.IsFixedRecourse) (x : EuclidVec n_x) (y : Fin n_y → ℤ)
    (ξ : Fin m → EuclidVec d) :
    (ofAffine sys).IsFeasible x y ξ ↔
      ∀ l : Fin m, sys.evalH (ξ l) l ≤
        (sys.evalA (ξ l) *ᵥ x.ofLp) l + (sys.evalB (ξ l) *ᵥ (intToEuclid y).ofLp) l := by
  rw [ofAffine_isFeasible_iff]
  refine forall_congr' fun l ↦ ?_
  rw [sys.evalB_eq_B0_of_isFixedRecourse hfr (ξ l)]

theorem ofAffine_continuous_a (sys : AffineConstrSystem n_x n_y d m) (i : Fin m) :
    Continuous ((ofAffine sys).a i) := by
  have hpi : Continuous (fun ξ : EuclidVec d ↦ fun j : Fin n_x ↦ sys.evalA ξ i j) := by
    refine continuous_pi fun j ↦ ?_
    simp only [AffineConstrSystem.evalA_def, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hcoord : ∀ r : Fin d, Continuous (fun ξ : EuclidVec d ↦ ξ r) :=
      fun r ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) r
    fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n_x ↦ ℝ)).comp hpi

theorem ofAffine_continuous_h (sys : AffineConstrSystem n_x n_y d m) (i : Fin m) :
    Continuous ((ofAffine sys).h i) := by
  simp only [ofAffine, AffineConstrSystem.evalH_def, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hcoord : ∀ r : Fin d, Continuous (fun ξ : EuclidVec d ↦ ξ r) :=
    fun r ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) r
  fun_prop

end ConstrWiseSystem

/-- Extended-real objective `f(x, y, ξ^1, ..., ξ^m) ∈ EReal` for constraint-wise uncertainty
with uncertainty-independent objective `ḡ(x, y)`. -/
noncomputable def constrWiseObj {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m)
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : Fin m → EuclidVec d) : EReal :=
  @ite EReal (cw.IsFeasible x y ξ) (Classical.propDecidable _) (gBar x y : EReal) ⊤

lemma constrWiseObj_def {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m)
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : Fin m → EuclidVec d) :
    constrWiseObj cw gBar x y ξ =
      @ite EReal (cw.IsFeasible x y ξ) (Classical.propDecidable _) (gBar x y : EReal) ⊤ := by
  simp only [constrWiseObj]

lemma constrWiseObj_of_isFeasible {n_x n_y d m : ℕ}
    {cw : ConstrWiseSystem n_x n_y d m}
    {gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ}
    {x : EuclidVec n_x} {y : Fin n_y → ℤ} {ξ : Fin m → EuclidVec d}
    (h : cw.IsFeasible x y ξ) :
    constrWiseObj cw gBar x y ξ = (gBar x y : EReal) := by
  classical
  rw [constrWiseObj_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

lemma constrWiseObj_of_not_isFeasible {n_x n_y d m : ℕ}
    {cw : ConstrWiseSystem n_x n_y d m}
    {gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ}
    {x : EuclidVec n_x} {y : Fin n_y → ℤ} {ξ : Fin m → EuclidVec d}
    (h : ¬ cw.IsFeasible x y ξ) :
    constrWiseObj cw gBar x y ξ = ⊤ := by
  classical
  rw [constrWiseObj_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Inner `(2RO-C)` value for constraint-wise uncertainty `ξ^1, ..., ξ^m ∈ U₀`. -/
noncomputable def constrWiseTwoStageInnerVal {Y : Type*} {d m : ℕ}
    (U₀ : Set (EuclidVec d)) (Yx : Set Y) (f : Y → (Fin m → EuclidVec d) → EReal) : EReal :=
  ⨆ (ξ : Fin m → EuclidVec d) (_ : ∀ i, ξ i ∈ U₀), ⨅ y ∈ Yx, f y ξ

lemma constrWiseTwoStageInnerVal_def {Y : Type*} {d m : ℕ}
    (U₀ : Set (EuclidVec d)) (Yx : Set Y) (f : Y → (Fin m → EuclidVec d) → EReal) :
    constrWiseTwoStageInnerVal U₀ Yx f =
      ⨆ (ξ : Fin m → EuclidVec d) (_ : ∀ i, ξ i ∈ U₀), ⨅ y ∈ Yx, f y ξ := by
  simp only [constrWiseTwoStageInnerVal]

/-- Optimal value of `(2RO-C)` under constraint-wise uncertainty `ξ^1, ..., ξ^m ∈ U₀`. -/
noncomputable def constrWiseTwoStageOptVal {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) : EReal :=
  ⨅ x ∈ X, constrWiseTwoStageInnerVal U₀ (Yset x) (f x)

lemma constrWiseTwoStageOptVal_def {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) :
    constrWiseTwoStageOptVal X U₀ Yset f =
      ⨅ x ∈ X, constrWiseTwoStageInnerVal U₀ (Yset x) (f x) := by
  simp only [constrWiseTwoStageOptVal]

/-- Inner `(k-ARO-C)` value for constraint-wise uncertainty `ξ^1, ..., ξ^m ∈ U₀`. -/
noncomputable def constrWiseKAdaptInnerVal {Y : Type*} {d m : ℕ}
    (U₀ : Set (EuclidVec d)) (Yx : Set Y) (f : Y → (Fin m → EuclidVec d) → EReal)
    (k : ℕ) : EReal :=
  ⨅ (y : Fin k → Y) (_ : ∀ j, y j ∈ Yx),
    ⨆ (ξ : Fin m → EuclidVec d) (_ : ∀ i, ξ i ∈ U₀), ⨅ j : Fin k, f (y j) ξ

lemma constrWiseKAdaptInnerVal_def {Y : Type*} {d m : ℕ}
    (U₀ : Set (EuclidVec d)) (Yx : Set Y) (f : Y → (Fin m → EuclidVec d) → EReal) (k : ℕ) :
    constrWiseKAdaptInnerVal U₀ Yx f k =
      ⨅ (y : Fin k → Y) (_ : ∀ j, y j ∈ Yx),
        ⨆ (ξ : Fin m → EuclidVec d) (_ : ∀ i, ξ i ∈ U₀), ⨅ j : Fin k, f (y j) ξ := by
  simp only [constrWiseKAdaptInnerVal]

/-- Optimal value of `(k-ARO-C)` under constraint-wise uncertainty `ξ^1, ..., ξ^m ∈ U₀`. -/
noncomputable def constrWiseKAdaptOptVal {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) (k : ℕ) : EReal :=
  ⨅ x ∈ X, constrWiseKAdaptInnerVal U₀ (Yset x) (f x) k

lemma constrWiseKAdaptOptVal_def {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) (k : ℕ) :
    constrWiseKAdaptOptVal X U₀ Yset f k =
      ⨅ x ∈ X, constrWiseKAdaptInnerVal U₀ (Yset x) (f x) k := by
  simp only [constrWiseKAdaptOptVal]

/-- Optimality of `x ∈ X` for constraint-wise `(2RO-C)`. -/
def IsConstrWiseTwoStageOptimal {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) (x : X₀) : Prop :=
  x ∈ X ∧ constrWiseTwoStageInnerVal U₀ (Yset x) (f x) = constrWiseTwoStageOptVal X U₀ Yset f

lemma isConstrWiseTwoStageOptimal_def {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) (x : X₀) :
    IsConstrWiseTwoStageOptimal X U₀ Yset f x =
      (x ∈ X ∧
        constrWiseTwoStageInnerVal U₀ (Yset x) (f x) = constrWiseTwoStageOptVal X U₀ Yset f) := by
  simp only [IsConstrWiseTwoStageOptimal]

@[simp]
lemma isConstrWiseTwoStageOptimal_iff {X₀ Y : Type*} {d m : ℕ}
    {X : Set X₀} {U₀ : Set (EuclidVec d)} {Yset : X₀ → Set Y}
    {f : X₀ → Y → (Fin m → EuclidVec d) → EReal} {x : X₀} :
    IsConstrWiseTwoStageOptimal X U₀ Yset f x ↔
      x ∈ X ∧
        constrWiseTwoStageInnerVal U₀ (Yset x) (f x) = constrWiseTwoStageOptVal X U₀ Yset f :=
  isConstrWiseTwoStageOptimal_def X U₀ Yset f x ▸ Iff.rfl

/-- Optimality of `x ∈ X` for constraint-wise `(k-ARO-C)`. -/
def IsConstrWiseKAdaptOptimal {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) (k : ℕ) (x : X₀) : Prop :=
  x ∈ X ∧ constrWiseKAdaptInnerVal U₀ (Yset x) (f x) k = constrWiseKAdaptOptVal X U₀ Yset f k

lemma isConstrWiseKAdaptOptimal_def {X₀ Y : Type*} {d m : ℕ}
    (X : Set X₀) (U₀ : Set (EuclidVec d)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → (Fin m → EuclidVec d) → EReal) (k : ℕ) (x : X₀) :
    IsConstrWiseKAdaptOptimal X U₀ Yset f k x =
      (x ∈ X ∧
        constrWiseKAdaptInnerVal U₀ (Yset x) (f x) k = constrWiseKAdaptOptVal X U₀ Yset f k) := by
  simp only [IsConstrWiseKAdaptOptimal]

@[simp]
lemma isConstrWiseKAdaptOptimal_iff {X₀ Y : Type*} {d m : ℕ}
    {X : Set X₀} {U₀ : Set (EuclidVec d)} {Yset : X₀ → Set Y}
    {f : X₀ → Y → (Fin m → EuclidVec d) → EReal} {k : ℕ} {x : X₀} :
    IsConstrWiseKAdaptOptimal X U₀ Yset f k x ↔
      x ∈ X ∧
        constrWiseKAdaptInnerVal U₀ (Yset x) (f x) k = constrWiseKAdaptOptVal X U₀ Yset f k :=
  isConstrWiseKAdaptOptimal_def X U₀ Yset f k x ▸ Iff.rfl

/-- Existence of a deterministic worst-case scenario `ξBar : Fin m → EuclidVec d` with
`ξBar i ∈ U₀` maximizing `h_i(ξ) - ⟪a_i(ξ), x⟫` over compact nonempty `U₀`. -/
theorem exists_worstCase_constrWise {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m) {U₀ : Set (EuclidVec d)}
    (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (x : EuclidVec n_x) :
    ∃ ξBar : Fin m → EuclidVec d, (∀ i, ξBar i ∈ U₀) ∧
      ∀ i : Fin m, ∀ ξ ∈ U₀,
        cw.h i ξ - ⟪cw.a i ξ, x⟫ ≤ cw.h i (ξBar i) - ⟪cw.a i (ξBar i), x⟫ := by
  have hmax : ∀ i : Fin m, ∃ ξi ∈ U₀,
      ∀ ξ ∈ U₀, cw.h i ξ - ⟪cw.a i ξ, x⟫ ≤ cw.h i ξi - ⟪cw.a i ξi, x⟫ := by
    intro i
    have hcont : ContinuousOn (fun ξ ↦ cw.h i ξ - ⟪cw.a i ξ, x⟫) U₀ :=
      (hh i).sub ((ha i).inner continuousOn_const)
    exact hU₀_comp.exists_isMaxOn hU₀_ne hcont
  choose ξBar hξBar using hmax
  exact ⟨ξBar, fun i ↦ (hξBar i).1, fun i ξ hξU ↦ (hξBar i).2 ξ hξU⟩

private lemma constrWiseObj_le_of_worstCase {n_x n_y d m : ℕ}
    {cw : ConstrWiseSystem n_x n_y d m} {U₀ : Set (EuclidVec d)}
    {gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ} {x : EuclidVec n_x}
    {ξBar : Fin m → EuclidVec d}
    (hmax : ∀ i : Fin m, ∀ ξ ∈ U₀,
      cw.h i ξ - ⟪cw.a i ξ, x⟫ ≤ cw.h i (ξBar i) - ⟪cw.a i (ξBar i), x⟫)
    (y : Fin n_y → ℤ) {ξ : Fin m → EuclidVec d} (hξ : ∀ i, ξ i ∈ U₀) :
    constrWiseObj cw gBar x y ξ ≤ constrWiseObj cw gBar x y ξBar := by
  by_cases hfeas : cw.IsFeasible x y ξBar
  · have hfeas' : cw.IsFeasible x y ξ := by
      rw [ConstrWiseSystem.isFeasible_iff] at hfeas ⊢
      intro i
      have h1 := hmax i (ξ i) (hξ i)
      have h2 := hfeas i
      linarith
    rw [constrWiseObj_of_isFeasible hfeas', constrWiseObj_of_isFeasible hfeas]
  · rw [constrWiseObj_of_not_isFeasible hfeas]
    exact le_top

/-- Deterministic worst-case reduction of the `(2RO-C)` inner value for constraint-wise
uncertainty and fixed recourse. -/
theorem constrWiseTwoStageInnerVal_eq_deterministic {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m) {U₀ : Set (EuclidVec d)}
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (x : EuclidVec n_x)
    {ξBar : Fin m → EuclidVec d} (hξBar_mem : ∀ i, ξBar i ∈ U₀)
    (hmax : ∀ i : Fin m, ∀ ξ ∈ U₀,
      cw.h i ξ - ⟪cw.a i ξ, x⟫ ≤ cw.h i (ξBar i) - ⟪cw.a i (ξBar i), x⟫) :
    constrWiseTwoStageInnerVal U₀ (Yset x) (constrWiseObj cw gBar x) =
      ⨅ y ∈ Yset x, constrWiseObj cw gBar x y ξBar := by
  rw [constrWiseTwoStageInnerVal_def]
  refine le_antisymm ?_ (le_iSup₂_of_le ξBar hξBar_mem le_rfl)
  refine iSup₂_le fun ξ hξU ↦ iInf₂_mono fun y _ ↦ ?_
  exact constrWiseObj_le_of_worstCase hmax y hξU

/-- Deterministic worst-case reduction of the `(k-ARO-C)` inner value for every `1 ≤ k` under
constraint-wise uncertainty and fixed recourse. -/
theorem constrWiseKAdaptInnerVal_eq_deterministic {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m) {U₀ : Set (EuclidVec d)}
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (x : EuclidVec n_x)
    {ξBar : Fin m → EuclidVec d} (hξBar_mem : ∀ i, ξBar i ∈ U₀)
    (hmax : ∀ i : Fin m, ∀ ξ ∈ U₀,
      cw.h i ξ - ⟪cw.a i ξ, x⟫ ≤ cw.h i (ξBar i) - ⟪cw.a i (ξBar i), x⟫)
    {k : ℕ} (hk : 1 ≤ k) :
    constrWiseKAdaptInnerVal U₀ (Yset x) (constrWiseObj cw gBar x) k =
      ⨅ y ∈ Yset x, constrWiseObj cw gBar x y ξBar := by
  rw [constrWiseKAdaptInnerVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun w hw ↦ ?_
    let y : Fin k → (Fin n_y → ℤ) := fun _ ↦ w
    refine iInf₂_le_of_le y (fun _ ↦ hw) (iSup₂_le fun ξ hξU ↦ ?_)
    exact iInf_le_of_le ⟨0, hk⟩ (constrWiseObj_le_of_worstCase hmax w hξU)
  · refine le_iInf₂ fun y hy ↦ le_iSup₂_of_le ξBar hξBar_mem (le_iInf fun j ↦ ?_)
    exact iInf₂_le (y j) (hy j)

/-- Deterministic constrained reformulation of `⨅ y ∈ Y(x), constrWiseObj cw gBar x y ξBar`:
equals `⨅ (y) (_ : y ∈ Y(x) ∧ cw.IsFeasible x y ξBar), (gBar x y : EReal)`. -/
theorem deterministic_constrWise_eq_iInf_feasible {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m) (Yx : Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ)
    (x : EuclidVec n_x) (ξBar : Fin m → EuclidVec d) :
    (⨅ y ∈ Yx, constrWiseObj cw gBar x y ξBar) =
      ⨅ (y) (_ : y ∈ Yx ∧ cw.IsFeasible x y ξBar), (gBar x y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ ?_
    refine iInf₂_le_of_le y hy.1 ?_
    rw [constrWiseObj_of_isFeasible hy.2]
  · refine le_iInf₂ fun y hy ↦ ?_
    by_cases hfeas : cw.IsFeasible x y ξBar
    · rw [constrWiseObj_of_isFeasible hfeas]
      exact iInf₂_le y ⟨hy, hfeas⟩
    · rw [constrWiseObj_of_not_isFeasible hfeas]
      exact le_top

/-- Under constraint-wise uncertainty, fixed recourse, and an uncertainty-independent objective,
`(2RO-C)` and `(k-ARO-C)` have identical inner values for all `1 ≤ k`. -/
theorem constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_of_one_le {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m) {U₀ : Set (EuclidVec d)}
    (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (x : EuclidVec n_x)
    {k : ℕ} (hk : 1 ≤ k) :
    constrWiseTwoStageInnerVal U₀ (Yset x) (constrWiseObj cw gBar x) =
      constrWiseKAdaptInnerVal U₀ (Yset x) (constrWiseObj cw gBar x) k := by
  obtain ⟨ξBar, hξBar_mem, hmax⟩ := exists_worstCase_constrWise cw hU₀_ne hU₀_comp ha hh x
  rw [constrWiseTwoStageInnerVal_eq_deterministic cw Yset gBar x hξBar_mem hmax,
    constrWiseKAdaptInnerVal_eq_deterministic cw Yset gBar x hξBar_mem hmax hk]

/-- Specialization `k = 1` of `constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_of_one_le`. -/
theorem constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_one {n_x n_y d m : ℕ}
    (cw : ConstrWiseSystem n_x n_y d m) {U₀ : Set (EuclidVec d)}
    (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (x : EuclidVec n_x) :
    constrWiseTwoStageInnerVal U₀ (Yset x) (constrWiseObj cw gBar x) =
      constrWiseKAdaptInnerVal U₀ (Yset x) (constrWiseObj cw gBar x) 1 :=
  constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_of_one_le cw hU₀_ne hU₀_comp ha hh Yset gBar x
    le_rfl

/-- Optimal value equality between constraint-wise `(2RO-C)` and `(k-ARO-C)` for all `1 ≤ k`
under fixed recourse and uncertainty-independent objective. -/
theorem constrWiseTwoStageOptVal_eq_kAdaptOptVal_of_one_le {n_x n_y d m : ℕ}
    (X : Set (EuclidVec n_x)) (cw : ConstrWiseSystem n_x n_y d m)
    {U₀ : Set (EuclidVec d)} (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    constrWiseTwoStageOptVal X U₀ Yset (constrWiseObj cw gBar) =
      constrWiseKAdaptOptVal X U₀ Yset (constrWiseObj cw gBar) k := by
  rw [constrWiseTwoStageOptVal_def, constrWiseKAdaptOptVal_def]
  refine le_antisymm (le_iInf₂ fun x hx ↦ iInf₂_le_of_le x hx ?_)
    (le_iInf₂ fun x hx ↦ iInf₂_le_of_le x hx ?_)
  · exact (constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_of_one_le
      cw hU₀_ne hU₀_comp ha hh Yset gBar x hk).le
  · exact (constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_of_one_le
      cw hU₀_ne hU₀_comp ha hh Yset gBar x hk).ge

/-- Optimal value equality between constraint-wise `(2RO-C)` and `(1-ARO-C)` under fixed
recourse and uncertainty-independent objective. -/
theorem constrWiseTwoStageOptVal_eq_kAdaptOptVal_one {n_x n_y d m : ℕ}
    (X : Set (EuclidVec n_x)) (cw : ConstrWiseSystem n_x n_y d m)
    {U₀ : Set (EuclidVec d)} (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) :
    constrWiseTwoStageOptVal X U₀ Yset (constrWiseObj cw gBar) =
      constrWiseKAdaptOptVal X U₀ Yset (constrWiseObj cw gBar) 1 :=
  constrWiseTwoStageOptVal_eq_kAdaptOptVal_of_one_le X cw hU₀_ne hU₀_comp ha hh Yset gBar le_rfl

/-- Optimality equivalence between constraint-wise `(2RO-C)` and `(k-ARO-C)` for all `1 ≤ k`
under fixed recourse and uncertainty-independent objective. -/
theorem isConstrWiseTwoStageOptimal_iff_isConstrWiseKAdaptOptimal_of_one_le {n_x n_y d m : ℕ}
    (X : Set (EuclidVec n_x)) (cw : ConstrWiseSystem n_x n_y d m)
    {U₀ : Set (EuclidVec d)} (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) {k : ℕ} (hk : 1 ≤ k) (x : EuclidVec n_x) :
    IsConstrWiseTwoStageOptimal X U₀ Yset (constrWiseObj cw gBar) x ↔
      IsConstrWiseKAdaptOptimal X U₀ Yset (constrWiseObj cw gBar) k x := by
  have hopt := constrWiseTwoStageOptVal_eq_kAdaptOptVal_of_one_le
    X cw hU₀_ne hU₀_comp ha hh Yset gBar hk
  have hinner := constrWiseTwoStageInnerVal_eq_kAdaptInnerVal_of_one_le
    cw hU₀_ne hU₀_comp ha hh Yset gBar x hk
  simp only [isConstrWiseTwoStageOptimal_iff, isConstrWiseKAdaptOptimal_iff]
  rw [hinner, hopt]

/-- **Corollary (`main.tex:471-490`)**: under constraint-wise uncertainty, fixed recourse, and an
uncertainty-independent objective, `k = 1` achieves exact optimality equivalence between
`(2RO-C)` and `(1-ARO-C)`. -/
theorem isConstrWiseTwoStageOptimal_iff_isConstrWiseKAdaptOptimal_one {n_x n_y d m : ℕ}
    (X : Set (EuclidVec n_x)) (cw : ConstrWiseSystem n_x n_y d m)
    {U₀ : Set (EuclidVec d)} (hU₀_ne : U₀.Nonempty) (hU₀_comp : IsCompact U₀)
    (ha : ∀ i : Fin m, ContinuousOn (cw.a i) U₀)
    (hh : ∀ i : Fin m, ContinuousOn (cw.h i) U₀)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (x : EuclidVec n_x) :
    IsConstrWiseTwoStageOptimal X U₀ Yset (constrWiseObj cw gBar) x ↔
      IsConstrWiseKAdaptOptimal X U₀ Yset (constrWiseObj cw gBar) 1 x :=
  isConstrWiseTwoStageOptimal_iff_isConstrWiseKAdaptOptimal_of_one_le
    X cw hU₀_ne hU₀_comp ha hh Yset gBar le_rfl x

/-- Specialization of the constraint-wise `k = 1` equivalence Corollary to an
`AffineConstrSystem` with fixed recourse (`sys.IsFixedRecourse`) evaluated constraint-wise
over `U₀`. -/
theorem isConstrWiseTwoStageOptimal_ofAffine_iff_kAdapt_one {n_x n_y d m : ℕ}
    (X : Set (EuclidVec n_x)) (sys : AffineConstrSystem n_x n_y d m)
    (hfr : sys.IsFixedRecourse) {U₀ : Set (EuclidVec d)} (hU₀_ne : U₀.Nonempty)
    (hU₀_comp : IsCompact U₀) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    (gBar : EuclidVec n_x → (Fin n_y → ℤ) → ℝ) (x : EuclidVec n_x) :
    IsConstrWiseTwoStageOptimal X U₀ Yset
        (fun x' y ξ ↦ @ite EReal
          (∀ l : Fin m, sys.evalH (ξ l) l ≤
            (sys.evalA (ξ l) *ᵥ x'.ofLp) l + (sys.evalB (ξ l) *ᵥ (intToEuclid y).ofLp) l)
          (Classical.propDecidable _) (gBar x' y : EReal) ⊤) x ↔
      IsConstrWiseKAdaptOptimal X U₀ Yset
        (fun x' y ξ ↦ @ite EReal
          (∀ l : Fin m, sys.evalH (ξ l) l ≤
            (sys.evalA (ξ l) *ᵥ x'.ofLp) l + (sys.evalB (ξ l) *ᵥ (intToEuclid y).ofLp) l)
          (Classical.propDecidable _) (gBar x' y : EReal) ⊤) 1 x := by
  have hobj :
      (fun x' y ξ ↦ @ite EReal
        (∀ l : Fin m, sys.evalH (ξ l) l ≤
          (sys.evalA (ξ l) *ᵥ x'.ofLp) l + (sys.evalB (ξ l) *ᵥ (intToEuclid y).ofLp) l)
        (Classical.propDecidable _) (gBar x' y : EReal) ⊤) =
      constrWiseObj (ConstrWiseSystem.ofAffine sys) gBar := by
    funext x' y ξ
    split_ifs with hc
    · have hfeas : (ConstrWiseSystem.ofAffine sys).IsFeasible x' y ξ :=
        (ConstrWiseSystem.ofAffine_isFeasible_iff_of_isFixedRecourse hfr x' y ξ).mpr hc
      rw [constrWiseObj_of_isFeasible hfeas]
    · have hnofeas : ¬ (ConstrWiseSystem.ofAffine sys).IsFeasible x' y ξ := fun hf ↦
        hc ((ConstrWiseSystem.ofAffine_isFeasible_iff_of_isFixedRecourse hfr x' y ξ).mp hf)
      rw [constrWiseObj_of_not_isFeasible hnofeas]
  rw [hobj]
  exact isConstrWiseTwoStageOptimal_iff_isConstrWiseKAdaptOptimal_one X
    (ConstrWiseSystem.ofAffine sys) hU₀_ne hU₀_comp
    (fun i ↦ (ConstrWiseSystem.ofAffine_continuous_a sys i).continuousOn)
    (fun i ↦ (ConstrWiseSystem.ofAffine_continuous_h sys i).continuousOn)
    Yset gBar x

end ConstraintWiseFixedRecourse

end Papers.arxiv_2409_12630
