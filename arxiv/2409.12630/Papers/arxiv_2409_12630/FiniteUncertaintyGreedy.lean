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

public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Papers.arxiv_2409_12630.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Approximation for Min-Max-Min Finite Uncertainty Sets

Formalization of Section 5.2 (`\label{eq:min-max-min}`, `main.tex:847-907`) of Jannis Kurtz,
*"Bounding the Optimal Number of Policies for Robust K-Adaptability"*, `arXiv:2409.12630v2`.

## Main declarations

- **Finite Set Cover reduction (`eq:min-max-min`)**:
  `finiteSetCoverInstance`, `twoStageUnconstrVal`,
  `erratum854_feasible_and_unconstr_not_isCoverable`,
  `erratum854_repaired_isCoverable_and_minCoverSize`,
  `twoStageConstrOptVal_singleton_zero`, `kAdaptConstrOptVal_singleton_zero`,
  `isCoverable_finiteSetCoverInstance`, `one_le_minCoverSize_finiteSetCoverInstance`,
  `twoStage_eq_kAdapt_iff_minCoverSize_le`, `minCoverSize_eq_sInf_kAdapt_eq_twoStage`.
- **Big-$M$ subproblem (`eq:max_set_cover`)**:
  `IsBigMFeasible`, `maxSetCoverBigMVal`, `bigM_maxSetCover_eq`,
  `exists_isBigMFeasible_optimal`, `isBigMFeasible_optimal_spec`.
- **Algorithm 1 harmonic bound & lower bound (`alg:greedy_setcover`)**:
  `finiteSetCover_greedySetCover_thm`, `IsAlg1GreedyTrace`, `IsGreedyCoverTrace`,
  `exists_isGreedyCoverTrace_of_isCoverable`, `isCover_toFinset_of_isGreedyCoverTrace`,
  `nodup_of_isGreedyCoverTrace`, `card_toFinset_eq_length_of_isGreedyCoverTrace`,
  `length_le_harmonic_maxSetCard_mul_minCoverSize_of_isGreedyCoverTrace`,
  `length_le_one_add_log_mul_minCoverSize_of_isGreedyCoverTrace`,
  `finiteSetCover_greedyTrace_thm`, `zero_lt_maxSetCard_of_isCoverable`,
  `ceil_div_maxSetCard_le_minCoverSize`, `ceil_div_bigM_le_minCoverSize`.

## Source correspondence

- `main.tex:847-864`: reduction of the no-first-stage finite
  min-max-min `(2RO-C)` / `(k-ARO-C)` equivalence to minimum set cover over
  `S_y = {ξ ∈ U | B(ξ) y ≥ h(ξ) ∧ g(y, ξ) ≤ v^*}`.
- `main.tex:865-873`: big-$M$ integer program computing the maximum
  uncovered marginal gain `opt(U')`.
- `main.tex:875-907` (`\label{alg:greedy_setcover}`, Theorem and Remark): `(1 + ln t) * k_opt`
  greedy guarantee (both for canonical `H.greedySetCover` and arbitrary optimal tie-breaking
  traces `IsGreedyCoverTrace`) and the lower bound `⌈t / opt(U)⌉ ≤ k_opt`.

## Formalization Notes

- **`main.tex:854` (Case 1)**: the display `v^* := max_{ξ ∈ U} min_{y ∈ Y} g(y, ξ)` omits the
  second-stage feasibility condition `B(ξ) y ≥ h(ξ)` inside `min_{y ∈ Y}`. On a concrete
  2-scenario, 2-decision feasible instance (`erratum854Sys`, `erratum854Obj`, `erratum854Xi`,
  `erratum854Y`), the unconstrained value drops below every feasible value at the second
  scenario, making `finiteSetCoverInstance` uncoverable
  (`erratum854_feasible_and_unconstr_not_isCoverable`). Defining `vStar` via
  `twoStageConstrInnerVal` (`constrObj`, penalizing infeasible `(y, ξ)` by `⊤`) restores
  coverability and the exact `(k-ARO-C)`/`(2RO-C)` equivalence
  (`twoStage_eq_kAdapt_iff_minCoverSize_le`).
-/

public section

namespace Computability.SetCoverInstance

/-- Maximum cardinality of a candidate set in `H`. -/
@[expose] def maxSetCard (H : SetCoverInstance) : ℕ :=
  Finset.univ.sup fun j : Fin H.numSets ↦ (H.sets j).card

lemma maxSetCard_def (H : SetCoverInstance) :
    H.maxSetCard = Finset.univ.sup fun j : Fin H.numSets ↦ (H.sets j).card := rfl

lemma card_sets_le_maxSetCard (H : SetCoverInstance) (j : Fin H.numSets) :
    (H.sets j).card ≤ H.maxSetCard :=
  Finset.le_sup (f := fun j : Fin H.numSets ↦ (H.sets j).card) (Finset.mem_univ j)

lemma maxSetCard_le_numElems (H : SetCoverInstance) : H.maxSetCard ≤ H.numElems := by
  refine Finset.sup_le fun j _ ↦ ?_
  calc (H.sets j).card ≤ (Finset.univ : Finset (Fin H.numElems)).card :=
        Finset.card_le_univ _
    _ = H.numElems := by simp

lemma numElems_le_minCoverSize_mul_maxSetCard (H : SetCoverInstance) (hcov : H.IsCoverable) :
    H.numElems ≤ H.minCoverSize * H.maxSetCard := by
  obtain ⟨C, hC, hcard⟩ := H.exists_isCover_card_eq_minCoverSize hcov
  have hsub : (Finset.univ : Finset (Fin H.numElems)) ⊆ C.biUnion H.sets := fun v _ ↦ by
    obtain ⟨j, hj, hv⟩ := hC v
    exact Finset.mem_biUnion.mpr ⟨j, hj, hv⟩
  calc H.numElems = (Finset.univ : Finset (Fin H.numElems)).card := by simp
    _ ≤ (C.biUnion H.sets).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ C, (H.sets j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ C, H.maxSetCard := Finset.sum_le_sum fun j _ ↦ H.card_sets_le_maxSetCard j
    _ = H.minCoverSize * H.maxSetCard := by rw [Finset.sum_const, smul_eq_mul, hcard]

end Computability.SetCoverInstance

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix

/-! ### 1. Min-Max-Min Finite Set Cover Reduction and Case 1 Erratum (`main.tex:854`) -/

section SetCoverReduction

/-- Finite Set Cover instance associated with a no-first-stage (`x = 0`) finite uncertainty
problem `(sys, g, ξVec, yVec)` at threshold `vStar`: universe `Fin t` of scenarios, candidate
sets `Fin m_Y` indexed by second-stage integer vectors `yVec j`, with
`S_j = {u | sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ vStar}`. -/
@[expose] noncomputable def finiteSetCoverInstance {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStar : EReal) : Computability.SetCoverInstance :=
  let _ := Classical.propDecidable
  ⟨t, m_Y, fun j ↦ Finset.univ.filter fun u : Fin t ↦
    sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ vStar⟩

lemma finiteSetCoverInstance_def {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStar : EReal) :
    finiteSetCoverInstance sys g ξVec yVec vStar =
      let _ := Classical.propDecidable
      ⟨t, m_Y, fun j ↦ Finset.univ.filter fun u : Fin t ↦
        sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ vStar⟩ := by
  simp only [finiteSetCoverInstance]

@[simp]
lemma numElems_finiteSetCoverInstance {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStar : EReal) :
    (finiteSetCoverInstance sys g ξVec yVec vStar).numElems = t := by
  simp only [finiteSetCoverInstance]

@[simp]
lemma numSets_finiteSetCoverInstance {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStar : EReal) :
    (finiteSetCoverInstance sys g ξVec yVec vStar).numSets = m_Y := by
  simp only [finiteSetCoverInstance]

@[simp]
lemma mem_sets_finiteSetCoverInstance_iff {n_y n_ξ m t m_Y : ℕ}
    {sys : AffineConstrSystem 1 n_y n_ξ m}
    {g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {ξVec : Fin t → EuclidVec n_ξ}
    {yVec : Fin m_Y → (Fin n_y → ℤ)}
    {vStar : EReal} {j : Fin m_Y} {u : Fin t} :
    u ∈ (finiteSetCoverInstance sys g ξVec yVec vStar).sets j ↔
      sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ vStar := by
  classical
  change u ∈ (let _ := Classical.propDecidable
    Finset.univ.filter fun u : Fin t ↦
      sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ vStar) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_sets_cast_iff {n_y n_ξ m t m_Y : ℕ}
    {sys : AffineConstrSystem 1 n_y n_ξ m}
    {g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {ξVec : Fin t → EuclidVec n_ξ}
    {yVec : Fin m_Y → (Fin n_y → ℤ)}
    {vStar : EReal}
    {j : Fin (finiteSetCoverInstance sys g ξVec yVec vStar).numSets}
    {u : Fin (finiteSetCoverInstance sys g ξVec yVec vStar).numElems} :
    u ∈ (finiteSetCoverInstance sys g ξVec yVec vStar).sets j ↔
      sys.IsFeasible 0 (yVec ⟨j.1, by simpa using j.2⟩) (ξVec ⟨u.1, by simpa using u.2⟩) ∧
        (g 0 (yVec ⟨j.1, by simpa using j.2⟩) (ξVec ⟨u.1, by simpa using u.2⟩) : EReal) ≤
          vStar := by
  let j' : Fin m_Y := ⟨j.1, by simpa using j.2⟩
  let u' : Fin t := ⟨u.1, by simpa using u.2⟩
  exact mem_sets_finiteSetCoverInstance_iff (j := j') (u := u')

/-- Literal unconstrained value `max_{u} min_{j} g(0, y_j, ξ_u)` written at `main.tex:854`
without the feasibility restriction `B(ξ) y ≥ h(ξ)`. -/
noncomputable def twoStageUnconstrVal {n_y n_ξ t m_Y : ℕ}
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ)) : EReal :=
  ⨆ u : Fin t, ⨅ j : Fin m_Y, (g 0 (yVec j) (ξVec u) : EReal)

lemma twoStageUnconstrVal_def {n_y n_ξ t m_Y : ℕ}
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ)) :
    twoStageUnconstrVal g ξVec yVec =
      ⨆ u : Fin t, ⨅ j : Fin m_Y, (g 0 (yVec j) (ξVec u) : EReal) := by
  simp only [twoStageUnconstrVal]

private lemma biInf_range_eq {α β γ : Type*} [CompleteLattice β] (s : α → γ) (F : γ → β) :
    (⨅ x ∈ Set.range s, F x) = ⨅ i : α, F (s i) :=
  le_antisymm (le_iInf fun i ↦ iInf₂_le (s i) ⟨i, rfl⟩)
    (le_iInf₂ fun _ ⟨i, hi⟩ ↦ hi ▸ iInf_le _ i)

private lemma biSup_range_eq {α β γ : Type*} [CompleteLattice β] (s : α → γ) (F : γ → β) :
    (⨆ x ∈ Set.range s, F x) = ⨆ i : α, F (s i) :=
  le_antisymm (iSup₂_le fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun k ↦ F (s k)) i)
    (iSup_le fun i ↦ le_iSup_of_le (s i) (le_iSup_of_le ⟨i, rfl⟩ le_rfl))

/-- `twoStageUnconstrVal` coincides with `twoStageConstrInnerVal` without the feasibility
penalty (`constrObj` replaced by raw `g`). -/
theorem twoStageUnconstrVal_eq_twoStageConstrInnerVal {n_y n_ξ t m_Y : ℕ}
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ)) :
    twoStageUnconstrVal g ξVec yVec =
      twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec)
        (fun y ξ ↦ (g 0 y ξ : EReal)) := by
  rw [twoStageUnconstrVal_def, twoStageConstrInnerVal_def, biSup_range_eq]
  refine iSup_congr fun u ↦ ?_
  exact (biInf_range_eq yVec fun y ↦ (g 0 y (ξVec u) : EReal)).symm

section Erratum854

/-- Concrete 1-constraint affine system `y ≥ ξ` (with `n_x = 1`, `A(ξ) = 0`, `B(ξ) = 1`,
`h(ξ) = ξ`) used to refute the unconstrained threshold `main.tex:854`. -/
noncomputable def erratum854Sys : AffineConstrSystem 1 1 1 1 where
  A0 := 0
  Ai := 0
  B0 := 1
  Bi := 0
  h0 := 0
  Hi := 1

lemma erratum854Sys_def :
    erratum854Sys = { A0 := 0, Ai := 0, B0 := 1, Bi := 0, h0 := 0, Hi := 1 } := by
  simp only [erratum854Sys]

/-- Concrete objective `g(x, y, ξ) = y_0` for the `main.tex:854` counterexample. -/
noncomputable def erratum854Obj : EuclidVec 1 → (Fin 1 → ℤ) → EuclidVec 1 → ℝ :=
  fun _ y _ ↦ (y 0 : ℝ)

lemma erratum854Obj_def (x : EuclidVec 1) (y : Fin 1 → ℤ) (ξ : EuclidVec 1) :
    erratum854Obj x y ξ = (y 0 : ℝ) := by
  simp only [erratum854Obj]

/-- Two distinct scenarios `ξ^0 = 0` and `ξ^1 = 1` in `EuclidVec 1`. -/
noncomputable def erratum854Xi : Fin 2 → EuclidVec 1 :=
  fun u ↦ WithLp.toLp 2 (fun _ ↦ (u.1 : ℝ))

lemma erratum854Xi_def (u : Fin 2) :
    erratum854Xi u = WithLp.toLp 2 (fun _ ↦ (u.1 : ℝ)) := by
  simp only [erratum854Xi]

/-- Two distinct integer recourse decisions `y^0 = 0` and `y^1 = 1` in `Fin 1 → ℤ`. -/
def erratum854Y : Fin 2 → (Fin 1 → ℤ) :=
  fun j _ ↦ (j.1 : ℤ)

lemma erratum854Y_def (j : Fin 2) (i : Fin 1) :
    erratum854Y j i = (j.1 : ℤ) := by
  simp only [erratum854Y]

private lemma erratum854_isFeasible_iff (j u : Fin 2) :
    erratum854Sys.IsFeasible 0 (erratum854Y j) (erratum854Xi u) ↔ u.1 ≤ j.1 := by
  have hevalH : erratum854Sys.evalH (erratum854Xi u) 0 = (u.1 : ℝ) := by
    rw [AffineConstrSystem.evalH_def, erratum854Sys_def, erratum854Xi_def]; simp
  have hevalA : (erratum854Sys.evalA (erratum854Xi u) *ᵥ (0 : EuclidVec 1).ofLp) 0 = 0 := by
    simp [WithLp.ofLp_zero, Matrix.mulVec_zero]
  have hevalB :
      (erratum854Sys.evalB (erratum854Xi u) *ᵥ (intToEuclid (erratum854Y j)).ofLp) 0 =
        (j.1 : ℝ) := by
    rw [AffineConstrSystem.evalB_def, erratum854Sys_def]; simp [intToEuclid_apply, erratum854Y_def]
  rw [AffineConstrSystem.isFeasible_iff]
  have h1 : ∀ l : Fin 1, l = 0 := fun l ↦ Fin.ext (by omega)
  constructor
  · intro h
    have h0 := h 0
    rw [hevalH, hevalA, hevalB, zero_add] at h0
    exact_mod_cast h0
  · intro huj l
    rw [h1 l, hevalH, hevalA, hevalB, zero_add]
    exact_mod_cast huj

private lemma erratum854_unconstrVal_eq :
    twoStageUnconstrVal erratum854Obj erratum854Xi erratum854Y = (0 : EReal) := by
  rw [twoStageUnconstrVal_def]
  have hrow : ∀ u : Fin 2,
      (⨅ j : Fin 2, (erratum854Obj 0 (erratum854Y j) (erratum854Xi u) : EReal)) =
        (0 : EReal) := fun u ↦ le_antisymm
    (iInf_le_of_le 0 (by simp [erratum854Obj_def, erratum854Y_def]))
    (le_iInf fun j ↦ by
      simp only [erratum854Obj_def, erratum854Y_def]; exact_mod_cast Nat.zero_le j.1)
  simp_rw [hrow, ciSup_const]

/-- **Case 1 Erratum Disproof (`main.tex:854`)**: on the feasible 2-scenario, 2-decision instance
`(erratum854Sys, erratum854Obj, erratum854Xi, erratum854Y)`, using the unconstrained value
`twoStageUnconstrVal` (`main.tex:854`) yields an uncoverable Set Cover instance
`finiteSetCoverInstance`, because scenario `ξ^1 = 1` has no feasible decision attaining
`g ≤ 0`. -/
theorem erratum854_feasible_and_unconstr_not_isCoverable :
    IsConstrFeasible erratum854Sys (Set.range erratum854Xi) (fun _ ↦ Set.range erratum854Y) 0 ∧
      ¬ (finiteSetCoverInstance erratum854Sys erratum854Obj erratum854Xi erratum854Y
          (twoStageUnconstrVal erratum854Obj erratum854Xi erratum854Y)).IsCoverable := by
  refine ⟨?_, ?_⟩
  · rw [isConstrFeasible_iff]
    rintro ξ ⟨u, rfl⟩
    exact ⟨erratum854Y 1, ⟨1, rfl⟩, (erratum854_isFeasible_iff 1 u).mpr (by omega)⟩
  · rintro ⟨C, hC⟩
    obtain ⟨j, _, hj⟩ := hC ⟨1, by simp⟩
    have hj_lt : j.1 < 2 := by simpa using j.2
    rw [mem_sets_cast_iff, erratum854_unconstrVal_eq, erratum854_isFeasible_iff] at hj
    have hj1 : j.1 = 1 := by dsimp at hj; omega
    simp only [erratum854Obj_def, erratum854Y_def, hj1] at hj
    have hle : (((1 : ℤ) : ℝ)) ≤ 0 := EReal.coe_le_coe_iff.mp hj.2
    norm_num at hle

/-- Under the repaired threshold `vStar := twoStageConstrInnerVal ...` (incorporating
`B(ξ) y ≥ h(ξ)` inside `constrObj`), the same witness is coverable with `minCoverSize = 1`. -/
theorem erratum854_repaired_isCoverable_and_minCoverSize :
    let vStar := twoStageConstrInnerVal (Set.range erratum854Xi) (Set.range erratum854Y)
      (constrObj erratum854Obj erratum854Sys 0)
    let H := finiteSetCoverInstance erratum854Sys erratum854Obj erratum854Xi erratum854Y vStar
    vStar = (1 : EReal) ∧ H.IsCoverable ∧ H.minCoverSize = 1 := by
  intro vStar H
  have hvStar : vStar = (1 : EReal) := by
    dsimp only [vStar]
    rw [twoStageConstrInnerVal_def, biSup_range_eq]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun u ↦ ?_
      rw [biInf_range_eq]
      refine iInf_le_of_le 1 ?_
      rw [constrObj_of_isFeasible ((erratum854_isFeasible_iff 1 u).mpr (by omega))]
      simp [erratum854Obj_def, erratum854Y_def]
    · refine le_iSup_of_le 1 ?_
      rw [biInf_range_eq]
      refine le_iInf fun j ↦ ?_
      fin_cases j
      · change 1 ≤ constrObj erratum854Obj erratum854Sys 0 (erratum854Y 0) (erratum854Xi 1)
        have hnf : ¬ erratum854Sys.IsFeasible 0 (erratum854Y 0) (erratum854Xi 1) := by
          rw [erratum854_isFeasible_iff]; omega
        rw [constrObj_of_not_isFeasible hnf]; exact le_top
      · change 1 ≤ constrObj erratum854Obj erratum854Sys 0 (erratum854Y 1) (erratum854Xi 1)
        rw [constrObj_of_isFeasible ((erratum854_isFeasible_iff 1 1).mpr le_rfl)]
        simp [erratum854Obj_def, erratum854Y_def]
  let j1 : Fin H.numSets := ⟨1, by simp [H]⟩
  have hcov : H.IsCover {j1} := by
    intro u
    refine ⟨j1, Finset.mem_singleton_self j1, ?_⟩
    dsimp only [H]
    rw [mem_sets_cast_iff, erratum854_isFeasible_iff, hvStar]
    have hu_lt : u.1 < 2 := by simpa [H] using u.2
    refine ⟨by dsimp [j1]; omega, ?_⟩
    simp [j1, erratum854Obj_def, erratum854Y_def]
  have hcovable : H.IsCoverable := ⟨{j1}, hcov⟩
  have hle : H.minCoverSize ≤ 1 := (H.minCoverSize_le_card hcov).trans_eq (Finset.card_singleton j1)
  have hge : 1 ≤ H.minCoverSize := H.one_le_minCoverSize hcovable (by simp [H])
  exact ⟨hvStar, hcovable, le_antisymm hle hge⟩

end Erratum854

/-- When `X = {(0 : EuclidVec 1)}`, `(2RO-C)` reduces to the inner worst-case value at `x = 0`.
-/
theorem twoStageConstrOptVal_singleton_zero {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec 1 → Set Y)
    (f : EuclidVec 1 → Y → EuclidVec n_ξ → EReal) :
    twoStageConstrOptVal ({(0 : EuclidVec 1)} : Set (EuclidVec 1)) U Yset f =
      twoStageConstrInnerVal U (Yset 0) (f 0) := by
  rw [twoStageConstrOptVal_def]
  simp

/-- When `X = {(0 : EuclidVec 1)}`, `(k-ARO-C)` reduces to the inner `k`-adaptability value at
`x = 0`. -/
theorem kAdaptConstrOptVal_singleton_zero {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec 1 → Set Y)
    (f : EuclidVec 1 → Y → EuclidVec n_ξ → EReal) (k : ℕ) :
    kAdaptConstrOptVal ({(0 : EuclidVec 1)} : Set (EuclidVec 1)) U Yset f k =
      kAdaptConstrInnerVal U (Yset 0) (f 0) k := by
  rw [kAdaptConstrOptVal_def]
  simp

private lemma twoStageConstrInnerVal_le_kAdaptConstrInnerVal {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal) (k : ℕ) :
    twoStageConstrInnerVal U Yx f ≤ kAdaptConstrInnerVal U Yx f k := by
  rw [twoStageConstrInnerVal_def, kAdaptConstrInnerVal_def]
  refine le_iInf₂ fun y hy ↦ iSup₂_le fun ξ hξ ↦ le_iSup₂_of_le ξ hξ ?_
  exact le_iInf fun i ↦ iInf₂_le (y i) (hy i)

private lemma exists_min_fin {m : ℕ} (hm : 0 < m) (F : Fin m → EReal) :
    ∃ j₀ : Fin m, (⨅ j : Fin m, F j) = F j₀ := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ F hne
  exact ⟨j₀, le_antisymm (iInf_le F j₀) (le_iInf fun j ↦ hj₀ j (Finset.mem_univ j))⟩

private lemma exists_max_fin {t : ℕ} (ht : 0 < t) (F : Fin t → EReal) :
    ∃ u₀ : Fin t, (⨆ u : Fin t, F u) = F u₀ := by
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ F hne
  exact ⟨u₀, le_antisymm (iSup_le fun u ↦ hu₀ u (Finset.mem_univ u)) (le_iSup F u₀)⟩

private lemma zero_lt_numSets_of_isConstrFeasible {n_y n_ξ m t m_Y : ℕ}
    {sys : AffineConstrSystem 1 n_y n_ξ m}
    {ξVec : Fin t → EuclidVec n_ξ} {yVec : Fin m_Y → (Fin n_y → ℤ)}
    (ht : 0 < t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    0 < m_Y := by
  rw [isConstrFeasible_iff] at hfeas
  obtain ⟨_, ⟨j, rfl⟩, _⟩ := hfeas (ξVec ⟨0, ht⟩) ⟨⟨0, ht⟩, rfl⟩
  exact Fin.pos j

/-- On a feasible finite instance with `0 < t`, the inner `(2RO-C)` value is finite (`∈ ℝ`) and
for every scenario `u` some `yVec j` is feasible with `g(0, yVec j, ξVec u) ≤ vStar`. -/
theorem twoStageConstrInnerVal_finite_and_attained {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 0 < t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    let vStar := twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0)
    (∃ vStarReal : ℝ, vStar = (vStarReal : EReal)) ∧
      ∀ u : Fin t, ∃ j : Fin m_Y,
        sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ vStar := by
  have hmY : 0 < m_Y := zero_lt_numSets_of_isConstrFeasible ht hfeas
  rw [isConstrFeasible_iff] at hfeas
  have hrow : ∀ u : Fin t, ∃ j : Fin m_Y,
      sys.IsFeasible 0 (yVec j) (ξVec u) ∧
        (⨅ y ∈ Set.range yVec, constrObj g sys 0 y (ξVec u)) =
          (g 0 (yVec j) (ξVec u) : EReal) := by
    intro u
    rw [biInf_range_eq]
    obtain ⟨ju, hju_eq⟩ := exists_min_fin hmY (fun j ↦ constrObj g sys 0 (yVec j) (ξVec u))
    obtain ⟨y₀, ⟨j₁, rfl⟩, hj₁⟩ := hfeas (ξVec u) ⟨u, rfl⟩
    have hlt_top : constrObj g sys 0 (yVec ju) (ξVec u) < ⊤ := by
      calc
        constrObj g sys 0 (yVec ju) (ξVec u)
          = ⨅ j : Fin m_Y, constrObj g sys 0 (yVec j) (ξVec u) := hju_eq.symm
        _ ≤ constrObj g sys 0 (yVec j₁) (ξVec u) := iInf_le _ j₁
        _ = (g 0 (yVec j₁) (ξVec u) : EReal) := constrObj_of_isFeasible hj₁
        _ < ⊤ := EReal.coe_lt_top _
    have hju_feas : sys.IsFeasible 0 (yVec ju) (ξVec u) := by
      by_contra hnf
      rw [constrObj_of_not_isFeasible hnf] at hlt_top
      exact lt_irrefl (⊤ : EReal) hlt_top
    exact ⟨ju, hju_feas, hju_eq.trans (constrObj_of_isFeasible hju_feas)⟩
  dsimp only
  rw [twoStageConstrInnerVal_def, biSup_range_eq]
  obtain ⟨uStar, huStar⟩ :=
    exists_max_fin ht (fun u ↦ ⨅ y ∈ Set.range yVec, constrObj g sys 0 y (ξVec u))
  obtain ⟨jStar, _, hjStar_eq⟩ := hrow uStar
  refine ⟨⟨g 0 (yVec jStar) (ξVec uStar), huStar.trans hjStar_eq⟩, fun u ↦ ?_⟩
  obtain ⟨j, hj_feas, hj_eq⟩ := hrow u
  refine ⟨j, hj_feas, ?_⟩
  rw [← hj_eq]
  exact le_iSup (fun u' ↦ ⨅ y ∈ Set.range yVec, constrObj g sys 0 y (ξVec u')) u

/-- On any feasible finite instance with `0 < t`, `finiteSetCoverInstance` is coverable. -/
theorem isCoverable_finiteSetCoverInstance {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 0 < t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    (finiteSetCoverInstance sys g ξVec yVec
      (twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec)
        (constrObj g sys 0))).IsCoverable := by
  have hall := (twoStageConstrInnerVal_finite_and_attained sys g ξVec yVec ht hfeas).2
  refine ⟨Finset.univ, fun u ↦ ?_⟩
  obtain ⟨j, hj_feas, hj_le⟩ := hall u
  exact ⟨j, Finset.mem_univ j, mem_sets_finiteSetCoverInstance_iff.mpr ⟨hj_feas, hj_le⟩⟩

/-- On any feasible finite instance with `0 < t`, `1 ≤ H.minCoverSize`. -/
theorem one_le_minCoverSize_finiteSetCoverInstance {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 0 < t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    1 ≤ (finiteSetCoverInstance sys g ξVec yVec
      (twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec)
        (constrObj g sys 0))).minCoverSize :=
  (finiteSetCoverInstance sys g ξVec yVec _).one_le_minCoverSize
    (isCoverable_finiteSetCoverInstance sys g ξVec yVec ht hfeas) ht

private lemma kAdaptConstrInnerVal_range_eq_iInf_idx {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ)) (k : ℕ) :
    kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0) k =
      ⨅ idx : Fin k → Fin m_Y,
        ⨆ u : Fin t, ⨅ i : Fin k, constrObj g sys 0 (yVec (idx i)) (ξVec u) := by
  rw [kAdaptConstrInnerVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun idx ↦ ?_
    refine iInf₂_le_of_le (fun i ↦ yVec (idx i)) (fun i ↦ ⟨idx i, rfl⟩) ?_
    rw [biSup_range_eq]
  · refine le_iInf₂ fun y hy ↦ ?_
    let idx : Fin k → Fin m_Y := fun i ↦ Classical.choose (hy i)
    have hidx : ∀ i : Fin k, yVec (idx i) = y i := fun i ↦ Classical.choose_spec (hy i)
    refine iInf_le_of_le idx ?_
    rw [biSup_range_eq]
    refine iSup_le fun u ↦ le_iSup_of_le u (le_iInf fun i ↦ ?_)
    rw [← hidx i]
    exact iInf_le _ i

/-- **Repaired Set Cover Equivalence (`eq:min-max-min`, `main.tex:849-864`)**: on a feasible
no-first-stage finite uncertainty instance with `0 < t`, `(k-ARO-C)` achieves the `(2RO-C)`
optimal value `vStar` if and only if `H.minCoverSize ≤ k`. -/
theorem twoStage_eq_kAdapt_iff_minCoverSize_le {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 0 < t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0)
    (k : ℕ) :
    let vStar := twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0)
    let H := finiteSetCoverInstance sys g ξVec yVec vStar
    kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0) k = vStar ↔
      H.minCoverSize ≤ k := by
  intro vStar H
  have hmY : 0 < m_Y := zero_lt_numSets_of_isConstrFeasible ht hfeas
  have hfin := twoStageConstrInnerVal_finite_and_attained sys g ξVec yVec ht hfeas
  obtain ⟨vStarReal, hvStar_real⟩ := hfin.1
  have hcovable : H.IsCoverable := isCoverable_finiteSetCoverInstance sys g ξVec yVec ht hfeas
  have hmin_ge : 1 ≤ H.minCoverSize :=
    one_le_minCoverSize_finiteSetCoverInstance sys g ξVec yVec ht hfeas
  constructor
  · intro hEq
    rw [kAdaptConstrInnerVal_range_eq_iInf_idx] at hEq
    have hidx_ne : Nonempty (Fin k → Fin m_Y) := ⟨fun _ ↦ ⟨0, hmY⟩⟩
    obtain ⟨idx, _, hidx⟩ := Finset.exists_min_image Finset.univ
      (fun idx : Fin k → Fin m_Y ↦
        ⨆ u : Fin t, ⨅ i : Fin k, constrObj g sys 0 (yVec (idx i)) (ξVec u))
      Finset.univ_nonempty
    have hiInf_eq : (⨅ idx' : Fin k → Fin m_Y,
        ⨆ u : Fin t, ⨅ i : Fin k, constrObj g sys 0 (yVec (idx' i)) (ξVec u)) =
        ⨆ u : Fin t, ⨅ i : Fin k, constrObj g sys 0 (yVec (idx i)) (ξVec u) :=
      le_antisymm (iInf_le _ idx) (le_iInf fun idx' ↦ hidx idx' (Finset.mem_univ idx'))
    have hsup_eq : (⨆ u : Fin t, ⨅ i : Fin k, constrObj g sys 0 (yVec (idx i)) (ξVec u)) =
        vStar := hiInf_eq.symm.trans hEq
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk_eq0
      have hu0 : (⨅ i : Fin 0, constrObj g sys 0 (yVec (idx i)) (ξVec ⟨0, ht⟩)) = ⊤ := by
        simp
      have htop : (⨆ u : Fin t, ⨅ i : Fin 0, constrObj g sys 0 (yVec (idx i)) (ξVec u)) = ⊤ :=
        le_antisymm le_top (hu0 ▸ le_iSup
          (fun u : Fin t ↦ ⨅ i : Fin 0, constrObj g sys 0 (yVec (idx i)) (ξVec u)) ⟨0, ht⟩)
      dsimp only [vStar] at hsup_eq
      rw [htop, hvStar_real] at hsup_eq
      exact EReal.top_ne_coe vStarReal hsup_eq
    let idxH : Fin k → Fin H.numSets := fun i ↦ ⟨(idx i).1, by simp [H]⟩
    let C : Finset (Fin H.numSets) := Finset.univ.image idxH
    have hC_cov : H.IsCover C := by
      intro u
      let u' : Fin t := ⟨u.1, by simpa [H] using u.2⟩
      have hinf_le : (⨅ i : Fin k, constrObj g sys 0 (yVec (idx i)) (ξVec u')) ≤ vStar := by
        rw [← hsup_eq]
        exact le_iSup (fun u'' ↦ ⨅ i : Fin k, constrObj g sys 0 (yVec (idx i)) (ξVec u'')) u'
      obtain ⟨i₀, hi₀⟩ :=
        exists_min_fin hk_pos (fun i ↦ constrObj g sys 0 (yVec (idx i)) (ξVec u'))
      have hle_v : constrObj g sys 0 (yVec (idx i₀)) (ξVec u') ≤ vStar := hi₀ ▸ hinf_le
      have hlt_top : constrObj g sys 0 (yVec (idx i₀)) (ξVec u') < ⊤ :=
        calc
          constrObj g sys 0 (yVec (idx i₀)) (ξVec u') ≤ vStar := hle_v
          _ = (vStarReal : EReal) := hvStar_real
          _ < ⊤ := EReal.coe_lt_top vStarReal
      have hfeas_i : sys.IsFeasible 0 (yVec (idx i₀)) (ξVec u') := by
        by_contra hnf
        rw [constrObj_of_not_isFeasible hnf] at hlt_top
        exact lt_irrefl (⊤ : EReal) hlt_top
      have hg_le : (g 0 (yVec (idx i₀)) (ξVec u') : EReal) ≤ vStar := by
        rwa [← constrObj_of_isFeasible hfeas_i]
      refine ⟨idxH i₀, Finset.mem_image_of_mem idxH (Finset.mem_univ i₀), ?_⟩
      exact mem_sets_cast_iff.mpr ⟨hfeas_i, hg_le⟩
    have hC_card : C.card ≤ k := Finset.card_image_le.trans_eq (by simp)
    exact (H.minCoverSize_le_card hC_cov).trans hC_card
  · intro hmin_le
    refine le_antisymm ?_
      (twoStageConstrInnerVal_le_kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec)
        (constrObj g sys 0) k)
    obtain ⟨C, hC_cov, hC_card⟩ := H.exists_isCover_card_eq_minCoverSize hcovable
    have hC_ne : C.Nonempty := Finset.card_pos.mp (hC_card ▸ hmin_ge)
    obtain ⟨j₀, hj₀⟩ := hC_ne
    let e := C.equivFin
    let idxH : Fin k → Fin H.numSets := fun i ↦
      if h : i.1 < C.card then (e.symm ⟨i.1, h⟩).1 else j₀
    let idx : Fin k → Fin m_Y := fun i ↦ ⟨(idxH i).1, by simpa [H] using (idxH i).2⟩
    have hidxH_surj : ∀ j ∈ C, ∃ i : Fin k, idxH i = j := by
      intro j hj
      let m := e ⟨j, hj⟩
      have hm_lt : m.1 < k := lt_of_lt_of_le m.2 (hC_card ▸ hmin_le)
      refine ⟨⟨m.1, hm_lt⟩, ?_⟩
      dsimp only [idxH]
      split_ifs with h
      · have hm_eq : (⟨m.1, h⟩ : Fin C.card) = e ⟨j, hj⟩ := Fin.ext rfl
        rw [hm_eq, Equiv.symm_apply_apply]
      · exact absurd m.2 h
    rw [kAdaptConstrInnerVal_range_eq_iInf_idx]
    refine iInf_le_of_le idx (iSup_le fun u ↦ ?_)
    let uH : Fin H.numElems := ⟨u.1, by simp [H]⟩
    obtain ⟨j, hjC, hju⟩ := hC_cov uH
    obtain ⟨i, rfl⟩ := hidxH_surj j hjC
    obtain ⟨hj_feas, hj_le⟩ := mem_sets_cast_iff.mp hju
    refine iInf_le_of_le i ?_
    rwa [constrObj_of_isFeasible hj_feas]

/-- `H.minCoverSize` equals the minimum `k` for which `(k-ARO-C)` equals `(2RO-C)`. -/
theorem minCoverSize_eq_sInf_kAdapt_eq_twoStage {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 0 < t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    let vStar := twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0)
    let H := finiteSetCoverInstance sys g ξVec yVec vStar
    H.minCoverSize = sInf {k : ℕ |
      kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0) k = vStar} := by
  intro vStar H
  have heq : {k : ℕ |
      kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0) k = vStar} =
      Set.Ici H.minCoverSize := by
    ext k
    exact twoStage_eq_kAdapt_iff_minCoverSize_le sys g ξVec yVec ht hfeas k
  rw [heq, csInf_Ici]

end SetCoverReduction

/-! ### 2. Big-$M$ Subproblem Formulation (`eq:max_set_cover`, `main.tex:865-873`) -/

section BigMSubproblem

/-- Feasibility predicate for the big-$M$ subproblem `eq:max_set_cover` (`main.tex:865-873`) on an
uncovered scenario subset `U' : Finset (Fin t)` with `x = 0` (`A(ξ) x = 0`). -/
def IsBigMFeasible {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t))
    (yIdx : Fin m_Y) (z : Fin t → ℕ) : Prop :=
  (∀ u : Fin t, z u = 0 ∨ z u = 1) ∧
  (∀ u ∈ U', g 0 (yVec yIdx) (ξVec u) ≤ vStarReal + M * (1 - (z u : ℝ))) ∧
  (∀ u ∈ U', ∀ l : Fin m,
    sys.evalH (ξVec u) l - M * (1 - (z u : ℝ)) ≤
      (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec yIdx)).ofLp) l)

lemma isBigMFeasible_def {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t))
    (yIdx : Fin m_Y) (z : Fin t → ℕ) :
    IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z =
      ((∀ u : Fin t, z u = 0 ∨ z u = 1) ∧
        (∀ u ∈ U', g 0 (yVec yIdx) (ξVec u) ≤ vStarReal + M * (1 - (z u : ℝ))) ∧
        (∀ u ∈ U', ∀ l : Fin m,
          sys.evalH (ξVec u) l - M * (1 - (z u : ℝ)) ≤
            (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec yIdx)).ofLp) l)) := by
  simp only [IsBigMFeasible]

@[simp]
lemma isBigMFeasible_iff {n_y n_ξ m t m_Y : ℕ}
    {sys : AffineConstrSystem 1 n_y n_ξ m}
    {g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {ξVec : Fin t → EuclidVec n_ξ}
    {yVec : Fin m_Y → (Fin n_y → ℤ)}
    {vStarReal M : ℝ} {U' : Finset (Fin t)}
    {yIdx : Fin m_Y} {z : Fin t → ℕ} :
    IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z ↔
      (∀ u : Fin t, z u = 0 ∨ z u = 1) ∧
      (∀ u ∈ U', g 0 (yVec yIdx) (ξVec u) ≤ vStarReal + M * (1 - (z u : ℝ))) ∧
      (∀ u ∈ U', ∀ l : Fin m,
        sys.evalH (ξVec u) l - M * (1 - (z u : ℝ)) ≤
          (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec yIdx)).ofLp) l) :=
  isBigMFeasible_def sys g ξVec yVec vStarReal M U' yIdx z ▸ Iff.rfl

/-- Optimal value `opt(U')` of the big-$M$ integer program `eq:max_set_cover`. -/
noncomputable def maxSetCoverBigMVal {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t)) : ℕ :=
  sSup {n : ℕ | ∃ (yIdx : Fin m_Y) (z : Fin t → ℕ),
    IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z ∧ (∑ u ∈ U', z u) = n}

lemma maxSetCoverBigMVal_def {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t)) :
    maxSetCoverBigMVal sys g ξVec yVec vStarReal M U' =
      sSup {n : ℕ | ∃ (yIdx : Fin m_Y) (z : Fin t → ℕ),
        IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z ∧ (∑ u ∈ U', z u) = n} := by
  simp only [maxSetCoverBigMVal]

private lemma isFeasible_zero_iff_evalH_le_evalB {n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    sys.IsFeasible 0 y ξ ↔
      ∀ l : Fin m, sys.evalH ξ l ≤ (sys.evalB ξ *ᵥ (intToEuclid y).ofLp) l := by
  rw [AffineConstrSystem.isFeasible_iff]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_add]

private lemma isBigMFeasible_indicator_of_large_M {n_y n_ξ m t m_Y : ℕ}
    {sys : AffineConstrSystem 1 n_y n_ξ m}
    {g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {ξVec : Fin t → EuclidVec n_ξ}
    {yVec : Fin m_Y → (Fin n_y → ℤ)}
    {vStarReal M : ℝ} (U' : Finset (Fin t))
    (hMg : ∀ j : Fin m_Y, ∀ u : Fin t, g 0 (yVec j) (ξVec u) - vStarReal ≤ M)
    (hMB : ∀ j : Fin m_Y, ∀ u : Fin t, ∀ l : Fin m,
      sys.evalH (ξVec u) l - (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec j)).ofLp) l ≤ M)
    (j : Fin m_Y) :
    let S_j : Fin m_Y → Finset (Fin t) := fun k ↦
      (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets k
    let z : Fin t → ℕ := fun u ↦ if u ∈ S_j j ∩ U' then 1 else 0
    IsBigMFeasible sys g ξVec yVec vStarReal M U' j z ∧
      (∑ u ∈ U', z u) = (S_j j ∩ U').card := by
  classical
  intro S_j z
  refine ⟨⟨fun u ↦ by dsimp only [z]; split_ifs <;> simp, ?_, ?_⟩, ?_⟩
  · intro u _
    dsimp only [z]
    split_ifs with hu
    · have hmem := mem_sets_finiteSetCoverInstance_iff.mp (Finset.mem_inter.mp hu).1
      simpa only [Nat.cast_one, sub_self, mul_zero, add_zero] using
        EReal.coe_le_coe_iff.mp hmem.2
    · simp only [Nat.cast_zero, sub_zero, mul_one]; linarith [hMg j u]
  · intro u _ l
    dsimp only [z]
    split_ifs with hu
    · have hmem := mem_sets_finiteSetCoverInstance_iff.mp (Finset.mem_inter.mp hu).1
      simpa only [Nat.cast_one, sub_self, mul_zero, sub_zero] using
        (isFeasible_zero_iff_evalH_le_evalB sys (yVec j) (ξVec u)).mp hmem.1 l
    · simp only [Nat.cast_zero, sub_zero, mul_one]; linarith [hMB j u l]
  · calc
      ∑ u ∈ U', z u = ∑ u ∈ U', (if u ∈ S_j j ∩ U' then 1 else 0) := rfl
      _ = (U'.filter fun u ↦ u ∈ S_j j ∩ U').card := (Finset.card_filter _ _).symm
      _ = (S_j j ∩ U').card := by
          congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter]; tauto

private lemma mem_sets_of_isBigMFeasible_one {n_y n_ξ m t m_Y : ℕ}
    {sys : AffineConstrSystem 1 n_y n_ξ m}
    {g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {ξVec : Fin t → EuclidVec n_ξ} {yVec : Fin m_Y → (Fin n_y → ℤ)}
    {vStarReal M : ℝ} {U' : Finset (Fin t)} {yIdx : Fin m_Y} {z : Fin t → ℕ}
    (hfeas : IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z)
    {u : Fin t} (huU : u ∈ U') (hzu : z u = 1) :
    u ∈ (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets yIdx := by
  rw [mem_sets_finiteSetCoverInstance_iff]
  have hg := hfeas.2.1 u huU
  have hB := hfeas.2.2 u huU
  simp only [hzu, Nat.cast_one, sub_self, mul_zero, add_zero, sub_zero] at hg hB
  exact ⟨(isFeasible_zero_iff_evalH_le_evalB sys (yVec yIdx) (ξVec u)).mpr hB,
    EReal.coe_le_coe_iff.mpr hg⟩

private lemma bddAbove_bigMSet {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ) (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t)) :
    BddAbove {n : ℕ | ∃ (yIdx : Fin m_Y) (z : Fin t → ℕ),
      IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z ∧ (∑ u ∈ U', z u) = n} := by
  refine ⟨U'.card, ?_⟩
  rintro n ⟨yIdx, z, hfeas, rfl⟩
  calc
    ∑ u ∈ U', z u ≤ ∑ _u ∈ U', (1 : ℕ) := Finset.sum_le_sum fun u _ ↦ by
      rcases hfeas.1 u with h0 | h1 <;> omega
    _ = U'.card := by simp

/-- **Big-$M$ equivalence (`eq:max_set_cover`, `main.tex:865-873`)**: whenever `0 < m_Y` and
`M` bounds both `g(0, y_j, ξ_u) - v^*` and `h(ξ_u)_l - (B(ξ_u) y_j)_l` for all `j, u, l`, the
optimal value of `eq:max_set_cover` equals `max_{j} |(S_j ∩ U')|`. -/
theorem bigM_maxSetCover_eq {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t))
    (hmY : 0 < m_Y)
    (hMg : ∀ j : Fin m_Y, ∀ u : Fin t, g 0 (yVec j) (ξVec u) - vStarReal ≤ M)
    (hMB : ∀ j : Fin m_Y, ∀ u : Fin t, ∀ l : Fin m,
      sys.evalH (ξVec u) l - (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec j)).ofLp) l ≤ M) :
    maxSetCoverBigMVal sys g ξVec yVec vStarReal M U' =
      Finset.univ.sup fun j : Fin m_Y ↦
        ((finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets j ∩ U').card := by
  classical
  let S_j : Fin m_Y → Finset (Fin t) := fun k ↦
    (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets k
  change maxSetCoverBigMVal sys g ξVec yVec vStarReal M U' =
    Finset.univ.sup fun j : Fin m_Y ↦ (S_j j ∩ U').card
  let S : Set ℕ := {n : ℕ | ∃ (yIdx : Fin m_Y) (z : Fin t → ℕ),
    IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z ∧ (∑ u ∈ U', z u) = n}
  have hbdd : BddAbove S := bddAbove_bigMSet sys g ξVec yVec vStarReal M U'
  have hne : S.Nonempty := by
    obtain ⟨hfeas₀, hsum₀⟩ := isBigMFeasible_indicator_of_large_M U' hMg hMB ⟨0, hmY⟩
    exact ⟨_, ⟨0, hmY⟩, _, hfeas₀, hsum₀⟩
  rw [maxSetCoverBigMVal_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro n ⟨yIdx, z, hfeas, rfl⟩
    have hle_card : ∑ u ∈ U', z u ≤ (S_j yIdx ∩ U').card := by
      have hterm : ∀ u ∈ U', z u ≤ if u ∈ S_j yIdx ∩ U' then 1 else 0 := by
        intro u huU
        rcases hfeas.1 u with hz0 | hz1
        · simp [hz0]
        · have hmem : u ∈ S_j yIdx ∩ U' :=
            Finset.mem_inter.mpr ⟨mem_sets_of_isBigMFeasible_one hfeas huU hz1, huU⟩
          simp [hz1, hmem]
      calc
        ∑ u ∈ U', z u ≤ ∑ u ∈ U', (if u ∈ S_j yIdx ∩ U' then 1 else 0) :=
          Finset.sum_le_sum hterm
        _ = (U'.filter fun u ↦ u ∈ S_j yIdx ∩ U').card := (Finset.card_filter _ _).symm
        _ = (S_j yIdx ∩ U').card := by
          congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    exact hle_card.trans
      (Finset.le_sup (f := fun j : Fin m_Y ↦ (S_j j ∩ U').card) (Finset.mem_univ yIdx))
  · refine Finset.sup_le fun j _ ↦ ?_
    obtain ⟨hfeas_j, hsum_j⟩ := isBigMFeasible_indicator_of_large_M U' hMg hMB j
    exact le_csSup hbdd ⟨j, _, hfeas_j, hsum_j⟩

/-- Existence of an optimal solution `(yIdx^*, z^*)` attaining `maxSetCoverBigMVal`. -/
theorem exists_isBigMFeasible_optimal {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t))
    (hmY : 0 < m_Y)
    (hMg : ∀ j : Fin m_Y, ∀ u : Fin t, g 0 (yVec j) (ξVec u) - vStarReal ≤ M)
    (hMB : ∀ j : Fin m_Y, ∀ u : Fin t, ∀ l : Fin m,
      sys.evalH (ξVec u) l - (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec j)).ofLp) l ≤ M) :
    ∃ (yIdx : Fin m_Y) (z : Fin t → ℕ),
      IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z ∧
        (∑ u ∈ U', z u) = maxSetCoverBigMVal sys g ξVec yVec vStarReal M U' := by
  let S_j : Fin m_Y → Finset (Fin t) := fun k ↦
    (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets k
  have hne_univ : (Finset.univ : Finset (Fin m_Y)).Nonempty := ⟨⟨0, hmY⟩, Finset.mem_univ _⟩
  obtain ⟨jStar, _, hjStar⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin m_Y ↦ (S_j j ∩ U').card) hne_univ
  obtain ⟨hfeas_j, hsum_j⟩ := isBigMFeasible_indicator_of_large_M U' hMg hMB jStar
  refine ⟨jStar, _, hfeas_j, ?_⟩
  rw [hsum_j, bigM_maxSetCover_eq sys g ξVec yVec vStarReal M U' hmY hMg hMB]
  change (S_j jStar ∩ U').card = Finset.univ.sup fun j : Fin m_Y ↦ (S_j j ∩ U').card
  exact le_antisymm
    (Finset.le_sup (f := fun j : Fin m_Y ↦ (S_j j ∩ U').card) (Finset.mem_univ jStar))
    (Finset.sup_le fun j _ ↦ hjStar j (Finset.mem_univ j))

/-- Any optimal solution `(yIdx^*, z^*)` of `eq:max_set_cover` selects a set `S_{yIdx^*}`
maximizing `|(S_j ∩ U')|`, and the scenarios removed by `z^* u = 1` are precisely
`S_{yIdx^*} ∩ U'`. -/
theorem isBigMFeasible_optimal_spec {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (vStarReal M : ℝ) (U' : Finset (Fin t))
    (hmY : 0 < m_Y)
    (hMg : ∀ j : Fin m_Y, ∀ u : Fin t, g 0 (yVec j) (ξVec u) - vStarReal ≤ M)
    (hMB : ∀ j : Fin m_Y, ∀ u : Fin t, ∀ l : Fin m,
      sys.evalH (ξVec u) l - (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec j)).ofLp) l ≤ M)
    {yIdx : Fin m_Y} {z : Fin t → ℕ}
    (hfeas : IsBigMFeasible sys g ξVec yVec vStarReal M U' yIdx z)
    (hopt : (∑ u ∈ U', z u) = maxSetCoverBigMVal sys g ξVec yVec vStarReal M U') :
    (∀ j : Fin m_Y,
      ((finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets j ∩ U').card ≤
        ((finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets yIdx ∩ U').card) ∧
      (U'.filter fun u ↦ z u = 1) =
        (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets yIdx ∩ U' ∧
      (U' \ U'.filter fun u ↦ z u = 1) =
        U' \ (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets yIdx := by
  classical
  let S_j : Fin m_Y → Finset (Fin t) := fun k ↦
    (finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)).sets k
  change (∀ j : Fin m_Y, (S_j j ∩ U').card ≤ (S_j yIdx ∩ U').card) ∧
    (U'.filter fun u ↦ z u = 1) = S_j yIdx ∩ U' ∧
    (U' \ U'.filter fun u ↦ z u = 1) = U' \ S_j yIdx
  have hsub : (U'.filter fun u ↦ z u = 1) ⊆ S_j yIdx ∩ U' := fun u hu ↦ by
    obtain ⟨huU, hzu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_inter.mpr ⟨mem_sets_of_isBigMFeasible_one hfeas huU hzu, huU⟩
  have hcard_eq : (U'.filter fun u ↦ z u = 1).card = ∑ u ∈ U', z u := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases hfeas.1 u with hz0 | hz1
    · simp [hz0]
    · simp [hz1]
  have hval : ∑ u ∈ U', z u = Finset.univ.sup fun j : Fin m_Y ↦ (S_j j ∩ U').card :=
    hopt.trans (bigM_maxSetCover_eq sys g ξVec yVec vStarReal M U' hmY hMg hMB)
  have hle_filt : (S_j yIdx ∩ U').card ≤ (U'.filter fun u ↦ z u = 1).card := by
    rw [hcard_eq, hval]
    exact Finset.le_sup (f := fun j : Fin m_Y ↦ (S_j j ∩ U').card) (Finset.mem_univ yIdx)
  have heq_filt : (U'.filter fun u ↦ z u = 1) = S_j yIdx ∩ U' :=
    Finset.eq_of_subset_of_card_le hsub hle_filt
  have hmax : ∀ j : Fin m_Y, (S_j j ∩ U').card ≤ (S_j yIdx ∩ U').card := fun j ↦ by
    rw [← heq_filt, hcard_eq, hval]
    exact Finset.le_sup (f := fun j : Fin m_Y ↦ (S_j j ∩ U').card) (Finset.mem_univ j)
  refine ⟨hmax, heq_filt, ?_⟩
  rw [heq_filt]; ext u; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto

end BigMSubproblem

/-! ### 3. Algorithm 1 (`alg:greedy_setcover`) Harmonic Bound & Lower Bound (`main.tex:875-907`) -/

section GreedyAlgorithmBounds

/-- Step-by-step execution trace of Algorithm 1 (`alg:greedy_setcover`) starting from uncovered
scenario subset `U'`: while `U'` is nonempty, pick *any* `jstar` maximizing `(H.sets j ∩ U').card`,
append `jstar` to the selected list, and recurse on `U' \ H.sets jstar`. -/
inductive IsAlg1GreedyTrace (H : Computability.SetCoverInstance) :
    Finset (Fin H.numElems) → List (Fin H.numSets) → Prop
  | done : IsAlg1GreedyTrace H ∅ []
  | step (U' : Finset (Fin H.numElems)) (jstar : Fin H.numSets)
      (trace : List (Fin H.numSets)) :
      U'.Nonempty →
      (∀ j : Fin H.numSets, (H.sets j ∩ U').card ≤ (H.sets jstar ∩ U').card) →
      IsAlg1GreedyTrace H (U' \ H.sets jstar) trace →
      IsAlg1GreedyTrace H U' (jstar :: trace)

/-- Complete execution trace of Algorithm 1 (`alg:greedy_setcover`) starting from
`U' = Finset.univ`. -/
def IsGreedyCoverTrace (H : Computability.SetCoverInstance)
    (trace : List (Fin H.numSets)) : Prop :=
  IsAlg1GreedyTrace H Finset.univ trace

lemma isGreedyCoverTrace_def (H : Computability.SetCoverInstance)
    (trace : List (Fin H.numSets)) :
    IsGreedyCoverTrace H trace = IsAlg1GreedyTrace H Finset.univ trace := by
  simp only [IsGreedyCoverTrace]

private lemma exists_isAlg1GreedyTrace_aux (H : Computability.SetCoverInstance)
    (hcov : H.IsCoverable) :
    ∀ n : ℕ, ∀ U' : Finset (Fin H.numElems), U'.card ≤ n →
      ∃ trace : List (Fin H.numSets), IsAlg1GreedyTrace H U' trace := by
  intro n
  induction n with
  | zero =>
    intro U' hU'
    have hemp : U' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU')
    subst hemp
    exact ⟨[], IsAlg1GreedyTrace.done⟩
  | succ n ih =>
    intro U' hU'
    by_cases hemp : U' = ∅
    · subst hemp
      exact ⟨[], IsAlg1GreedyTrace.done⟩
    · have hne : U'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨j₀, _, hv₀j₀⟩ := H.isCoverable_iff_isCover_univ.mp hcov v₀
      have huniv_ne : (Finset.univ : Finset (Fin H.numSets)).Nonempty :=
        ⟨j₀, Finset.mem_univ j₀⟩
      obtain ⟨jstar, _, hjstar⟩ :=
        Finset.exists_max_image Finset.univ (fun j : Fin H.numSets ↦ (H.sets j ∩ U').card) huniv_ne
      have hpos : 0 < (H.sets jstar ∩ U').card := Nat.lt_of_lt_of_le
        (Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀j₀, hv₀⟩⟩)
        (hjstar j₀ (Finset.mem_univ j₀))
      have hlt_card : (U' \ H.sets jstar).card < U'.card := by
        have hsum := Finset.card_sdiff_add_card_inter U' (H.sets jstar)
        rw [Finset.inter_comm] at hsum; omega
      obtain ⟨trace', htr'⟩ := ih (U' \ H.sets jstar) (by omega)
      exact ⟨jstar :: trace',
        IsAlg1GreedyTrace.step U' jstar trace' hne (fun j ↦ hjstar j (Finset.mem_univ j)) htr'⟩

/-- Every coverable Set Cover instance `H` admits at least one Algorithm 1 greedy execution trace.
-/
theorem exists_isGreedyCoverTrace_of_isCoverable {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) :
    ∃ trace : List (Fin H.numSets), IsGreedyCoverTrace H trace :=
  exists_isAlg1GreedyTrace_aux H hcov H.numElems Finset.univ (by simp)

private lemma subset_biUnion_of_isAlg1GreedyTrace {H : Computability.SetCoverInstance}
    {U' : Finset (Fin H.numElems)} {trace : List (Fin H.numSets)}
    (htr : IsAlg1GreedyTrace H U' trace) :
    U' ⊆ trace.toFinset.biUnion H.sets := by
  classical
  induction htr with
  | done => simp
  | step U' jstar trace _ _ _ ih =>
    intro v hv
    by_cases hvj : v ∈ H.sets jstar
    · exact Finset.mem_biUnion.mpr ⟨jstar, by simp, hvj⟩
    · obtain ⟨j, hj, hvj'⟩ := Finset.mem_biUnion.mp (ih (Finset.mem_sdiff.mpr ⟨hv, hvj⟩))
      exact Finset.mem_biUnion.mpr ⟨j, by simp [hj], hvj'⟩

/-- Every complete Algorithm 1 execution trace `trace` yields a valid set cover `trace.toFinset`.
-/
theorem isCover_toFinset_of_isGreedyCoverTrace {H : Computability.SetCoverInstance}
    {trace : List (Fin H.numSets)} (htr : IsGreedyCoverTrace H trace) :
    H.IsCover trace.toFinset := fun v ↦
  Finset.mem_biUnion.mp (subset_biUnion_of_isAlg1GreedyTrace htr (Finset.mem_univ v))

private lemma disjoint_sets_of_isAlg1GreedyTrace {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) {U' : Finset (Fin H.numElems)} {trace : List (Fin H.numSets)}
    (htr : IsAlg1GreedyTrace H U' trace) :
    ∀ j ∈ trace, (H.sets j ∩ U').Nonempty := by
  induction htr with
  | done => intro j hj; simp at hj
  | step U' jstar trace hne hmax _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with heq | hj'
    · obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨j₀, _, hv₀j₀⟩ := H.isCoverable_iff_isCover_univ.mp hcov v₀
      have hpos : 0 < (H.sets jstar ∩ U').card :=
        Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀j₀, hv₀⟩⟩) (hmax j₀)
      rw [heq]; exact Finset.card_pos.mp hpos
    · obtain ⟨v, hv⟩ := ih j hj'
      have hv_inter := Finset.mem_inter.mp hv
      exact ⟨v, Finset.mem_inter.mpr ⟨hv_inter.1, (Finset.mem_sdiff.mp hv_inter.2).1⟩⟩

private lemma nodup_of_isAlg1GreedyTrace {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) {U' : Finset (Fin H.numElems)} {trace : List (Fin H.numSets)}
    (htr : IsAlg1GreedyTrace H U' trace) :
    trace.Nodup := by
  induction htr with
  | done => simp
  | step U' jstar trace _ _ htr' ih =>
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih⟩
    obtain ⟨v, hv⟩ := disjoint_sets_of_isAlg1GreedyTrace hcov htr' jstar hmem
    have hv' := Finset.mem_inter.mp hv
    exact (Finset.mem_sdiff.mp hv'.2).2 hv'.1

/-- On a coverable instance `H`, no set is selected twice in an Algorithm 1 execution trace. -/
theorem nodup_of_isGreedyCoverTrace {H : Computability.SetCoverInstance} (hcov : H.IsCoverable)
    {trace : List (Fin H.numSets)} (htr : IsGreedyCoverTrace H trace) :
    trace.Nodup :=
  nodup_of_isAlg1GreedyTrace hcov htr

/-- On a coverable instance `H`, `trace.toFinset.card = trace.length` for any Algorithm 1 trace.
-/
theorem card_toFinset_eq_length_of_isGreedyCoverTrace {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) {trace : List (Fin H.numSets)} (htr : IsGreedyCoverTrace H trace) :
    trace.toFinset.card = trace.length :=
  List.toFinset_card_of_nodup (nodup_of_isGreedyCoverTrace hcov htr)

private noncomputable def traceUncovered (H : Computability.SetCoverInstance) :
    Finset (Fin H.numElems) → List (Fin H.numSets) → ℕ → Finset (Fin H.numElems)
  | U', _, 0 => U'
  | U', [], _ + 1 => U'
  | U', j :: js, t + 1 => traceUncovered H (U' \ H.sets j) js t

private lemma traceUncovered_zero (H : Computability.SetCoverInstance)
    (U' : Finset (Fin H.numElems)) (trace : List (Fin H.numSets)) :
    traceUncovered H U' trace 0 = U' := by
  cases trace <;> rfl

private lemma traceUncovered_step_props {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) {U' : Finset (Fin H.numElems)} {trace : List (Fin H.numSets)}
    (htr : IsAlg1GreedyTrace H U' trace) :
    ∀ t < trace.length,
      let N := traceUncovered H U' trace t \ traceUncovered H U' trace (t + 1)
      traceUncovered H U' trace (t + 1) ⊆ traceUncovered H U' trace t ∧
        0 < N.card ∧
        ∀ j : Fin H.numSets, (H.sets j ∩ traceUncovered H U' trace t).card ≤ N.card := by
  induction htr with
  | done => intro t ht; simp at ht
  | step U' jstar trace hne hmax _ ih =>
    intro t ht
    cases t with
    | zero =>
      dsimp only [traceUncovered]
      rw [traceUncovered_zero]
      have hsdiff_eq : U' \ (U' \ H.sets jstar) = H.sets jstar ∩ U' := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [hsdiff_eq]
      obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨j₀, _, hv₀j₀⟩ := H.isCoverable_iff_isCover_univ.mp hcov v₀
      have hpos : 0 < (H.sets jstar ∩ U').card :=
        Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀j₀, hv₀⟩⟩) (hmax j₀)
      exact ⟨Finset.sdiff_subset, hpos, hmax⟩
    | succ t =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
      exact ih t ht

private lemma harmonic_mono_real' {a b : ℕ} (h : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  have hq : harmonic a ≤ harmonic b := by
    rw [harmonic, harmonic]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ by positivity
  exact_mod_cast hq

private lemma sub_mul_one_div_le_harmonic_sub' {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    ((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) ≤ (harmonic b : ℝ) - (harmonic a : ℝ) := by
  have hharm : (harmonic b : ℝ) - (harmonic a : ℝ) =
      ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hq : harmonic a + ∑ k ∈ Finset.Ico a b, ((k + 1 : ℕ) : ℚ)⁻¹ = harmonic b := by
      simpa [harmonic] using Finset.sum_range_add_sum_Ico (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹) hab
    have hr : (harmonic a : ℝ) + ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
        (harmonic b : ℝ) := by
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
      simpa [Rat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hcast
    linarith
  have hlhs : ((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) =
      ∑ _k ∈ Finset.Ico a b, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hharm, hlhs]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hklt : k < b := (Finset.mem_Ico.mp hk).2
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkd_real : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans hklt hbd
  exact one_div_le_one_div_of_le hkpos hkd_real

/-- **Chvátal harmonic bound for arbitrary optimal tie-breaking Algorithm 1 traces**:
any valid `IsGreedyCoverTrace H trace` satisfies
`trace.length ≤ harmonic H.maxSetCard * H.minCoverSize`. -/
theorem length_le_harmonic_maxSetCard_mul_minCoverSize_of_isGreedyCoverTrace
    {H : Computability.SetCoverInstance} (hcov : H.IsCoverable)
    {trace : List (Fin H.numSets)} (htr : IsGreedyCoverTrace H trace) :
    (trace.length : ℝ) ≤ (harmonic H.maxSetCard : ℝ) * (H.minCoverSize : ℝ) := by
  let T : ℕ := trace.length
  let U_seq : ℕ → Finset (Fin H.numElems) := traceUncovered H Finset.univ trace
  let N : ℕ → Finset (Fin H.numElems) := fun t ↦ U_seq t \ U_seq (t + 1)
  let d : ℕ → ℕ := fun t ↦ (N t).card
  have hstep_prop := traceUncovered_step_props hcov htr
  let price : Fin H.numElems → ℝ :=
    fun v ↦ ∑ t ∈ Finset.range T, if v ∈ N t then (1 : ℝ) / (d t : ℝ) else 0
  have hprice_nonneg : ∀ v : Fin H.numElems, 0 ≤ price v := fun v ↦
    Finset.sum_nonneg fun t _ ↦ by split_ifs <;> positivity
  have hsum_price : ∑ v : Fin H.numElems, price v = (T : ℝ) := by
    calc
      ∑ v : Fin H.numElems, price v
        = ∑ t ∈ Finset.range T,
            ∑ v : Fin H.numElems, (if v ∈ N t then (1 : ℝ) / (d t : ℝ) else 0) := Finset.sum_comm
      _ = ∑ t ∈ Finset.range T, ∑ _v ∈ N t, (1 : ℝ) / (d t : ℝ) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ t ∈ Finset.range T, (1 : ℝ) := Finset.sum_congr rfl fun t ht ↦ by
          have hd_pos : 0 < d t := (hstep_prop t (Finset.mem_range.mp ht)).2.1
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hd_pos.ne')]
      _ = (T : ℝ) := by simp
  have hset_price : ∀ j : Fin H.numSets,
      ∑ v ∈ H.sets j, price v ≤ (harmonic (H.sets j).card : ℝ) := by
    intro j
    let u : ℕ → ℕ := fun t ↦ (H.sets j ∩ U_seq t).card
    have hu_drop : ∀ t < T,
        u (t + 1) ≤ u t ∧ (H.sets j ∩ N t).card = u t - u (t + 1) := by
      intro t ht
      have hsub_inter : H.sets j ∩ U_seq (t + 1) ⊆ H.sets j ∩ U_seq t :=
        Finset.inter_subset_inter Finset.Subset.rfl (hstep_prop t ht).1
      have hinter_eq : H.sets j ∩ N t =
          (H.sets j ∩ U_seq t) \ (H.sets j ∩ U_seq (t + 1)) := by
        dsimp only [N]; ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
      exact ⟨Finset.card_le_card hsub_inter,
        by rw [hinter_eq, Finset.card_sdiff_of_subset hsub_inter]⟩
    have hsum_j : ∑ v ∈ H.sets j, price v =
        ∑ t ∈ Finset.range T, ((u t - u (t + 1) : ℕ) : ℝ) * ((1 : ℝ) / (d t : ℝ)) := by
      calc
        ∑ v ∈ H.sets j, price v
          = ∑ t ∈ Finset.range T,
              ∑ v ∈ H.sets j, (if v ∈ N t then (1 : ℝ) / (d t : ℝ) else 0) := Finset.sum_comm
        _ = ∑ t ∈ Finset.range T, ∑ _v ∈ H.sets j ∩ N t, (1 : ℝ) / (d t : ℝ) :=
            Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        _ = ∑ t ∈ Finset.range T, ((u t - u (t + 1) : ℕ) : ℝ) * ((1 : ℝ) / (d t : ℝ)) :=
            Finset.sum_congr rfl fun t ht ↦ by
              rw [Finset.sum_const, nsmul_eq_mul, (hu_drop t (Finset.mem_range.mp ht)).2]
    rw [hsum_j]
    have hstep_le :
        ∑ t ∈ Finset.range T, ((u t - u (t + 1) : ℕ) : ℝ) * ((1 : ℝ) / (d t : ℝ)) ≤
          ∑ t ∈ Finset.range T, ((harmonic (u t) : ℝ) - (harmonic (u (t + 1)) : ℝ)) :=
      Finset.sum_le_sum fun t ht ↦
        have htT : t < T := Finset.mem_range.mp ht
        sub_mul_one_div_le_harmonic_sub' (hu_drop t htT).1 ((hstep_prop t htT).2.2 j)
    refine hstep_le.trans ?_
    rw [Finset.sum_range_sub' (fun t ↦ (harmonic (u t) : ℝ)) T]
    have hu0 : u 0 = (H.sets j).card := by simp [u, U_seq, traceUncovered_zero]
    have huT_nonneg : 0 ≤ (harmonic (u T) : ℝ) := by
      simpa using harmonic_mono_real' (Nat.zero_le (u T))
    rw [hu0]; linarith
  obtain ⟨Copt, hCopt, hcard_opt⟩ := H.exists_isCover_card_eq_minCoverSize hcov
  have hcov_ineq : ∑ v : Fin H.numElems, price v ≤ ∑ j ∈ Copt, ∑ v ∈ H.sets j, price v := by
    calc
      ∑ v : Fin H.numElems, price v
        ≤ ∑ v : Fin H.numElems, ∑ j ∈ Copt, (if v ∈ H.sets j then price v else 0) :=
          Finset.sum_le_sum fun v _ ↦ by
            obtain ⟨j, hj, hv⟩ := hCopt v
            simpa [hv] using Finset.single_le_sum
              (f := fun j' ↦ if v ∈ H.sets j' then price v else 0)
              (fun j' _ ↦ by by_cases hv' : v ∈ H.sets j' <;> simp [hv', hprice_nonneg v]) hj
      _ = ∑ j ∈ Copt, ∑ v : Fin H.numElems, (if v ∈ H.sets j then price v else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Copt, ∑ v ∈ H.sets j, price v := Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    (T : ℝ) = ∑ v : Fin H.numElems, price v := hsum_price.symm
    _ ≤ ∑ j ∈ Copt, ∑ v ∈ H.sets j, price v := hcov_ineq
    _ ≤ ∑ _j ∈ Copt, (harmonic H.maxSetCard : ℝ) := Finset.sum_le_sum fun j _ ↦
        (hset_price j).trans (harmonic_mono_real' (H.card_sets_le_maxSetCard j))
    _ = (harmonic H.maxSetCard : ℝ) * (H.minCoverSize : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_opt, mul_comm]

/-- **Logarithmic Johnson/Chvátal bound for arbitrary optimal tie-breaking Algorithm 1 traces**:
whenever `H.IsCoverable` and `1 ≤ H.numElems`, any `IsGreedyCoverTrace H trace` satisfies
`trace.length ≤ (1 + Real.log H.numElems) * H.minCoverSize`. -/
theorem length_le_one_add_log_mul_minCoverSize_of_isGreedyCoverTrace
    {H : Computability.SetCoverInstance} (hcov : H.IsCoverable) (hne : 1 ≤ H.numElems)
    {trace : List (Fin H.numSets)} (htr : IsGreedyCoverTrace H trace) :
    (trace.length : ℝ) ≤ (1 + Real.log (H.numElems : ℝ)) * (H.minCoverSize : ℝ) := by
  refine (length_le_harmonic_maxSetCard_mul_minCoverSize_of_isGreedyCoverTrace hcov htr).trans ?_
  have hharm : (harmonic H.maxSetCard : ℝ) ≤ (harmonic H.numElems : ℝ) :=
    harmonic_mono_real' H.maxSetCard_le_numElems
  have hlog : (harmonic H.numElems : ℝ) ≤ 1 + Real.log (H.numElems : ℝ) := by
    have hy : (1 : ℝ) ≤ (H.numElems : ℝ) := by exact_mod_cast hne
    simpa [Nat.floor_natCast] using harmonic_floor_le_one_add_log (H.numElems : ℝ) hy
  exact mul_le_mul_of_nonneg_right (hharm.trans hlog) (Nat.cast_nonneg _)

/-- Canonical greedy set cover obtained from an optimal-gain Algorithm 1 trace. -/
noncomputable def _root_.Computability.SetCoverInstance.greedySetCover
    (H : Computability.SetCoverInstance) : Finset (Fin H.numSets) :=
  if h : H.IsCoverable then
    (Classical.choose (exists_isGreedyCoverTrace_of_isCoverable h)).toFinset
  else ∅

private theorem _root_.Computability.SetCoverInstance.isCover_greedySetCover
    (H : Computability.SetCoverInstance) (hcov : H.IsCoverable) :
    H.IsCover H.greedySetCover := by
  simp only [Computability.SetCoverInstance.greedySetCover, hcov, ↓reduceDIte]
  exact isCover_toFinset_of_isGreedyCoverTrace
    (Classical.choose_spec (exists_isGreedyCoverTrace_of_isCoverable hcov))

private theorem
    _root_.Computability.SetCoverInstance.card_greedySetCover_le_one_add_log_mul_minCoverSize
    (H : Computability.SetCoverInstance) (hcov : H.IsCoverable) (hne : 0 < H.numElems) :
    (H.greedySetCover.card : ℝ) ≤
      (1 + Real.log (H.numElems : ℝ)) * (H.minCoverSize : ℝ) := by
  simp only [Computability.SetCoverInstance.greedySetCover, hcov, ↓reduceDIte]
  have htr := Classical.choose_spec (exists_isGreedyCoverTrace_of_isCoverable hcov)
  rw [card_toFinset_eq_length_of_isGreedyCoverTrace hcov htr]
  exact length_le_one_add_log_mul_minCoverSize_of_isGreedyCoverTrace hcov hne htr

/-- **Algorithm 1 (`alg:greedy_setcover`) via canonical `H.greedySetCover`**: on any feasible
no-first-stage finite uncertainty instance with `1 ≤ t`, `H.greedySetCover` covers all `t`
scenarios, yields an `(k-ARO-C)` policy tuple of size `H.greedySetCover.card` attaining `vStar`,
and satisfies `H.greedySetCover.card ≤ (1 + ln t) * H.minCoverSize`. -/
theorem finiteSetCover_greedySetCover_thm {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 1 ≤ t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    let vStar := twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0)
    let H := finiteSetCoverInstance sys g ξVec yVec vStar
    H.IsCover H.greedySetCover ∧
      kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec)
          (constrObj g sys 0) H.greedySetCover.card = vStar ∧
      (H.greedySetCover.card : ℝ) ≤ (1 + Real.log (t : ℝ)) * (H.minCoverSize : ℝ) := by
  intro vStar H
  have ht0 : 0 < t := ht
  have hcovable : H.IsCoverable := isCoverable_finiteSetCoverInstance sys g ξVec yVec ht0 hfeas
  have hcov : H.IsCover H.greedySetCover := H.isCover_greedySetCover hcovable
  have hmin_le : H.minCoverSize ≤ H.greedySetCover.card := H.minCoverSize_le_card hcov
  have hkEq :
      kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec)
        (constrObj g sys 0) H.greedySetCover.card = vStar :=
    (twoStage_eq_kAdapt_iff_minCoverSize_le sys g ξVec yVec ht0 hfeas
      H.greedySetCover.card).mpr hmin_le
  have hlog : (H.greedySetCover.card : ℝ) ≤ (1 + Real.log (t : ℝ)) * (H.minCoverSize : ℝ) := by
    have hlog' := H.card_greedySetCover_le_one_add_log_mul_minCoverSize hcovable ht0
    rwa [show H.numElems = t from numElems_finiteSetCoverInstance sys g ξVec yVec vStar] at hlog'
  exact ⟨hcov, hkEq, hlog⟩

/-- **Algorithm 1 (`alg:greedy_setcover`) theorem for arbitrary optimal tie-breaking traces**:
on any feasible no-first-stage finite uncertainty instance with `1 ≤ t`, an optimal execution
trace exists, and ANY `IsGreedyCoverTrace H trace` yields a set cover `trace.toFinset`,
attains `(2RO-C)` optimal value `vStar` at `k = trace.length` (with `trace.toFinset.card =
trace.length`), and satisfies `trace.length ≤ (1 + ln t) * H.minCoverSize`. -/
theorem finiteSetCover_greedyTrace_thm {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    (ht : 1 ≤ t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0) :
    let vStar := twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0)
    let H := finiteSetCoverInstance sys g ξVec yVec vStar
    (∃ trace : List (Fin H.numSets), IsGreedyCoverTrace H trace) ∧
      ∀ trace : List (Fin H.numSets), IsGreedyCoverTrace H trace →
        H.IsCover trace.toFinset ∧
        trace.toFinset.card = trace.length ∧
        kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec)
          (constrObj g sys 0) trace.length = vStar ∧
        (trace.length : ℝ) ≤ (1 + Real.log (t : ℝ)) * (H.minCoverSize : ℝ) := by
  intro vStar H
  have ht0 : 0 < t := ht
  have hcovable : H.IsCoverable := isCoverable_finiteSetCoverInstance sys g ξVec yVec ht0 hfeas
  refine ⟨exists_isGreedyCoverTrace_of_isCoverable hcovable, fun trace htr ↦ ?_⟩
  have hcov : H.IsCover trace.toFinset := isCover_toFinset_of_isGreedyCoverTrace htr
  have hcard : trace.toFinset.card = trace.length :=
    card_toFinset_eq_length_of_isGreedyCoverTrace hcovable htr
  have hkEq : kAdaptConstrInnerVal (Set.range ξVec) (Set.range yVec)
      (constrObj g sys 0) trace.length = vStar :=
    (twoStage_eq_kAdapt_iff_minCoverSize_le sys g ξVec yVec ht0 hfeas trace.length).mpr
      (hcard ▸ H.minCoverSize_le_card hcov)
  have hne : 1 ≤ H.numElems := by
    rw [show H.numElems = t from numElems_finiteSetCoverInstance sys g ξVec yVec vStar]; exact ht
  have hlog : (trace.length : ℝ) ≤ (1 + Real.log (t : ℝ)) * (H.minCoverSize : ℝ) := by
    have hlog' := length_le_one_add_log_mul_minCoverSize_of_isGreedyCoverTrace hcovable hne htr
    rwa [show H.numElems = t from numElems_finiteSetCoverInstance sys g ξVec yVec vStar] at hlog'
  exact ⟨hcov, hcard, hkEq, hlog⟩

/-- On any coverable Set Cover instance with `1 ≤ H.numElems`, `0 < H.maxSetCard`. -/
theorem zero_lt_maxSetCard_of_isCoverable {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) (hne : 1 ≤ H.numElems) :
    0 < H.maxSetCard := by
  have hvol := H.numElems_le_minCoverSize_mul_maxSetCard hcov
  by_contra h0
  have hmax0 : H.maxSetCard = 0 := Nat.eq_zero_of_not_pos h0
  rw [hmax0, mul_zero] at hvol; omega

/-- **Lower bound Remark (`main.tex:902-907`)**: on any coverable Set Cover instance with
`1 ≤ H.numElems`, `⌈H.numElems / H.maxSetCard⌉₊ ≤ H.minCoverSize`. -/
theorem ceil_div_maxSetCard_le_minCoverSize {H : Computability.SetCoverInstance}
    (hcov : H.IsCoverable) (hne : 1 ≤ H.numElems) :
    Nat.ceil ((H.numElems : ℝ) / (H.maxSetCard : ℝ)) ≤ H.minCoverSize := by
  have hmax_pos : (0 : ℝ) < (H.maxSetCard : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_maxSetCard_of_isCoverable hcov hne)
  have hvol : (H.numElems : ℝ) ≤ (H.minCoverSize : ℝ) * (H.maxSetCard : ℝ) := by
    exact_mod_cast H.numElems_le_minCoverSize_mul_maxSetCard hcov
  exact Nat.ceil_le.mpr ((div_le_iff₀ hmax_pos).mpr hvol)

/-- **Lower bound Remark specialized to the first big-$M$ iteration `opt(U)` (`main.tex:902-907`)**:
whenever `1 ≤ t`, `vStar = (vStarReal : EReal)`, `(2RO-C)` is feasible, and `M` satisfies the
big-$M$ bounds, `0 < maxSetCoverBigMVal ... Finset.univ` and
`⌈t / maxSetCoverBigMVal ... Finset.univ⌉₊ ≤ H.minCoverSize`. -/
theorem ceil_div_bigM_le_minCoverSize {n_y n_ξ m t m_Y : ℕ}
    (sys : AffineConstrSystem 1 n_y n_ξ m)
    (g : EuclidVec 1 → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (ξVec : Fin t → EuclidVec n_ξ)
    (yVec : Fin m_Y → (Fin n_y → ℤ))
    {vStarReal M : ℝ}
    (ht : 1 ≤ t)
    (hfeas : IsConstrFeasible sys (Set.range ξVec) (fun _ ↦ Set.range yVec) 0)
    (hvStar :
      twoStageConstrInnerVal (Set.range ξVec) (Set.range yVec) (constrObj g sys 0) =
        (vStarReal : EReal))
    (hMg : ∀ j : Fin m_Y, ∀ u : Fin t, g 0 (yVec j) (ξVec u) - vStarReal ≤ M)
    (hMB : ∀ j : Fin m_Y, ∀ u : Fin t, ∀ l : Fin m,
      sys.evalH (ξVec u) l - (sys.evalB (ξVec u) *ᵥ (intToEuclid (yVec j)).ofLp) l ≤ M) :
    let H := finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)
    let optU := maxSetCoverBigMVal sys g ξVec yVec vStarReal M Finset.univ
    0 < optU ∧ optU = H.maxSetCard ∧
      Nat.ceil ((t : ℝ) / (optU : ℝ)) ≤ H.minCoverSize := by
  intro H optU
  have hmY : 0 < m_Y := zero_lt_numSets_of_isConstrFeasible ht hfeas
  have hcovable : H.IsCoverable := by
    dsimp only [H]; rw [← hvStar]
    exact isCoverable_finiteSetCoverInstance sys g ξVec yVec ht hfeas
  have hopt_eq : optU = H.maxSetCard := by
    dsimp only [optU]
    rw [bigM_maxSetCover_eq sys g ξVec yVec vStarReal M Finset.univ hmY hMg hMB]
    rw [Computability.SetCoverInstance.maxSetCard_def]
    dsimp only [H]
    let S : Fin m_Y → Finset (Fin t) := fun j ↦
      let _ := Classical.propDecidable
      Finset.univ.filter fun u : Fin t ↦
        sys.IsFeasible 0 (yVec j) (ξVec u) ∧ (g 0 (yVec j) (ξVec u) : EReal) ≤ (vStarReal : EReal)
    change (Finset.univ.sup fun j : Fin m_Y ↦ (S j ∩ Finset.univ).card) =
      Finset.univ.sup fun j : Fin m_Y ↦ (S j).card
    refine Finset.sup_congr rfl fun j _ ↦ ?_
    rw [Finset.inter_univ]
  have hpos : 0 < optU := hopt_eq ▸ zero_lt_maxSetCard_of_isCoverable hcovable ht
  have hceil : Nat.ceil ((t : ℝ) / (optU : ℝ)) ≤ H.minCoverSize := by
    have hnum : H.numElems = t :=
      numElems_finiteSetCoverInstance sys g ξVec yVec (vStarReal : EReal)
    have hceil' := ceil_div_maxSetCard_le_minCoverSize hcovable (hnum ▸ ht)
    rw [hnum] at hceil'
    rwa [hopt_eq]
  exact ⟨hpos, hopt_eq, hceil⟩

end GreedyAlgorithmBounds

end Papers.arxiv_2409_12630
