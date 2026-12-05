module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.DecisionDiagram.KnapsackMerging
public import PaperLib.Optimization.DecisionDiagram.NetworkFlow
public import Papers.arxiv_2403_19471.SelectiveAdaptability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust Assignment Problem: Vector-State BDDs, Exact NF, and Multi NF

This module formalizes Section 6.2 (`\label{subsec:assignment}`, `\label{model:2S-assignment}`) and
Electronic Companion Sections EC.3.1–EC.3.2 (`\label{app:RAP}`, `\label{appsub:RAP_recursion}`) of
Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow Models for Robust Binary
Optimization with Selective Adaptability*, `arXiv:2403.19471v1`, under standard Lean axioms
    (Section EC.3.3 is in `Papers.«arxiv-2403.19471».RobustAssignmentKAdapt`):
1. **Bipartite assignment & vector-state recursion (`main.tex` lines 881–904, 1235–1248)**:
   `rapFirstStageSet`, `rapLinkingSet`, `rapAssignmentSet`, `rapRecursiveFormulation`,
   `solutionSet_rapRecursiveFormulation`, `isExactFor_reduce_toExactBDD_rapRecursiveFormulation`.
2. **Static vs. adaptive assignment, LP dualization & Exact NF (`main.tex` lines 881–921,
   1253–1293)**: `rapUncertaintySet`, `rapStaticOptVal_le_rapMaxMinMaxOptVal`,
   `forall_mem_rapUncertaintySet_neg_dotProduct_le_iff`, `rapAdversarialDual_eq`,
   `rapMinMaxMinOptVal_eq_rapExactNFOptVal`, `rapMaxMinMaxOptVal_eq_neg_rapExactNF_reduced`.
3. **Multi NF & agent-degree integral polytope (`main.tex` lines 923–925)**:
   `rapTaskKnapsackBDD`, `isExactFor_rapTaskKnapsackBDD`, `rapAgentDegreePolytope_eq_convexHull`,
   `rapMultiNFMinOptVal_le_rapMinMaxMinOptVal`, `rapMaxMinMaxOptVal_le_neg_rapMultiNF_knapsack`.

## Source correspondence & errata

Corresponds to `main.tex` (Section 6.2 lines 823–932 and Sections
EC.3.1–EC.3.2 lines 1233–1293) of `arXiv:2403.19471v1`. Errata: None in Sections 6.2 and
EC.3.1–EC.3.2 (Errata 4b in Section EC.3.3 is proved in `RobustAssignmentKAdapt`).
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2403_19471

open Optimization

private lemma sInf_neg_image_eq_neg_sSup_image' {α : Type*} (s : Set α) (g : α → ℝ) :
    sInf ((fun a ↦ -g a) '' s) = -sSup (g '' s) := by
  have himg : ((fun a ↦ -g a) '' s) = -(g '' s) := by
    ext r; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by linarith⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by linarith⟩⟩
  rw [himg, Real.sInf_neg]

private lemma sSup_neg_image_eq_neg_sInf_image' {α : Type*} (s : Set α) (g : α → ℝ) :
    sSup ((fun a ↦ -g a) '' s) = -sInf (g '' s) := by
  have h := sInf_neg_image_eq_neg_sSup_image' s (fun a ↦ -g a); simp only [neg_neg] at h; linarith

private lemma sInf_upwardClosure_eq {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf {v : ℝ | ∃ w ∈ S, w ≤ v} = sInf S := by
  have hbdd_up : BddBelow {v : ℝ | ∃ w ∈ S, w ≤ v} :=
    ⟨sInf S, fun v ⟨w, hw, hwv⟩ ↦ (csInf_le hbdd hw).trans hwv⟩
  rcases hne with ⟨w₀, hw₀⟩
  exact le_antisymm (csInf_le_csInf hbdd_up ⟨w₀, hw₀⟩ fun w hw ↦ ⟨w, hw, le_rfl⟩)
    (le_csInf ⟨w₀, w₀, hw₀, le_rfl⟩ fun v ⟨w, hw, hwv⟩ ↦ (csInf_le hbdd hw).trans hwv)

/-! ### 1. Bipartite assignment set and vector-state recursive formulation -/

section BipartiteAssignmentAndRecursion

/-- First-stage cardinality-budgeted binary set (`main.tex` lines 903 & 1290). -/
def rapFirstStageSet {n : ℕ} (β_card : ℝ) : Set (Fin n → ℝ) :=
  {x | IsBinaryVec x ∧ (∑ k : Fin n, x k) ≤ β_card}

@[simp, grind =] lemma mem_rapFirstStageSet_iff {n : ℕ} {β_card : ℝ} {x : Fin n → ℝ} :
    x ∈ rapFirstStageSet β_card ↔ IsBinaryVec x ∧ (∑ k : Fin n, x k) ≤ β_card := Iff.rfl

/-- Zero belongs to `rapFirstStageSet β_card` whenever `0 ≤ β_card`. -/
theorem zero_mem_rapFirstStageSet {n : ℕ} {β_card : ℝ} (hβ : 0 ≤ β_card) :
    (0 : Fin n → ℝ) ∈ rapFirstStageSet β_card := ⟨isBinaryVec_zero, by simp [hβ]⟩

/-- Diagonal selective linking index pairs `{(k, k) | k : Fin n}` (`main.tex` line 900). -/
def rapLinkingPairs (n : ℕ) : Set (Fin n × Fin n) := {p | p.1 = p.2}

/-- Selective adaptability linking set `rapLinkingSet n x` enforcing `y ≤ x`. -/
def rapLinkingSet (n : ℕ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  selectiveLinkingSet (rapLinkingPairs n) ∅ ∅ x

lemma rapLinkingSet_def (n : ℕ) (x : Fin n → ℝ) :
    rapLinkingSet n x = selectiveLinkingSet (rapLinkingPairs n) ∅ ∅ x := (rfl)

@[simp, grind =] lemma mem_rapLinkingSet_iff {n : ℕ} {x y : Fin n → ℝ} :
    y ∈ rapLinkingSet n x ↔ y ≤ x := by
  simp only [rapLinkingSet_def, mem_selectiveLinkingSet_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, and_true, rapLinkingPairs, Set.mem_ofPred_eq, Pi.le_def]
  exact ⟨fun h k ↦ h (k, k) rfl, fun h p hp ↦ hp ▸ h p.1⟩

/-- Second-stage bipartite assignment constraint set (`\label{model:2S-assignment}`,
`main.tex` lines 893–899): binary link selections `y ∈ {0, 1}^n` satisfying task capacities and
agent degree bounds. -/
def rapAssignmentSet {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) : Set (Fin n → ℝ) :=
  {y | IsBinaryVec y ∧
    (∀ m : Fin M, (∑ k : Fin n with (links k).2 = m, a (links k).1 * y k) ≤ bCap m) ∧
    (∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, y k) ≤ 1)}

@[simp, grind =] lemma mem_rapAssignmentSet_iff {n L M : ℕ} {links : Fin n → Fin L × Fin M}
    {a : Fin L → ℝ} {bCap : Fin M → ℝ} {y : Fin n → ℝ} :
    y ∈ rapAssignmentSet links a bCap ↔ IsBinaryVec y ∧
      (∀ m : Fin M, (∑ k : Fin n with (links k).2 = m, a (links k).1 * y k) ≤ bCap m) ∧
      (∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, y k) ≤ 1) := Iff.rfl

/-- Zero belongs to `rapAssignmentSet links a bCap` whenever `0 ≤ bCap`. -/
theorem zero_mem_rapAssignmentSet {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) :
    (0 : Fin n → ℝ) ∈ rapAssignmentSet links a bCap :=
  ⟨isBinaryVec_zero, fun m ↦ by simpa using hb m, fun _ ↦ by simp⟩

/-- Combined vector upper bound `Sum.elim bCap 1 : Fin M ⊕ Fin L → ℝ` (`main.tex` line 1247). -/
def rapCapBound {L M : ℕ} (bCap : Fin M → ℝ) : Fin M ⊕ Fin L → ℝ := Sum.elim bCap 1

/-- Single-stage state increment `[agent(y_k); task(y_k)]` (`main.tex` line 1247). -/
def rapStepDelta {n L M : ℕ} (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ)
    (k : Fin n) (b : Bool) : Fin M ⊕ Fin L → ℝ := fun s ↦
  if b then match s with
    | Sum.inl m => if (links k).2 = m then a (links k).1 else 0
    | Sum.inr ℓ => if (links k).1 = ℓ then 1 else 0
  else 0

/-- Vector-state recursive formulation for RAP
(`\label{appsub:RAP_recursion}`, `main.tex` line 1247). -/
noncomputable def rapRecursiveFormulation {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) : RecursiveFormulation n (Fin M ⊕ Fin L → ℝ) where
  initState := 0
  feasibleActions k s :=
    Finset.univ.filter fun b : Bool ↦ s + rapStepDelta links a k b ≤ rapCapBound bCap
  transition k s b := s + rapStepDelta links a k b

@[simp, grind =] lemma initState_rapRecursiveFormulation {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) (bCap : Fin M → ℝ) :
    (rapRecursiveFormulation links a bCap).initState = 0 := (rfl)

@[simp, grind =] lemma transition_rapRecursiveFormulation {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) (bCap : Fin M → ℝ)
    (k : Fin n) (s : Fin M ⊕ Fin L → ℝ) (b : Bool) :
    (rapRecursiveFormulation links a bCap).transition k s b = s + rapStepDelta links a k b := (rfl)

@[simp, grind =] lemma mem_feasibleActions_rapRecursiveFormulation_iff {n L M : ℕ}
    {links : Fin n → Fin L × Fin M} {a : Fin L → ℝ} {bCap : Fin M → ℝ}
    {k : Fin n} {s : Fin M ⊕ Fin L → ℝ} {b : Bool} :
    b ∈ (rapRecursiveFormulation links a bCap).feasibleActions k s ↔
      s + rapStepDelta links a k b ≤ rapCapBound bCap := by
  simp only [rapRecursiveFormulation, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sum_filter_castSucc_lt_succ {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (j : Fin n) (f : Fin n → ℝ) :
    (∑ k : Fin n with k.castSucc < j.succ ∧ P k, f k) =
      (∑ k : Fin n with k.castSucc < j.castSucc ∧ P k, f k) + if P j then f j else 0 := by
  have hSplit : (Finset.univ.filter fun k : Fin n ↦ k.castSucc < j.succ ∧ P k) =
      (if P j then {j} else ∅) ∪
        (Finset.univ.filter fun k : Fin n ↦ k.castSucc < j.castSucc ∧ P k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    split_ifs with hpj <;> simp only [Finset.mem_singleton, Finset.notMem_empty, false_or]
    · exact ⟨fun ⟨hle, hpk⟩ ↦ (eq_or_lt_of_le hle).imp id fun hlt ↦ ⟨hlt, hpk⟩,
        fun h ↦ h.elim (fun hk ↦ ⟨hk.le, hk ▸ hpj⟩) fun ⟨hlt, hpk⟩ ↦ ⟨hlt.le, hpk⟩⟩
    · exact ⟨fun ⟨hle, hpk⟩ ↦ ⟨lt_of_le_of_ne hle fun heq ↦ hpj (heq ▸ hpk), hpk⟩,
        fun ⟨hlt, hpk⟩ ↦ ⟨hlt.le, hpk⟩⟩
  have hDisj : Disjoint (if P j then ({j} : Finset (Fin n)) else ∅)
      (Finset.univ.filter fun k : Fin n ↦ k.castSucc < j.castSucc ∧ P k) := by split_ifs <;> simp
  rw [hSplit, Finset.sum_union hDisj, add_comm]; congr 1; split_ifs <;> simp

/-- At layer `r : Fin (n + 1)`, the vector state of `rapRecursiveFormulation` equals the partial
task load on `Sum.inl m` and partial agent degree on `Sum.inr ℓ`. -/
theorem stateAt_rapRecursiveFormulation {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (b : Fin n → Bool) (r : Fin (n + 1)) :
    (∀ m : Fin M, (rapRecursiveFormulation links a bCap).stateAt b r (Sum.inl m) =
      ∑ k : Fin n with k.castSucc < r ∧ (links k).2 = m, a (links k).1 * bitsToRealVec b k) ∧
    (∀ ℓ : Fin L, (rapRecursiveFormulation links a bCap).stateAt b r (Sum.inr ℓ) =
      ∑ k : Fin n with k.castSucc < r ∧ (links k).1 = ℓ, bitsToRealVec b k) := by
  refine Fin.induction ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩ (fun j ih ↦ ⟨fun m ↦ ?_, fun ℓ ↦ ?_⟩) r
  · rw [RecursiveFormulation.stateAt_succ, transition_rapRecursiveFormulation, Pi.add_apply,
      ih.1 m, sum_filter_castSucc_lt_succ (fun k ↦ (links k).2 = m) j]
    congr 1; cases hbj : b j <;> simp [rapStepDelta, bitsToRealVec_apply, hbj]
  · rw [RecursiveFormulation.stateAt_succ, transition_rapRecursiveFormulation, Pi.add_apply,
      ih.2 ℓ, sum_filter_castSucc_lt_succ (fun k ↦ (links k).1 = ℓ) j]
    congr 1; cases hbj : b j <;> simp [rapStepDelta, bitsToRealVec_apply, hbj]

/-- At the terminal layer `Fin.last n`, `stateAt` equals the full task loads and agent degrees. -/
theorem stateAt_last_rapRecursiveFormulation {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (b : Fin n → Bool) :
    (∀ m : Fin M, (rapRecursiveFormulation links a bCap).stateAt b (Fin.last n) (Sum.inl m) =
      ∑ k : Fin n with (links k).2 = m, a (links k).1 * bitsToRealVec b k) ∧
    (∀ ℓ : Fin L, (rapRecursiveFormulation links a bCap).stateAt b (Fin.last n) (Sum.inr ℓ) =
      ∑ k : Fin n with (links k).1 = ℓ, bitsToRealVec b k) := by
  have h := stateAt_rapRecursiveFormulation links a bCap b (Fin.last n)
  exact ⟨fun m ↦ (h.1 m).trans (by congr 1; ext k; simp),
    fun ℓ ↦ (h.2 ℓ).trans (by congr 1; ext k; simp)⟩

/-- Exact solution-set equivalence (`\label{appsub:RAP_recursion}`, `main.tex` line 1247). -/
theorem solutionSet_rapRecursiveFormulation {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    {a : Fin L → ℝ} (ha : 0 ≤ a) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) :
    (rapRecursiveFormulation links a bCap).solutionSet = rapAssignmentSet links a bCap := by
  let R := rapRecursiveFormulation links a bCap
  ext y; simp only [RecursiveFormulation.mem_solutionSet_iff, mem_rapAssignmentSet_iff]
  constructor
  · rintro ⟨b, hbFeas, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hnPos
    · exact ⟨isBinaryVec_bitsToRealVec b, fun m ↦ by simpa using hb m, fun _ ↦ by simp⟩
    · let lastIdx : Fin n := ⟨n - 1, by omega⟩
      have hSuccLast : lastIdx.succ = Fin.last n :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last, lastIdx]; omega)
      have hAct := mem_feasibleActions_rapRecursiveFormulation_iff.mp
        ((R.isFeasibleBits_iff_forall b).mp hbFeas lastIdx)
      refine ⟨isBinaryVec_bitsToRealVec b, fun m ↦ ?_, fun ℓ ↦ ?_⟩
      · have hInl := hAct (Sum.inl m); simp only [rapCapBound, Sum.elim_inl] at hInl
        rwa [← transition_rapRecursiveFormulation, ← R.stateAt_succ b lastIdx, hSuccLast,
          (stateAt_last_rapRecursiveFormulation links a bCap b).1 m] at hInl
      · have hInr := hAct (Sum.inr ℓ); simp only [rapCapBound, Sum.elim_inr, Pi.one_apply] at hInr
        rwa [← transition_rapRecursiveFormulation, ← R.stateAt_succ b lastIdx, hSuccLast,
          (stateAt_last_rapRecursiveFormulation links a bCap b).2 ℓ] at hInr
  · rintro ⟨hyBin, hTask, hAgent⟩
    obtain ⟨b, rfl⟩ := exists_bitsToRealVec_of_isBinaryVec hyBin
    refine ⟨b, (R.isFeasibleBits_iff_forall b).mpr fun k ↦ ?_, rfl⟩
    rw [mem_feasibleActions_rapRecursiveFormulation_iff,
      ← transition_rapRecursiveFormulation, ← R.stateAt_succ b k]
    rintro (m | ℓ)
    · simp only [rapCapBound, Sum.elim_inl]
      rw [(stateAt_rapRecursiveFormulation links a bCap b k.succ).1 m]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩)
        fun j _ _ ↦ mul_nonneg (ha (links j).1) (isBinaryVec_bitsToRealVec b j).nonneg).trans
          (hTask m)
    · simp only [rapCapBound, Sum.elim_inr, Pi.one_apply]
      rw [(stateAt_rapRecursiveFormulation links a bCap b k.succ).2 ℓ]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩)
        fun j _ _ ↦ (isBinaryVec_bitsToRealVec b j).nonneg).trans (hAgent ℓ)

/-- The reduced exact BDD compiled from `rapRecursiveFormulation` is exact for
`rapAssignmentSet links a bCap` (`main.tex` line 920). -/
theorem isExactFor_reduce_toExactBDD_rapRecursiveFormulation {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) {a : Fin L → ℝ} (ha : 0 ≤ a)
    {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) :
    (rapRecursiveFormulation links a bCap).toExactBDD.reduce.IsExactFor
      (rapAssignmentSet links a bCap) := by
  rw [DecisionDiagram.isExactFor_iff, RecursiveFormulation.solutionSet_reduce_toExactBDD,
    solutionSet_rapRecursiveFormulation links ha hb]

end BipartiteAssignmentAndRecursion

/-! ### 2. Percentage-deviation uncertainty, LP dualization, Exact NF & Multi NF -/

section UncertaintyDualizationAndNetworkFlows

/-- Percentage-deviation uncertainty set (`main.tex` lines 913 & 1260). -/
def rapUncertaintySet {n : ℕ} (ξ₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∑ i : Fin n, |ξ i / ξ₀ i - 1|) ≤ (1 / 10 : ℝ) * n ∧
    ∀ i : Fin n, |ξ i / ξ₀ i - 1| ≤ (1 / 2 : ℝ)}

@[simp, grind =] lemma mem_rapUncertaintySet_iff {n : ℕ} {ξ₀ ξ : Fin n → ℝ} :
    ξ ∈ rapUncertaintySet ξ₀ ↔ (∑ i : Fin n, |ξ i / ξ₀ i - 1|) ≤ (1 / 10 : ℝ) * n ∧
      ∀ i : Fin n, |ξ i / ξ₀ i - 1| ≤ (1 / 2 : ℝ) := Iff.rfl

/-- Nominal vector `ξ₀` belongs to `rapUncertaintySet ξ₀` whenever `0 < ξ₀ i` for all `i`. -/
theorem mem_rapUncertaintySet_self {n : ℕ} {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    ξ₀ ∈ rapUncertaintySet ξ₀ := by
  have hzero : ∀ i : Fin n, |ξ₀ i / ξ₀ i - 1| = 0 := fun i ↦ by
    rw [div_self (hξ₀ i).ne', sub_self, abs_zero]
  exact ⟨by simp only [hzero, Finset.sum_const_zero]; positivity,
    fun i ↦ by rw [hzero i]; norm_num⟩

/-- `rapUncertaintySet ξ₀` is nonempty whenever `∀ i, 0 < ξ₀ i`. -/
theorem nonempty_rapUncertaintySet {n : ℕ} {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    (rapUncertaintySet ξ₀).Nonempty := ⟨ξ₀, mem_rapUncertaintySet_self hξ₀⟩

/-- `rapUncertaintySet ξ₀` is convex over `ℝ`. -/
theorem convex_rapUncertaintySet {n : ℕ} (ξ₀ : Fin n → ℝ) : Convex ℝ (rapUncertaintySet ξ₀) := by
  intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab
  have habs_le : ∀ i : Fin n, |(a * ξ₁ i + b * ξ₂ i) / ξ₀ i - 1| ≤
      a * |ξ₁ i / ξ₀ i - 1| + b * |ξ₂ i / ξ₀ i - 1| := fun i ↦ by
    have hcomb : (a * ξ₁ i + b * ξ₂ i) / ξ₀ i - 1 =
        a * (ξ₁ i / ξ₀ i - 1) + b * (ξ₂ i / ξ₀ i - 1) := by
      calc (a * ξ₁ i + b * ξ₂ i) / ξ₀ i - 1
          = a * (ξ₁ i / ξ₀ i) + b * (ξ₂ i / ξ₀ i) - (a + b) := by rw [hab]; ring
        _ = a * (ξ₁ i / ξ₀ i - 1) + b * (ξ₂ i / ξ₀ i - 1) := by ring
    rw [hcomb]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  refine ⟨?_, fun i ↦ (habs_le i).trans (by nlinarith [h₁.2 i, h₂.2 i])⟩
  calc ∑ i : Fin n, |(a * ξ₁ i + b * ξ₂ i) / ξ₀ i - 1|
      ≤ ∑ i : Fin n, (a * |ξ₁ i / ξ₀ i - 1| + b * |ξ₂ i / ξ₀ i - 1|) :=
        Finset.sum_le_sum fun i _ ↦ habs_le i
    _ = a * (∑ i, |ξ₁ i / ξ₀ i - 1|) + b * (∑ i, |ξ₂ i / ξ₀ i - 1|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 10 : ℝ) * n := by nlinarith [h₁.1, h₂.1]

/-- `rapUncertaintySet ξ₀` is compact in `Fin n → ℝ` whenever `∀ i, 0 < ξ₀ i`. -/
theorem isCompact_rapUncertaintySet {n : ℕ} {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    IsCompact (rapUncertaintySet ξ₀) := by
  refine (isCompact_univ_pi fun i : Fin n ↦
    isCompact_Icc (a := (1 / 2 : ℝ) * ξ₀ i) (b := (3 / 2 : ℝ) * ξ₀ i)).of_isClosed_subset ?_ ?_
  · have heq : rapUncertaintySet ξ₀ =
        {ξ | (∑ i : Fin n, |ξ i / ξ₀ i - 1|) ≤ (1 / 10 : ℝ) * n} ∩
          ⋂ i : Fin n, {ξ | |ξ i / ξ₀ i - 1| ≤ (1 / 2 : ℝ)} := by ext ξ; simp [rapUncertaintySet]
    rw [heq]
    exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const)
  · intro ξ hξ i _
    have hi := abs_le.mp (hξ.2 i); have hpos := hξ₀ i
    have hdiv : (ξ i / ξ₀ i - 1) * ξ₀ i = ξ i - ξ₀ i := by
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hi.1 hpos.le],
      by nlinarith [mul_le_mul_of_nonneg_right hi.2 hpos.le]⟩

/-- Dual feasibility for the lifted percentage-deviation adversarial LP (`main.tex` lines
1277–1280). -/
def RAPAdversarialDualFeasible {n : ℕ} (ξ₀ y lam1 lam2 π : Fin n → ℝ) (α : ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ π ∧ 0 ≤ α ∧
    (∀ i : Fin n, lam1 i - lam2 i = -ξ₀ i * y i) ∧
    (∀ i : Fin n, π i - lam1 i - lam2 i + α = 0)

@[simp, grind =] lemma rapAdversarialDualFeasible_iff {n : ℕ} {ξ₀ y lam1 lam2 π : Fin n → ℝ}
    {α : ℝ} : RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ π ∧ 0 ≤ α ∧
        (∀ i : Fin n, lam1 i - lam2 i = -ξ₀ i * y i) ∧
        (∀ i : Fin n, π i - lam1 i - lam2 i + α = 0) := Iff.rfl

/-- Dual objective value `0.1 * n * α + ∑ i, (lam1 i - lam2 i + 0.5 * π i)` (`main.tex` line
1276). -/
noncomputable def rapAdversarialDualObjVal {n : ℕ} (lam1 lam2 π : Fin n → ℝ) (α : ℝ) : ℝ :=
  (1 / 10 : ℝ) * n * α + ∑ i : Fin n, (lam1 i - lam2 i + (1 / 2 : ℝ) * π i)

@[simp, grind =] lemma rapAdversarialDualObjVal_apply {n : ℕ} (lam1 lam2 π : Fin n → ℝ)
    (α : ℝ) : rapAdversarialDualObjVal lam1 lam2 π α =
      (1 / 10 : ℝ) * n * α + ∑ i : Fin n, (lam1 i - lam2 i + (1 / 2 : ℝ) * π i) := (rfl)

/-- Weak LP duality for the percentage-deviation adversarial problem. -/
theorem neg_dotProduct_le_rapAdversarialDualObjVal {n : ℕ} {ξ₀ : Fin n → ℝ}
    (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) {ξ y lam1 lam2 π : Fin n → ℝ} {α : ℝ}
    (hξ : ξ ∈ rapUncertaintySet ξ₀)
    (hfeas : RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α) :
    -(ξ ⬝ᵥ y) ≤ rapAdversarialDualObjVal lam1 lam2 π α := by
  rcases hfeas with ⟨h1, h2, hπ, hα, heq1, heq2⟩
  let w : Fin n → ℝ := fun i ↦ |ξ i / ξ₀ i - 1|
  have hsum_id : -(ξ ⬝ᵥ y) = ∑ i : Fin n, (lam1 i - lam2 i) * (ξ i / ξ₀ i) := by
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos := hξ₀ i; rw [heq1 i]; field_simp
  have hrow : ∀ i : Fin n,
      (lam1 i - lam2 i) * (ξ i / ξ₀ i) ≤ lam1 i - lam2 i + α * w i + (1 / 2 : ℝ) * π i := by
    intro i
    have hw := abs_le.mp (le_rfl : |ξ i / ξ₀ i - 1| ≤ w i)
    have ht1 := mul_le_mul_of_nonneg_left hw.2 (h1 i)
    have ht2 := mul_le_mul_of_nonneg_left (show 1 - ξ i / ξ₀ i ≤ w i by linarith [hw.1]) (h2 i)
    have hw_half := mul_le_mul_of_nonneg_left (hξ.2 i) (hπ i)
    have hsum_lam : (lam1 i + lam2 i) * w i = α * w i + π i * w i := by
      rw [show lam1 i + lam2 i = π i + α by linarith [heq2 i]]; ring
    linarith [show (lam1 i - lam2 i) * (ξ i / ξ₀ i) =
      (lam1 i - lam2 i) + lam1 i * (ξ i / ξ₀ i - 1) + lam2 i * (1 - ξ i / ξ₀ i) by ring]
  rw [hsum_id, rapAdversarialDualObjVal_apply]
  calc ∑ i : Fin n, (lam1 i - lam2 i) * (ξ i / ξ₀ i)
      ≤ ∑ i : Fin n, (lam1 i - lam2 i + α * w i + (1 / 2 : ℝ) * π i) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = α * (∑ i : Fin n, w i) + ∑ i : Fin n, (lam1 i - lam2 i + (1 / 2 : ℝ) * π i) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ (1 / 10 : ℝ) * n * α + ∑ i : Fin n, (lam1 i - lam2 i + (1 / 2 : ℝ) * π i) := by
        linarith [mul_le_mul_of_nonneg_left hξ.1 hα]

/-- Every vector `y : Fin n → ℝ` admits a dual-feasible tuple `(lam1, lam2, π, α)` for
`RAPAdversarialDualFeasible ξ₀ y`. -/
theorem exists_rapAdversarialDualFeasible {n : ℕ} (ξ₀ y : Fin n → ℝ) :
    ∃ (lam1 lam2 π : Fin n → ℝ) (α : ℝ), RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α := by
  let β : Fin n → ℝ := fun i ↦ -ξ₀ i * y i
  let l1 : Fin n → ℝ := fun i ↦ max (β i) 0
  let l2 : Fin n → ℝ := fun i ↦ max (-β i) 0
  refine ⟨l1, l2, fun i ↦ l1 i + l2 i, 0, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
    fun _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _), le_rfl, fun i ↦ ?_, fun _ ↦ by ring⟩
  dsimp [l1, l2]
  rcases le_total 0 (β i) with hm | hm
  · rw [max_eq_left hm, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hm, max_eq_left (by linarith), zero_sub, neg_neg]

private abbrev rapLiftedRowIdx (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit

private noncomputable def rapLiftedMatrix {n : ℕ} (ξ₀ : Fin n → ℝ) :
    Matrix (rapLiftedRowIdx n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => if i = j then 1 / ξ₀ i else 0
    | Sum.inl i, Sum.inr j => if i = j then -1 else 0
    | Sum.inr (Sum.inl i), Sum.inl j => if i = j then -(1 / ξ₀ i) else 0
    | Sum.inr (Sum.inl i), Sum.inr j => if i = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr j => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr ())), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr ())), Sum.inr _ => 1

private noncomputable def rapLiftedRhs (n : ℕ) : rapLiftedRowIdx n → ℝ := fun r ↦ match r with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1 / 2
  | Sum.inr (Sum.inr (Sum.inr ())) => (1 / 10 : ℝ) * n

/-- **Adversarial LP Epigraph Duality Equivalence (`main.tex` lines 1265–1280)**:
for `∀ i, 0 < ξ₀ i`, any `y : Fin n → ℝ`, and any bound `v : ℝ`, `-(ξ ⬝ᵥ y) ≤ v` holds for all
`ξ ∈ rapUncertaintySet ξ₀` if and only if there exist `(lam1, lam2, π, α)` satisfying
`RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α` with
`rapAdversarialDualObjVal lam1 lam2 π α ≤ v`. -/
theorem forall_mem_rapUncertaintySet_neg_dotProduct_le_iff {n : ℕ} {ξ₀ : Fin n → ℝ}
    (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) (y : Fin n → ℝ) (v : ℝ) :
    (∀ ξ ∈ rapUncertaintySet ξ₀, -(ξ ⬝ᵥ y) ≤ v) ↔
      ∃ (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ∧
          rapAdversarialDualObjVal lam1 lam2 π α ≤ v := by
  constructor
  · intro hle
    have hpoly_ne : (Matrix.matrixPolyhedron (rapLiftedMatrix ξ₀) (rapLiftedRhs n)).Nonempty := by
      refine ⟨Sum.elim ξ₀ 0, ?_⟩; rintro (i | i | i | ⟨⟩)
      · simp [rapLiftedMatrix, rapLiftedRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          inv_mul_cancel₀ (hξ₀ i).ne']
      · simp [rapLiftedMatrix, rapLiftedRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          inv_mul_cancel₀ (hξ₀ i).ne']
      · simp [rapLiftedMatrix, rapLiftedRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · simp only [rapLiftedMatrix, rapLiftedRhs, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero]; positivity
    have hpoly_le : ∀ z ∈ Matrix.matrixPolyhedron (rapLiftedMatrix ξ₀) (rapLiftedRhs n),
        Sum.elim (-y) 0 ⬝ᵥ z ≤ v := by
      intro z hz
      have hξ_mem : (z ∘ Sum.inl) ∈ rapUncertaintySet ξ₀ := by
        have habs : ∀ i : Fin n, |z (Sum.inl i) / ξ₀ i - 1| ≤ z (Sum.inr i) := fun i ↦ by
          have h1 := hz (Sum.inl i); have h2 := hz (Sum.inr (Sum.inl i))
          simp only [rapLiftedMatrix, rapLiftedRhs, Matrix.of_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true] at h1 h2
          exact abs_le.mpr ⟨by linarith [show -(1 / ξ₀ i) * z (Sum.inl i) =
              -(z (Sum.inl i) / ξ₀ i) by ring],
            by linarith [show (1 / ξ₀ i) * z (Sum.inl i) = z (Sum.inl i) / ξ₀ i by ring]⟩
        have h3 : ∀ i : Fin n, z (Sum.inr i) ≤ 1 / 2 := fun i ↦ by
          simpa [rapLiftedMatrix, rapLiftedRhs, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type] using hz (Sum.inr (Sum.inr (Sum.inl i)))
        have h4 : ∑ i : Fin n, z (Sum.inr i) ≤ (1 / 10 : ℝ) * n := by
          simpa [rapLiftedMatrix, rapLiftedRhs, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type] using hz (Sum.inr (Sum.inr (Sum.inr ())))
        exact ⟨(Finset.sum_le_sum fun i _ ↦ habs i).trans h4, fun i ↦ (habs i).trans (h3 i)⟩
      have hdot : Sum.elim (-y) 0 ⬝ᵥ z = -((z ∘ Sum.inl) ⬝ᵥ y) := by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot]; exact hle (z ∘ Sum.inl) hξ_mem
    rcases (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hpoly_ne
      (Sum.elim (-y) 0) v).mp hpoly_le with ⟨μ, hμ_nn, hμ_eq, hμ_le⟩
    let lam1 : Fin n → ℝ := fun i ↦ μ (Sum.inl i)
    let lam2 : Fin n → ℝ := fun i ↦ μ (Sum.inr (Sum.inl i))
    let π : Fin n → ℝ := fun i ↦ μ (Sum.inr (Sum.inr (Sum.inl i)))
    let α : ℝ := μ (Sum.inr (Sum.inr (Sum.inr ())))
    have hfeas : RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α := by
      refine ⟨fun _ ↦ hμ_nn _, fun _ ↦ hμ_nn _, fun _ ↦ hμ_nn _, hμ_nn _, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := congrFun hμ_eq (Sum.inl i)
        simp only [rapLiftedMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero, Sum.elim_inl,
          Pi.neg_apply] at hi
        have hpos := hξ₀ i; have hmul := congrArg (· * ξ₀ i) hi
        dsimp [lam1, lam2]; field_simp at hmul; linarith
      · have hi := congrFun hμ_eq (Sum.inr i)
        simp only [rapLiftedMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Fintype.sum_unique, Sum.elim_inr, Pi.zero_apply,
          one_mul] at hi
        change -1 * lam1 i + (-1 * lam2 i + (π i + α)) = 0 at hi; linarith
    have hobj : rapAdversarialDualObjVal lam1 lam2 π α = μ ⬝ᵥ rapLiftedRhs n := by
      simp only [rapAdversarialDualObjVal_apply, dotProduct, rapLiftedRhs, Fintype.sum_sum_type,
        Fintype.sum_unique, lam1, lam2, π, α, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]; ring
    exact ⟨lam1, lam2, π, α, hfeas, hobj ▸ hμ_le⟩
  · rintro ⟨lam1, lam2, π, α, hfeas, hobj_le⟩ ξ hξ
    exact (neg_dotProduct_le_rapAdversarialDualObjVal hξ₀ hξ hfeas).trans hobj_le

/-- **EC.3.2 Step-by-Step Adversarial LP Lifting and Dualization (`main.tex` lines 1265–1280)**:
for `∀ i, 0 < ξ₀ i` and any `y : Fin n → ℝ`, maximizing `-(ξ ⬝ᵥ y)` over
`rapUncertaintySet ξ₀` equals the infimum of `rapAdversarialDualObjVal` over
`RAPAdversarialDualFeasible`. -/
theorem rapAdversarialDual_eq {n : ℕ} {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i)
    (y : Fin n → ℝ) :
    sSup ((fun ξ ↦ -(ξ ⬝ᵥ y)) '' rapUncertaintySet ξ₀) =
      sInf {val | ∃ (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ∧
          rapAdversarialDualObjVal lam1 lam2 π α = val} := by
  let Pset := {val | ∃ (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
    RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ∧
      rapAdversarialDualObjVal lam1 lam2 π α = val}
  have hD_ne : Pset.Nonempty := by
    rcases exists_rapAdversarialDualFeasible ξ₀ y with ⟨l1, l2, π, α, hf⟩
    exact ⟨rapAdversarialDualObjVal l1 l2 π α, l1, l2, π, α, hf, rfl⟩
  have hD_bdd : BddBelow Pset := ⟨-(ξ₀ ⬝ᵥ y), fun _ ⟨l1, l2, π, α, hf, hval⟩ ↦
    hval ▸ neg_dotProduct_le_rapAdversarialDualObjVal hξ₀ (mem_rapUncertaintySet_self hξ₀) hf⟩
  have hcont : Continuous fun ξ : Fin n → ℝ ↦ -(ξ ⬝ᵥ y) := by
    change Continuous fun ξ : Fin n → ℝ ↦ -∑ i, ξ i * y i; fun_prop
  have hbdd_p : BddAbove ((fun ξ ↦ -(ξ ⬝ᵥ y)) '' rapUncertaintySet ξ₀) :=
    ((isCompact_rapUncertaintySet hξ₀).image hcont).bddAbove
  refine le_antisymm (csSup_le ((nonempty_rapUncertaintySet hξ₀).image _) fun _ ⟨ξ, hξ, hval⟩ ↦
    hval ▸ le_csInf hD_ne fun _ ⟨l1, l2, π, α, hf, hv⟩ ↦
      hv ▸ neg_dotProduct_le_rapAdversarialDualObjVal hξ₀ hξ hf) ?_
  rcases (forall_mem_rapUncertaintySet_neg_dotProduct_le_iff hξ₀ y _).mp
    (fun ξ hξ ↦ le_csSup hbdd_p ⟨ξ, hξ, rfl⟩) with ⟨l1, l2, π, α, hf, hle⟩
  exact (csInf_le hD_bdd ⟨l1, l2, π, α, hf, rfl⟩).trans hle

/-- Static robust assignment optimal value (`main.tex` lines 881–884). -/
noncomputable def rapStaticOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (ξ₀ : Fin n → ℝ) : ℝ :=
  sSup ((fun x ↦ sInf ((fun ξ ↦ ξ ⬝ᵥ x) '' rapUncertaintySet ξ₀)) ''
    rapAssignmentSet links a bCap)

lemma rapStaticOptVal_def {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (ξ₀ : Fin n → ℝ) :
    rapStaticOptVal links a bCap ξ₀ =
      sSup ((fun x ↦ sInf ((fun ξ ↦ ξ ⬝ᵥ x) '' rapUncertaintySet ξ₀)) ''
        rapAssignmentSet links a bCap) := (rfl)

/-- When `(n : ℝ) ≤ β_card`, `rapAssignmentSet links a bCap ⊆ rapFirstStageSet β_card`. -/
theorem rapAssignmentSet_subset_rapFirstStageSet_of_le {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) (bCap : Fin M → ℝ) {β_card : ℝ}
    (hn : (n : ℝ) ≤ β_card) :
    rapAssignmentSet links a bCap ⊆ rapFirstStageSet β_card := fun x hx ↦
  ⟨hx.1, (Finset.sum_le_sum fun k _ ↦ (hx.1 k).le_one).trans (by simpa using hn)⟩

/-- Max-min-max reward optimal value (`\label{model:2S-assignment}`, `main.tex` line 892). -/
noncomputable def rapMaxMinMaxOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) : ℝ :=
  sSup ((fun x ↦ sInf ((fun ξ ↦ sSup ((fun y ↦ ξ ⬝ᵥ y) ''
      (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) ''
    {x ∈ rapFirstStageSet β_card | (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty})

lemma rapMaxMinMaxOptVal_def {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) :
    rapMaxMinMaxOptVal links a bCap β_card ξ₀ =
      sSup ((fun x ↦ sInf ((fun ξ ↦ sSup ((fun y ↦ ξ ⬝ᵥ y) ''
          (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) ''
        {x ∈ rapFirstStageSet β_card |
          (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty}) := (rfl)

/-- **Static vs. Adaptive Robust Assignment (`main.tex` lines 881–903)**. -/
theorem rapStaticOptVal_le_rapMaxMinMaxOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ}
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i)
    (hsub : rapAssignmentSet links a bCap ⊆ rapFirstStageSet β_card) :
    rapStaticOptVal links a bCap ξ₀ ≤ rapMaxMinMaxOptVal links a bCap β_card ξ₀ := by
  rw [rapStaticOptVal_def, rapMaxMinMaxOptVal_def]
  have hY_ne : (rapAssignmentSet links a bCap).Nonempty :=
    ⟨0, zero_mem_rapAssignmentSet links a hb⟩
  have hY_fin : (rapAssignmentSet links a bCap).Finite :=
    (finite_setOf_isBinaryVec (Fin n)).subset fun _ hy ↦ hy.1
  have hX_fin : {x ∈ rapFirstStageSet β_card |
      (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty}.Finite :=
    (finite_setOf_isBinaryVec (Fin n)).subset fun _ hx ↦ hx.1.1
  refine csSup_le (hY_ne.image _) ?_; rintro _ ⟨x, hxY, rfl⟩
  have hx_mem : x ∈ rapAssignmentSet links a bCap ∩ rapLinkingSet n x :=
    ⟨hxY, mem_rapLinkingSet_iff.mpr le_rfl⟩
  have hcont_x : Continuous fun ξ : Fin n → ℝ ↦ ξ ⬝ᵥ x := by
    change Continuous fun ξ : Fin n → ℝ ↦ ∑ i, ξ i * x i; fun_prop
  refine (le_csInf ((nonempty_rapUncertaintySet hξ₀).image _) ?_).trans
    (le_csSup (hX_fin.image _).bddAbove ⟨x, ⟨hsub hxY, ⟨x, hx_mem⟩⟩, rfl⟩)
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (csInf_le ((isCompact_rapUncertaintySet hξ₀).image hcont_x).bddBelow ⟨ξ, hξ, rfl⟩).trans
    (le_csSup ((hY_fin.subset Set.inter_subset_left).image _).bddAbove ⟨x, hx_mem, rfl⟩)

/-- Unconstrained-budget (`(n : ℝ) ≤ β_card`) specialization of
`rapStaticOptVal_le_rapMaxMinMaxOptVal`. -/
theorem rapStaticOptVal_le_rapMaxMinMaxOptVal_of_le {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ} (hn : (n : ℝ) ≤ β_card)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    rapStaticOptVal links a bCap ξ₀ ≤ rapMaxMinMaxOptVal links a bCap β_card ξ₀ :=
  rapStaticOptVal_le_rapMaxMinMaxOptVal links a hb hξ₀
    (rapAssignmentSet_subset_rapFirstStageSet_of_le links a bCap hn)

/-- Equivalent min-max-min objective optimal value (`main.tex` line 1255). -/
noncomputable def rapMinMaxMinOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) : ℝ :=
  sInf ((fun x ↦ sSup ((fun ξ ↦ sInf ((fun y ↦ -(ξ ⬝ᵥ y)) ''
      (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) ''
    {x ∈ rapFirstStageSet β_card | (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty})

lemma rapMinMaxMinOptVal_def {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) :
    rapMinMaxMinOptVal links a bCap β_card ξ₀ =
      sInf ((fun x ↦ sSup ((fun ξ ↦ sInf ((fun y ↦ -(ξ ⬝ᵥ y)) ''
          (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) ''
        {x ∈ rapFirstStageSet β_card |
          (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty}) := (rfl)

/-- Representation of `rapMinMaxMinOptVal` as `arboOptVal` over `-rapUncertaintySet ξ₀`. -/
theorem rapMinMaxMinOptVal_eq_arboOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ) (ξ₀ : Fin n → ℝ) :
    rapMinMaxMinOptVal links a bCap β_card ξ₀ =
      arboOptVal (0 : Fin n → ℝ) (rapFirstStageSet β_card) (-rapUncertaintySet ξ₀)
        (rapAssignmentSet links a bCap) (rapLinkingSet n) := by
  rw [rapMinMaxMinOptVal_def, arboOptVal_def]
  congr 1; refine Set.image_congr fun x _ ↦ ?_
  rw [arboWorstCaseVal_def]; congr 1
  ext v; simp only [Set.mem_image, Set.mem_neg, zero_dotProduct, zero_add, arboRecourseVal_def]
  exact ⟨fun ⟨ξ, hξ, hv⟩ ↦ ⟨-ξ, by simpa using hξ,
      hv ▸ congrArg sInf (Set.image_congr fun _ _ ↦ by rw [neg_dotProduct])⟩,
    fun ⟨ξ', hξ', hv⟩ ↦ ⟨-ξ', hξ',
      hv ▸ congrArg sInf (Set.image_congr fun _ _ ↦ by rw [neg_dotProduct, neg_neg])⟩⟩

/-- Negation correspondence between the max-min-max reward formulation and min-max-min
formulation (`main.tex` line 1255). -/
theorem rapMaxMinMaxOptVal_eq_neg_rapMinMaxMinOptVal {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) (bCap : Fin M → ℝ) (β_card : ℝ)
    (ξ₀ : Fin n → ℝ) :
    rapMaxMinMaxOptVal links a bCap β_card ξ₀ =
      -rapMinMaxMinOptVal links a bCap β_card ξ₀ := by
  rw [rapMaxMinMaxOptVal_def, rapMinMaxMinOptVal_def]
  let Xf := {x ∈ rapFirstStageSet β_card |
    (rapAssignmentSet links a bCap ∩ rapLinkingSet n x).Nonempty}
  have himg : ((fun x ↦ sSup ((fun ξ ↦ sInf ((fun y ↦ -(ξ ⬝ᵥ y)) ''
      (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) '' Xf) =
      ((fun x ↦ -sInf ((fun ξ ↦ sSup ((fun y ↦ ξ ⬝ᵥ y) ''
        (rapAssignmentSet links a bCap ∩ rapLinkingSet n x))) '' rapUncertaintySet ξ₀)) '' Xf) :=
    Set.image_congr fun x _ ↦ by
      rw [Set.image_congr (g := fun ξ ↦ -sSup ((fun y ↦ ξ ⬝ᵥ y) ''
        (rapAssignmentSet links a bCap ∩ rapLinkingSet n x)))
        fun ξ _ ↦ sInf_neg_image_eq_neg_sSup_image' _ _, sSup_neg_image_eq_neg_sInf_image']
  rw [himg, sInf_neg_image_eq_neg_sSup_image', neg_neg]

private lemma neg_sum_le_rapAdversarialDualObjVal_of_le_one {n : ℕ} {ξ₀ y lam1 lam2 π : Fin n → ℝ}
    {α : ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) (hy : ∀ i : Fin n, y i ≤ 1)
    (hfeas : RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α) :
    -∑ i : Fin n, ξ₀ i ≤ rapAdversarialDualObjVal lam1 lam2 π α := by
  have hdot : -(∑ i : Fin n, ξ₀ i) ≤ -(ξ₀ ⬝ᵥ y) := by
    simp only [dotProduct, neg_le_neg_iff]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hy i) (hξ₀ i).le).trans_eq (mul_one _)
  exact hdot.trans
    (neg_dotProduct_le_rapAdversarialDualObjVal hξ₀ (mem_rapUncertaintySet_self hξ₀) hfeas)

private lemma rapMinMaxMinOptVal_eq_continuousRecourseOptVal {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap)
    {β_card : ℝ} (hβ : 0 ≤ β_card) {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    rapMinMaxMinOptVal links a bCap β_card ξ₀ =
      continuousRecourseOptVal (0 : Fin n → ℝ) (rapFirstStageSet β_card) (-rapUncertaintySet ξ₀)
        (convexHull ℝ (rapAssignmentSet links a bCap)) (rapLinkingPairs n) ∅ ∅ := by
  have hX_bin : ∀ x : Fin n → ℝ, x ∈ rapFirstStageSet β_card → IsBinaryVec x := fun _ hx ↦ hx.1
  have hY_bin : rapAssignmentSet links a bCap ⊆ {y | IsBinaryVec y} := fun _ hy ↦ hy.1
  have hfeas0 : ∃ x ∈ rapFirstStageSet β_card,
      (rapAssignmentSet links a bCap ∩ selectiveLinkingSet (rapLinkingPairs n) ∅ ∅ x).Nonempty :=
    ⟨0, zero_mem_rapFirstStageSet hβ, 0, zero_mem_rapAssignmentSet links a hb,
      rapLinkingSet_def n 0 ▸ mem_rapLinkingSet_iff.mpr le_rfl⟩
  rw [rapMinMaxMinOptVal_eq_arboOptVal, funext (rapLinkingSet_def n),
    arboOptVal_eq_mono1OptVal 0 hX_bin hY_bin (nonempty_rapUncertaintySet hξ₀).neg
      (isCompact_rapUncertaintySet hξ₀).neg hfeas0,
    mono1OptVal_eq_monoSimpOptVal 0 (nonempty_rapUncertaintySet hξ₀).neg
      (convex_rapUncertaintySet ξ₀).neg hX_bin hY_bin,
    monoSimpOptVal_def, continuousRecourseOptVal_def]
  congr 1; ext z
  simp only [mem_monoSimpObjSet_iff, mem_continuousRecourseObjSet_iff,
    monoSimpFeasible_iff, continuousRecourseFeasible_iff]

private lemma continuousRecourseObjSet_rap_eq_upwardClosure {n : ℕ} {β_card : ℝ}
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) (C : Set (Fin n → ℝ)) :
    continuousRecourseObjSet (0 : Fin n → ℝ) (rapFirstStageSet β_card) (-rapUncertaintySet ξ₀)
      C (rapLinkingPairs n) ∅ ∅ =
    {val | ∃ w ∈ {u | ∃ (x y : Fin n → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
      x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ y ∈ C ∧
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ∧
        rapAdversarialDualObjVal lam1 lam2 π α = u}, w ≤ val} := by
  ext val
  simp only [mem_continuousRecourseObjSet_iff, continuousRecourseFeasible_iff, zero_dotProduct,
    zero_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, x, y, ⟨hx, hrob, hyC, hy_link⟩, rfl⟩
    have hrob' : ∀ ξ ∈ rapUncertaintySet ξ₀, -(ξ ⬝ᵥ y) ≤ v := fun ξ hξ ↦ by
      simpa [neg_dotProduct] using hrob (-ξ) (Set.neg_mem_neg.mpr hξ)
    rcases (forall_mem_rapUncertaintySet_neg_dotProduct_le_iff hξ₀ y v).mp hrob' with
      ⟨l1, l2, π, α, hdual, hle⟩
    exact ⟨rapAdversarialDualObjVal l1 l2 π α, ⟨x, y, l1, l2, π, α, hx,
      mem_rapLinkingSet_iff.mp (rapLinkingSet_def n x ▸ hy_link), hyC, hdual, rfl⟩, hle⟩
  · rintro ⟨_, ⟨x, y, l1, l2, π, α, hx, hyx, hyC, hdual, rfl⟩, hle⟩
    refine ⟨val, x, y, ⟨hx, fun ξ' hξ' ↦ ?_, hyC,
      rapLinkingSet_def n x ▸ mem_rapLinkingSet_iff.mpr hyx⟩, rfl⟩
    have h1 := (forall_mem_rapUncertaintySet_neg_dotProduct_le_iff hξ₀ y val).mpr
      ⟨l1, l2, π, α, hdual, hle⟩ (-ξ') (Set.mem_neg.mp hξ')
    simpa [neg_dotProduct] using h1

/-- Exact NF feasibility (`main.tex` lines 1285–1291) over `D : DecisionDiagram n`. -/
def RAPExactNFFeasible {n : ℕ} (β_card : ℝ) (ξ₀ : Fin n → ℝ) (D : DecisionDiagram.{0} n)
    (x y : Fin n → ℝ) (z : D.Arc → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ) : Prop :=
  x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ (y, z) ∈ D.networkFlowSet ∧
    RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α

@[simp, grind =] lemma rapExactNFFeasible_iff {n : ℕ} {β_card : ℝ} {ξ₀ : Fin n → ℝ}
    {D : DecisionDiagram.{0} n} {x y : Fin n → ℝ} {z : D.Arc → ℝ} {lam1 lam2 π : Fin n → ℝ}
    {α : ℝ} :
    RAPExactNFFeasible β_card ξ₀ D x y z lam1 lam2 π α ↔
      x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ (y, z) ∈ D.networkFlowSet ∧
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α := Iff.rfl

/-- Set of Exact NF objective values. -/
def rapExactNFObjSet {n : ℕ} (β_card : ℝ) (ξ₀ : Fin n → ℝ) (D : DecisionDiagram.{0} n) : Set ℝ :=
  {val | ∃ (x y : Fin n → ℝ) (z : D.Arc → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
    RAPExactNFFeasible β_card ξ₀ D x y z lam1 lam2 π α ∧
      rapAdversarialDualObjVal lam1 lam2 π α = val}

@[simp, grind =] lemma mem_rapExactNFObjSet_iff {n : ℕ} {β_card : ℝ} {ξ₀ : Fin n → ℝ}
    {D : DecisionDiagram.{0} n} {val : ℝ} :
    val ∈ rapExactNFObjSet β_card ξ₀ D ↔
      ∃ (x y : Fin n → ℝ) (z : D.Arc → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
        RAPExactNFFeasible β_card ξ₀ D x y z lam1 lam2 π α ∧
          rapAdversarialDualObjVal lam1 lam2 π α = val := Iff.rfl

/-- Exact NF optimal value `sInf (rapExactNFObjSet β_card ξ₀ D)` (`main.tex` line 1285). -/
noncomputable def rapExactNFOptVal {n : ℕ} (β_card : ℝ) (ξ₀ : Fin n → ℝ)
    (D : DecisionDiagram.{0} n) : ℝ := sInf (rapExactNFObjSet β_card ξ₀ D)

lemma rapExactNFOptVal_def {n : ℕ} (β_card : ℝ) (ξ₀ : Fin n → ℝ)
    (D : DecisionDiagram.{0} n) :
    rapExactNFOptVal β_card ξ₀ D = sInf (rapExactNFObjSet β_card ξ₀ D) := (rfl)

/-- **EC.3.2 Exact NF Equivalence (`main.tex` lines 1284–1292)**: when `0 ≤ bCap`, `0 ≤ β_card`,
`∀ i, 0 < ξ₀ i`, and `D.IsExactFor (rapAssignmentSet links a bCap)`, `rapMinMaxMinOptVal` equals
`rapExactNFOptVal`. -/
theorem rapMinMaxMinOptVal_eq_rapExactNFOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ} (hβ : 0 ≤ β_card)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) (D : DecisionDiagram.{0} n)
    (hExact : D.IsExactFor (rapAssignmentSet links a bCap)) :
    rapMinMaxMinOptVal links a bCap β_card ξ₀ = rapExactNFOptVal β_card ξ₀ D := by
  have hfp_eq : D.flowProjection = convexHull ℝ (rapAssignmentSet links a bCap) :=
    DecisionDiagram.flowProjection_eq_convexHull_of_isExactFor hExact
  have hset_eq : {u | ∃ (x y : Fin n → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
      x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ y ∈ D.flowProjection ∧
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ∧
        rapAdversarialDualObjVal lam1 lam2 π α = u} = rapExactNFObjSet β_card ξ₀ D := by
    ext u; simp only [Set.mem_ofPred_eq, mem_rapExactNFObjSet_iff, rapExactNFFeasible_iff,
      DecisionDiagram.flowProjection_def, Set.mem_image, Prod.exists]
    exact ⟨fun ⟨x, y, l1, l2, π, α, hx, hyx, ⟨y', z, hyz, hy'⟩, hd, hu⟩ ↦
        ⟨x, y, z, l1, l2, π, α, ⟨hx, hyx, hy' ▸ hyz, hd⟩, hu⟩,
      fun ⟨x, y, z, l1, l2, π, α, ⟨hx, hyx, hyz, hd⟩, hu⟩ ↦
        ⟨x, y, l1, l2, π, α, hx, hyx, ⟨y, z, hyz, rfl⟩, hd, hu⟩⟩
  have hNF_ne : (rapExactNFObjSet β_card ξ₀ D).Nonempty := by
    have h0 : (0 : Fin n → ℝ) ∈ D.flowProjection :=
      hfp_eq ▸ subset_convexHull ℝ _ (zero_mem_rapAssignmentSet links a hb)
    rcases DecisionDiagram.mem_flowProjection_iff.mp h0 with ⟨z₀, hz_nn, hz_fl, hz_y⟩
    rcases exists_rapAdversarialDualFeasible ξ₀ 0 with ⟨l1, l2, π, α, hd⟩
    exact ⟨_, 0, 0, z₀, l1, l2, π, α, ⟨zero_mem_rapFirstStageSet hβ, le_rfl,
      DecisionDiagram.mem_networkFlowSet_iff.mpr ⟨hz_nn, hz_fl, hz_y⟩, hd⟩, rfl⟩
  have hNF_bdd : BddBelow (rapExactNFObjSet β_card ξ₀ D) := ⟨-∑ i : Fin n, ξ₀ i,
    fun _ ⟨x, y, _, l1, l2, π, α, ⟨hx, hyx, _, hd⟩, hval⟩ ↦ hval ▸
      neg_sum_le_rapAdversarialDualObjVal_of_le_one hξ₀
        (fun i ↦ (hyx i).trans (hx.1 i).le_one) hd⟩
  rw [rapMinMaxMinOptVal_eq_continuousRecourseOptVal links a hb hβ hξ₀, ← hfp_eq,
    continuousRecourseOptVal_def, continuousRecourseObjSet_rap_eq_upwardClosure hξ₀, hset_eq,
    sInf_upwardClosure_eq hNF_ne hNF_bdd, ← rapExactNFOptVal_def]

/-- Reward-maximization Exact NF identity: `rapMaxMinMaxOptVal = -rapExactNFOptVal` whenever
`D.IsExactFor (rapAssignmentSet links a bCap)`. -/
theorem rapMaxMinMaxOptVal_eq_neg_rapExactNFOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ} (hβ : 0 ≤ β_card)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) (D : DecisionDiagram.{0} n)
    (hExact : D.IsExactFor (rapAssignmentSet links a bCap)) :
    rapMaxMinMaxOptVal links a bCap β_card ξ₀ = -rapExactNFOptVal β_card ξ₀ D := by
  rw [rapMaxMinMaxOptVal_eq_neg_rapMinMaxMinOptVal,
    rapMinMaxMinOptVal_eq_rapExactNFOptVal links a hb hβ hξ₀ D hExact]

/-- Instantiation of `rapMaxMinMaxOptVal_eq_neg_rapExactNFOptVal` on the reduced exact BDD
`(rapRecursiveFormulation links a bCap).toExactBDD.reduce` (`main.tex` line 920). -/
theorem rapMaxMinMaxOptVal_eq_neg_rapExactNF_reduced {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) {a : Fin L → ℝ} (ha : 0 ≤ a)
    {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ} (hβ : 0 ≤ β_card)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    rapMaxMinMaxOptVal links a bCap β_card ξ₀ =
      -rapExactNFOptVal β_card ξ₀ (rapRecursiveFormulation links a bCap).toExactBDD.reduce :=
  rapMaxMinMaxOptVal_eq_neg_rapExactNFOptVal links a hb hβ hξ₀ _
    (isExactFor_reduce_toExactBDD_rapRecursiveFormulation links ha hb)

end UncertaintyDualizationAndNetworkFlows

/-! ### 3. Multi NF formulation and agent-degree integral polytope (`main.tex` lines 923–925) -/

section MultiNFAndIntegralPolytope

/-- Per-task binary knapsack set (`main.tex` line 923). -/
def rapTaskKnapsackSet {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (m : Fin M) : Set (Fin n → ℝ) :=
  {y | IsBinaryVec y ∧ (∑ k : Fin n with (links k).2 = m, a (links k).1 * y k) ≤ bCap m}

@[simp, grind =] lemma mem_rapTaskKnapsackSet_iff {n L M : ℕ} {links : Fin n → Fin L × Fin M}
    {a : Fin L → ℝ} {bCap : Fin M → ℝ} {m : Fin M} {y : Fin n → ℝ} :
    y ∈ rapTaskKnapsackSet links a bCap m ↔
      IsBinaryVec y ∧ (∑ k : Fin n with (links k).2 = m, a (links k).1 * y k) ≤ bCap m := Iff.rfl

/-- Reduced exact BDD compiled for single-task knapsack constraint `m : Fin M` (`main.tex` line
923). -/
noncomputable def rapTaskKnapsackBDD {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) (bCap : Fin M → ℝ) (m : Fin M) : DecisionDiagram.{0} n :=
  (knapsackRecursiveFormulation
    (fun k : Fin n ↦ if (links k).2 = m then a (links k).1 else 0) (bCap m)).toExactBDD.reduce

/-- When `0 ≤ a` and `0 ≤ bCap`, `rapTaskKnapsackBDD links a bCap m` is exact for
`rapTaskKnapsackSet links a bCap m`. -/
theorem isExactFor_rapTaskKnapsackBDD {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    {a : Fin L → ℝ} (ha : 0 ≤ a) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) (m : Fin M) :
    (rapTaskKnapsackBDD links a bCap m).IsExactFor (rapTaskKnapsackSet links a bCap m) := by
  have hg : 0 ≤ fun k : Fin n ↦ if (links k).2 = m then a (links k).1 else 0 := fun k ↦ by
    by_cases h : (links k).2 = m <;> [simpa [h] using ha _; simp [h]]
  rw [rapTaskKnapsackBDD, DecisionDiagram.isExactFor_iff,
    RecursiveFormulation.solutionSet_reduce_toExactBDD,
    solutionSet_knapsackRecursiveFormulation hg (Or.inr (hb m))]
  ext y; simp only [Set.mem_ofPred_eq, mem_rapTaskKnapsackSet_iff, dotProduct, ite_mul, zero_mul,
    Finset.sum_filter]

/-- Binary agent-degree constraint set (`main.tex` lines 894 & 923). -/
def rapAgentDegreeBinarySet {n L M : ℕ} (links : Fin n → Fin L × Fin M) : Set (Fin n → ℝ) :=
  {y | IsBinaryVec y ∧ ∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, y k) ≤ 1}

@[simp, grind =] lemma mem_rapAgentDegreeBinarySet_iff {n L M : ℕ}
    {links : Fin n → Fin L × Fin M} {y : Fin n → ℝ} : y ∈ rapAgentDegreeBinarySet links ↔
      IsBinaryVec y ∧ ∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, y k) ≤ 1 := Iff.rfl

/-- Continuous agent-degree polytope (`main.tex` line 923). -/
def rapAgentDegreePolytope {n L M : ℕ} (links : Fin n → Fin L × Fin M) : Set (Fin n → ℝ) :=
  {y | (∀ k : Fin n, 0 ≤ y k ∧ y k ≤ 1) ∧
    ∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, y k) ≤ 1}

@[simp, grind =] lemma mem_rapAgentDegreePolytope_iff {n L M : ℕ}
    {links : Fin n → Fin L × Fin M} {y : Fin n → ℝ} : y ∈ rapAgentDegreePolytope links ↔
      (∀ k : Fin n, 0 ≤ y k ∧ y k ≤ 1) ∧
        ∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, y k) ≤ 1 := Iff.rfl

/-- `rapAgentDegreePolytope links` is convex over `ℝ`. -/
theorem convex_rapAgentDegreePolytope {n L M : ℕ} (links : Fin n → Fin L × Fin M) :
    Convex ℝ (rapAgentDegreePolytope links) := by
  rintro y₁ hy₁ y₂ hy₂ a b ha hb hab; refine ⟨fun k ↦ ?_, fun ℓ ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hy₁.1 k).1) (mul_nonneg hb (hy₂.1 k).1),
      by nlinarith [(hy₁.1 k).2, (hy₂.1 k).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hy₁.2 ℓ, hy₂.2 ℓ]

/-- **Agent-Degree Integral Polyhedron Theorem (`main.tex` line 923)**: the continuous agent-degree
polytope `rapAgentDegreePolytope links` equals `convexHull ℝ (rapAgentDegreeBinarySet links)`. -/
theorem rapAgentDegreePolytope_eq_convexHull {n L M : ℕ} (links : Fin n → Fin L × Fin M) :
    rapAgentDegreePolytope links = convexHull ℝ (rapAgentDegreeBinarySet links) := by
  classical
  refine Set.Subset.antisymm ?_
    (convexHull_min (fun y hy ↦ ⟨fun k ↦ ⟨(hy.1 k).nonneg, (hy.1 k).le_one⟩, hy.2⟩)
      (convex_rapAgentDegreePolytope links))
  let fracSet (y : Fin n → ℝ) := Finset.univ.filter fun k : Fin n ↦ 0 < y k ∧ y k < 1
  have hmain : ∀ c : ℕ, ∀ y ∈ rapAgentDegreePolytope links, (fracSet y).card = c →
      y ∈ convexHull ℝ (rapAgentDegreeBinarySet links) := by
    intro c; induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro y hy hcard; rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · refine subset_convexHull ℝ _ ⟨fun k ↦ ?_, hy.2⟩
        have hk_not : k ∉ fracSet y := by rw [Finset.card_eq_zero.mp hcard]; simp
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_lt] at hk_not
        exact (isBinary_iff _).mpr (hk_not.imp (fun h ↦ le_antisymm h (hy.1 k).1)
          fun h ↦ le_antisymm (hy.1 k).2 h)
      · obtain ⟨k₀, hk₀_mem⟩ := Finset.card_pos.mp (hcard ▸ hc_pos)
        have hk₀_frac : 0 < y k₀ ∧ y k₀ < 1 := (Finset.mem_filter.mp hk₀_mem).2
        let ℓ₀ : Fin L := (links k₀).1
        by_cases hex : ∃ k₁ ∈ fracSet y, k₁ ≠ k₀ ∧ (links k₁).1 = ℓ₀
        · rcases hex with ⟨k₁, hk₁_mem, hk₁_ne, hk₁_ℓ⟩
          have hk₁_frac : 0 < y k₁ ∧ y k₁ < 1 := (Finset.mem_filter.mp hk₁_mem).2
          let δ : Fin n → ℝ := fun k ↦ (if k = k₀ then 1 else 0) - (if k = k₁ then 1 else 0)
          have hδ_sum : ∀ ℓ : Fin L, (∑ k : Fin n with (links k).1 = ℓ, δ k) = 0 := fun ℓ ↦ by
            simp only [δ, Finset.sum_sub_distrib, Finset.sum_ite_eq',
              Finset.mem_filter, Finset.mem_univ, true_and]; rw [hk₁_ℓ]; dsimp [ℓ₀]; ring
          let εp : ℝ := min (1 - y k₀) (y k₁); let εm : ℝ := min (y k₀) (1 - y k₁)
          have hstep : ∀ s : ℝ, -εm ≤ s → s ≤ εp → (s = εp ∨ s = -εm) →
              (fun k ↦ y k + s * δ k) ∈ rapAgentDegreePolytope links ∧
                (fracSet (fun k ↦ y k + s * δ k)).card < c := by
            intro s hlo hhi hhit
            have hlo1 : -y k₀ ≤ s := (neg_le_neg (min_le_left _ _)).trans hlo
            have hlo2 : -(1 - y k₁) ≤ s := (neg_le_neg (min_le_right _ _)).trans hlo
            have hhi1 : s ≤ 1 - y k₀ := hhi.trans (min_le_left _ _)
            have hhi2 : s ≤ y k₁ := hhi.trans (min_le_right _ _)
            refine ⟨⟨fun k ↦ ?_, fun ℓ ↦ ?_⟩, ?_⟩
            · by_cases hk0 : k = k₀
              · subst hk0; simp only [δ, ite_true, hk₁_ne.symm, ite_false]
                exact ⟨by linarith, by linarith⟩
              · by_cases hk1 : k = k₁
                · subst hk1; simp only [δ, hk₁_ne, ite_false, ite_true]
                  exact ⟨by linarith, by linarith⟩
                · simp [δ, hk0, hk1, hy.1 k]
            · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hδ_sum ℓ, mul_zero, add_zero]
              exact hy.2 ℓ
            · rw [← hcard]; refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
              · by_cases hk0 : k = k₀; · exact hk0 ▸ hk₀_mem
                by_cases hk1 : k = k₁; · exact hk1 ▸ hk₁_mem
                simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, δ, hk0, hk1,
                  ite_false, sub_self, mul_zero, add_zero] at hk ⊢; exact hk
              · have hk0_val := hsub hk₀_mem; have hk1_val := hsub hk₁_mem
                simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, δ, ite_true,
                  hk₁_ne.symm, hk₁_ne, ite_false] at hk0_val hk1_val
                rcases hhit with rfl | rfl
                · rcases min_choice (1 - y k₀) (y k₁) with hm | hm <;> linarith
                · rcases min_choice (y k₀) (1 - y k₁) with hm | hm <;> linarith
          have hεp : 0 < εp := lt_min (by linarith) hk₁_frac.1
          have hεm : 0 < εm := lt_min hk₀_frac.1 (by linarith)
          have hp := hstep εp (by linarith) le_rfl (Or.inl rfl)
          have hm := hstep (-εm) le_rfl (by linarith) (Or.inr rfl)
          have hsum_pos : 0 < εp + εm := add_pos hεp hεm
          have hcomb : (εm / (εp + εm)) • (fun k ↦ y k + εp * δ k) +
              (εp / (εp + εm)) • (fun k ↦ y k + (-εm) * δ k) = y := by
            ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
          rw [← hcomb]
          exact convex_convexHull ℝ _ (ih _ hp.2 _ hp.1 rfl) (ih _ hm.2 _ hm.1 rfl)
            (by positivity) (by positivity) (by field_simp; ring)
        · push Not at hex
          have hzero_other : ∀ k : Fin n, (links k).1 = ℓ₀ → k ≠ k₀ → y k = 0 := by
            intro k hk_ℓ hk_ne
            have hk_not : k ∉ fracSet y := fun hmem ↦ hex k hmem hk_ne hk_ℓ
            simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_lt] at hk_not
            rcases hk_not with hle0 | hge1; · exact le_antisymm hle0 (hy.1 k).1
            exfalso
            have hpair_sub : ({k₀, k} : Finset (Fin n)) ⊆
                Finset.univ.filter (fun j : Fin n ↦ (links j).1 = ℓ₀) := fun j hj ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hj with rfl | rfl <;> [rfl; exact hk_ℓ]
            have hpair_sum : y k₀ + y k ≤ ∑ j : Fin n with (links j).1 = ℓ₀, y j := by
              rw [← Finset.sum_pair hk_ne.symm]
              exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun j _ _ ↦ (hy.1 j).1
            linarith [hy.2 ℓ₀, le_antisymm (hy.1 k).2 hge1]
          have hupd : ∀ b : ℝ, (b = 0 ∨ b = 1) →
              Function.update y k₀ b ∈ rapAgentDegreePolytope links ∧
                (fracSet (Function.update y k₀ b)).card < c := by
            intro b hb_bin
            have hb_box : 0 ≤ b ∧ b ≤ 1 := by rcases hb_bin with rfl | rfl <;> norm_num
            refine ⟨⟨fun k ↦ ?_, fun ℓ ↦ ?_⟩, ?_⟩
            · by_cases hk : k = k₀ <;> [simp [hk, hb_box]; simp [hk, hy.1 k]]
            · by_cases hℓ : ℓ = ℓ₀
              · subst hℓ
                have hcongr : (∑ k with (links k).1 = ℓ₀, Function.update y k₀ b k) =
                    ∑ k with (links k).1 = ℓ₀, if k = k₀ then b else 0 :=
                  Finset.sum_congr rfl fun k hk ↦ by
                    by_cases hk0 : k = k₀ <;>
                      [simp [hk0]; simp [hk0, hzero_other k (Finset.mem_filter.mp hk).2 hk0]]
                rw [hcongr, Finset.sum_ite_eq']; simp [ℓ₀, hb_box.2]
              · have hcongr : (∑ k with (links k).1 = ℓ, Function.update y k₀ b k) =
                    ∑ k with (links k).1 = ℓ, y k :=
                  Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne
                    (fun heq : k = k₀ ↦
                      hℓ ((Finset.mem_filter.mp hk).2.symm.trans (by rw [heq]))) _ _
                rw [hcongr]; exact hy.2 ℓ
            · rw [← hcard]; refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
              · by_cases hk0 : k = k₀; · exact hk0 ▸ hk₀_mem
                simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.update_of_ne hk0] at hk ⊢; exact hk
              · have := hsub hk₀_mem; rcases hb_bin with rfl | rfl <;> simp [fracSet] at this
          have hp := hupd 1 (Or.inr rfl); have hm := hupd 0 (Or.inl rfl)
          have hcomb : y k₀ • Function.update y k₀ 1 + (1 - y k₀) • Function.update y k₀ 0 = y := by
            ext k; by_cases hk : k = k₀ <;> [simp [hk]; (simp [hk]; ring)]
          rw [← hcomb]
          exact convex_convexHull ℝ _ (ih _ hp.2 _ hp.1 rfl) (ih _ hm.2 _ hm.1 rfl)
            hk₀_frac.1.le (by linarith) (by ring)
  exact fun y hy ↦ hmain (fracSet y).card y hy rfl

/-- Multi NF feasibility (`main.tex` lines 923–925). -/
def RAPMultiNFFeasible {n L M : ℕ} (links : Fin n → Fin L × Fin M) (β_card : ℝ)
    (ξ₀ : Fin n → ℝ) (D : Fin M → DecisionDiagram.{0} n) (x y : Fin n → ℝ)
    (z : ∀ m : Fin M, (D m).Arc → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ) : Prop :=
  x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ y ∈ rapAgentDegreePolytope links ∧
    (∀ m : Fin M, (y, z m) ∈ (D m).networkFlowSet) ∧
    RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α

@[simp, grind =] lemma rapMultiNFFeasible_iff {n L M : ℕ} {links : Fin n → Fin L × Fin M}
    {β_card : ℝ} {ξ₀ : Fin n → ℝ} {D : Fin M → DecisionDiagram.{0} n} {x y : Fin n → ℝ}
    {z : ∀ m : Fin M, (D m).Arc → ℝ} {lam1 lam2 π : Fin n → ℝ} {α : ℝ} :
    RAPMultiNFFeasible links β_card ξ₀ D x y z lam1 lam2 π α ↔
      x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ y ∈ rapAgentDegreePolytope links ∧
        (∀ m : Fin M, (y, z m) ∈ (D m).networkFlowSet) ∧
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α := Iff.rfl

/-- Set of Multi NF objective values. -/
def rapMultiNFObjSet {n L M : ℕ} (links : Fin n → Fin L × Fin M) (β_card : ℝ)
    (ξ₀ : Fin n → ℝ) (D : Fin M → DecisionDiagram.{0} n) : Set ℝ :=
  {val | ∃ (x y : Fin n → ℝ) (z : ∀ m : Fin M, (D m).Arc → ℝ) (lam1 lam2 π : Fin n → ℝ)
    (α : ℝ), RAPMultiNFFeasible links β_card ξ₀ D x y z lam1 lam2 π α ∧
      rapAdversarialDualObjVal lam1 lam2 π α = val}

@[simp, grind =] lemma mem_rapMultiNFObjSet_iff {n L M : ℕ} {links : Fin n → Fin L × Fin M}
    {β_card : ℝ} {ξ₀ : Fin n → ℝ} {D : Fin M → DecisionDiagram.{0} n} {val : ℝ} :
    val ∈ rapMultiNFObjSet links β_card ξ₀ D ↔
      ∃ (x y : Fin n → ℝ) (z : ∀ m : Fin M, (D m).Arc → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
        RAPMultiNFFeasible links β_card ξ₀ D x y z lam1 lam2 π α ∧
          rapAdversarialDualObjVal lam1 lam2 π α = val := Iff.rfl

/-- Multi NF minimization optimal value `sInf (rapMultiNFObjSet links β_card ξ₀ D)`. -/
noncomputable def rapMultiNFMinOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (β_card : ℝ) (ξ₀ : Fin n → ℝ) (D : Fin M → DecisionDiagram.{0} n) : ℝ :=
  sInf (rapMultiNFObjSet links β_card ξ₀ D)

lemma rapMultiNFMinOptVal_def {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (β_card : ℝ) (ξ₀ : Fin n → ℝ) (D : Fin M → DecisionDiagram.{0} n) :
    rapMultiNFMinOptVal links β_card ξ₀ D = sInf (rapMultiNFObjSet links β_card ξ₀ D) := (rfl)

/-- **Multi NF Dual Lower Bound on Min-Max-Min Value (`main.tex` lines 923–925)**. -/
theorem rapMultiNFMinOptVal_le_rapMinMaxMinOptVal {n L M : ℕ} (links : Fin n → Fin L × Fin M)
    (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ} (hβ : 0 ≤ β_card)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) (D : Fin M → DecisionDiagram.{0} n)
    (hRelax : ∀ m : Fin M, (D m).IsRelaxedFor (rapTaskKnapsackSet links a bCap m)) :
    rapMultiNFMinOptVal links β_card ξ₀ D ≤ rapMinMaxMinOptVal links a bCap β_card ξ₀ := by
  let Y := rapAssignmentSet links a bCap
  let C_multi := rapAgentDegreePolytope links ∩ ⋂ m : Fin M, (D m).flowProjection
  have hsub_conv : convexHull ℝ Y ⊆ C_multi :=
    DecisionDiagram.convexHull_subset_inter_iInter_flowProjection
      (convex_rapAgentDegreePolytope links)
      (fun y hy ↦ (rapAgentDegreePolytope_eq_convexHull links).symm ▸
        subset_convexHull ℝ _ (mem_rapAgentDegreeBinarySet_iff.mpr ⟨hy.1, hy.2.2⟩))
      (fun m y hy ↦ mem_rapTaskKnapsackSet_iff.mpr ⟨hy.1, hy.2.1 m⟩) hRelax
  have hset_eq : {u | ∃ (x y : Fin n → ℝ) (lam1 lam2 π : Fin n → ℝ) (α : ℝ),
      x ∈ rapFirstStageSet β_card ∧ y ≤ x ∧ y ∈ C_multi ∧
        RAPAdversarialDualFeasible ξ₀ y lam1 lam2 π α ∧
        rapAdversarialDualObjVal lam1 lam2 π α = u} = rapMultiNFObjSet links β_card ξ₀ D := by
    ext u; simp only [Set.mem_ofPred_eq, mem_rapMultiNFObjSet_iff, rapMultiNFFeasible_iff]
    constructor
    · rintro ⟨x, y, l1, l2, π, α, hx, hyx, ⟨hy_deg, hy_fp⟩, hd, hu⟩
      have hex_z : ∀ m : Fin M, ∃ zm : (D m).Arc → ℝ, (y, zm) ∈ (D m).networkFlowSet :=
        fun m ↦ by
          rcases Set.mem_iInter.mp hy_fp m with ⟨⟨y', zm⟩, hmem, hy'⟩
          exact ⟨zm, (hy' : y' = y) ▸ hmem⟩
      choose z hz using hex_z; exact ⟨x, y, z, l1, l2, π, α, ⟨hx, hyx, hy_deg, hz, hd⟩, hu⟩
    · rintro ⟨x, y, z, l1, l2, π, α, ⟨hx, hyx, hy_deg, hz, hd⟩, hu⟩
      exact ⟨x, y, l1, l2, π, α, hx, hyx,
        ⟨hy_deg, Set.mem_iInter.mpr fun m ↦ ⟨(y, z m), hz m, rfl⟩⟩, hd, hu⟩
  have hMNF_bdd : BddBelow (rapMultiNFObjSet links β_card ξ₀ D) := ⟨-∑ i : Fin n, ξ₀ i,
    fun _ ⟨x, y, _, l1, l2, π, α, ⟨hx, hyx, _, _, hd⟩, hval⟩ ↦ hval ▸
      neg_sum_le_rapAdversarialDualObjVal_of_le_one hξ₀
        (fun i ↦ (hyx i).trans (hx.1 i).le_one) hd⟩
  have hMNF_ne : (rapMultiNFObjSet links β_card ξ₀ D).Nonempty := by
    rcases exists_rapAdversarialDualFeasible ξ₀ 0 with ⟨l1, l2, π, α, hd⟩; rw [← hset_eq]
    exact ⟨_, 0, 0, l1, l2, π, α, zero_mem_rapFirstStageSet hβ, le_rfl,
      hsub_conv (subset_convexHull ℝ Y (zero_mem_rapAssignmentSet links a hb)), hd, rfl⟩
  have hC1_ne : (continuousRecourseObjSet (0 : Fin n → ℝ) (rapFirstStageSet β_card)
      (-rapUncertaintySet ξ₀) (convexHull ℝ Y) (rapLinkingPairs n) ∅ ∅).Nonempty := by
    rw [continuousRecourseObjSet_rap_eq_upwardClosure hξ₀]
    rcases exists_rapAdversarialDualFeasible ξ₀ 0 with ⟨l1, l2, π, α, hd⟩
    exact ⟨_, _, ⟨0, 0, l1, l2, π, α, zero_mem_rapFirstStageSet hβ, le_rfl,
      subset_convexHull ℝ Y (zero_mem_rapAssignmentSet links a hb), hd, rfl⟩, le_rfl⟩
  have hC2_bdd : BddBelow (continuousRecourseObjSet (0 : Fin n → ℝ) (rapFirstStageSet β_card)
      (-rapUncertaintySet ξ₀) C_multi (rapLinkingPairs n) ∅ ∅) := by
    rw [continuousRecourseObjSet_rap_eq_upwardClosure hξ₀, hset_eq]
    rcases hMNF_bdd with ⟨B, hB⟩; exact ⟨B, fun v ⟨w, hw, hwv⟩ ↦ (hB hw).trans hwv⟩
  rw [rapMinMaxMinOptVal_eq_continuousRecourseOptVal links a hb hβ hξ₀]
  have hanti := continuousRecourseOptVal_anti hsub_conv hC1_ne hC2_bdd
  rwa [continuousRecourseOptVal_def, continuousRecourseObjSet_rap_eq_upwardClosure hξ₀, hset_eq,
    sInf_upwardClosure_eq hMNF_ne hMNF_bdd, ← rapMultiNFMinOptVal_def] at hanti

/-- **Multi NF Dual Upper Bound on Reward Optimal Value (`main.tex` lines 923–925)**. -/
theorem rapMaxMinMaxOptVal_le_neg_rapMultiNFMinOptVal {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) (a : Fin L → ℝ) {bCap : Fin M → ℝ} (hb : 0 ≤ bCap)
    {β_card : ℝ} (hβ : 0 ≤ β_card) {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i)
    (D : Fin M → DecisionDiagram.{0} n)
    (hRelax : ∀ m : Fin M, (D m).IsRelaxedFor (rapTaskKnapsackSet links a bCap m)) :
    rapMaxMinMaxOptVal links a bCap β_card ξ₀ ≤ -rapMultiNFMinOptVal links β_card ξ₀ D := by
  rw [rapMaxMinMaxOptVal_eq_neg_rapMinMaxMinOptVal]
  exact neg_le_neg (rapMultiNFMinOptVal_le_rapMinMaxMinOptVal links a hb hβ hξ₀ D hRelax)

/-- Instantiation of `rapMaxMinMaxOptVal_le_neg_rapMultiNFMinOptVal` on `rapTaskKnapsackBDD`
(`main.tex` line 923). -/
theorem rapMaxMinMaxOptVal_le_neg_rapMultiNF_knapsack {n L M : ℕ}
    (links : Fin n → Fin L × Fin M) {a : Fin L → ℝ} (ha : 0 ≤ a)
    {bCap : Fin M → ℝ} (hb : 0 ≤ bCap) {β_card : ℝ} (hβ : 0 ≤ β_card)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ∀ i : Fin n, 0 < ξ₀ i) :
    rapMaxMinMaxOptVal links a bCap β_card ξ₀ ≤
      -rapMultiNFMinOptVal links β_card ξ₀ (rapTaskKnapsackBDD links a bCap) :=
  rapMaxMinMaxOptVal_le_neg_rapMultiNFMinOptVal links a hb hβ hξ₀ _ fun m ↦
    (isExactFor_rapTaskKnapsackBDD links ha hb m).isRelaxedFor

end MultiNFAndIntegralPolytope

end Papers.arxiv_2403_19471
