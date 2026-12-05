module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.Defs
public import Papers.arxiv_2405_18754.MaxKCoverHardness
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation for General Submodular Max-Min Diversification (Theorem 4.1)

This module gives an unconditional proof of **Theorem 4.1** (`thm:general_hardness`) of Fahrbach
et al. (`arXiv:2405.18754`): for every `δ > 0`, it is NP-hard to approximate the Max-Min
Diversification with Monotone Submodular Utility problem within a factor of
`2 (1 - 1 / e) / (2 (1 - 1 / e) + 1) + δ < 0.55836 + δ` (and hence there is no polynomial-time
`0.5584`-approximation algorithm unless `P = NP`).

Following `main.tex` Appendix C.1 (lines 1038–1141), we reduce from our unconditional uniform
group-partitioned Max `k`-Cover hardness (`exists_satToMaxKCover` in `MaxKCoverHardness.lean`) to
`CoverageMDMSInstance` endowed with the genuine `{d, 2d}` metric (`dist = 2d` iff disjoint sets
from distinct groups, `dist = d` otherwise, `d ≈ (1 - 1 / e) · |U|`, `λ = 1`) and the monotone
submodular coverage utility `g(T) = |⋃_{i ∈ T} S_i|`.

## Main definitions

* `Papers.arxiv_2405_18754.generalHardnessThreshold`: `2 (1 - e⁻¹) / (2 (1 - e⁻¹) + 1)`.
* `Papers.arxiv_2405_18754.CoverageMDMSInstance`,
  `Papers.arxiv_2405_18754.encCoverageMDMSInstance`: explicit finite `{d, 2d}`-metric coverage
  MDMS instance.
* `Papers.arxiv_2405_18754.GapCoverageMDMS`: gap promise problem for submodular coverage MDMS.

## Main results

* `Papers.arxiv_2405_18754.generalHardnessThreshold_lt`:
  `2 (1 - e⁻¹) / (2 (1 - e⁻¹) + 1) < 0.55836`.
* `Papers.arxiv_2405_18754.CoverageMDMSInstance.monotone_utility`,
  `Papers.arxiv_2405_18754.CoverageMDMSInstance.isSubmodular_utility`.
* `Papers.arxiv_2405_18754.GapCoverageMDMS_npHard`: **Theorem 4.1** (gap form).
* `Papers.arxiv_2405_18754.P_eq_NP_of_coverageMDMS_approx`: **Theorem 4.1** (approximation
  algorithm form).
* `Papers.arxiv_2405_18754.P_eq_NP_of_coverageMDMS_approx_05584`: Section 4 headline corollary
  (no polynomial-time `0.5584`-approximation unless `P = NP`).
* `Papers.arxiv_2405_18754.coverageMDMS_hardness_nonvacuous`: concrete YES/NO witnesses.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.Algorithms.Lean.Submodular Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Exact threshold constant `2(1 - 1/e) / (2(1 - 1/e) + 1) < 0.55836` -/

/-- Exact inapproximability threshold `2 (1 - 1 / e) / (2 (1 - 1 / e) + 1)` from Theorem 4.1. -/
noncomputable def generalHardnessThreshold : ℝ :=
  2 * (1 - Real.exp (-1)) / (2 * (1 - Real.exp (-1)) + 1)

private theorem exp_neg_one_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)

theorem one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have h1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  linarith

theorem generalHardnessThreshold_pos : 0 < generalHardnessThreshold := by
  unfold generalHardnessThreshold
  have h := one_sub_exp_neg_one_pos
  positivity

theorem generalHardnessThreshold_lt : generalHardnessThreshold < 0.55836 := by
  unfold generalHardnessThreshold
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv : (1 : ℝ) / 2.7182818286 < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt he_pos he_lt
  have h1me_lt : 1 - Real.exp (-1) < 1 - 1 / 2.7182818286 := by linarith
  have hden_pos : 0 < 2 * (1 - Real.exp (-1)) + 1 := by linarith [one_sub_exp_neg_one_pos]
  rw [div_lt_iff₀ hden_pos]
  linarith

theorem generalHardnessThreshold_lt_one : generalHardnessThreshold < 1 :=
  generalHardnessThreshold_lt.trans (by norm_num)

/-! ### Explicit `{d, 2d}`-metric coverage MDMS instances -/

/-- An explicit finite instance of Max-Min Diversification with Monotone Submodular Coverage
Utility on a `{d, 2d}` metric space (`d = dNum / dDen > 0`, `λ = 1`, `target = targetNum /
targetDen`). Two distinct sets have distance `2d` iff they are disjoint and belong to distinct
groups; otherwise their distance is `d`. -/
@[ext]
structure CoverageMDMSInstance where
  /-- Universe size `|U|`. -/
  univSize : ℕ
  /-- Ground set of explicit subsets of `{0, ..., univSize - 1}`. -/
  sets : List (List ℕ)
  /-- Group assignment for each set. -/
  groups : List ℕ
  /-- Numerator of the base distance `d = dNum / dDen`. -/
  dNum : ℕ
  /-- Denominator of the base distance `d = dNum / dDen`. -/
  dDen : ℕ
  /-- Cardinality budget `k`. -/
  k : ℕ
  /-- Numerator of the rational gap threshold `target = targetNum / targetDen`. -/
  targetNum : ℕ
  /-- Denominator of the rational gap threshold `target = targetNum / targetDen`. -/
  targetDen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `CoverageMDMSInstance`. -/
enc_structure encCoverageMDMSInstance : CoverageMDMSInstance where
  univSize : encUnary,
  sets : (encList (encList encUnary)),
  groups : (encList encUnary),
  dNum : encNat,
  dDen : encNat,
  k : encUnary,
  targetNum : encNat,
  targetDen : encNat

namespace CoverageMDMSInstance

/-- Number of points (sets) in the instance. -/
@[expose] def size (inst : CoverageMDMSInstance) : ℕ :=
  inst.sets.length

/-- The `i`-th set as a `Finset (Fin inst.univSize)`. -/
@[expose] def setFinset (inst : CoverageMDMSInstance) (i : Fin inst.size) :
    Finset (Fin inst.univSize) :=
  Finset.univ.filter fun x ↦ x.1 ∈ inst.sets.getD i.1 []

/-- Base distance `d = dNum / dDen`. -/
@[expose] noncomputable def dReal (inst : CoverageMDMSInstance) : ℝ :=
  (inst.dNum : ℝ) / (inst.dDen : ℝ)

/-- Gap threshold `target = targetNum / targetDen`. -/
@[expose] noncomputable def targetReal (inst : CoverageMDMSInstance) : ℝ :=
  (inst.targetNum : ℝ) / (inst.targetDen : ℝ)

/-- Validity predicate: positive base distance `d > 0`, matching group list, positive target
denominator, and in-range set elements. -/
@[expose] def IsValid (inst : CoverageMDMSInstance) : Prop :=
  0 < inst.dNum ∧ 0 < inst.dDen ∧ 0 < inst.targetDen ∧
  inst.groups.length = inst.sets.length ∧
  (∀ i : Fin inst.size, ∀ x ∈ inst.sets.getD i.1 [], x < inst.univSize)

theorem dReal_pos {inst : CoverageMDMSInstance} (h : inst.IsValid) : 0 < inst.dReal := by
  unfold dReal
  exact div_pos (Nat.cast_pos.2 h.1) (Nat.cast_pos.2 h.2.1)

/-- Whether two distinct sets `i, j` are at distance `2d` (disjoint and in distinct groups). -/
@[expose] def isFarPair (inst : CoverageMDMSInstance) (i j : Fin inst.size) : Prop :=
  Disjoint (inst.setFinset i) (inst.setFinset j) ∧ inst.groups.getD i.1 0 ≠ inst.groups.getD j.1 0

instance instDecidableIsFarPair (inst : CoverageMDMSInstance) (i j : Fin inst.size) :
    Decidable (inst.isFarPair i j) := by
  unfold isFarPair
  infer_instance

/-- Genuine `{d, 2d}`-metric space on `Fin inst.size` (`main.tex`, lines 1054–1057). -/
@[instance_reducible] noncomputable def toMetricSpace (inst : CoverageMDMSInstance)
    (h : inst.IsValid) :
    MetricSpace (Fin inst.size) where
  dist i j := if i = j then 0 else if inst.isFarPair i j then 2 * inst.dReal else inst.dReal
  dist_self i := by simp
  dist_comm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hsym : inst.isFarPair i j ↔ inst.isFarPair j i := by
        unfold isFarPair
        exact ⟨fun ⟨hd, hg⟩ ↦ ⟨hd.symm, hg.symm⟩, fun ⟨hd, hg⟩ ↦ ⟨hd.symm, hg.symm⟩⟩
      simp only [hij, hji, ↓reduceIte, hsym]
  dist_triangle x y z := by
    have hd : 0 < inst.dReal := dReal_pos h
    by_cases hxz : x = z
    · subst hxz; simp only [↓reduceIte]
      split_ifs <;> linarith
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxz]
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          split_ifs <;> linarith
  eq_of_dist_eq_zero {x y} hxy := by
    have hd : 0 < inst.dReal := dReal_pos h
    by_contra hne
    simp only [hne, ↓reduceIte] at hxy
    split_ifs at hxy <;> linarith

/-- Coverage submodular utility function `g(T) = |⋃_{i ∈ T} S_i|` (`main.tex`, line 1052). -/
@[expose] noncomputable def utility (inst : CoverageMDMSInstance)
    (T : Finset (Fin inst.size)) : ℝ :=
  ((T.biUnion inst.setFinset).card : ℝ)

theorem utility_empty (inst : CoverageMDMSInstance) : inst.utility ∅ = 0 := by
  simp [utility]

theorem utility_nonneg (inst : CoverageMDMSInstance) (T : Finset (Fin inst.size)) :
    0 ≤ inst.utility T :=
  Nat.cast_nonneg _

theorem monotone_utility (inst : CoverageMDMSInstance) : Monotone inst.utility := by
  intro S T hST
  exact Nat.cast_le.2 (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hST))

theorem isSubmodular_utility (inst : CoverageMDMSInstance) : IsSubmodular inst.utility := by
  have heq : inst.utility = weightedCoverage inst.setFinset (fun _ ↦ (1 : ℝ)) := by
    funext T
    simp [utility, weightedCoverage]
  rw [heq]
  exact isSubmodular_weightedCoverage inst.setFinset fun _ ↦ zero_le_one

/-- MDMS objective `f(T) = g(T) + 1 · div(T)` in the `{d, 2d}` metric space (`λ = 1`). -/
@[expose] noncomputable def obj (inst : CoverageMDMSInstance) (h : inst.IsValid)
    (T : Finset (Fin inst.size)) : ℝ :=
  let _ := inst.toMetricSpace h
  mdmsObj (Finset.univ : Finset (Fin inst.size)) inst.utility 1 T

/-- Optimal MDMS objective `OPT` over subsets of cardinality at most `inst.k`. -/
@[expose] noncomputable def opt (inst : CoverageMDMSInstance) : ℝ := by
  classical
  exact if h : inst.IsValid then
    let _ := inst.toMetricSpace h
    mdmsOpt (Finset.univ : Finset (Fin inst.size)) inst.utility 1 inst.k
  else 0

theorem opt_eq_of_isValid {inst : CoverageMDMSInstance} (h : inst.IsValid) :
    inst.opt =
      let _ := inst.toMetricSpace h
      mdmsOpt (Finset.univ : Finset (Fin inst.size)) inst.utility 1 inst.k := by
  classical
  simp [opt, h]

theorem obj_le_opt {inst : CoverageMDMSInstance} (h : inst.IsValid)
    {T : Finset (Fin inst.size)} (hcard : T.card ≤ inst.k) :
    inst.obj h T ≤ inst.opt := by
  rw [opt_eq_of_isValid h]
  let _ := inst.toMetricSpace h
  exact mdmsObj_le_mdmsOpt (Finset.subset_univ T) hcard

theorem exists_opt_subset {inst : CoverageMDMSInstance} (h : inst.IsValid) :
    ∃ T : Finset (Fin inst.size), T.card ≤ inst.k ∧ inst.obj h T = inst.opt := by
  rw [opt_eq_of_isValid h]
  let _ := inst.toMetricSpace h
  obtain ⟨T, -, hcard, hopt⟩ := exists_mdmsOpt_eq (Finset.univ : Finset (Fin inst.size))
    inst.utility 1 inst.k
  exact ⟨T, hcard, hopt⟩

/-! ### Exact integer evaluators (`coverCardNat`, `divFactorNat`, `objNum`) -/

/-- Convert a list of candidate set indices to a `Finset (Fin inst.size)`. -/
def toFinset (inst : CoverageMDMSInstance) (S : List ℕ) : Finset (Fin inst.size) :=
  Finset.univ.filter fun i ↦ i.1 ∈ S

/-- Deduplicated in-range set indices selected by `S`. -/
def selectedIndices (inst : CoverageMDMSInstance) (S : List ℕ) : List ℕ :=
  (List.range inst.size).filter fun i ↦ S.any fun x ↦ x == i

theorem mem_selectedIndices_iff (inst : CoverageMDMSInstance) (S : List ℕ) (i : ℕ) :
    i ∈ inst.selectedIndices S ↔ i < inst.size ∧ i ∈ S := by
  simp only [selectedIndices, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h1, x, hx, h2⟩ ↦ ⟨h1, h2 ▸ hx⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, i, h2, rfl⟩⟩

/-- Boolean check that sets `i` and `j` are disjoint and belong to distinct groups. -/
def isFarPairBool (inst : CoverageMDMSInstance) (i j : ℕ) : Bool :=
  decide (inst.groups.getD i 0 ≠ inst.groups.getD j 0) &&
  !((inst.sets.getD i []).any fun x ↦ (inst.sets.getD j []).any fun y ↦ x == y)

theorem isFarPairBool_eq_true_iff (inst : CoverageMDMSInstance) (h : inst.IsValid)
    (i j : Fin inst.size) :
    inst.isFarPairBool i.1 j.1 = true ↔ inst.isFarPair i j := by
  unfold isFarPairBool isFarPair
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    List.any_eq_true, beq_iff_eq, not_exists, not_and]
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  rw [Finset.disjoint_left]
  constructor
  · intro hno x hxi hxj
    have h1 : x.1 ∈ inst.sets.getD i.1 [] := (Finset.mem_filter.1 hxi).2
    have h2 : x.1 ∈ inst.sets.getD j.1 [] := (Finset.mem_filter.1 hxj).2
    exact hno x.1 h1 x.1 h2 rfl
  · intro hdisj x hxi y hxj heq
    subst heq
    have hxlt : x < inst.univSize := h.2.2.2.2 i x hxi
    exact hdisj (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨x, hxlt⟩ : Fin inst.univSize), hxi⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨x, hxlt⟩ : Fin inst.univSize), hxj⟩)

/-- Exact coverage count `|⋃_{i ∈ S} S_i|` in `ℕ`. -/
def coverCardNat (inst : CoverageMDMSInstance) (S : List ℕ) : ℕ :=
  let T := inst.selectedIndices S
  (List.range inst.univSize).countP fun x ↦
    T.any fun i ↦ (inst.sets.getD i []).any fun y ↦ y == x

theorem cast_coverCardNat_eq_utility (inst : CoverageMDMSInstance) (S : List ℕ) :
    (inst.coverCardNat S : ℝ) = inst.utility (inst.toFinset S) := by
  unfold coverCardNat utility
  congr 1
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_range (n := inst.univSize)).filter _)]
  refine Finset.card_bij (fun x hx ↦ ⟨x, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hx; exact hx.1⟩)
    ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
      beq_iff_eq] at hx
    obtain ⟨hxlt, i, hiT, y, hy, rfl⟩ := hx
    obtain ⟨hilt, hiS⟩ := (mem_selectedIndices_iff inst S i).1 hiT
    exact Finset.mem_biUnion.2 ⟨⟨i, hilt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiS⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx
    have hiS : i.1 ∈ S := (Finset.mem_filter.1 hi).2
    have hxmem : x.1 ∈ inst.sets.getD i.1 [] := (Finset.mem_filter.1 hxi).2
    refine ⟨x.1, ?_, rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
    exact ⟨x.2, i.1, (mem_selectedIndices_iff inst S i.1).2 ⟨i.2, hiS⟩, x.1, hxmem, rfl⟩

/-- Exact diameter multiplier (`0`, `1`, or `2` times `dReal`). -/
def diamFactorNat (inst : CoverageMDMSInstance) : ℕ :=
  if inst.size < 2 then 0
  else if (List.range inst.size).any fun i ↦
      (List.range inst.size).any fun j ↦ decide (i ≠ j) && inst.isFarPairBool i j then 2
  else 1

/-- Exact diversity multiplier (`0`, `1`, or `2` times `dReal`) of candidate list `S`. -/
def divFactorNat (inst : CoverageMDMSInstance) (S : List ℕ) : ℕ :=
  let T := inst.selectedIndices S
  if T.length < 2 then inst.diamFactorNat
  else if T.all fun i ↦ T.all fun j ↦ decide (i = j) || inst.isFarPairBool i j then 2
  else 1

theorem diamFactorNat_mul_eq_diameter (inst : CoverageMDMSInstance) (h : inst.IsValid) :
    (inst.diamFactorNat : ℝ) * inst.dReal =
      let _ := inst.toMetricSpace h
      diameter (Finset.univ : Finset (Fin inst.size)) := by
  let _ := inst.toMetricSpace h
  have hd : 0 < inst.dReal := dReal_pos h
  unfold diamFactorNat
  by_cases hlt : inst.size < 2
  · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_mul]
    by_cases h0 : inst.size = 0
    · have hemp : (Finset.univ : Finset (Fin inst.size)) = ∅ := by
        ext i; exact absurd i.2 (by omega)
      rw [hemp, diameter_empty]
    · have hne : (Finset.univ : Finset (Fin inst.size)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine le_antisymm (diameter_nonneg _) ?_
      refine (diameter_le_iff hne).2 fun i _ j _ ↦ ?_
      have hij : i = j := Fin.ext (by omega)
      subst hij; simp
  · simp only [hlt, ↓reduceIte]
    have hne : (Finset.univ : Finset (Fin inst.size)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    by_cases hex : ((List.range inst.size).any fun i ↦
        (List.range inst.size).any fun j ↦ decide (i ≠ j) && inst.isFarPairBool i j) = true
    · simp only [hex, ↓reduceIte, Nat.cast_ofNat]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hex
      obtain ⟨i, hi, j, hj, hij, hfar⟩ := hex
      have hfar' : inst.isFarPair ⟨i, hi⟩ ⟨j, hj⟩ :=
        (isFarPairBool_eq_true_iff inst h ⟨i, hi⟩ ⟨j, hj⟩).1 hfar
      refine le_antisymm ?_ ?_
      · have hdist : dist (⟨i, hi⟩ : Fin inst.size) ⟨j, hj⟩ = 2 * inst.dReal := by
          change (if (⟨i, hi⟩ : Fin inst.size) = ⟨j, hj⟩ then 0
            else if inst.isFarPair ⟨i, hi⟩ ⟨j, hj⟩ then 2 * inst.dReal else inst.dReal) = _
          have hneF : (⟨i, hi⟩ : Fin inst.size) ≠ ⟨j, hj⟩ := fun heq ↦ hij (congrArg Fin.val heq)
          simp [hneF, hfar']
        rw [← hdist]
        exact dist_le_diameter (Finset.mem_univ _) (Finset.mem_univ _)
      · refine (diameter_le_iff hne).2 fun a _ b _ ↦ ?_
        change (if a = b then 0 else if inst.isFarPair a b then 2 * inst.dReal else inst.dReal) ≤ _
        split_ifs <;> linarith
    · simp only [hex, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul]
      have hnofar : ∀ a b : Fin inst.size, a ≠ b → ¬ inst.isFarPair a b := by
        intro a b hab hfar
        apply hex
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨a.1, a.2, b.1, b.2, fun heq ↦ hab (Fin.ext heq),
          (isFarPairBool_eq_true_iff inst h a b).2 hfar⟩
      refine le_antisymm ?_ ?_
      · have hdist : dist (⟨0, by omega⟩ : Fin inst.size) ⟨1, by omega⟩ = inst.dReal := by
          change (if (⟨0, by omega⟩ : Fin inst.size) = ⟨1, by omega⟩ then 0
            else if inst.isFarPair _ _ then 2 * inst.dReal else inst.dReal) = _
          have h01 : (⟨0, by omega⟩ : Fin inst.size) ≠ ⟨1, by omega⟩ := by simp
          simp [h01, hnofar _ _ h01]
        rw [← hdist]
        exact dist_le_diameter (V := (Finset.univ : Finset (Fin inst.size)))
          (Finset.mem_univ _) (Finset.mem_univ _)
      · refine (diameter_le_iff hne).2 fun a _ b _ ↦ ?_
        change (if a = b then 0 else if inst.isFarPair a b then 2 * inst.dReal else inst.dReal) ≤ _
        by_cases hab : a = b
        · simp [hab, hd.le]
        · simp [hab, hnofar a b hab]

theorem divFactorNat_mul_eq_diversity (inst : CoverageMDMSInstance) (h : inst.IsValid)
    (S : List ℕ) :
    (inst.divFactorNat S : ℝ) * inst.dReal =
      let _ := inst.toMetricSpace h
      diversity (Finset.univ : Finset (Fin inst.size)) (inst.toFinset S) := by
  let _ := inst.toMetricSpace h
  have hd : 0 < inst.dReal := dReal_pos h
  have hTcard : (inst.selectedIndices S).length = (inst.toFinset S).card := by
    unfold selectedIndices
    rw [← List.toFinset_card_of_nodup ((List.nodup_range (n := inst.size)).filter _)]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i, ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).1⟩)
      (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).2⟩)
      (fun _ _ _ _ he ↦ congrArg Fin.val he)
      fun i hi ↦ ⟨i.1, List.mem_toFinset.2 ((mem_selectedIndices_iff inst S i.1).2
        ⟨i.2, (Finset.mem_filter.1 hi).2⟩), rfl⟩
  unfold divFactorNat
  by_cases hlt : (inst.selectedIndices S).length < 2
  · simp only [hlt, ↓reduceIte]
    rw [diamFactorNat_mul_eq_diameter inst h, diversity_eq_diameter_of_card_le_one (by omega)]
  · simp only [hlt, ↓reduceIte]
    have hge2 : 2 ≤ (inst.toFinset S).card := by omega
    by_cases hall : ((inst.selectedIndices S).all fun i ↦
        (inst.selectedIndices S).all fun j ↦ decide (i = j) || inst.isFarPairBool i j) = true
    · simp only [hall, ↓reduceIte, Nat.cast_ofNat]
      simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hall
      have hfar_all : ∀ a ∈ inst.toFinset S, ∀ b ∈ inst.toFinset S, a ≠ b →
          inst.isFarPair a b := by
        intro a ha b hb hab
        have haT := (mem_selectedIndices_iff inst S a.1).2 ⟨a.2, (Finset.mem_filter.1 ha).2⟩
        have hbT := (mem_selectedIndices_iff inst S b.1).2 ⟨b.2, (Finset.mem_filter.1 hb).2⟩
        rcases hall a.1 haT b.1 hbT with heq | hbool
        · exact absurd (Fin.ext heq) hab
        · exact (isFarPairBool_eq_true_iff inst h a b).1 hbool
      refine le_antisymm ?_ ?_
      · refine le_diversity_of_card_ge_two hge2 fun a ha b hb hab ↦ ?_
        change 2 * inst.dReal ≤
          if a = b then 0 else if inst.isFarPair a b then 2 * inst.dReal else inst.dReal
        simp [hab, hfar_all a ha b hb hab]
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (inst.toFinset S).card)
        calc diversity Finset.univ (inst.toFinset S)
            ≤ dist a b := diversity_le_dist ha hb hab
          _ = 2 * inst.dReal := by
              change (if a = b then 0
                else if inst.isFarPair a b then 2 * inst.dReal else inst.dReal) = _
              simp [hab, hfar_all a ha b hb hab]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul]
      have hex_near : ∃ a ∈ inst.toFinset S, ∃ b ∈ inst.toFinset S,
          a ≠ b ∧ ¬ inst.isFarPair a b := by
        by_contra hnone
        apply hall
        simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        intro i hiT j hjT
        by_cases hij : i = j
        · exact Or.inl hij
        · right
          obtain ⟨hi_lt, hiS⟩ := (mem_selectedIndices_iff inst S i).1 hiT
          obtain ⟨hj_lt, hjS⟩ := (mem_selectedIndices_iff inst S j).1 hjT
          have hfar : inst.isFarPair ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ := by
            by_contra hnot
            exact hnone ⟨⟨i, hi_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiS⟩,
              ⟨j, hj_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjS⟩,
              fun heq ↦ hij (congrArg Fin.val heq), hnot⟩
          exact (isFarPairBool_eq_true_iff inst h ⟨i, hi_lt⟩ ⟨j, hj_lt⟩).2 hfar
      obtain ⟨a, ha, b, hb, hab, hnot⟩ := hex_near
      refine le_antisymm ?_ ?_
      · refine le_diversity_of_card_ge_two hge2 fun u _ v _ huv ↦ ?_
        change inst.dReal ≤
          if u = v then 0 else if inst.isFarPair u v then 2 * inst.dReal else inst.dReal
        simp only [huv, ↓reduceIte]
        split_ifs <;> linarith
      · calc diversity Finset.univ (inst.toFinset S)
            ≤ dist a b := diversity_le_dist ha hb hab
          _ = inst.dReal := by
              change (if a = b then 0
                else if inst.isFarPair a b then 2 * inst.dReal else inst.dReal) = _
              simp [hab, hnot]

/-- Exact numerator `dDen · g(S) + dNum · divFactor(S)` of `dDen · obj(S)`. -/
def objNum (inst : CoverageMDMSInstance) (S : List ℕ) : ℕ :=
  inst.dDen * inst.coverCardNat S + inst.dNum * inst.divFactorNat S

theorem obj_toFinset_eq (inst : CoverageMDMSInstance) (h : inst.IsValid) (S : List ℕ) :
    inst.obj h (inst.toFinset S) = (inst.objNum S : ℝ) / (inst.dDen : ℝ) := by
  have hdDen_pos : (0 : ℝ) < (inst.dDen : ℝ) := Nat.cast_pos.2 h.2.1
  unfold obj objNum
  let _ := inst.toMetricSpace h
  rw [mdmsObj_eq_add, one_mul, ← cast_coverCardNat_eq_utility,
    ← divFactorNat_mul_eq_diversity inst h S]
  unfold dReal
  push_cast
  field_simp [hdDen_pos.ne']

/-! ### Polynomial-time computability of `objNum` -/

theorem computableInPolyTime_objNum :
    ComputableInPolyTime (fun p : CoverageMDMSInstance × List ℕ ↦ p.1.objNum p.2)
      (encPair encCoverageMDMSInstance (encList encUnary)) encNat := by
  let encIn := encPair encCoverageMDMSInstance (encList encUnary)
  have hinst := ComputableInPolyTime.fst encCoverageMDMSInstance (encList encUnary)
  have hS := ComputableInPolyTime.snd encCoverageMDMSInstance (encList encUnary)
  have hU_of := encCoverageMDMSInstance_univSize_polyTime
    (ComputableInPolyTime.id' (encIn := encCoverageMDMSInstance))
  have hSets_of := encCoverageMDMSInstance_sets_polyTime
    (ComputableInPolyTime.id' (encIn := encCoverageMDMSInstance))
  have hGrp_of := encCoverageMDMSInstance_groups_polyTime
    (ComputableInPolyTime.id' (encIn := encCoverageMDMSInstance))
  have hSz_of := hSets_of.trans (ComputableInPolyTime.length_list _)
  have hfar : ComputableInPolyTime
      (fun q : (CoverageMDMSInstance × ℕ) × ℕ ↦ q.1.1.isFarPairBool q.1.2 q.2)
      (encPair (encPair encCoverageMDMSInstance encUnary) encUnary) encBool := by
    unfold isFarPairBool
    let encQ := encPair (encPair encCoverageMDMSInstance encUnary) encUnary
    have hq1 := ComputableInPolyTime.fst (encPair encCoverageMDMSInstance encUnary) encUnary
    have hI := hq1.trans (ComputableInPolyTime.fst encCoverageMDMSInstance encUnary)
    have hi := hq1.trans (ComputableInPolyTime.snd encCoverageMDMSInstance encUnary)
    have hj := ComputableInPolyTime.snd (encPair encCoverageMDMSInstance encUnary) encUnary
    have hgi := ComputableInPolyTime.listGetDWithInput (hI.trans hGrp_of) hi 0
    have hgj := ComputableInPolyTime.listGetDWithInput (hI.trans hGrp_of) hj 0
    have hneq := ComputableInPolyTime.decide_ne hgi hgj
    have hsi := ComputableInPolyTime.listGetDWithInput (hI.trans hSets_of) hi []
    have hsj := ComputableInPolyTime.listGetDWithInput (hI.trans hSets_of) hj []
    have hoverlap : ComputableInPolyTime
        (fun q : (CoverageMDMSInstance × ℕ) × ℕ ↦
          (q.1.1.sets.getD q.1.2 []).any fun x ↦
            (q.1.1.sets.getD q.2 []).any fun y ↦ x == y) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hsi ?_
      have hr1 := ComputableInPolyTime.fst encQ encUnary
      have hx := ComputableInPolyTime.snd encQ encUnary
      refine ComputableInPolyTime.anyWithInput (hr1.trans hsj) ?_
      have hr2 := ComputableInPolyTime.fst (encPair encQ encUnary) encUnary
      have hy := ComputableInPolyTime.snd (encPair encQ encUnary) encUnary
      exact ComputableInPolyTime.unary_beq (hr2.trans hx) hy
    exact ComputableInPolyTime.bool_and' hneq
      (hoverlap.trans (ComputableInPolyTime.of_finite Bool.not))
  have hsel : ComputableInPolyTime
      (fun p : CoverageMDMSInstance × List ℕ ↦ p.1.selectedIndices p.2)
      encIn (encList encUnary) := by
    unfold selectedIndices size
    refine ComputableInPolyTime.filterWithInput
      ((hinst.trans hSz_of).trans ComputableInPolyTime.range) ?_
    have h1 := ComputableInPolyTime.fst encIn encUnary
    have hi := ComputableInPolyTime.snd encIn encUnary
    refine ComputableInPolyTime.anyWithInput (h1.trans hS) ?_
    have h2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
    have hx := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    exact ComputableInPolyTime.unary_beq hx (h2.trans hi)
  have hcov : ComputableInPolyTime
      (fun p : CoverageMDMSInstance × List ℕ ↦ p.1.coverCardNat p.2) encIn encUnary := by
    unfold coverCardNat
    refine ComputableInPolyTime.countPWithInput
      ((hinst.trans hU_of).trans ComputableInPolyTime.range) ?_
    have h1 := ComputableInPolyTime.fst encIn encUnary
    have hx := ComputableInPolyTime.snd encIn encUnary
    refine ComputableInPolyTime.anyWithInput (h1.trans hsel) ?_
    have h2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
    have hi := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    have hsi := ComputableInPolyTime.listGetDWithInput ((h2.trans (h1.trans hinst)).trans hSets_of)
      hi []
    refine ComputableInPolyTime.anyWithInput hsi ?_
    have h3 := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have hy := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary) encUnary
    exact ComputableInPolyTime.unary_beq hy (h3.trans (h2.trans hx))
  have hdiamF : ComputableInPolyTime diamFactorNat encCoverageMDMSInstance encUnary := by
    unfold diamFactorNat size
    have hI : ComputableInPolyTime (fun x : CoverageMDMSInstance ↦ x)
        encCoverageMDMSInstance encCoverageMDMSInstance := .id'
    have hc1 := ComputableInPolyTime.unary_lt' hSz_of (.const 2)
    have hc2 : ComputableInPolyTime
        (fun inst : CoverageMDMSInstance ↦
          (List.range inst.sets.length).any fun i ↦
            (List.range inst.sets.length).any fun j ↦ decide (i ≠ j) && inst.isFarPairBool i j)
        encCoverageMDMSInstance encBool := by
      refine ComputableInPolyTime.anyWithInput (hSz_of.trans ComputableInPolyTime.range) ?_
      have h1 := ComputableInPolyTime.fst encCoverageMDMSInstance encUnary
      have hi := ComputableInPolyTime.snd encCoverageMDMSInstance encUnary
      refine ComputableInPolyTime.anyWithInput
        ((h1.trans hSz_of).trans ComputableInPolyTime.range) ?_
      have h2 := ComputableInPolyTime.fst (encPair encCoverageMDMSInstance encUnary) encUnary
      have hj := ComputableInPolyTime.snd (encPair encCoverageMDMSInstance encUnary) encUnary
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_ne (h2.trans hi) hj)
        ((((h2.trans h1).prod (h2.trans hi)).prod hj).trans hfar)
    have heq : (fun inst : CoverageMDMSInstance ↦
        if inst.sets.length < 2 then 0
        else if (List.range inst.sets.length).any (fun i ↦
            (List.range inst.sets.length).any fun j ↦ decide (i ≠ j) && inst.isFarPairBool i j)
          then 2 else 1) =
        fun inst ↦ if decide (inst.sets.length < 2) then 0
        else if (List.range inst.sets.length).any (fun i ↦
            (List.range inst.sets.length).any fun j ↦ decide (i ≠ j) && inst.isFarPairBool i j)
          then 2 else 1 := by funext inst; simp
    rw [heq]
    exact hc1.ite' (.const 0) (hc2.ite' (.const 2) (.const 1))
  have hdivF : ComputableInPolyTime
      (fun p : CoverageMDMSInstance × List ℕ ↦ p.1.divFactorNat p.2) encIn encUnary := by
    unfold divFactorNat
    have hc1 := ComputableInPolyTime.unary_lt' (hsel.trans (ComputableInPolyTime.length_list _))
      (.const 2)
    have hall : ComputableInPolyTime
        (fun p : CoverageMDMSInstance × List ℕ ↦
          (p.1.selectedIndices p.2).all fun i ↦
            (p.1.selectedIndices p.2).all fun j ↦ decide (i = j) || p.1.isFarPairBool i j)
        encIn encBool := by
      have heq_all : ∀ (l : List ℕ) (f : ℕ → Bool), l.all f = !(l.any fun x ↦ !f x) := by
        intro l f; induction l with
        | nil => simp
        | cons a as ih => simp [ih]
      have hinner : ComputableInPolyTime
          (fun q : (CoverageMDMSInstance × List ℕ) × ℕ ↦
            !((q.1.1.selectedIndices q.1.2).any fun j ↦
              !(decide (q.2 = j) || q.1.1.isFarPairBool q.2 j)))
          (encPair encIn encUnary) encBool := by
        have h1 := ComputableInPolyTime.fst encIn encUnary
        have hi := ComputableInPolyTime.snd encIn encUnary
        have hany : ComputableInPolyTime
            (fun q : (CoverageMDMSInstance × List ℕ) × ℕ ↦
              (q.1.1.selectedIndices q.1.2).any fun j ↦
                !(decide (q.2 = j) || q.1.1.isFarPairBool q.2 j))
            (encPair encIn encUnary) encBool := by
          refine ComputableInPolyTime.anyWithInput (h1.trans hsel) ?_
          have h2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
          have hj := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
          have hor := ComputableInPolyTime.bool_or'
            (ComputableInPolyTime.decide_eq' (h2.trans hi) hj)
            ((((h2.trans (h1.trans hinst)).prod (h2.trans hi)).prod hj).trans hfar)
          exact hor.trans (ComputableInPolyTime.of_finite Bool.not)
        exact hany.trans (ComputableInPolyTime.of_finite Bool.not)
      have houter : ComputableInPolyTime
          (fun p : CoverageMDMSInstance × List ℕ ↦
            !((p.1.selectedIndices p.2).any fun i ↦
              !(!((p.1.selectedIndices p.2).any fun j ↦
                !(decide (i = j) || p.1.isFarPairBool i j))))) encIn encBool :=
        (ComputableInPolyTime.anyWithInput hsel
          (hinner.trans (ComputableInPolyTime.of_finite Bool.not))).trans
          (ComputableInPolyTime.of_finite Bool.not)
      have hany_congr : ∀ {α : Type} (l : List α) (p q : α → Bool),
          (∀ x ∈ l, p x = q x) → l.any p = l.any q := fun l p q h ↦ by
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp [h a List.mem_cons_self, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
      exact houter.of_enc_eq fun p ↦ by
        congr 1; rw [heq_all]; congr 1
        refine hany_congr _ _ _ fun i _ ↦ ?_
        rw [heq_all]
    have heq : (fun p : CoverageMDMSInstance × List ℕ ↦
        if (p.1.selectedIndices p.2).length < 2 then p.1.diamFactorNat
        else if (p.1.selectedIndices p.2).all (fun i ↦
            (p.1.selectedIndices p.2).all fun j ↦ decide (i = j) || p.1.isFarPairBool i j)
          then 2 else 1) =
        fun p ↦ if decide ((p.1.selectedIndices p.2).length < 2) then p.1.diamFactorNat
        else if (p.1.selectedIndices p.2).all (fun i ↦
            (p.1.selectedIndices p.2).all fun j ↦ decide (i = j) || p.1.isFarPairBool i j)
          then 2 else 1 := by funext p; simp
    rw [heq]
    exact hc1.ite' (hinst.trans hdiamF) (hall.ite' (.const 2) (.const 1))
  unfold objNum
  have hdDen := encCoverageMDMSInstance_dDen_polyTime hinst
  have hdNum := encCoverageMDMSInstance_dNum_polyTime hinst
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hdDen (hcov.trans ComputableInPolyTime.unary_to_binary))
    (ComputableInPolyTime.binary_mul' hdNum (hdivF.trans ComputableInPolyTime.unary_to_binary))

end CoverageMDMSInstance

/-! ### Elementary inequalities for Appendix C.1 (Cases a and b) -/

/-- Third-order binomial lower bound (`main.tex`, line 1116): for `0 ≤ x ≤ 1` and all `ℓ : ℕ`,
`1 - ℓ x + ℓ (ℓ - 1) / 2 · x² - ℓ (ℓ - 1) (ℓ - 2) / 6 · x³ ≤ (1 - x)^ℓ`. -/
private theorem one_sub_pow_ge_cubic (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ ℓ : ℕ,
      1 - (ℓ : ℝ) * x + (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * x ^ 2 -
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) / 6 * x ^ 3 ≤ (1 - x) ^ ℓ
  | 0 => by simp
  | ℓ + 1 => by
    have ih := one_sub_pow_ge_cubic x hx0 hx1 ℓ
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_left ih h1mx
    rw [← pow_succ'] at hmul
    have hnonneg : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) / 6 * x ^ 4 := by
      have hℓ_prod : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) := by
        rcases ℓ with _ | _ | _ | m
        · simp
        · simp
        · simp
        · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      exact mul_nonneg (by linarith) (pow_nonneg hx0 4)
    have hident :
        (1 - x) * (1 - (ℓ : ℝ) * x + (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * x ^ 2 -
          (ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) / 6 * x ^ 3) -
        (1 - ((ℓ + 1 : ℕ) : ℝ) * x + ((ℓ + 1 : ℕ) : ℝ) * (((ℓ + 1 : ℕ) : ℝ) - 1) / 2 * x ^ 2 -
          ((ℓ + 1 : ℕ) : ℝ) * (((ℓ + 1 : ℕ) : ℝ) - 1) * (((ℓ + 1 : ℕ) : ℝ) - 2) / 6 * x ^ 3) =
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) / 6 * x ^ 4 := by
      push_cast; ring
    linarith

/-- Quadratic lower bound (`main.tex`, line 1120): for `2 ≤ ℓ ≤ k`,
`1 - ℓ / k + ℓ² / (6 k²) ≤ (1 - 1 / k)^ℓ`. -/
private theorem one_sub_inv_pow_ge_quad {ℓ k : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k) :
    1 - (ℓ : ℝ) / (k : ℝ) + (ℓ : ℝ) ^ 2 / (6 * (k : ℝ) ^ 2) ≤ (1 - 1 / (k : ℝ)) ^ ℓ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓkR : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
  have hcub := one_sub_pow_ge_cubic (1 / (k : ℝ)) (by positivity)
    (by rw [div_le_one hk_pos]; linarith) ℓ
  have hdiff :
      (1 - (ℓ : ℝ) * (1 / (k : ℝ)) + (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * (1 / (k : ℝ)) ^ 2 -
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) / 6 * (1 / (k : ℝ)) ^ 3) -
      (1 - (ℓ : ℝ) / (k : ℝ) + (ℓ : ℝ) ^ 2 / (6 * (k : ℝ) ^ 2)) =
      (ℓ : ℝ) * (((ℓ : ℝ) - 2) ^ 2 + 2 * ((ℓ : ℝ) - 2) * ((k : ℝ) - (ℓ : ℝ)) +
        4 * ((ℓ : ℝ) - 2) + ((k : ℝ) - (ℓ : ℝ)) + 2) / (6 * (k : ℝ) ^ 3) := by
    field_simp [hk_pos.ne']; ring
  have hnum_nn : 0 ≤ (ℓ : ℝ) * (((ℓ : ℝ) - 2) ^ 2 + 2 * ((ℓ : ℝ) - 2) * ((k : ℝ) - (ℓ : ℝ)) +
      4 * ((ℓ : ℝ) - 2) + ((k : ℝ) - (ℓ : ℝ)) + 2) := by
    have h1 : 0 ≤ ((ℓ : ℝ) - 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * ((ℓ : ℝ) - 2) * ((k : ℝ) - (ℓ : ℝ)) := by nlinarith
    nlinarith
  have hstep : 0 ≤ (ℓ : ℝ) * (((ℓ : ℝ) - 2) ^ 2 + 2 * ((ℓ : ℝ) - 2) * ((k : ℝ) - (ℓ : ℝ)) +
      4 * ((ℓ : ℝ) - 2) + ((k : ℝ) - (ℓ : ℝ)) + 2) / (6 * (k : ℝ) ^ 3) :=
    div_nonneg hnum_nn (by positivity)
  linarith

/-- Lower bound for Case (a) (`main.tex`, line 1082): for `2 ≤ k`,
`exp(-1) - 1 / k ≤ (1 - 1 / k)^k`. -/
private theorem exp_neg_one_sub_inv_le_pow {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (-1) - 1 / (k : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h1 : 1 + 1 / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    linarith [Real.add_one_le_exp (1 / ((k : ℝ) - 1))]
  have hpow : (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1) ≤ Real.exp 1 := by
    calc (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1)
        ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) := pow_le_pow_left₀ (by positivity) h1 (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hkm1.ne']
  have hfrac : (1 - 1 / (k : ℝ)) * (1 + 1 / ((k : ℝ) - 1)) = 1 := by
    field_simp [hkm1.ne', show (k : ℝ) ≠ 0 by linarith]; ring
  have hbase_pos : 0 < 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hinv : Real.exp (-1) ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) := by
    have hprod1 : (1 - 1 / (k : ℝ)) ^ (k - 1) * (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1) = 1 := by
      rw [← mul_pow, hfrac, one_pow]
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
    calc (1 : ℝ) = (1 - 1 / (k : ℝ)) ^ (k - 1) * (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1) := hprod1.symm
      _ ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg hbase_pos.le _)
  have hmul := mul_le_mul_of_nonneg_right hinv hbase_pos.le
  have hkeq : (k - 1) + 1 = k := by omega
  rw [← pow_succ, hkeq] at hmul
  have hexp_le1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  have hinv_pos : 0 ≤ 1 / (k : ℝ) := by positivity
  nlinarith

/-! ### Theorem 4.1 (`thm:general_hardness`): Gap NP-hardness & No-Approximation -/

/-- Gap promise problem for submodular coverage MDMS at ratio `r`. -/
noncomputable def GapCoverageMDMS (r : ℝ) : PromiseProblem CoverageMDMSInstance where
  yes := { inst | inst.IsValid ∧ inst.targetReal ≤ inst.opt }
  no := { inst | inst.IsValid ∧ inst.opt ≤ r * inst.targetReal ∧
    r * inst.targetReal < inst.targetReal }
  disjoint := Set.disjoint_left.2 fun _ hyes hno ↦
    lt_irrefl _ ((hyes.2.trans hno.2.1).trans_lt hno.2.2)

theorem mem_yes_GapCoverageMDMS {r : ℝ} {inst : CoverageMDMSInstance} :
    inst ∈ (GapCoverageMDMS r).yes ↔ inst.IsValid ∧ inst.targetReal ≤ inst.opt :=
  Iff.rfl

theorem mem_no_GapCoverageMDMS {r : ℝ} {inst : CoverageMDMSInstance} :
    inst ∈ (GapCoverageMDMS r).no ↔
      inst.IsValid ∧ inst.opt ≤ r * inst.targetReal ∧ r * inst.targetReal < inst.targetReal :=
  Iff.rfl

/-- Convert a `MaxKCoverInstance` to a `CoverageMDMSInstance` using rational approximation
`rNum / rDen` of `1 - 1 / e` (`d = (rNum / rDen) · |U|`, `target = (2 · rNum / rDen + 1) · |U|`).
-/
def maxKCoverToCoverageMDMS (rNum rDen : ℕ) (inst : MaxKCoverInstance) : CoverageMDMSInstance where
  univSize := inst.univSize
  sets := inst.sets
  groups := inst.groups
  dNum := rNum * inst.univSize
  dDen := rDen
  k := inst.numGroups
  targetNum := (2 * rNum + rDen) * inst.univSize
  targetDen := rDen

private theorem computableInPolyTime_maxKCoverToCoverageMDMS (rNum rDen : ℕ) :
    ComputableInPolyTime (maxKCoverToCoverageMDMS rNum rDen)
      encMaxKCoverInstance encCoverageMDMSInstance := by
  unfold maxKCoverToCoverageMDMS
  have hI : ComputableInPolyTime (fun x : MaxKCoverInstance ↦ x)
      encMaxKCoverInstance encMaxKCoverInstance := .id'
  have hU := encMaxKCoverInstance_univSize_polyTime hI
  have hS := encMaxKCoverInstance_sets_polyTime hI
  have hG := encMaxKCoverInstance_groups_polyTime hI
  have hK := encMaxKCoverInstance_numGroups_polyTime hI
  have hUbin := hU.trans ComputableInPolyTime.unary_to_binary
  have hdNum := ComputableInPolyTime.binary_mul' (.const (encOut := encNat) rNum) hUbin
  have htarNum := ComputableInPolyTime.binary_mul'
    (.const (encOut := encNat) (2 * rNum + rDen)) hUbin
  exact encCoverageMDMSInstance_mk_polyTime hU hS hG hdNum (.const (encOut := encNat) rDen)
    hK htarNum (.const (encOut := encNat) rDen)

/-- **Theorem 4.1 (`thm:general_hardness`, gap NP-hardness)**: For every `δ > 0` with
`generalHardnessThreshold + δ < 1`, `GapCoverageMDMS (generalHardnessThreshold + δ)` is NP-hard. -/
theorem GapCoverageMDMS_npHard {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : generalHardnessThreshold + δ < 1) :
    PromiseProblem.NPHard encCoverageMDMSInstance
      (GapCoverageMDMS (generalHardnessThreshold + δ)) := by
  -- Choose `ε > 0` and rational `r = rNum / rDen ≈ 1 - 1 / e`.
  let c0 : ℝ := 1 - Real.exp (-1)
  have hc0_pos : 0 < c0 := one_sub_exp_neg_one_pos
  have hc0_lt1 : c0 < 1 := by dsimp [c0]; linarith [exp_neg_one_pos]
  let ε : ℝ := min (δ / 8) ((δ / 4) ^ 2 / 6)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  -- Pick `rDen` large enough that `1 / rDen < min (c0 / 2) (δ / 16)`.
  let η : ℝ := min (c0 / 2) (δ / 16)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨rDen, hrDen_pos, hrDen_lt⟩ : ∃ m : ℕ, 0 < m ∧ (1 : ℝ) / (m : ℝ) < η := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη_pos
    exact ⟨m + 1, Nat.succ_pos m, by simpa using hm⟩
  let rNum : ℕ := ⌊c0 * (rDen : ℝ)⌋₊
  have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.2 hrDen_pos
  have hr_le : (rNum : ℝ) / (rDen : ℝ) ≤ c0 := by
    rw [div_le_iff₀ hrDenR]
    exact Nat.floor_le (by positivity)
  have hr_ge : c0 - η < (rNum : ℝ) / (rDen : ℝ) := by
    have hlt : c0 * (rDen : ℝ) - 1 < (rNum : ℝ) := by
      have := Nat.lt_floor_add_one (c0 * (rDen : ℝ))
      linarith
    rw [lt_div_iff₀ hrDenR]
    have h1 : (1 : ℝ) < η * (rDen : ℝ) := (div_lt_iff₀ hrDenR).1 hrDen_lt
    nlinarith
  have hrNum_pos : 0 < rNum := by
    have hposR : (0 : ℝ) < (rNum : ℝ) / (rDen : ℝ) := by
      have hη_le : η ≤ c0 / 2 := min_le_left ..
      linarith
    have : (0 : ℝ) < (rNum : ℝ) := (div_pos_iff_of_pos_right hrDenR).1 hposR
    exact_mod_cast this
  -- Obtain unconditional uniform Max `k`-Cover reduction for `c = 1` and `ε`.
  obtain ⟨fMKC, hf_poly, hf_wf, hf_unif, hf_kgt, hf_yes, hf_no⟩ :=
    exists_satToMaxKCover (c := 1) le_rfl hε_pos
  refine PromiseProblem.npHard_of_polyTimeReducible_SAT ?_
  refine ⟨fun φ ↦ maxKCoverToCoverageMDMS rNum rDen (fMKC φ),
    hf_poly.trans (computableInPolyTime_maxKCoverToCoverageMDMS rNum rDen), ?_, ?_⟩
  · -- YES case: `φ.Satisfiable`.
    intro φ hφ
    have hsat : φ.Satisfiable := (mem_SAT).1 hφ
    have hwf := hf_wf φ
    obtain ⟨S, hScard, hSdisj, hScov⟩ := hf_yes φ hsat
    let mInst := fMKC φ
    let cInst := maxKCoverToCoverageMDMS rNum rDen mInst
    have hval : cInst.IsValid :=
      ⟨Nat.mul_pos hrNum_pos hwf.1, hrDen_pos, hrDen_pos, hwf.2.2.1, hwf.2.2.2.2⟩
    rw [mem_yes_GapCoverageMDMS]
    refine ⟨hval, ?_⟩
    let S' : Finset (Fin cInst.size) := S
    have hobj_ge : cInst.targetReal ≤ cInst.obj hval S' := by
      unfold CoverageMDMSInstance.obj CoverageMDMSInstance.targetReal
      let _ := cInst.toMetricSpace hval
      rw [mdmsObj_eq_add, one_mul]
      have hutil : cInst.utility S' = (mInst.univSize : ℝ) := by
        unfold CoverageMDMSInstance.utility
        exact_mod_cast hScov
      have hk2 : 2 ≤ mInst.numGroups := by
        have hkgt := hf_kgt φ
        have h1 : (1 : ℝ) < (mInst.numGroups : ℝ) := by
          have : 0 < 1 / ε := by positivity
          linarith
        have : 1 < mInst.numGroups := by exact_mod_cast h1
        omega
      have hdiv : 2 * cInst.dReal ≤ diversity Finset.univ S' := by
        refine le_diversity_of_card_ge_two (by change 2 ≤ S.card; rw [hScard]; exact hk2)
          fun a ha b hb hab ↦ ?_
        change 2 * cInst.dReal ≤
          if a = b then 0 else if cInst.isFarPair a b then 2 * cInst.dReal else cInst.dReal
        have hfar : cInst.isFarPair a b := hSdisj a ha b hb hab
        simp [hab, hfar]
      rw [hutil]
      change ((2 * rNum + rDen) * mInst.univSize : ℕ) / (rDen : ℝ) ≤
        (mInst.univSize : ℝ) + diversity Finset.univ S'
      have hd_eq : cInst.dReal = (rNum : ℝ) * (mInst.univSize : ℝ) / (rDen : ℝ) := by
        unfold CoverageMDMSInstance.dReal cInst maxKCoverToCoverageMDMS
        push_cast; ring
      rw [hd_eq] at hdiv
      push_cast
      have halg : ((2 * (rNum : ℝ) + (rDen : ℝ)) * (mInst.univSize : ℝ)) / (rDen : ℝ) =
          (mInst.univSize : ℝ) + 2 * ((rNum : ℝ) * (mInst.univSize : ℝ) / (rDen : ℝ)) := by
        field_simp [hrDenR.ne']; ring
      linarith
    exact hobj_ge.trans (cInst.obj_le_opt hval (by
      change S.card ≤ (fMKC φ).numGroups; omega))
  · -- NO case: `¬ φ.Satisfiable`.
    intro φ hφ
    have hwf := hf_wf φ
    have hunif := hf_unif φ
    have hkgt := hf_kgt φ
    have hsb := hf_no φ hφ
    let mInst := fMKC φ
    let cInst := maxKCoverToCoverageMDMS rNum rDen mInst
    have hval : cInst.IsValid :=
      ⟨Nat.mul_pos hrNum_pos hwf.1, hrDen_pos, hrDen_pos, hwf.2.2.1, hwf.2.2.2.2⟩
    have hUpos : (0 : ℝ) < (mInst.univSize : ℝ) := Nat.cast_pos.2 hwf.1
    have htar_pos : 0 < cInst.targetReal := by
      unfold CoverageMDMSInstance.targetReal cInst maxKCoverToCoverageMDMS
      have : 0 < (2 * rNum + rDen) * mInst.univSize := Nat.mul_pos (by omega) hwf.1
      exact div_pos (Nat.cast_pos.2 this) hrDenR
    rw [mem_no_GapCoverageMDMS]
    refine ⟨hval, ?_, by nlinarith⟩
    obtain ⟨T, hTcard, hTopt⟩ := cInst.exists_opt_subset hval
    have hTle_k : T.card ≤ mInst.numGroups := hTcard
    rw [← hTopt]
    unfold CoverageMDMSInstance.obj
    let _ := cInst.toMetricSpace hval
    rw [mdmsObj_eq_add, one_mul]
    set r : ℝ := (rNum : ℝ) / (rDen : ℝ)
    have hr_pos : 0 < r := div_pos (Nat.cast_pos.2 hrNum_pos) hrDenR
    have hd_eq : cInst.dReal = r * (mInst.univSize : ℝ) := by
      unfold CoverageMDMSInstance.dReal cInst maxKCoverToCoverageMDMS
      dsimp [r]; push_cast; ring
    have htar_eq : cInst.targetReal = (2 * r + 1) * (mInst.univSize : ℝ) := by
      unfold CoverageMDMSInstance.targetReal cInst maxKCoverToCoverageMDMS
      dsimp [r]; push_cast; field_simp [hrDenR.ne']
    have hk2 : 2 ≤ mInst.numGroups := by
      have : 0 < 1 / ε := by positivity
      have h1 : (1 : ℝ) < (mInst.numGroups : ℝ) := by linarith
      have : 1 < mInst.numGroups := by exact_mod_cast h1
      omega
    have h1_div_k_lt : 1 / (mInst.numGroups : ℝ) < ε := by
      have hkR : (0 : ℝ) < (mInst.numGroups : ℝ) :=
        Nat.cast_pos.2 (by omega : 0 < mInst.numGroups)
      rw [div_lt_iff₀ hkR]
      have h1 : 1 / ε < (mInst.numGroups : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hε_pos).1 h1
      linarith
    have hdiv_le2 : diversity Finset.univ T ≤ 2 * cInst.dReal := by
      have hdiam : diameter (Finset.univ : Finset (Fin cInst.size)) ≤ 2 * cInst.dReal := by
        by_cases hne : (Finset.univ : Finset (Fin cInst.size)).Nonempty
        · refine (diameter_le_iff hne).2 fun a _ b _ ↦ ?_
          change (if a = b then 0
            else if cInst.isFarPair a b then 2 * cInst.dReal else cInst.dReal) ≤ _
          have hd0 : 0 < cInst.dReal := cInst.dReal_pos hval
          split_ifs <;> linarith
        · simp only [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, diameter_empty]
          have hd0 : 0 < cInst.dReal := cInst.dReal_pos hval
          linarith
      exact (diversity_le_diameter (Finset.subset_univ T)).trans hdiam
    -- Split into Case (a) (`T` has a near pair, `div T ≤ d`) vs Case (b) (`T` is pairwise far).
    by_cases hnear : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ cInst.isFarPair a b
    · -- Case (a): `diversity ≤ d` and `utility ≤ (c0 + 2ε) · U`.
      obtain ⟨a, ha, b, hb, hab, hnot⟩ := hnear
      have hdiv_le1 : diversity Finset.univ T ≤ cInst.dReal := by
        calc diversity Finset.univ T
            ≤ dist a b := diversity_le_dist ha hb hab
          _ = cInst.dReal := by
              change (if a = b then 0
                else if cInst.isFarPair a b then 2 * cInst.dReal else cInst.dReal) = _
              simp [hab, hnot]
      have hTcard' : T.card ≤ 1 * mInst.numGroups := by
        simpa [one_mul] using hTle_k
      have hcov_le : cInst.utility T ≤ (1 - (1 - 1 / (mInst.numGroups : ℝ)) ^ T.card + ε) *
          (mInst.univSize : ℝ) := hsb T hTcard'
      have hpow_ge : Real.exp (-1) - ε ≤ (1 - 1 / (mInst.numGroups : ℝ)) ^ T.card := by
        have hbase0 : 0 ≤ 1 - 1 / (mInst.numGroups : ℝ) := by
          have : 1 / (mInst.numGroups : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < mInst.numGroups))]
            exact_mod_cast (by omega : 1 ≤ mInst.numGroups)
          linarith
        have hbase1 : 1 - 1 / (mInst.numGroups : ℝ) ≤ 1 := by
          have : 0 ≤ 1 / (mInst.numGroups : ℝ) := by positivity
          linarith
        have hmono := pow_le_pow_of_le_one hbase0 hbase1 hTle_k
        have hexp := exp_neg_one_sub_inv_le_pow hk2
        linarith
      have hutil_le : cInst.utility T ≤ (c0 + 2 * ε) * (mInst.univSize : ℝ) := by
        have h1 : 1 - (1 - 1 / (mInst.numGroups : ℝ)) ^ T.card + ε ≤ c0 + 2 * ε := by
          dsimp [c0]; linarith
        exact hcov_le.trans (mul_le_mul_of_nonneg_right h1 hUpos.le)
      have hsum_le : cInst.utility T + diversity Finset.univ T ≤
          (c0 + 2 * ε + r) * (mInst.univSize : ℝ) := by
        rw [hd_eq] at hdiv_le1; linarith
      rw [htar_eq, ← mul_assoc]
      refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ hUpos.le)
      -- Show `c0 + 2ε + r ≤ (generalHardnessThreshold + δ) * (2r + 1)`.
      have hε_le : ε ≤ δ / 8 := min_le_left ..
      have hη_le : η ≤ δ / 16 := min_le_right ..
      have hthr_eq : generalHardnessThreshold * (2 * c0 + 1) = 2 * c0 := by
        unfold generalHardnessThreshold
        have hden : 2 * c0 + 1 ≠ 0 := by linarith
        dsimp [c0] at hden ⊢
        field_simp [hden]
      have hthr_lt1 : generalHardnessThreshold < 1 := generalHardnessThreshold_lt_one
      have hdiff_r : c0 - r < η := by linarith
      have h2r1_ge1 : 1 ≤ 2 * r + 1 := by linarith
      have hthr_diff : generalHardnessThreshold * (2 * (c0 - r)) ≤ 2 * η := by
        have h1 : generalHardnessThreshold * (2 * (c0 - r)) ≤ 1 * (2 * (c0 - r)) :=
          mul_le_mul_of_nonneg_right hthr_lt1.le (by linarith)
        linarith
      have hthr_r : 2 * c0 - 2 * η ≤ generalHardnessThreshold * (2 * r + 1) := by
        have hsplit : generalHardnessThreshold * (2 * r + 1) =
            generalHardnessThreshold * (2 * c0 + 1) -
              generalHardnessThreshold * (2 * (c0 - r)) := by
          ring
        linarith
      have hδ_mul : δ ≤ δ * (2 * r + 1) := by
        have := mul_le_mul_of_nonneg_left h2r1_ge1 hδ.le; linarith
      have hexp_mul : (generalHardnessThreshold + δ) * (2 * r + 1) =
          generalHardnessThreshold * (2 * r + 1) + δ * (2 * r + 1) := by ring
      linarith
    · -- Case (b): all distinct pairs in `T` are disjoint, so `g(T) = |T| · (U / k) ≤ (δ / 4) · U`.
      have hdisj_all :
          ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (mInst.setFinset a) (mInst.setFinset b) := by
        intro a ha b hb hab
        by_contra hnotD
        exact hnear ⟨a, ha, b, hb, hab, fun hf ↦ hnotD hf.1⟩
      have hutil_exact : cInst.utility T = ((T.card : ℝ) / (mInst.numGroups : ℝ)) *
          (mInst.univSize : ℝ) := by
        unfold CoverageMDMSInstance.utility
        have hcard_union : (T.biUnion mInst.setFinset).card = ∑ a ∈ T, (mInst.setFinset a).card :=
          Finset.card_biUnion fun a ha b hb hab ↦ hdisj_all a ha b hb hab
        have hmul : (T.biUnion mInst.setFinset).card * mInst.numGroups =
            T.card * mInst.univSize := by
          rw [hcard_union, Finset.sum_mul]
          have heach : ∀ a ∈ T, (mInst.setFinset a).card * mInst.numGroups = mInst.univSize :=
            fun a _ ↦ hunif a
          rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
        have hmulR : ((T.biUnion mInst.setFinset).card : ℝ) * (mInst.numGroups : ℝ) =
            (T.card : ℝ) * (mInst.univSize : ℝ) := by exact_mod_cast hmul
        have hkR : (0 : ℝ) < (mInst.numGroups : ℝ) := by
          exact_mod_cast (by omega : 0 < mInst.numGroups)
        have : ((T.biUnion mInst.setFinset).card : ℝ) =
            (T.card : ℝ) * (mInst.univSize : ℝ) / (mInst.numGroups : ℝ) := by
          field_simp [hkR.ne']; linarith
        change ((T.biUnion mInst.setFinset).card : ℝ) = _
        rw [this]; ring
      have hfrac_le : (T.card : ℝ) / (mInst.numGroups : ℝ) ≤ δ / 4 := by
        by_cases hT2 : 2 ≤ T.card
        · have hTcard' : T.card ≤ 1 * mInst.numGroups := by
            simpa [one_mul] using hTle_k
          have hcov_le := hsb T hTcard'
          have hcov_eq : (mInst.coverCard T : ℝ) =
              ((T.card : ℝ) / (mInst.numGroups : ℝ)) * (mInst.univSize : ℝ) := hutil_exact
          rw [hcov_eq] at hcov_le
          have hfrac_ub : (T.card : ℝ) / (mInst.numGroups : ℝ) ≤
              1 - (1 - 1 / (mInst.numGroups : ℝ)) ^ T.card + ε :=
            le_of_mul_le_mul_right hcov_le hUpos
          have hquad := one_sub_inv_pow_ge_quad hT2 hTle_k
          have hsq : ((T.card : ℝ) / (mInst.numGroups : ℝ)) ^ 2 ≤ 6 * ε := by
            have heq : (T.card : ℝ) ^ 2 / (6 * (mInst.numGroups : ℝ) ^ 2) =
                ((T.card : ℝ) / (mInst.numGroups : ℝ)) ^ 2 / 6 := by ring
            linarith
          have h6ε : 6 * ε ≤ (δ / 4) ^ 2 := by
            have : ε ≤ (δ / 4) ^ 2 / 6 := min_le_right ..
            linarith
          have hnn : 0 ≤ (T.card : ℝ) / (mInst.numGroups : ℝ) := by positivity
          nlinarith
        · have hle1 : T.card ≤ 1 := by omega
          have h1 : (T.card : ℝ) / (mInst.numGroups : ℝ) ≤ 1 / (mInst.numGroups : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
          have hε_le : ε ≤ δ / 8 := min_le_left ..
          linarith
      have hsum_le : cInst.utility T + diversity Finset.univ T ≤
          (δ / 4 + 2 * r) * (mInst.univSize : ℝ) := by
        rw [hutil_exact]
        rw [hd_eq] at hdiv_le2
        nlinarith
      rw [htar_eq, ← mul_assoc]
      refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ hUpos.le)
      -- Show `δ / 4 + 2 * r ≤ (generalHardnessThreshold + δ) * (2 * r + 1)`.
      have hthr_eq : generalHardnessThreshold * (2 * c0 + 1) = 2 * c0 := by
        unfold generalHardnessThreshold
        have hden : 2 * c0 + 1 ≠ 0 := by linarith
        dsimp [c0] at hden ⊢
        field_simp [hden]
      have hthr_lt1 : generalHardnessThreshold < 1 := generalHardnessThreshold_lt_one
      have h2r1_ge1 : 1 ≤ 2 * r + 1 := by linarith
      -- Since `r ≤ c0`, `2r / (2r + 1) ≤ 2c0 / (2c0 + 1) = generalHardnessThreshold`.
      have hr_ratio : 2 * r ≤ generalHardnessThreshold * (2 * r + 1) := by
        have hdiff_id : (2 * c0) * (2 * r + 1) - (2 * r) * (2 * c0 + 1) = 2 * (c0 - r) := by ring
        have h1 : (2 * r) * (2 * c0 + 1) ≤ (2 * c0) * (2 * r + 1) := by linarith
        have hden : 0 < 2 * c0 + 1 := by linarith
        have h2 : generalHardnessThreshold * (2 * r + 1) * (2 * c0 + 1) =
            (2 * c0) * (2 * r + 1) := by
          calc generalHardnessThreshold * (2 * r + 1) * (2 * c0 + 1)
              = (generalHardnessThreshold * (2 * c0 + 1)) * (2 * r + 1) := by ring
            _ = (2 * c0) * (2 * r + 1) := by rw [hthr_eq]
        exact le_of_mul_le_mul_right (by linarith) hden
      have hδ_mul : δ ≤ δ * (2 * r + 1) := by
        have := mul_le_mul_of_nonneg_left h2r1_ge1 hδ.le; linarith
      have hexp_mul : (generalHardnessThreshold + δ) * (2 * r + 1) =
          generalHardnessThreshold * (2 * r + 1) + δ * (2 * r + 1) := by ring
      linarith

/-- **Theorem 4.1 (`thm:general_hardness`, no-approximation form)**: For any `δ > 0`, a
polynomial-time `(generalHardnessThreshold + δ)`-approximation algorithm for Max-Min
Diversification with Monotone Submodular Utility implies `P = NP`. -/
theorem P_eq_NP_of_coverageMDMS_approx {δ : ℝ} (hδ : 0 < δ)
    {alg : CoverageMDMSInstance → List ℕ}
    (halg_poly : ComputableInPolyTime alg encCoverageMDMSInstance (encList encUnary))
    (halg_card : ∀ inst : CoverageMDMSInstance, inst.IsValid →
      (inst.toFinset (alg inst)).card ≤ inst.k)
    (halg_approx : ∀ inst : CoverageMDMSInstance, (h : inst.IsValid) →
      (generalHardnessThreshold + δ) * inst.opt ≤ inst.obj h (inst.toFinset (alg inst)))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  let δ' : ℝ := min (δ / 2) ((1 - generalHardnessThreshold) / 2)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by linarith [generalHardnessThreshold_lt_one])
  have hδ'_lt1 : generalHardnessThreshold + δ' < 1 := by
    have : δ' ≤ (1 - generalHardnessThreshold) / 2 := min_le_right ..
    linarith [generalHardnessThreshold_lt_one]
  have hδ'_lt : δ' < δ := by
    have : δ' ≤ δ / 2 := min_le_left ..
    linarith
  have hnpHard := GapCoverageMDMS_npHard hδ'_pos hδ'_lt1
  -- Pick rational threshold `p / q` strictly between `generalHardnessThreshold + δ'` and `+ δ`.
  obtain ⟨q, hq_pos, hq_lt⟩ : ∃ q : ℕ, 0 < q ∧ (1 : ℝ) / q < δ - δ' := by
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.2 hδ'_lt)
    exact ⟨q + 1, Nat.succ_pos q, by simpa using hq⟩
  let p : ℕ := ⌈(generalHardnessThreshold + δ') * (q : ℝ)⌉₊
  have hp_ge : (generalHardnessThreshold + δ') * (q : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
  have hp_lt : (p : ℝ) < (generalHardnessThreshold + δ) * (q : ℝ) := by
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have h0 : 0 ≤ (generalHardnessThreshold + δ') * (q : ℝ) :=
      mul_nonneg (by linarith [generalHardnessThreshold_pos]) hqR.le
    have hceil : (p : ℝ) < (generalHardnessThreshold + δ') * (q : ℝ) + 1 :=
      Nat.ceil_lt_add_one h0
    have h1 : (1 : ℝ) < (δ - δ') * (q : ℝ) := by rwa [div_lt_iff₀ hqR] at hq_lt
    linarith
  -- Exact rational comparison: `p * targetNum * dDen < q * objNum * targetDen`.
  let decider (inst : CoverageMDMSInstance) : Bool :=
    decide (inst.targetNum ≤ 0) ||
    decide (p * inst.targetNum * inst.dDen < q * inst.objNum (alg inst) * inst.targetDen)
  refine hnpHard.P_eq_NP_of_mem_PromiseP ?_ enc
  rw [mem_PromiseP_iff]
  refine ⟨decider, ?_, ?_, ?_⟩
  · unfold decider
    have hI : ComputableInPolyTime (fun x : CoverageMDMSInstance ↦ x)
        encCoverageMDMSInstance encCoverageMDMSInstance := .id'
    have hTN := encCoverageMDMSInstance_targetNum_polyTime hI
    have hTD := encCoverageMDMSInstance_targetDen_polyTime hI
    have hdD := encCoverageMDMSInstance_dDen_polyTime hI
    have hObj := (hI.prod halg_poly).trans CoverageMDMSInstance.computableInPolyTime_objNum
    have hlhs := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (.const (encOut := encNat) p) hTN) hdD
    have hrhs := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (.const (encOut := encNat) q) hObj) hTD
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_le' hTN (.const (encOut := encNat) 0))
      (ComputableInPolyTime.binary_lt' hlhs hrhs)
  · intro inst hyes
    rw [mem_yes_GapCoverageMDMS] at hyes
    obtain ⟨hval, hge⟩ := hyes
    dsimp only [decider]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos inst.targetNum with h0 | hposN
    · exact Or.inl (Nat.le_zero.2 h0)
    · right
      have hdD_pos : (0 : ℝ) < (inst.dDen : ℝ) := Nat.cast_pos.2 hval.2.1
      have htD_pos : (0 : ℝ) < (inst.targetDen : ℝ) := Nat.cast_pos.2 hval.2.2.1
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
      have htar_pos : 0 < inst.targetReal :=
        div_pos (Nat.cast_pos.2 hposN) htD_pos
      have hobj_ge : (generalHardnessThreshold + δ) * inst.targetReal ≤
          inst.obj hval (inst.toFinset (alg inst)) :=
        (mul_le_mul_of_nonneg_left hge (by linarith [generalHardnessThreshold_pos])).trans
          (halg_approx inst hval)
      rw [inst.obj_toFinset_eq hval] at hobj_ge
      have hstrict : (p : ℝ) * inst.targetReal <
          (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ)) := by
        calc (p : ℝ) * inst.targetReal
            < ((generalHardnessThreshold + δ) * (q : ℝ)) * inst.targetReal :=
              mul_lt_mul_of_pos_right hp_lt htar_pos
          _ = (q : ℝ) * ((generalHardnessThreshold + δ) * inst.targetReal) := by ring
          _ ≤ (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ)) :=
              mul_le_mul_of_nonneg_left hobj_ge hqR.le
      unfold CoverageMDMSInstance.targetReal at hstrict
      have hmul : ((p * inst.targetNum * inst.dDen : ℕ) : ℝ) <
          ((q * inst.objNum (alg inst) * inst.targetDen : ℕ) : ℝ) := by
        have h1 : (p : ℝ) * ((inst.targetNum : ℝ) / (inst.targetDen : ℝ)) *
            ((inst.dDen : ℝ) * (inst.targetDen : ℝ)) <
            (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ)) *
            ((inst.dDen : ℝ) * (inst.targetDen : ℝ)) :=
          mul_lt_mul_of_pos_right hstrict (mul_pos hdD_pos htD_pos)
        push_cast
        have hL : (p : ℝ) * ((inst.targetNum : ℝ) / (inst.targetDen : ℝ)) *
            ((inst.dDen : ℝ) * (inst.targetDen : ℝ)) =
            (p : ℝ) * (inst.targetNum : ℝ) * (inst.dDen : ℝ) := by
          field_simp [htD_pos.ne']
        have hR : (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ)) *
            ((inst.dDen : ℝ) * (inst.targetDen : ℝ)) =
            (q : ℝ) * (inst.objNum (alg inst) : ℝ) * (inst.targetDen : ℝ) := by
          field_simp [hdD_pos.ne']
        linarith
      exact_mod_cast hmul
  · intro inst hno
    rw [mem_no_GapCoverageMDMS] at hno
    obtain ⟨hval, hle, hlt⟩ := hno
    dsimp only [decider]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    have hdD_pos : (0 : ℝ) < (inst.dDen : ℝ) := Nat.cast_pos.2 hval.2.1
    have htD_pos : (0 : ℝ) < (inst.targetDen : ℝ) := Nat.cast_pos.2 hval.2.2.1
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have htne : inst.targetNum ≠ 0 := by
      intro h0
      have : inst.targetReal = 0 := by simp [CoverageMDMSInstance.targetReal, h0]
      simp [this] at hlt
    refine ⟨by omega, ?_⟩
    have htar_nn : 0 ≤ inst.targetReal := div_nonneg (Nat.cast_nonneg _) htD_pos.le
    have hobj_le : inst.obj hval (inst.toFinset (alg inst)) ≤
        (generalHardnessThreshold + δ') * inst.targetReal :=
      (inst.obj_le_opt hval (halg_card inst hval)).trans hle
    rw [inst.obj_toFinset_eq hval] at hobj_le
    have hbound : (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ)) ≤
        (p : ℝ) * inst.targetReal := by
      calc (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ))
          ≤ (q : ℝ) * ((generalHardnessThreshold + δ') * inst.targetReal) :=
            mul_le_mul_of_nonneg_left hobj_le hqR.le
        _ = ((generalHardnessThreshold + δ') * (q : ℝ)) * inst.targetReal := by ring
        _ ≤ (p : ℝ) * inst.targetReal := mul_le_mul_of_nonneg_right hp_ge htar_nn
    unfold CoverageMDMSInstance.targetReal at hbound
    have hmul : ((q * inst.objNum (alg inst) * inst.targetDen : ℕ) : ℝ) ≤
        ((p * inst.targetNum * inst.dDen : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hbound (mul_pos hdD_pos htD_pos).le
      push_cast
      have hL : (p : ℝ) * ((inst.targetNum : ℝ) / (inst.targetDen : ℝ)) *
          ((inst.dDen : ℝ) * (inst.targetDen : ℝ)) =
          (p : ℝ) * (inst.targetNum : ℝ) * (inst.dDen : ℝ) := by
        field_simp [htD_pos.ne']
      have hR : (q : ℝ) * ((inst.objNum (alg inst) : ℝ) / (inst.dDen : ℝ)) *
          ((inst.dDen : ℝ) * (inst.targetDen : ℝ)) =
          (q : ℝ) * (inst.objNum (alg inst) : ℝ) * (inst.targetDen : ℝ) := by
        field_simp [hdD_pos.ne']
      linarith
    exact_mod_cast hmul

/-- **Section 4 headline corollary (`main.tex`, line 577)**: There is no polynomial-time
`0.5584`-approximation algorithm for Max-Min Diversification with Monotone Submodular Utility,
unless `P = NP`. -/
theorem P_eq_NP_of_coverageMDMS_approx_05584
    {alg : CoverageMDMSInstance → List ℕ}
    (halg_poly : ComputableInPolyTime alg encCoverageMDMSInstance (encList encUnary))
    (halg_card : ∀ inst : CoverageMDMSInstance, inst.IsValid →
      (inst.toFinset (alg inst)).card ≤ inst.k)
    (halg_approx : ∀ inst : CoverageMDMSInstance, (h : inst.IsValid) →
      (0.5584 : ℝ) * inst.opt ≤ inst.obj h (inst.toFinset (alg inst)))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have hδ : 0 < (0.5584 : ℝ) - generalHardnessThreshold := by
    linarith [generalHardnessThreshold_lt]
  refine P_eq_NP_of_coverageMDMS_approx hδ halg_poly halg_card (fun inst h ↦ ?_) enc
  have heq : generalHardnessThreshold + ((0.5584 : ℝ) - generalHardnessThreshold) = 0.5584 := by
    ring
  rw [heq]
  exact halg_approx inst h

/-- Joint non-vacuity witness for Theorem 4.1: concrete 3-set `{d, 2d}`-metric coverage MDMS
instances witnessing both YES and NO cases of `GapCoverageMDMS 0.5584`. -/
theorem coverageMDMS_hardness_nonvacuous :
    ∃ instYes instNo : CoverageMDMSInstance,
      instYes.IsValid ∧ instYes.size = 3 ∧ instYes ∈ (GapCoverageMDMS 0.5584).yes ∧
      instNo.IsValid ∧ instNo.size = 3 ∧ instNo ∈ (GapCoverageMDMS 0.5584).no := by
  let yInst : CoverageMDMSInstance := ⟨4, [[0, 1], [2, 3], [0, 2]], [0, 1, 2], 1, 1, 2, 6, 1⟩
  let nInst : CoverageMDMSInstance := ⟨4, [[0, 1], [0, 2], [0, 3]], [0, 1, 2], 1, 1, 2, 10, 1⟩
  have hY_val : yInst.IsValid := by
    refine ⟨by decide, by decide, by decide, rfl, fun i x hx ↦ ?_⟩
    dsimp only [yInst] at hx ⊢
    fin_cases i <;> simp at hx <;> omega
  have hN_val : nInst.IsValid := by
    refine ⟨by decide, by decide, by decide, rfl, fun i x hx ↦ ?_⟩
    dsimp only [nInst] at hx ⊢
    fin_cases i <;> simp at hx <;> omega
  refine ⟨yInst, nInst, hY_val, rfl, mem_yes_GapCoverageMDMS.2 ⟨hY_val, ?_⟩,
    hN_val, rfl, mem_no_GapCoverageMDMS.2 ⟨hN_val, ?_, ?_⟩⟩
  · -- Pick sets 0 = {0, 1} and 1 = {2, 3} (disjoint, distinct groups): cover = 4, div = 2, obj = 6.
    have hcard : (yInst.toFinset [0, 1]).card ≤ yInst.k := by
      calc (yInst.toFinset [0, 1]).card
          ≤ ([0, 1] : List ℕ).toFinset.card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun i hi ↦ List.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
        _ ≤ 2 := List.toFinset_card_le _
    have hge := yInst.obj_le_opt hY_val hcard
    rw [yInst.obj_toFinset_eq hY_val] at hge
    have hnum : yInst.objNum [0, 1] = 6 := by decide
    rw [hnum] at hge
    unfold CoverageMDMSInstance.targetReal
    simpa [yInst] using hge
  · -- In nInst, all sets share element 0, so max distance is 1, max cover is 4, OPT ≤ 5 < 5.584.
    obtain ⟨T, -, hTopt⟩ := nInst.exists_opt_subset hN_val
    rw [← hTopt]
    unfold CoverageMDMSInstance.obj CoverageMDMSInstance.targetReal
    let _ := nInst.toMetricSpace hN_val
    rw [mdmsObj_eq_add, one_mul]
    have hutil : nInst.utility T ≤ 4 := by
      unfold CoverageMDMSInstance.utility
      have : (T.biUnion nInst.setFinset).card ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_univ _
      exact_mod_cast (by simpa using this : (T.biUnion nInst.setFinset).card ≤ 4)
    have hdiam : nInst.diamFactorNat = 1 := by decide
    have hdiv : diversity Finset.univ T ≤ 1 := by
      calc diversity Finset.univ T
          ≤ diameter (Finset.univ : Finset (Fin nInst.size)) :=
            diversity_le_diameter (Finset.subset_univ T)
        _ = (nInst.diamFactorNat : ℝ) * nInst.dReal :=
            (nInst.diamFactorNat_mul_eq_diameter hN_val).symm
        _ = 1 := by rw [hdiam]; norm_num [CoverageMDMSInstance.dReal, nInst]
    have htar : ((nInst.targetNum : ℝ) / (nInst.targetDen : ℝ)) = 10 := by norm_num [nInst]
    rw [htar]
    linarith
  · unfold CoverageMDMSInstance.targetReal
    norm_num [nInst]

end Papers.arxiv_2405_18754
