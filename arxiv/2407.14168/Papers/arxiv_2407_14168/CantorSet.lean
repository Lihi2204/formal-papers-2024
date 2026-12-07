module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168v1,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ClusterPt

/-!
# Generalized Cantor Sets and Their Lebesgue Measure

This module formalizes the recursive construction, interval decomposition, Lebesgue measure
formulas, and topological and cardinality properties of generalized Cantor sets in `[0, 1]`
determined by a ratio sequence `α : ℕ → ℝ` with `α n ∈ Set.Ioo 0 1` (0-indexed, where `α n`
corresponds to the `(n + 1)`-st removal ratio in 1-indexed notation).

## Main declarations

- `Papers.arxiv_2407_14168.cantorLevelLength`: length `L_n = 2⁻ⁿ ∏_{j < n} (1 - α j)` of each
  level-`n` closed subinterval.
- `Papers.arxiv_2407_14168.cantorGapLength`: length `L_n * α n` of each open interval removed at
  stage `n + 1`.
- `Papers.arxiv_2407_14168.cantorBlockLeft`, `Papers.arxiv_2407_14168.cantorClosedBlock`,
  `Papers.arxiv_2407_14168.cantorRemovedInterval`: recursive endpoints, closed blocks, and
  removed middle open intervals `I_{n, k}`.
- `Papers.arxiv_2407_14168.generalizedPreCantorSet`,
  `Papers.arxiv_2407_14168.generalizedCantorSet`, `Papers.arxiv_2407_14168.cantorComplement`:
  level-`n` approximations `C_n`, limiting generalized Cantor set `C`, and open complement `I`.
- `Papers.arxiv_2407_14168.cantorGapLength_eq_sub_prod`,
  `Papers.arxiv_2407_14168.ratio_eq_cantorGapLength_div`: algebraic identities relating gap
  lengths and removal ratios.
- `Papers.arxiv_2407_14168.pairwiseDisjoint_cantorRemovedInterval`,
  `Papers.arxiv_2407_14168.cantorComplement_eq_iUnion_removedInterval`: disjointness and exact
  partition of `[0, 1] \ C`.
- `Papers.arxiv_2407_14168.volume_real_cantorComplement_eq_tsum`,
  `Papers.arxiv_2407_14168.volume_real_generalizedCantorSet_eq_tprod`,
  `Papers.arxiv_2407_14168.volume_real_generalizedCantorSet_eq_one_sub_tsum`,
  `Papers.arxiv_2407_14168.volume_real_generalizedCantorSet_mem_Ico`: Lebesgue measure formulas.
- `Papers.arxiv_2407_14168.isCompact_generalizedCantorSet`,
  `Papers.arxiv_2407_14168.isClosed_generalizedCantorSet`,
  `Papers.arxiv_2407_14168.interior_generalizedCantorSet_eq_empty`,
  `Papers.arxiv_2407_14168.isTotallyDisconnected_generalizedCantorSet`,
  `Papers.arxiv_2407_14168.accPt_generalizedCantorSet`,
  `Papers.arxiv_2407_14168.mk_generalizedCantorSet_eq_continuum`: compactness, nowhere-density,
  total disconnectedness, absence of isolated points, and continuum cardinality.

## Source correspondence

- `main.tex` (`arXiv:2407.14168v1`), Section 1.3
  ("Generalized Cantor sets", lines 246–278):
  - Level-`n` block length, gap length, and recursive intervals: `cantorLevelLength`,
    `cantorGapLength`, `cantorBlockLeft`, `cantorClosedBlock`, `cantorRemovedInterval`,
    `generalizedPreCantorSet`, `generalizedCantorSet`, `cantorComplement`.
  - Gap-length formula (Eq. (2), `main.tex:261`): `cantorGapLength_eq_sub_prod`.
  - Ratio formula (Eq. (3), `main.tex:265`): `ratio_eq_cantorGapLength_div`.
  - Complement decomposition `[0, 1] \ C = ⊔_{n, k} I_{n, k}`:
    `pairwiseDisjoint_cantorRemovedInterval`, `cantorComplement_eq_iUnion_removedInterval`.
  - Measure formula (Eq. (4), `main.tex:273`) and complement measure:
    `volume_real_cantorComplement_eq_tsum`, `volume_real_generalizedCantorSet_eq_tprod`,
    `volume_real_generalizedCantorSet_eq_one_sub_tsum`,
    `volume_real_generalizedCantorSet_mem_Ico`.
  - Topological and cardinality properties: `isCompact_generalizedCantorSet`,
    `isClosed_generalizedCantorSet`, `interior_generalizedCantorSet_eq_empty`,
    `isTotallyDisconnected_generalizedCantorSet`, `accPt_generalizedCantorSet`,
    `mk_generalizedCantorSet_eq_continuum`.
-/

public section

namespace Papers.arxiv_2407_14168

open Filter MeasureTheory Set Topology
open scoped Cardinal ENNReal

section Definitions

/-- Length `(1 / 2)^n * ∏_{j < n} (1 - α j)` of each of the `2^n` closed intervals at stage `n`
of the generalized Cantor set construction. -/
noncomputable def cantorLevelLength (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * ∏ j ∈ Finset.range n, (1 - α j)

/-- Explicit unfolding equation for `cantorLevelLength`. -/
lemma cantorLevelLength_def (α : ℕ → ℝ) (n : ℕ) :
    cantorLevelLength α n = (1 / 2 : ℝ) ^ n * ∏ j ∈ Finset.range n, (1 - α j) := by
  unfold cantorLevelLength; rfl

@[simp]
lemma cantorLevelLength_zero (α : ℕ → ℝ) : cantorLevelLength α 0 = 1 := by
  simp [cantorLevelLength]

lemma cantorLevelLength_succ (α : ℕ → ℝ) (n : ℕ) :
    cantorLevelLength α (n + 1) = cantorLevelLength α n * (1 - α n) / 2 := by
  simp only [cantorLevelLength, pow_succ, Finset.prod_range_succ]
  ring

/-- Length `cantorLevelLength α n * α n` of each of the `2^n` open intervals removed at stage
`n + 1` of the generalized Cantor set construction. -/
noncomputable def cantorGapLength (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  cantorLevelLength α n * α n

/-- Explicit unfolding equation for `cantorGapLength`. -/
lemma cantorGapLength_def (α : ℕ → ℝ) (n : ℕ) :
    cantorGapLength α n = cantorLevelLength α n * α n := by
  unfold cantorGapLength; rfl

/-- Left endpoint of the `k`-th closed subinterval at stage `n` (`0 ≤ k < 2^n`). -/
noncomputable def cantorBlockLeft (α : ℕ → ℝ) : (n k : ℕ) → ℝ
  | 0, _ => 0
  | n + 1, k =>
    if Even k then
      cantorBlockLeft α n (k / 2)
    else
      cantorBlockLeft α n (k / 2) + cantorLevelLength α n * (1 + α n) / 2

@[simp]
lemma cantorBlockLeft_zero (α : ℕ → ℝ) (k : ℕ) : cantorBlockLeft α 0 k = 0 := by
  unfold cantorBlockLeft; rfl

lemma cantorBlockLeft_succ (α : ℕ → ℝ) (n k : ℕ) :
    cantorBlockLeft α (n + 1) k =
      if Even k then cantorBlockLeft α n (k / 2)
      else cantorBlockLeft α n (k / 2) + cantorLevelLength α n * (1 + α n) / 2 := by
  conv_lhs => unfold cantorBlockLeft

@[simp]
lemma cantorBlockLeft_succ_two_mul (α : ℕ → ℝ) (n k : ℕ) :
    cantorBlockLeft α (n + 1) (2 * k) = cantorBlockLeft α n k := by
  simp [cantorBlockLeft_succ]

@[simp]
lemma cantorBlockLeft_succ_two_mul_add_one (α : ℕ → ℝ) (n k : ℕ) :
    cantorBlockLeft α (n + 1) (2 * k + 1) =
      cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2 := by
  simp [cantorBlockLeft_succ, show (2 * k + 1) / 2 = k by omega]

/-- The `k`-th closed interval at stage `n` of the generalized Cantor set construction. -/
noncomputable def cantorClosedBlock (α : ℕ → ℝ) (n k : ℕ) : Set ℝ :=
  Set.Icc (cantorBlockLeft α n k) (cantorBlockLeft α n k + cantorLevelLength α n)

/-- Explicit unfolding equation for `cantorClosedBlock`. -/
lemma cantorClosedBlock_def (α : ℕ → ℝ) (n k : ℕ) :
    cantorClosedBlock α n k =
      Set.Icc (cantorBlockLeft α n k) (cantorBlockLeft α n k + cantorLevelLength α n) := by
  unfold cantorClosedBlock; rfl

/-- The `k`-th open middle `α n`-th interval removed from `cantorClosedBlock α n k` at stage
`n + 1`. -/
noncomputable def cantorRemovedInterval (α : ℕ → ℝ) (n k : ℕ) : Set ℝ :=
  Set.Ioo
    (cantorBlockLeft α n k + cantorLevelLength α n * (1 - α n) / 2)
    (cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2)

/-- Explicit unfolding equation for `cantorRemovedInterval`. -/
lemma cantorRemovedInterval_def (α : ℕ → ℝ) (n k : ℕ) :
    cantorRemovedInterval α n k =
      Set.Ioo
        (cantorBlockLeft α n k + cantorLevelLength α n * (1 - α n) / 2)
        (cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2) := by
  unfold cantorRemovedInterval; rfl

/-- The stage-`n` closed pre-Cantor approximation `⋃_{k < 2^n} cantorClosedBlock α n k`. -/
noncomputable def generalizedPreCantorSet (α : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.range (2 ^ n), cantorClosedBlock α n k

/-- Explicit unfolding equation for `generalizedPreCantorSet`. -/
lemma generalizedPreCantorSet_def (α : ℕ → ℝ) (n : ℕ) :
    generalizedPreCantorSet α n = ⋃ k ∈ Finset.range (2 ^ n), cantorClosedBlock α n k := by
  unfold generalizedPreCantorSet; rfl

/-- The generalized Cantor set `⋂_{n : ℕ} generalizedPreCantorSet α n` associated to `α`. -/
noncomputable def generalizedCantorSet (α : ℕ → ℝ) : Set ℝ :=
  ⋂ n : ℕ, generalizedPreCantorSet α n

/-- Explicit unfolding equation for `generalizedCantorSet`. -/
lemma generalizedCantorSet_def (α : ℕ → ℝ) :
    generalizedCantorSet α = ⋂ n : ℕ, generalizedPreCantorSet α n := by
  unfold generalizedCantorSet; rfl

/-- The open complement `Set.Icc 0 1 \ generalizedCantorSet α` in `[0, 1]`. -/
noncomputable def cantorComplement (α : ℕ → ℝ) : Set ℝ :=
  Set.Icc 0 1 \ generalizedCantorSet α

/-- Explicit unfolding equation for `cantorComplement`. -/
lemma cantorComplement_def (α : ℕ → ℝ) :
    cantorComplement α = Set.Icc 0 1 \ generalizedCantorSet α := by
  unfold cantorComplement; rfl

end Definitions

section AlgebraicIdentities

/-- Expression of the stage-`(n + 1)` gap length as a scaled difference of consecutive partial
products of `(1 - α j)`. -/
theorem cantorGapLength_eq_sub_prod (α : ℕ → ℝ) (n : ℕ) :
    cantorGapLength α n =
      (1 / 2 : ℝ) ^ n *
        ((∏ j ∈ Finset.range n, (1 - α j)) - ∏ j ∈ Finset.range (n + 1), (1 - α j)) := by
  rw [cantorGapLength_def, cantorLevelLength_def, Finset.prod_range_succ]
  ring

private lemma sum_two_pow_mul_cantorGapLength (α : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * cantorGapLength α j =
      1 - ∏ j ∈ Finset.range n, (1 - α j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, cantorGapLength_eq_sub_prod]
    have hpow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (1 - ∏ j ∈ Finset.range n, (1 - α j)) +
          (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n *
            ((∏ j ∈ Finset.range n, (1 - α j)) - ∏ j ∈ Finset.range (n + 1), (1 - α j)))
        = (1 - ∏ j ∈ Finset.range n, (1 - α j)) +
            ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) *
              ((∏ j ∈ Finset.range n, (1 - α j)) - ∏ j ∈ Finset.range (n + 1), (1 - α j)) := by
          ring
      _ = 1 - ∏ j ∈ Finset.range (n + 1), (1 - α j) := by rw [hpow]; ring

/-- Recovery of the `n`-th removal ratio `α n` from the gap lengths `cantorGapLength α j`
(`j ≤ n`). -/
theorem ratio_eq_cantorGapLength_div {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    α n = (2 ^ n * cantorGapLength α n) /
      (1 - ∑ j ∈ Finset.range n, 2 ^ j * cantorGapLength α j) := by
  have hprod_pos : 0 < ∏ j ∈ Finset.range n, (1 - α j) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (hα j).2
  have hdenom : 1 - ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * cantorGapLength α j =
      ∏ j ∈ Finset.range n, (1 - α j) := by
    rw [sum_two_pow_mul_cantorGapLength]
    ring
  have hnum : (2 : ℝ) ^ n * cantorGapLength α n =
      (∏ j ∈ Finset.range n, (1 - α j)) * α n := by
    rw [cantorGapLength_def, cantorLevelLength_def, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hdenom, hnum, mul_div_cancel_left₀ _ hprod_pos.ne']

end AlgebraicIdentities

section IntervalDecomposition

private lemma cantorLevelLength_pos {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    0 < cantorLevelLength α n :=
  mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hα j).2)

private lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul_of_nonneg_right (hf1 a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))).trans
      ((one_mul _).trans_le
        (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))))

private lemma cantorLevelLength_le_inv_two_pow {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    cantorLevelLength α n ≤ (1 / 2 : ℝ) ^ n := by
  rw [cantorLevelLength_def]
  have hprod : ∏ j ∈ Finset.range n, (1 - α j) ≤ 1 :=
    prod_le_one_of_nonneg_le_one (Finset.range n)
      (fun j _ ↦ sub_nonneg.mpr (hα j).2.le) (fun j _ ↦ sub_le_self 1 (hα j).1.le)
  exact mul_le_of_le_one_right (by positivity) hprod

private lemma cantorGapLength_pos {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    0 < cantorGapLength α n :=
  mul_pos (cantorLevelLength_pos hα n) (hα n).1

private lemma cantorRemovedInterval_subset_cantorClosedBlock {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n k : ℕ) :
    cantorRemovedInterval α n k ⊆ cantorClosedBlock α n k := by
  intro x hx
  rw [cantorRemovedInterval_def, Set.mem_Ioo] at hx
  rw [cantorClosedBlock_def, Set.mem_Icc]
  have hL := cantorLevelLength_pos hα n
  have hr0 := (hα n).1
  have hr1 := (hα n).2
  constructor <;> nlinarith

private lemma cantorClosedBlock_succ_left_subset {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n k : ℕ) :
    cantorClosedBlock α (n + 1) (2 * k) ⊆ cantorClosedBlock α n k := by
  intro x hx
  rw [cantorClosedBlock_def, cantorBlockLeft_succ_two_mul, cantorLevelLength_succ,
    Set.mem_Icc] at hx
  rw [cantorClosedBlock_def, Set.mem_Icc]
  have hL := cantorLevelLength_pos hα n
  have hr0 := (hα n).1
  exact ⟨hx.1, by nlinarith [hx.2]⟩

private lemma cantorClosedBlock_succ_right_subset {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n k : ℕ) :
    cantorClosedBlock α (n + 1) (2 * k + 1) ⊆ cantorClosedBlock α n k := by
  intro x hx
  rw [cantorClosedBlock_def, cantorBlockLeft_succ_two_mul_add_one, cantorLevelLength_succ,
    Set.mem_Icc] at hx
  rw [cantorClosedBlock_def, Set.mem_Icc]
  have hL := cantorLevelLength_pos hα n
  have hr0 := (hα n).1
  refine ⟨by nlinarith [hx.1], ?_⟩
  linarith [hx.2, show cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2 +
    cantorLevelLength α n * (1 - α n) / 2 =
    cantorBlockLeft α n k + cantorLevelLength α n by ring]

private lemma cantorClosedBlock_diff_removed_eq {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n k : ℕ) :
    cantorClosedBlock α n k \ cantorRemovedInterval α n k =
      cantorClosedBlock α (n + 1) (2 * k) ∪ cantorClosedBlock α (n + 1) (2 * k + 1) := by
  ext x
  simp only [Set.mem_sdiff, cantorClosedBlock_def, cantorRemovedInterval_def,
    cantorBlockLeft_succ_two_mul, cantorBlockLeft_succ_two_mul_add_one,
    cantorLevelLength_succ, Set.mem_Icc, Set.mem_Ioo, Set.mem_union]
  have hL := cantorLevelLength_pos hα n
  have hr0 := (hα n).1
  have hr1 := (hα n).2
  have hsum : cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2 +
      cantorLevelLength α n * (1 - α n) / 2 =
      cantorBlockLeft α n k + cantorLevelLength α n := by ring
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hnot⟩
    by_cases hle : x ≤ cantorBlockLeft α n k + cantorLevelLength α n * (1 - α n) / 2
    · exact Or.inl ⟨hx1, hle⟩
    · push Not at hle
      refine Or.inr ⟨?_, by linarith⟩
      by_contra hlt
      push Not at hlt
      exact hnot ⟨hle, hlt⟩
  · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · refine ⟨⟨hx1, by nlinarith⟩, fun h ↦ by linarith [h.1]⟩
    · refine ⟨⟨by nlinarith, by linarith⟩, fun h ↦ by linarith [h.2]⟩

private lemma cantorBlockLeft_add_levelLength_lt_of_lt {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) {n j k : ℕ} (hjk : j < k) (hk : k < 2 ^ n) :
    cantorBlockLeft α n j + cantorLevelLength α n < cantorBlockLeft α n k := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    have hj_bound : cantorBlockLeft α (n + 1) j + cantorLevelLength α (n + 1) ≤
        cantorBlockLeft α n (j / 2) + cantorLevelLength α n := by
      rw [cantorBlockLeft_succ, cantorLevelLength_succ]
      split_ifs
      · nlinarith [cantorLevelLength_pos hα n, (hα n).1]
      · linarith [show cantorBlockLeft α n (j / 2) + cantorLevelLength α n * (1 + α n) / 2 +
          cantorLevelLength α n * (1 - α n) / 2 =
          cantorBlockLeft α n (j / 2) + cantorLevelLength α n by ring]
    have hk_bound : cantorBlockLeft α n (k / 2) ≤ cantorBlockLeft α (n + 1) k := by
      rw [cantorBlockLeft_succ]
      split_ifs
      · exact le_rfl
      · nlinarith [cantorLevelLength_pos hα n, (hα n).1]
    rcases Nat.eq_or_lt_of_le (Nat.div_le_div_right (c := 2) hjk.le) with hdiv | hdiv
    · have hj_eq : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
      have hk_eq : k = 2 * (j / 2) + k % 2 := by rw [hdiv]; exact (Nat.div_add_mod k 2).symm
      have hj_mod : j % 2 < 2 := Nat.mod_lt j two_pos
      have hk_mod : k % 2 < 2 := Nat.mod_lt k two_pos
      have hj_even : Even j := Nat.even_iff.mpr (by omega)
      have hk_odd : ¬ Even k := by rw [Nat.even_iff]; omega
      rw [cantorBlockLeft_succ, ite_eq_left hj_even, cantorLevelLength_succ,
        cantorBlockLeft_succ, ite_eq_right hk_odd, hdiv]
      nlinarith [cantorLevelLength_pos hα n, (hα n).1]
    · have hk2 : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
      linarith [ih hdiv hk2]

private lemma disjoint_cantorClosedBlock {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {n j k : ℕ} (hj : j < 2 ^ n) (hk : k < 2 ^ n) (hne : j ≠ k) :
    Disjoint (cantorClosedBlock α n j) (cantorClosedBlock α n k) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  rw [cantorClosedBlock_def, Set.mem_Icc] at hxj hxk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [cantorBlockLeft_add_levelLength_lt_of_lt hα hlt hk]
  · linarith [cantorBlockLeft_add_levelLength_lt_of_lt hα hgt hj]

private lemma generalizedPreCantorSet_zero (α : ℕ → ℝ) :
    generalizedPreCantorSet α 0 = Set.Icc 0 1 := by
  simp [generalizedPreCantorSet, cantorClosedBlock]

private lemma generalizedPreCantorSet_succ_eq_diff {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    generalizedPreCantorSet α (n + 1) =
      generalizedPreCantorSet α n \ ⋃ k ∈ Finset.range (2 ^ n), cantorRemovedInterval α n k := by
  ext x
  simp only [generalizedPreCantorSet_def, Set.mem_iUnion₂, Finset.mem_range, Set.mem_sdiff,
    not_exists]
  constructor
  · rintro ⟨m, hm, hxm⟩
    have hk : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hsub : cantorClosedBlock α (n + 1) m ⊆ cantorClosedBlock α n (m / 2) := by
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · simpa using cantorClosedBlock_succ_left_subset hα n k
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [hdiv]
        exact cantorClosedBlock_succ_right_subset hα n k
    refine ⟨⟨m / 2, hk, hsub hxm⟩, fun j hj hxj_rem ↦ ?_⟩
    by_cases hjk : j = m / 2
    · subst hjk
      have hdiff : x ∈ cantorClosedBlock α n (m / 2) \ cantorRemovedInterval α n (m / 2) := by
        rw [cantorClosedBlock_diff_removed_eq hα n (m / 2), Set.mem_union]
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · simpa using Or.inl hxm
        · have hdiv : (2 * k + 1) / 2 = k := by omega
          rw [hdiv]
          exact Or.inr hxm
      exact hdiff.2 hxj_rem
    · exact Set.disjoint_left.mp (disjoint_cantorClosedBlock hα hj hk hjk)
        (cantorRemovedInterval_subset_cantorClosedBlock hα n j hxj_rem) (hsub hxm)
  · rintro ⟨⟨k, hk, hxk⟩, hnot⟩
    have hdiff : x ∈ cantorClosedBlock α n k \ cantorRemovedInterval α n k :=
      ⟨hxk, fun hx_rem ↦ hnot k hk hx_rem⟩
    rw [cantorClosedBlock_diff_removed_eq hα n k, Set.mem_union] at hdiff
    rcases hdiff with hx0 | hx1
    · exact ⟨2 * k, by rw [pow_succ']; omega, hx0⟩
    · exact ⟨2 * k + 1, by rw [pow_succ']; omega, hx1⟩

private lemma generalizedPreCantorSet_antitone {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Antitone (generalizedPreCantorSet α) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [generalizedPreCantorSet_succ_eq_diff hα n]
  exact Set.sdiff_subset

/-- The removed middle open intervals `cantorRemovedInterval α n k` (`k < 2^n`) are pairwise
disjoint across all stages `n` and indices `k`. -/
theorem pairwiseDisjoint_cantorRemovedInterval {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Set.PairwiseDisjoint {p : ℕ × ℕ | p.2 < 2 ^ p.1}
      (fun p ↦ cantorRemovedInterval α p.1 p.2) := by
  rintro ⟨m, j⟩ (hj : j < 2 ^ m) ⟨n, k⟩ (hk : k < 2 ^ n) hne
  have hdisj_lt : ∀ {m n j k : ℕ}, j < 2 ^ m → k < 2 ^ n → m < n →
      Disjoint (cantorRemovedInterval α m j) (cantorRemovedInterval α n k) := by
    intro m n j k hj' hk' hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hxn_pre : x ∈ generalizedPreCantorSet α n :=
      Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk',
        cantorRemovedInterval_subset_cantorClosedBlock hα n k hxn⟩
    have hxn_succ : x ∈ generalizedPreCantorSet α (m + 1) :=
      generalizedPreCantorSet_antitone hα (Nat.succ_le_of_lt hmn) hxn_pre
    rw [generalizedPreCantorSet_succ_eq_diff hα m] at hxn_succ
    exact hxn_succ.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj', hxm⟩)
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hdisj_lt hj hk hlt
  · have hjk : j ≠ k := fun h ↦ hne (Prod.ext rfl h)
    exact (disjoint_cantorClosedBlock hα hj hk hjk).mono
      (cantorRemovedInterval_subset_cantorClosedBlock hα m j)
      (cantorRemovedInterval_subset_cantorClosedBlock hα m k)
  · exact (hdisj_lt hk hj hgt).symm

private lemma Icc_diff_generalizedPreCantorSet {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    Set.Icc 0 1 \ generalizedPreCantorSet α n =
      ⋃ m ∈ Finset.range n, ⋃ k ∈ Finset.range (2 ^ m), cantorRemovedInterval α m k := by
  induction n with
  | zero => simp [generalizedPreCantorSet_zero]
  | succ n ih =>
    rw [generalizedPreCantorSet_succ_eq_diff hα n, Set.sdiff_sdiff_right, ih,
      Finset.range_add_one]
    have hsub : (⋃ k ∈ Finset.range (2 ^ n), cantorRemovedInterval α n k) ⊆ Set.Icc 0 1 := by
      refine Set.iUnion₂_subset fun k hk ↦ ?_
      exact (cantorRemovedInterval_subset_cantorClosedBlock hα n k).trans
        ((Set.subset_iUnion₂ (s := fun j _ ↦ cantorClosedBlock α n j) k hk).trans
          (generalizedPreCantorSet_zero α ▸
            generalizedPreCantorSet_antitone hα (Nat.zero_le n)))
    rw [Set.inter_eq_right.mpr hsub, Set.union_comm]
    ext y
    simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union, exists_prop]
    constructor
    · rintro (⟨k, hk, hy⟩ | ⟨m, hm, k, hk, hy⟩)
      · exact ⟨n, Or.inl rfl, k, hk, hy⟩
      · exact ⟨m, Or.inr hm, k, hk, hy⟩
    · rintro ⟨m, rfl | hm, k, hk, hy⟩
      · exact Or.inl ⟨k, hk, hy⟩
      · exact Or.inr ⟨m, hm, k, hk, hy⟩

/-- Exact decomposition of `cantorComplement α = [0, 1] \ C` as the countable union of all
removed open middle intervals `cantorRemovedInterval α n k` (`k < 2^n`). -/
theorem cantorComplement_eq_iUnion_removedInterval {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    cantorComplement α =
      ⋃ n : ℕ, ⋃ k ∈ Finset.range (2 ^ n), cantorRemovedInterval α n k := by
  rw [cantorComplement_def, generalizedCantorSet_def, Set.sdiff_iInter]
  simp_rw [Icc_diff_generalizedPreCantorSet hα]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range]
  exact ⟨fun ⟨_, m, hmn, k, hk, hx⟩ ↦ ⟨m, k, hk, hx⟩,
    fun ⟨m, k, hk, hx⟩ ↦ ⟨m + 1, m, Nat.lt_succ_self m, k, hk, hx⟩⟩

/-- The generalized Cantor set is contained in the unit interval `[0, 1]`. -/
theorem generalizedCantorSet_subset_Icc (α : ℕ → ℝ) :
    generalizedCantorSet α ⊆ Set.Icc 0 1 := by
  rw [generalizedCantorSet_def, ← generalizedPreCantorSet_zero α]
  exact Set.iInter_subset _ 0

private lemma isClosed_generalizedPreCantorSet (α : ℕ → ℝ) (n : ℕ) :
    IsClosed (generalizedPreCantorSet α n) :=
  (Finset.range (2 ^ n)).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc

/-- Every generalized Cantor set is a closed subset of `ℝ`. -/
theorem isClosed_generalizedCantorSet (α : ℕ → ℝ) :
    IsClosed (generalizedCantorSet α) :=
  isClosed_iInter (isClosed_generalizedPreCantorSet α)

/-- Every generalized Cantor set is compact. -/
theorem isCompact_generalizedCantorSet (α : ℕ → ℝ) :
    IsCompact (generalizedCantorSet α) :=
  isCompact_Icc.of_isClosed_subset (isClosed_generalizedCantorSet α)
    (generalizedCantorSet_subset_Icc α)

/-- Every generalized Cantor set is Borel measurable. -/
theorem measurableSet_generalizedCantorSet (α : ℕ → ℝ) :
    MeasurableSet (generalizedCantorSet α) :=
  (isClosed_generalizedCantorSet α).measurableSet

/-- The complement `cantorComplement α = [0, 1] \ C` is Borel measurable. -/
theorem measurableSet_cantorComplement (α : ℕ → ℝ) :
    MeasurableSet (cantorComplement α) :=
  measurableSet_Icc.diff (measurableSet_generalizedCantorSet α)

end IntervalDecomposition

section MeasureFormulas

private lemma volume_generalizedPreCantorSet {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    volume (generalizedPreCantorSet α n) = ENNReal.ofReal (∏ j ∈ Finset.range n, (1 - α j)) := by
  rw [generalizedPreCantorSet_def, measure_biUnion_finset
    (fun j hj k hk hne ↦ disjoint_cantorClosedBlock hα (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hk) hne)
    (fun _ _ ↦ measurableSet_Icc)]
  simp only [cantorClosedBlock_def, Real.volume_Icc, add_sub_cancel_left,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), cantorLevelLength_def]
  congr 1
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

private lemma volume_real_generalizedPreCantorSet {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    volume.real (generalizedPreCantorSet α n) = ∏ j ∈ Finset.range n, (1 - α j) := by
  rw [measureReal_def, volume_generalizedPreCantorSet hα n,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα j).2.le)]

private lemma tendsto_prod_range_volume_real {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ ∏ j ∈ Finset.range n, (1 - α j)) atTop
      (𝓝 (volume.real (generalizedCantorSet α))) := by
  have htend := tendsto_measure_iInter_atTop (μ := volume)
    (fun n ↦ (isClosed_generalizedPreCantorSet α n).measurableSet.nullMeasurableSet)
    (generalizedPreCantorSet_antitone hα)
    ⟨0, by rw [generalizedPreCantorSet_zero, Real.volume_Icc]; simp⟩
  have hfin : volume (generalizedCantorSet α) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp)
      (measure_mono (generalizedCantorSet_subset_Icc α))
  have hreal := (ENNReal.tendsto_toReal hfin).comp htend
  simp_rw [Function.comp_def, ← measureReal_def, volume_real_generalizedPreCantorSet hα] at hreal
  exact hreal

private lemma hasProd_of_antitone_prod_range {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf1 : ∀ n, f n ≤ 1) {L : ℝ} (htend : Tendsto (fun n ↦ ∏ j ∈ Finset.range n, f j) atTop (𝓝 L)) :
    HasProd f L := by
  let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range n, f j
  have hP_nonneg : ∀ n, 0 ≤ P n := fun n ↦ Finset.prod_nonneg fun j _ ↦ hf0 j
  have hP_anti : Antitone P := antitone_nat_of_succ_le fun n ↦ by
    simpa [P, Finset.prod_range_succ] using mul_le_of_le_one_right (hP_nonneg n) (hf1 n)
  have hL_le : ∀ n, L ≤ P n := fun n ↦
    le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦ hP_anti hm⟩)
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds L hε))
  rw [eventually_atTop]
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  have h_upper : ∏ j ∈ s, f j ≤ P N := by
    rw [← Finset.prod_sdiff hs]
    exact mul_le_of_le_one_left (hP_nonneg N)
      (prod_le_one_of_nonneg_le_one (s \ Finset.range N) (fun j _ ↦ hf0 j) (fun j _ ↦ hf1 j))
  have h_lower : L ≤ ∏ j ∈ s, f j := by
    let M := s.sup id + 1
    have hsM : s ⊆ Finset.range M := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    refine (hL_le M).trans ?_
    dsimp only [P]
    rw [← Finset.prod_sdiff hsM]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ ↦ hf0 j)
      (prod_le_one_of_nonneg_le_one (Finset.range M \ s) (fun j _ ↦ hf0 j) (fun j _ ↦ hf1 j))
  rw [Real.dist_eq, abs_lt]
  have hPN_lt : P N < L + ε := by
    have hball := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hball
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma volume_real_cantorComplement_eq_one_sub (α : ℕ → ℝ) :
    volume.real (cantorComplement α) = 1 - volume.real (generalizedCantorSet α) := by
  have hsub := generalizedCantorSet_subset_Icc α
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Icc]; simp
  rw [cantorComplement_def, measureReal_def,
    measure_sdiff hsub (measurableSet_generalizedCantorSet α).nullMeasurableSet
      (ne_top_of_le_ne_top hfin (measure_mono hsub)),
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin,
    ← measureReal_def, ← measureReal_def, Real.volume_real_Icc]
  norm_num

/-- Lebesgue measure of the open complement `cantorComplement α = [0, 1] \ C` as the sum of the
removed interval lengths `∑' n, 2^n * cantorGapLength α n`. -/
theorem volume_real_cantorComplement_eq_tsum {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    volume.real (cantorComplement α) = ∑' n : ℕ, 2 ^ n * cantorGapLength α n := by
  have htend_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * cantorGapLength α j)
      atTop (𝓝 (volume.real (cantorComplement α))) := by
    simp_rw [sum_two_pow_mul_cantorGapLength]
    rw [volume_real_cantorComplement_eq_one_sub]
    exact tendsto_const_nhds.sub (tendsto_prod_range_volume_real hα)
  have hsum : HasSum (fun n ↦ (2 : ℝ) ^ n * cantorGapLength α n)
      (volume.real (cantorComplement α)) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (cantorGapLength_pos hα n).le) _).mpr htend_sum
  exact hsum.tsum_eq.symm

/-- Lebesgue measure of the generalized Cantor set as the infinite product `∏' n, (1 - α n)`. -/
theorem volume_real_generalizedCantorSet_eq_tprod {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    volume.real (generalizedCantorSet α) = ∏' n : ℕ, (1 - α n) :=
  (hasProd_of_antitone_prod_range (fun n ↦ sub_nonneg.mpr (hα n).2.le)
    (fun n ↦ sub_le_self 1 (hα n).1.le) (tendsto_prod_range_volume_real hα)).tprod_eq.symm

/-- Lebesgue measure of the generalized Cantor set in terms of the total removed gap length:
`volume.real (generalizedCantorSet α) = 1 - ∑' n, 2^n * cantorGapLength α n`. -/
theorem volume_real_generalizedCantorSet_eq_one_sub_tsum {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    volume.real (generalizedCantorSet α) = 1 - ∑' n : ℕ, 2 ^ n * cantorGapLength α n := by
  rw [← volume_real_cantorComplement_eq_tsum hα, volume_real_cantorComplement_eq_one_sub]
  ring

/-- The Lebesgue measure of any generalized Cantor set lies in `[0, 1)`. -/
theorem volume_real_generalizedCantorSet_mem_Ico {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    volume.real (generalizedCantorSet α) ∈ Set.Ico 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : volume.real (generalizedCantorSet α) ≤
      volume.real (generalizedPreCantorSet α 1) :=
    ENNReal.toReal_mono (by rw [volume_generalizedPreCantorSet hα 1]; exact ENNReal.ofReal_ne_top)
      (measure_mono (Set.iInter_subset _ 1))
  rw [volume_real_generalizedPreCantorSet hα 1, Finset.prod_range_one] at hle
  linarith [(hα 0).1]

end MeasureFormulas

section TopologyAndCardinality

private lemma exists_nat_cantorLevelLength_lt {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, cantorLevelLength α n < r := by
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hr)).exists
  exact ⟨n, (cantorLevelLength_le_inv_two_pow hα n).trans_lt hn⟩

/-- Every generalized Cantor set has empty interior (and hence is nowhere dense in `ℝ`). -/
theorem interior_generalizedCantorSet_eq_empty {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    interior (generalizedCantorSet α) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨n, hn⟩ := exists_nat_cantorLevelLength_lt hα hr
  have hxn : x ∈ generalizedPreCantorSet α n := Set.mem_iInter.mp (interior_subset hx) n
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hxn
  rw [cantorClosedBlock_def, Set.mem_Icc] at hxk
  let m := cantorBlockLeft α n k + cantorLevelLength α n / 2
  have hm_rem : m ∈ cantorRemovedInterval α n k := by
    rw [cantorRemovedInterval_def, Set.mem_Ioo]
    dsimp only [m]
    have hL := cantorLevelLength_pos hα n
    have hr0 := (hα n).1
    constructor <;> nlinarith
  have hm_not : m ∉ generalizedCantorSet α := by
    have hm_comp : m ∈ cantorComplement α := by
      rw [cantorComplement_eq_iUnion_removedInterval hα]
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨k, hk, hm_rem⟩⟩
    exact hm_comp.2
  have hm_ball : m ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [m]
    have hL := cantorLevelLength_pos hα n
    constructor <;> linarith
  exact hm_not (hball hm_ball)

/-- Every generalized Cantor set is totally disconnected. -/
theorem isTotallyDisconnected_generalizedCantorSet {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    IsTotallyDisconnected (generalizedCantorSet α) := by
  intro s hs hconn x hxs y hys
  by_contra hxy
  wlog hlt : x < y generalizing x y
  · exact this hys hxs (Ne.symm hxy) ((lt_or_gt_of_ne hxy).resolve_left hlt)
  obtain ⟨n, hn⟩ := exists_nat_cantorLevelLength_lt hα (sub_pos.mpr hlt)
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp (hs hxs) n)
  obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp (hs hys) n)
  have hj_lt : j < 2 ^ n := Finset.mem_range.mp hj
  have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
  rw [cantorClosedBlock_def, Set.mem_Icc] at hxj hyk
  have hjk : j < k := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hkj
    · linarith
    · linarith [cantorBlockLeft_add_levelLength_lt_of_lt hα hkj hj_lt]
  have hsep := cantorBlockLeft_add_levelLength_lt_of_lt hα (Nat.sub_lt (by omega) zero_lt_one)
    hk_lt
  have hj_le_pred : j ≤ k - 1 := by omega
  have hright_le : cantorBlockLeft α n j + cantorLevelLength α n ≤
      cantorBlockLeft α n (k - 1) + cantorLevelLength α n := by
    rcases eq_or_lt_of_le hj_le_pred with rfl | hlt_pred
    · exact le_rfl
    · exact (cantorBlockLeft_add_levelLength_lt_of_lt hα hlt_pred (by omega)).le.trans
        (le_add_of_nonneg_right (cantorLevelLength_pos hα n).le)
  let g := (cantorBlockLeft α n (k - 1) + cantorLevelLength α n + cantorBlockLeft α n k) / 2
  have hg_not_pre : g ∉ generalizedPreCantorSet α n := by
    rw [generalizedPreCantorSet_def, Set.mem_iUnion₂]
    rintro ⟨i, hi, hgi⟩
    have hi_lt : i < 2 ^ n := Finset.mem_range.mp hi
    rw [cantorClosedBlock_def, Set.mem_Icc] at hgi
    dsimp only [g] at hgi
    rcases le_or_gt i (k - 1) with hik1 | hik1
    · rcases eq_or_lt_of_le hik1 with rfl | hlt_ik1
      · linarith
      · linarith [cantorBlockLeft_add_levelLength_lt_of_lt (n := n) hα hlt_ik1 (by omega)]
    · have hki : k ≤ i := by omega
      rcases eq_or_lt_of_le hki with rfl | hlt_ki
      · linarith
      · linarith [cantorBlockLeft_add_levelLength_lt_of_lt hα hlt_ki hi_lt]
  have hg_not_s : g ∉ s := fun hgs ↦ hg_not_pre (Set.mem_iInter.mp (hs hgs) n)
  have hsub : s ⊆ Set.Iio g ∪ Set.Ioi g := fun z hzs ↦ by
    rcases lt_trichotomy z g with hzg | rfl | hgz
    · exact Or.inl hzg
    · exact absurd hzs hg_not_s
    · exact Or.inr hgz
  have hdisj_empty : s ∩ (Set.Iio g ∩ Set.Ioi g) = ∅ :=
    Set.ext fun z ↦ ⟨fun ⟨_, hz1, hz2⟩ ↦ not_lt.mpr hz2.le hz1, False.elim⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn (Set.Iio g) (Set.Ioi g)
      isOpen_Iio isOpen_Ioi hsub hdisj_empty with hleft | hright
  · have hgy := hleft hys
    simp only [Set.mem_Iio] at hgy
    dsimp only [g] at hgy
    linarith
  · have hgx := hright hxs
    simp only [Set.mem_Ioi] at hgx
    dsimp only [g] at hgx
    linarith

private lemma cantorBlockLeft_shift_pow (α : ℕ → ℝ) (n k d : ℕ) :
    cantorBlockLeft α (n + d) (k * 2 ^ d) = cantorBlockLeft α n k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : k * 2 ^ (d + 1) = 2 * (k * 2 ^ d) := by rw [pow_succ']; ring
    rw [← Nat.add_assoc, heq, cantorBlockLeft_succ_two_mul, ih]

private lemma cantorBlockLeft_mem_generalizedCantorSet {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) {n k : ℕ} (hk : k < 2 ^ n) :
    cantorBlockLeft α n k ∈ generalizedCantorSet α := by
  rw [generalizedCantorSet_def, Set.mem_iInter]
  intro m
  rcases le_total m n with hmn | hnm
  · refine generalizedPreCantorSet_antitone hα hmn ?_
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk,
      ⟨le_rfl, le_add_of_nonneg_right (cantorLevelLength_pos hα n).le⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine Set.mem_iUnion₂.mpr ⟨k * 2 ^ d, Finset.mem_range.mpr ?_, ?_⟩
    · rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
    · rw [cantorClosedBlock_def, cantorBlockLeft_shift_pow, Set.mem_Icc]
      exact ⟨le_rfl, le_add_of_nonneg_right (cantorLevelLength_pos hα (n + d)).le⟩

private lemma cantorBlockLeft_right_shift_pow (α : ℕ → ℝ) (n k d : ℕ) :
    cantorBlockLeft α (n + d) (k * 2 ^ d + (2 ^ d - 1)) + cantorLevelLength α (n + d) =
      cantorBlockLeft α n k + cantorLevelLength α n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have heq : k * 2 ^ (d + 1) + (2 ^ (d + 1) - 1) =
        2 * (k * 2 ^ d + (2 ^ d - 1)) + 1 := by
      calc
        k * 2 ^ (d + 1) + (2 ^ (d + 1) - 1) = 2 * (k * 2 ^ d) + (2 * 2 ^ d - 1) := by
          rw [pow_succ']
          ring
        _ = 2 * (k * 2 ^ d + (2 ^ d - 1)) + 1 := by omega
    rw [← Nat.add_assoc, heq, cantorBlockLeft_succ_two_mul_add_one, cantorLevelLength_succ]
    calc
      cantorBlockLeft α (n + d) (k * 2 ^ d + (2 ^ d - 1)) +
          cantorLevelLength α (n + d) * (1 + α (n + d)) / 2 +
          cantorLevelLength α (n + d) * (1 - α (n + d)) / 2
        = cantorBlockLeft α (n + d) (k * 2 ^ d + (2 ^ d - 1)) +
            cantorLevelLength α (n + d) := by ring
      _ = cantorBlockLeft α n k + cantorLevelLength α n := ih

private lemma cantorBlockLeft_add_levelLength_mem_generalizedCantorSet {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) {n k : ℕ} (hk : k < 2 ^ n) :
    cantorBlockLeft α n k + cantorLevelLength α n ∈ generalizedCantorSet α := by
  rw [generalizedCantorSet_def, Set.mem_iInter]
  intro m
  rcases le_total m n with hmn | hnm
  · refine generalizedPreCantorSet_antitone hα hmn ?_
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk,
      ⟨le_add_of_nonneg_right (cantorLevelLength_pos hα n).le, le_rfl⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine Set.mem_iUnion₂.mpr ⟨k * 2 ^ d + (2 ^ d - 1), Finset.mem_range.mpr ?_, ?_⟩
    · rw [pow_add]
      have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hmul : k * 2 ^ d + 2 ^ d ≤ 2 ^ n * 2 ^ d := by
        simpa [add_mul] using Nat.mul_le_mul_right (2 ^ d) (hk : k + 1 ≤ 2 ^ n)
      omega
    · rw [cantorClosedBlock_def, ← cantorBlockLeft_right_shift_pow α n k d, Set.mem_Icc]
      exact ⟨le_add_of_nonneg_right (cantorLevelLength_pos hα (n + d)).le, le_rfl⟩

/-- Every generalized Cantor set is perfect (has no isolated points): every point of
`generalizedCantorSet α` is an accumulation point of `generalizedCantorSet α`. -/
theorem accPt_generalizedCantorSet {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {x : ℝ} (hx : x ∈ generalizedCantorSet α) :
    AccPt x (𝓟 (generalizedCantorSet α)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  obtain ⟨n, hn⟩ := exists_nat_cantorLevelLength_lt hα hr
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx n)
  have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
  rw [cantorClosedBlock_def, Set.mem_Icc] at hxk
  by_cases hxeq : x = cantorBlockLeft α n k
  · refine ⟨cantorBlockLeft α n k + cantorLevelLength α n,
      ⟨hball ?_, cantorBlockLeft_add_levelLength_mem_generalizedCantorSet hα hk_lt⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, hxeq, add_sub_cancel_left,
        abs_of_pos (cantorLevelLength_pos hα n)]
      exact hn
    · linarith [cantorLevelLength_pos hα n]
  · refine ⟨cantorBlockLeft α n k,
      ⟨hball ?_, cantorBlockLeft_mem_generalizedCantorSet hα hk_lt⟩, Ne.symm hxeq⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

private def prefixIndex (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * prefixIndex ω n + if ω n then 1 else 0

private lemma prefixIndex_lt (ω : ℕ → Bool) (n : ℕ) : prefixIndex ω n < 2 ^ n := by
  induction n with
  | zero => simp [prefixIndex]
  | succ n ih =>
    simp only [prefixIndex, pow_succ']
    cases ω n <;> simp <;> omega

private noncomputable def cantorCodeMap (α : ℕ → ℝ) (ω : ℕ → Bool) : ℝ :=
  ⨆ n : ℕ, cantorBlockLeft α n (prefixIndex ω n)

private lemma cantorCodeMap_mem_cantorClosedBlock {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    (ω : ℕ → Bool) (n : ℕ) :
    cantorCodeMap α ω ∈ cantorClosedBlock α n (prefixIndex ω n) := by
  let a : ℕ → ℝ := fun m ↦ cantorBlockLeft α m (prefixIndex ω m)
  let b : ℕ → ℝ := fun m ↦ a m + cantorLevelLength α m
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun m ↦ by
    simp only [a, prefixIndex]
    cases ω m
    · simp
    · simp only [↓reduceIte, cantorBlockLeft_succ_two_mul_add_one]
      nlinarith [cantorLevelLength_pos hα m, (hα m).1]
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun m ↦ by
    simp only [b, a, prefixIndex, cantorLevelLength_succ]
    cases ω m
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, cantorBlockLeft_succ_two_mul]
      nlinarith [cantorLevelLength_pos hα m, (hα m).1]
    · simp only [↓reduceIte, cantorBlockLeft_succ_two_mul_add_one]
      linarith [show cantorBlockLeft α m (prefixIndex ω m) +
        cantorLevelLength α m * (1 + α m) / 2 +
        cantorLevelLength α m * (1 - α m) / 2 =
        cantorBlockLeft α m (prefixIndex ω m) + cantorLevelLength α m by ring]
  have hab : ∀ m, a m ≤ b m := fun m ↦ le_add_of_nonneg_right (cantorLevelLength_pos hα m).le
  have hbdd : BddAbove (Set.range a) := ⟨b 0, by
    rintro _ ⟨m, rfl⟩
    exact (hab m).trans (hb_anti (Nat.zero_le m))⟩
  rw [cantorClosedBlock_def, Set.mem_Icc]
  refine ⟨le_ciSup hbdd n, ciSup_le fun m ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (ha_mono hmn).trans (hab n)
  · exact (hab m).trans (hb_anti hnm)

private lemma cantorCodeMap_mem_generalizedCantorSet {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    (ω : ℕ → Bool) :
    cantorCodeMap α ω ∈ generalizedCantorSet α := by
  rw [generalizedCantorSet_def, Set.mem_iInter]
  intro n
  exact Set.mem_iUnion₂.mpr ⟨prefixIndex ω n, Finset.mem_range.mpr (prefixIndex_lt ω n),
    cantorCodeMap_mem_cantorClosedBlock hα ω n⟩

private lemma cantorCodeMap_injective {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Function.Injective (cantorCodeMap α) := by
  classical
  intro ω₁ ω₂ h_eq
  by_contra hne
  have hex : ∃ n, ω₁ n ≠ ω₂ n := Function.ne_iff.mp hne
  let n := Nat.find hex
  have hmin : ∀ m < n, ω₁ m = ω₂ m := fun m hm ↦ not_not.mp (Nat.find_min hex hm)
  have hspec : ω₁ n ≠ ω₂ n := Nat.find_spec hex
  have hpref_le : ∀ k ≤ n, prefixIndex ω₁ k = prefixIndex ω₂ k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [prefixIndex]
      rw [ih (Nat.le_of_succ_le hm), hmin m hm]
  have hpref := hpref_le n le_rfl
  have hne_succ : prefixIndex ω₁ (n + 1) ≠ prefixIndex ω₂ (n + 1) := by
    simp only [prefixIndex, hpref]
    cases h₁ : ω₁ n <;> cases h₂ : ω₂ n
    · exact absurd (h₁.trans h₂.symm) hspec
    · simp
    · simp
    · exact absurd (h₁.trans h₂.symm) hspec
  have hmem₁ := cantorCodeMap_mem_cantorClosedBlock hα ω₁ (n + 1)
  have hmem₂ := cantorCodeMap_mem_cantorClosedBlock hα ω₂ (n + 1)
  rw [h_eq] at hmem₁
  exact Set.disjoint_left.mp
    (disjoint_cantorClosedBlock hα (prefixIndex_lt ω₁ (n + 1)) (prefixIndex_lt ω₂ (n + 1)) hne_succ)
    hmem₁ hmem₂

/-- Every generalized Cantor set has the cardinality of the continuum `𝔠`. -/
theorem mk_generalizedCantorSet_eq_continuum {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Cardinal.mk (generalizedCantorSet α) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk (generalizedCantorSet α) ≤ Cardinal.mk ℝ := Cardinal.mk_set_le _
      _ = Cardinal.continuum := Cardinal.mk_real
  · let f : (ℕ → Bool) → generalizedCantorSet α :=
      fun ω ↦ ⟨cantorCodeMap α ω, cantorCodeMap_mem_generalizedCantorSet hα ω⟩
    have hf : Function.Injective f := fun ω₁ ω₂ h ↦
      cantorCodeMap_injective hα (congrArg Subtype.val h)
    calc
      Cardinal.continuum = (2 : Cardinal) ^ ℵ₀ := Cardinal.two_power_aleph0.symm
      _ = Cardinal.mk (ℕ → Bool) := by simp
      _ ≤ Cardinal.mk (generalizedCantorSet α) := Cardinal.mk_le_of_injective hf

end TopologyAndCardinality

end Papers.arxiv_2407_14168
