module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.ExtensionTheorem4
public import Papers.arxiv_2404_00078.GeneralTermination

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 Modified L-Surface: Case-1 Disproof of `(4.1)`, Sharp Repair, and Per-Square Areas

This module formalizes the modified 3-square L-surface (`paper-ids-bcy.tex:1581–1816`) of
`arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang) on
`Dynamics.lShapeRegion` (`{(0, 0), (1, 0), (0, 1)}`) with vertical one-sided barrier `B = [0, b)`
on the right vertical edge of `(0, 0)` jumping back to `(0, 0)`:

1. **Case-1 Disproofs & Non-Vacuity for Literal Equation `(4.1)` (`paper-ids-bcy.tex:1637`)**:
   - `modLSystem_eq41_nonvacuous`: exhibits `α = 1 / √2 ∈ (2/3, 3/4)` (`Irrational α`) and
     `b = 1 / 20 ∈ (0, 2 * α - 1)` satisfying all standing and literal `(4.1)` hypotheses.
   - `modLSystem_eq41_disproof_eq42`: whenever `2/3 < α < 3/4` and `0 < b < 3 * α - 2` (so literal
     `(4.1)` holds), the fifth transition equation `T_α(L_{2,3}) = L_{1,1}` of `(4.2)` is false.
   - `modLSystem_eq41_disproof_areas`: at `α = 1 / √2` and `b = 1 / 20`, `phaseMeasure` of
     `recurrentSet α` is `1` (`≠ 2`) and `phaseMeasure` of `transientSet α` is `2` (`≠ 1`),
     refuting the literal `(4.1)` area assertions `|R| = 2` and `|W| = 1`.
2. **Sharp Repaired Theorems (`3 * α - 2 ≤ b < 2 * α - 1`, `2/3 < α < 3/4`, `Irrational α`)**:
   - `modLSystem_eq42_and_eq43`: all 8 subsegment transition equations `(4.2)` and all 4 segment
     equations `(4.3)` on `L_1, L_2, L_3, L_4` and `L_{1,1}, ..., L_{4,2}` (`(4.4)`).
   - `modLSystem_repaired_areas`: `phaseMeasure (recurrentSet α) = 2`,
     `phaseMeasure (transientSet α) = 1`, and a.e. identification of `recurrentSet α` with the
     2-sheet polygonal lift of `modLVEdge α`.
   - `modLSystem_remark_square_areas`: exact per-square recurrent areas `2 - 2 * α` in `(1, 0)`,
     `2 - α⁻¹` in `(0, 1)`, and `2 * α + α⁻¹ - 2` in `(0, 0)` (`paper-ids-bcy.tex:1806–1816`).

The 10-interval exchange ergodicity (`modLSystem_iet_ergodic`) and the `b = 4 / 5` strict-inclusion
example (`modLSystem_four_fifths_strict_inclusion`, Figures 23–25) are formalized in
`Papers.arxiv_2404_00078.ModifiedLSurfaceIET`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Carrier, Atomic Squares, and Left-Edge Segments `(4.4)` -/

section CarrierAndSegments

/-- Bottom-left atomic square `(0, 0)` of `Dynamics.lShapeRegion`. -/
@[expose]
def modLSq0 : Dynamics.lShapeRegion.squares := ⟨(0, 0), by decide⟩

/-- Bottom-right atomic square `(1, 0)` of `Dynamics.lShapeRegion`. -/
@[expose]
def modLSq1 : Dynamics.lShapeRegion.squares := ⟨(1, 0), by decide⟩

/-- Top-left atomic square `(0, 1)` of `Dynamics.lShapeRegion`. -/
@[expose]
def modLSq2 : Dynamics.lShapeRegion.squares := ⟨(0, 1), by decide⟩

lemma modL_cases (c : Dynamics.lShapeRegion.squares) :
    c = modLSq0 ∨ c = modLSq1 ∨ c = modLSq2 := by
  rcases c with ⟨v, hv⟩
  have hv' := hv
  rw [Dynamics.lShapeRegion_squares] at hv'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

lemma modL_σa_0 : Dynamics.lShapeRegion.toOrigami.σa modLSq0 = modLSq1 := by decide
lemma modL_σa_1 : Dynamics.lShapeRegion.toOrigami.σa modLSq1 = modLSq0 := by decide
lemma modL_σa_2 : Dynamics.lShapeRegion.toOrigami.σa modLSq2 = modLSq2 := by decide
lemma modL_σb_0 : Dynamics.lShapeRegion.toOrigami.σb modLSq0 = modLSq2 := by decide
lemma modL_σb_1 : Dynamics.lShapeRegion.toOrigami.σb modLSq1 = modLSq1 := by decide
lemma modL_σb_2 : Dynamics.lShapeRegion.toOrigami.σb modLSq2 = modLSq0 := by decide

lemma modL_distinct_vert : modLSq0 ≠ Dynamics.lShapeRegion.toOrigami.σa modLSq0 := by
  rw [modL_σa_0]; decide

/-- Modified L-surface dissipative system (`paper-ids-bcy.tex:1581–1596`): `Dynamics.lShapeRegion`
with vertical barrier `B = [0, b)` on the right vertical edge of `(0, 0)` (shared with `(1, 0)`)
jumping back to the left vertical edge of `(0, 0)`. -/
abbrev modLSystem (b : ℝ) (_hb0 : 0 < b) (hb1 : b < 1) :
    DissipativeSystem Dynamics.lShapeRegion.squares where
  origami := Dynamics.lShapeRegion.toOrigami
  connected := Dynamics.isConnected_lShapeRegion.isConnected_toOrigami
  barrierSquare := modLSq0
  jumpTargetSquare := modLSq0
  sameHorizStreet := Dynamics.Origami.mem_horizStreet_self _ _
  distinctVertEdge := modL_distinct_vert
  barrierSet := Ico 0 b
  barrierFiniteUnion :=
    IsFiniteIntervalUnion.single ordConnected_Ico fun _ hy ↦ ⟨hy.1, hy.2.trans hb1⟩

lemma modLSystem_openBarrierSet_nonempty {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (modLSystem b hb0 hb1).openBarrierSet.Nonempty := by
  refine ⟨b / 2, ?_⟩
  rw [(modLSystem b hb0 hb1).openBarrierSet_def]
  change b / 2 ∈ interior (Ico 0 b)
  rw [interior_Ico]
  exact ⟨by linarith, by linarith⟩

/-- Left-edge segment `L_1 = {(0, 0)} × [0, α)` (`paper-ids-bcy.tex:1666`). -/
@[expose]
def modLSeg1 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq0} ×ˢ Ico 0 α

/-- Left-edge segment `L_2 = {(0, 1)} × [0, 2α - 1)` (`paper-ids-bcy.tex:1668`). -/
@[expose]
def modLSeg2 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq2} ×ˢ Ico 0 (2 * α - 1)

/-- Left-edge segment `L_3 = {(0, 1)} × [α, 1)` (`paper-ids-bcy.tex:1671`). -/
@[expose]
def modLSeg3 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq2} ×ˢ Ico α 1

/-- Left-edge segment `L_4 = {(1, 0)} × [2α - 1, 1)` (`paper-ids-bcy.tex:1673`). -/
@[expose]
def modLSeg4 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq1} ×ˢ Ico (2 * α - 1) 1

/-- Subsegment `L_{1, 1} = {(0, 0)} × [0, 3α - 2)` (`paper-ids-bcy.tex:1680, 1762`). -/
@[expose]
def modLSeg11 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq0} ×ˢ Ico 0 (3 * α - 2)

/-- Subsegment `L_{1, 2} = {(0, 0)} × [3α - 2, 1 - α)` (`paper-ids-bcy.tex:1680, 1762`). -/
@[expose]
def modLSeg12 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) :=
  {modLSq0} ×ˢ Ico (3 * α - 2) (1 - α)

/-- Subsegment `L_{1, 3} = {(0, 0)} × [1 - α, 2α - 1)` (`paper-ids-bcy.tex:1681, 1762`). -/
@[expose]
def modLSeg13 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) :=
  {modLSq0} ×ˢ Ico (1 - α) (2 * α - 1)

/-- Subsegment `L_{1, 4} = {(0, 0)} × [2α - 1, α)` (`paper-ids-bcy.tex:1681, 1762`). -/
@[expose]
def modLSeg14 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq0} ×ˢ Ico (2 * α - 1) α

/-- Subsegment `L_{2, 1} = {(0, 1)} × [0, 3α - 2)` (`paper-ids-bcy.tex:1685, 1762`). -/
@[expose]
def modLSeg21 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq2} ×ˢ Ico 0 (3 * α - 2)

/-- Subsegment `L_{2, 2} = {(0, 1)} × [3α - 2, 1 - α)` (`paper-ids-bcy.tex:1685, 1762`). -/
@[expose]
def modLSeg22 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) :=
  {modLSq2} ×ˢ Ico (3 * α - 2) (1 - α)

/-- Subsegment `L_{2, 3} = {(0, 1)} × [1 - α, 2α - 1)` (`paper-ids-bcy.tex:1686, 1762`). -/
@[expose]
def modLSeg23 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) :=
  {modLSq2} ×ˢ Ico (1 - α) (2 * α - 1)

/-- Subsegment `L_{4, 1} = {(1, 0)} × [2α - 1, α)` (`paper-ids-bcy.tex:1688, 1762`). -/
@[expose]
def modLSeg41 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq1} ×ˢ Ico (2 * α - 1) α

/-- Subsegment `L_{4, 2} = {(1, 0)} × [α, 1)` (`paper-ids-bcy.tex:1688, 1762`). -/
@[expose]
def modLSeg42 (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq1} ×ˢ Ico α 1

/-- Combined 2-sheet left-edge cross-section `L_1 ∪ L_2 ∪ L_3 ∪ L_4` (`paper-ids-bcy.tex:1762`). -/
@[expose]
def modLVEdge (α : ℝ) : Set (Dynamics.lShapeRegion.squares × ℝ) :=
  modLSeg1 α ∪ modLSeg2 α ∪ modLSeg3 α ∪ modLSeg4 α

lemma mem_modLVEdge_iff {α : ℝ} {c : Dynamics.lShapeRegion.squares} {y : ℝ} :
    (c, y) ∈ modLVEdge α ↔
      (c = modLSq0 ∧ y ∈ Ico 0 α) ∨
      (c = modLSq2 ∧ y ∈ Ico 0 (2 * α - 1)) ∨
      (c = modLSq2 ∧ y ∈ Ico α 1) ∨
      (c = modLSq1 ∧ y ∈ Ico (2 * α - 1) 1) := by
  simp only [modLVEdge, modLSeg1, modLSeg2, modLSeg3, modLSeg4, mem_union, mem_prod,
    mem_singleton_iff, or_assoc]

lemma modLSeg1_eq_union {α : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4) :
    modLSeg1 α = modLSeg11 α ∪ modLSeg12 α ∪ modLSeg13 α ∪ modLSeg14 α := by
  simp only [modLSeg1, modLSeg11, modLSeg12, modLSeg13, modLSeg14, ← prod_union]
  rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith),
    Ico_union_Ico_eq_Ico (by linarith) (by linarith),
    Ico_union_Ico_eq_Ico (by linarith) (by linarith)]

lemma modLSeg2_eq_union {α : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4) :
    modLSeg2 α = modLSeg21 α ∪ modLSeg22 α ∪ modLSeg23 α := by
  simp only [modLSeg2, modLSeg21, modLSeg22, modLSeg23, ← prod_union]
  rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith),
    Ico_union_Ico_eq_Ico (by linarith) (by linarith)]

lemma modLSeg4_eq_union {α : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4) :
    modLSeg4 α = modLSeg41 α ∪ modLSeg42 α := by
  simp only [modLSeg4, modLSeg41, modLSeg42, ← prod_union]
  rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]

end CarrierAndSegments

/-! ### Case-1 Disproofs and Non-Vacuity under Literal Equation `(4.1)` -/

section Case1Disproofs

lemma inv_sqrt_two_enclosure :
    707106 / 1000000 < (1 : ℝ) / Real.sqrt 2 ∧ (1 : ℝ) / Real.sqrt 2 < 707107 / 1000000 ∧
      Irrational ((1 : ℝ) / Real.sqrt 2) := by
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlo : 707106 / 1000000 < (1 : ℝ) / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hsq_pos, one_mul]
    have hlt : Real.sqrt 2 < 1000000 / 707106 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hhi : (1 : ℝ) / Real.sqrt 2 < 707107 / 1000000 := by
    rw [div_lt_div_iff₀ hsq_pos (by norm_num), one_mul]
    have hgt : (1000000 : ℝ) / 707107 < Real.sqrt 2 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨hlo, hhi, by simpa [one_div] using irrational_sqrt_two.inv⟩

/-- Non-vacuity of the literal parameter regime `(4.1)` (`paper-ids-bcy.tex:1637`,
`2/3 < α < 3/4` irrational and `0 < b < 2 * α - 1`): witnessed by the paper's benchmark slope
`α = 1 / √2` (`paper-ids-bcy.tex:1811`) and `b = 1 / 20`. -/
theorem modLSystem_eq41_nonvacuous :
    ∃ (α b : ℝ) (hb0 : 0 < b) (hb1 : b < 1),
      2 / 3 < α ∧ α < 3 / 4 ∧ Irrational α ∧ 0 < b ∧ b < 2 * α - 1 ∧
      (modLSystem b hb0 hb1).openBarrierSet.Nonempty := by
  obtain ⟨hlo, hhi, hirr⟩ := inv_sqrt_two_enclosure
  refine ⟨1 / Real.sqrt 2, 1 / 20, by norm_num, by norm_num, by linarith, by linarith, hirr,
    by norm_num, by linarith, modLSystem_openBarrierSet_nonempty (by norm_num) (by norm_num)⟩

/-- **Case-1 Disproof of Equation `(4.2)` under Literal `(4.1)` (`paper-ids-bcy.tex:1637, 1722`)**:
for every slope `2 / 3 < α < 3 / 4` and every barrier height `0 < b < 3 * α - 2` (all of which
satisfy the printed bound `0 < b < 2 * α - 1` of `(4.1)` since `3 * α - 2 < 2 * α - 1`), the fifth
subsegment equation `T_α(L_{2, 3}) = L_{1, 1}` of `(4.2)` is false because points near the top of
`L_{2, 3}` cross the right vertical edge of `(0, 0)` at height `∈ [b, 3 * α - 2)` above the barrier
`B = [0, b)` and pass unblocked into `(1, 0)` instead of jumping to `L_{1, 1}` on `(0, 0)`. -/
theorem modLSystem_eq41_disproof_eq42 {α b : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4)
    (hb0 : 0 < b) (hb_lt : b < 3 * α - 2) :
    let hb1 : b < 1 := by linarith
    0 < 3 * α - 2 ∧ 0 < b ∧ b < 2 * α - 1 ∧
      ((modLSystem b hb0 hb1).dissipativeEdgeMap α) '' modLSeg23 α ≠ modLSeg11 α := by
  have hb1 : b < 1 := by linarith
  have h3a_pos : 0 < 3 * α - 2 := by
    have hmul := mul_lt_mul_of_pos_left hα_gt three_pos
    norm_num at hmul
    exact sub_pos.mpr hmul
  refine ⟨h3a_pos, hb0, by linarith, fun heq ↦ ?_⟩
  let z : ℝ := (b + (3 * α - 2)) / 2
  let y : ℝ := (1 - α) + z
  have hy_mem : (modLSq2, y) ∈ modLSeg23 α :=
    ⟨rfl, by dsimp [y, z]; linarith, by dsimp [y, z]; linarith⟩
  have hz_sum : y + α = 1 + z := by dsimp [y]; ring
  have hfl : ⌊y + α⌋ = 1 := by
    rw [hz_sum]
    exact Int.floor_eq_iff.mpr ⟨by dsimp [z]; norm_num; linarith, by dsimp [z]; norm_num; linarith⟩
  have hfr : Int.fract (y + α) = z := by
    rw [Int.fract, hfl, hz_sum]; push_cast; ring
  have hz_not_bar : z ∉ (modLSystem b hb0 hb1).barrierSet := by
    change z ∉ Ico 0 b
    intro hzB
    dsimp [z] at hzB
    linarith [hzB.2]
  have himg_eq : (modLSystem b hb0 hb1).dissipativeEdgeMap α (modLSq2, y) = (modLSq1, z) := by
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl,
      show (1 : ℤ).toNat = 1 from rfl, pow_one, hfr]
    have hσb : (modLSystem b hb0 hb1).origami.σb modLSq2 = modLSq0 := modL_σb_2
    rw [hσb, DissipativeSystem.edgeTarget_def, ite_eq_right fun h ↦ hz_not_bar h.2]
    exact Prod.ext modL_σa_0 rfl
  have hmem11 : (modLSq1, z) ∈ modLSeg11 α := by
    rw [← heq]
    exact ⟨(modLSq2, y), hy_mem, himg_eq⟩
  have hsq : modLSq1 = modLSq0 := hmem11.1
  exact absurd hsq (by decide)

lemma modL_iter_step {α : ℝ} (hlo_a : 707106 / 1000000 < α)
    (hhi_a : α < 707107 / 1000000) {q₀ : Dynamics.lShapeRegion.squares × ℝ}
    {n : ℕ} {c : Dynamics.lShapeRegion.squares} (c' : Dynamics.lShapeRegion.squares)
    {lo hi lo' hi' : ℝ}
    (hn : ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[n] q₀).1 = c ∧
      ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[n] q₀).2 ∈ Ioo lo hi)
    (k : ℕ) (hfl_lo : (k : ℝ) ≤ lo + 707106 / 1000000)
    (hfl_hi : hi + 707107 / 1000000 < (k : ℝ) + 1)
    (hlo' : lo + 707106 / 1000000 - (k : ℝ) = lo')
    (hhi' : hi + 707107 / 1000000 - (k : ℝ) = hi')
    (hc' : Dynamics.lShapeRegion.toOrigami.σa
      ((Dynamics.lShapeRegion.toOrigami.σb ^ k) c) = c') :
    ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[n + 1] q₀).1 = c' ∧
      ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[n + 1] q₀).2 ∈ Ioo lo' hi' := by
  rw [Function.iterate_succ_apply', origamiEdgeMap_def]
  set y := ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[n] q₀).2
  have hfl : ⌊y + α⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith [hn.2.1], by push_cast; linarith [hn.2.2]⟩
  have hfr : Int.fract (y + α) = y + α - (k : ℝ) := by
    rw [Int.fract, hfl]; push_cast; ring
  rw [hn.1, hfl, Int.toNat_natCast, hc', hfr]
  exact ⟨rfl, ⟨by linarith [hn.2.1], by linarith [hn.2.2]⟩⟩

lemma modL_not_AB_of_sq2 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {q : Dynamics.lShapeRegion.squares × ℝ} {lo hi : ℝ}
    (h : q.1 = modLSq2 ∧ q.2 ∈ Ioo lo hi) :
    q ∉ edgeSetAB (modLSystem b hb0 hb1) := by
  intro hm
  rcases (mem_edgeSetAB_iff.mp hm).1 with hA | hB
  · rw [h.1] at hA; change modLSq2 = modLSq0 at hA; exact absurd hA (by decide)
  · rw [h.1] at hB
    have hB' : modLSq2 = modLSq1 := hB.trans modL_σa_0
    exact absurd hB' (by decide)

lemma modL_not_AB_of_ge {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {c : Dynamics.lShapeRegion.squares} {q : Dynamics.lShapeRegion.squares × ℝ} {lo hi : ℝ}
    (h : q.1 = c ∧ q.2 ∈ Ioo lo hi) (hge : b ≤ lo) :
    q ∉ edgeSetAB (modLSystem b hb0 hb1) := by
  intro hm
  have hyB : q.2 ∈ Ico 0 b := (mem_edgeSetAB_iff.mp hm).2
  linarith [h.2.1, hyB.2]

/-- **Case-1 Disproof of Area Claims under Literal `(4.1)` (`paper-ids-bcy.tex:1637, 1656, 1799`)**:
at the paper's slope `α = 1 / √2 ∈ (2/3, 3/4)` (`Irrational α`) and barrier height
`b = 1 / 20 ∈ (0, 2 * α - 1)` (satisfying all standing and literal `(4.1)` hypotheses), the
modified L-surface has `phaseMeasure (recurrentSet α) = 1 ≠ 2` and
`phaseMeasure (transientSet α) = 2 ≠ 1`. -/
theorem modLSystem_eq41_disproof_areas :
    let α : ℝ := 1 / Real.sqrt 2
    let hb0 : (0 : ℝ) < 1 / 20 := by norm_num
    let hb1 : (1 : ℝ) / 20 < 1 := by norm_num
    let P := modLSystem (1 / 20) hb0 hb1
    2 / 3 < α ∧ α < 3 / 4 ∧ Irrational α ∧ (0 : ℝ) < 1 / 20 ∧ (1 : ℝ) / 20 < 2 * α - 1 ∧
      P.phaseMeasure (P.recurrentSet α) = 1 ∧ P.phaseMeasure (P.recurrentSet α) ≠ 2 ∧
      P.phaseMeasure (P.transientSet α) = 2 ∧ P.phaseMeasure (P.transientSet α) ≠ 1 := by
  dsimp only
  obtain ⟨hlo_a, hhi_a, hα_irr⟩ := inv_sqrt_two_enclosure
  set α : ℝ := 1 / Real.sqrt 2
  have hb0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hb1 : (1 : ℝ) / 20 < 1 := by norm_num
  have hα0 : 0 < α := by linarith
  have hne := modLSystem_openBarrierSet_nonempty hb0 hb1
  have hret_ge24 : ∀ y ∈ Ioo ((5 : ℝ) / 1000) (49 / 1000),
      24 ≤ firstReturnTime
        (origamiEdgeMap (modLSystem (1 / 20) hb0 hb1).origami α)
        (edgeSetAB (modLSystem (1 / 20) hb0 hb1)) (modLSq1, y) := by
    intro y hy
    let q₀ : Dynamics.lShapeRegion.squares × ℝ := (modLSq1, y)
    have s0 : ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[0] q₀).1 = modLSq1 ∧
        ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[0] q₀).2 ∈
          Ioo (5 / 1000) (49 / 1000) := ⟨rfl, hy⟩
    have s1 := modL_iter_step hlo_a hhi_a modLSq0 s0 0 (by norm_num) (by norm_num)
      (lo' := 356053 / 500000) (hi' := 756107 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s2 := modL_iter_step hlo_a hhi_a modLSq2 s1 1 (by norm_num) (by norm_num)
      (lo' := 104803 / 250000) (hi' := 231607 / 500000) (by norm_num) (by norm_num) (by decide)
    have s3 := modL_iter_step hlo_a hhi_a modLSq1 s2 1 (by norm_num) (by norm_num)
      (lo' := 63159 / 500000) (hi' := 170321 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s4 := modL_iter_step hlo_a hhi_a modLSq0 s3 0 (by norm_num) (by norm_num)
      (lo' := 52089 / 62500) (hi' := 219357 / 250000) (by norm_num) (by norm_num) (by decide)
    have s5 := modL_iter_step hlo_a hhi_a modLSq2 s4 1 (by norm_num) (by norm_num)
      (lo' := 54053 / 100000) (hi' := 116907 / 200000) (by norm_num) (by norm_num) (by decide)
    have s6 := modL_iter_step hlo_a hhi_a modLSq1 s5 1 (by norm_num) (by norm_num)
      (lo' := 61909 / 250000) (hi' := 145821 / 500000) (by norm_num) (by norm_num) (by decide)
    have s7 := modL_iter_step hlo_a hhi_a modLSq0 s6 0 (by norm_num) (by norm_num)
      (lo' := 477371 / 500000) (hi' := 998749 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s8 := modL_iter_step hlo_a hhi_a modLSq2 s7 1 (by norm_num) (by norm_num)
      (lo' := 82731 / 125000) (hi' := 11029 / 15625) (by norm_num) (by norm_num) (by decide)
    have s9 := modL_iter_step hlo_a hhi_a modLSq1 s8 1 (by norm_num) (by norm_num)
      (lo' := 184477 / 500000) (hi' := 412963 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s10 := modL_iter_step hlo_a hhi_a modLSq0 s9 1 (by norm_num) (by norm_num)
      (lo' := 3803 / 50000) (hi' := 12007 / 100000) (by norm_num) (by norm_num) (by decide)
    have s11 := modL_iter_step hlo_a hhi_a modLSq1 s10 0 (by norm_num) (by norm_num)
      (lo' := 391583 / 500000) (hi' := 827177 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s12 := modL_iter_step hlo_a hhi_a modLSq0 s11 1 (by norm_num) (by norm_num)
      (lo' := 15321 / 31250) (hi' := 133571 / 250000) (by norm_num) (by norm_num) (by decide)
    have s13 := modL_iter_step hlo_a hhi_a modLSq2 s12 1 (by norm_num) (by norm_num)
      (lo' := 98689 / 500000) (hi' := 241391 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s14 := modL_iter_step hlo_a hhi_a modLSq2 s13 0 (by norm_num) (by norm_num)
      (lo' := 226121 / 250000) (hi' := 474249 / 500000) (by norm_num) (by norm_num) (by decide)
    have s15 := modL_iter_step hlo_a hhi_a modLSq1 s14 1 (by norm_num) (by norm_num)
      (lo' := 61159 / 100000) (hi' := 131121 / 200000) (by norm_num) (by norm_num) (by decide)
    have s16 := modL_iter_step hlo_a hhi_a modLSq0 s15 1 (by norm_num) (by norm_num)
      (lo' := 39837 / 125000) (hi' := 45339 / 125000) (by norm_num) (by norm_num) (by decide)
    have s17 := modL_iter_step hlo_a hhi_a modLSq2 s16 1 (by norm_num) (by norm_num)
      (lo' := 12901 / 500000) (hi' := 69819 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s18 := modL_iter_step hlo_a hhi_a modLSq2 s17 0 (by norm_num) (by norm_num)
      (lo' := 183227 / 250000) (hi' := 388463 / 500000) (by norm_num) (by norm_num) (by decide)
    have s19 := modL_iter_step hlo_a hhi_a modLSq1 s18 1 (by norm_num) (by norm_num)
      (lo' := 220007 / 500000) (hi' := 484033 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s20 := modL_iter_step hlo_a hhi_a modLSq0 s19 1 (by norm_num) (by norm_num)
      (lo' := 1839 / 12500) (hi' := 9557 / 50000) (by norm_num) (by norm_num) (by decide)
    have s21 := modL_iter_step hlo_a hhi_a modLSq1 s20 0 (by norm_num) (by norm_num)
      (lo' := 427113 / 500000) (hi' := 898247 / 1000000) (by norm_num) (by norm_num) (by decide)
    have s22 := modL_iter_step hlo_a hhi_a modLSq0 s21 1 (by norm_num) (by norm_num)
      (lo' := 140333 / 250000) (hi' := 302677 / 500000) (by norm_num) (by norm_num) (by decide)
    have s23 := modL_iter_step hlo_a hhi_a modLSq2 s22 1 (by norm_num) (by norm_num)
      (lo' := 134219 / 500000) (hi' := 312461 / 1000000) (by norm_num) (by norm_num) (by decide)
    have hmiss : ∀ j : ℕ, 1 ≤ j → j < 24 →
        (origamiEdgeMap (modLSystem (1 / 20) hb0 hb1).origami α)^[j] q₀ ∉
          edgeSetAB (modLSystem (1 / 20) hb0 hb1) := by
      intro j hj1 hj24
      change (origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[j] q₀ ∉ _
      interval_cases j
      exacts [modL_not_AB_of_ge hb0 hb1 s1 (by norm_num),
        modL_not_AB_of_sq2 hb0 hb1 s2,
        modL_not_AB_of_ge hb0 hb1 s3 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s4 (by norm_num),
        modL_not_AB_of_sq2 hb0 hb1 s5,
        modL_not_AB_of_ge hb0 hb1 s6 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s7 (by norm_num),
        modL_not_AB_of_sq2 hb0 hb1 s8,
        modL_not_AB_of_ge hb0 hb1 s9 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s10 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s11 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s12 (by norm_num),
        modL_not_AB_of_sq2 hb0 hb1 s13,
        modL_not_AB_of_sq2 hb0 hb1 s14,
        modL_not_AB_of_ge hb0 hb1 s15 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s16 (by norm_num),
        modL_not_AB_of_sq2 hb0 hb1 s17,
        modL_not_AB_of_sq2 hb0 hb1 s18,
        modL_not_AB_of_ge hb0 hb1 s19 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s20 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s21 (by norm_num),
        modL_not_AB_of_ge hb0 hb1 s22 (by norm_num),
        modL_not_AB_of_sq2 hb0 hb1 s23]
    obtain ⟨_, _, hfwd, _⟩ :=
      exists_uniform_return_bound_edgeSetAB (modLSystem (1 / 20) hb0 hb1) hα0 hα_irr hne
    have hy01 : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hret := hfwd q₀ hy01
    by_contra! hlt
    exact hmiss _ hret.1 hlt hret.2.2
  have hstrip_gt1 : 1 < (modLSystem (1 / 20) hb0 hb1).phaseMeasure
      (firstReturnStrip (modLSystem (1 / 20) hb0 hb1) α
        (edgeSetB (modLSystem (1 / 20) hb0 hb1))) := by
    let E_sub : Set (Dynamics.lShapeRegion.squares × ℝ) :=
      {modLSq1} ×ˢ Ioo ((5 : ℝ) / 1000) (49 / 1000)
    have hE_m : MeasurableSet E_sub := (measurableSet_singleton _).prod measurableSet_Ioo
    have hE_sub_B : E_sub ⊆ edgeSetB (modLSystem (1 / 20) hb0 hb1) := by
      rintro ⟨c, y⟩ ⟨hc, hy⟩
      exact mem_edgeSetB_iff.mpr ⟨hc.trans modL_σa_0.symm, by linarith [hy.1], by linarith [hy.2]⟩
    have hsub_strip : firstReturnStrip (modLSystem (1 / 20) hb0 hb1) α E_sub ⊆
        firstReturnStrip (modLSystem (1 / 20) hb0 hb1) α
          (edgeSetB (modLSystem (1 / 20) hb0 hb1)) := by
      intro p hp
      rw [mem_firstReturnStrip_iff] at hp ⊢
      obtain ⟨q, ⟨hqE, hqAB⟩, h, hh0, hhlt, hp_eq⟩ := hp
      exact ⟨q, ⟨hE_sub_B hqE, hqAB⟩, h, hh0, hhlt, hp_eq⟩
    have hmeas_E : (modLSystem (1 / 20) hb0 hb1).phaseMeasure
        (firstReturnStrip (modLSystem (1 / 20) hb0 hb1) α E_sub) =
        ∫⁻ q in E_sub,
          (firstReturnTime (origamiEdgeMap (modLSystem (1 / 20) hb0 hb1).origami α)
            (edgeSetAB (modLSystem (1 / 20) hb0 hb1)) q : ℝ≥0∞) ∂(Measure.count.prod volume) :=
      phaseMeasure_firstReturnStrip_eq_lintegral (modLSystem (1 / 20) hb0 hb1) hα0 hα_irr hne hE_m
        (hE_sub_B.trans (edgeSetB_subset_edgeSetAB _))
    have hge_24 : (24 : ℝ≥0∞) * (Measure.count.prod volume) E_sub ≤
        (modLSystem (1 / 20) hb0 hb1).phaseMeasure
          (firstReturnStrip (modLSystem (1 / 20) hb0 hb1) α E_sub) := by
      rw [hmeas_E, ← setLIntegral_const]
      refine setLIntegral_mono' hE_m fun ⟨c, y⟩ ⟨hc, hy⟩ ↦ ?_
      dsimp only at hc hy
      rw [mem_singleton_iff.mp hc]
      exact_mod_cast hret_ge24 y hy
    have hvol_E : (Measure.count.prod volume) E_sub = ENNReal.ofReal (44 / 1000) := by
      rw [Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ioo]
      congr 1; norm_num
    have hgt : (1 : ℝ≥0∞) < (24 : ℝ≥0∞) * ENNReal.ofReal (44 / 1000) := by
      rw [show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact hgt.trans_le ((hvol_E ▸ hge_24).trans (measure_mono hsub_strip))
  have htr_gt1 : 1 < (modLSystem (1 / 20) hb0 hb1).phaseMeasure
      ((modLSystem (1 / 20) hb0 hb1).transientSet α) := by
    have htr_ae := (thm4 (modLSystem (1 / 20) hb0 hb1) hα0 hα_irr hne).2.1
    rw [measure_congr htr_ae]
    exact hstrip_gt1.trans_le (measure_mono subset_union_left)
  obtain ⟨m, hm1, hmlt, hm_eq⟩ :=
    recurrentSet_phaseMeasure_card_bounds (modLSystem (1 / 20) hb0 hb1) hα0 hα_irr hne
  have hcard3 : Fintype.card Dynamics.lShapeRegion.squares = 3 := by
    rw [Fintype.card_coe]; decide
  rw [hcard3] at hmlt
  have hsum : (modLSystem (1 / 20) hb0 hb1).phaseMeasure
      ((modLSystem (1 / 20) hb0 hb1).recurrentSet α) +
      (modLSystem (1 / 20) hb0 hb1).phaseMeasure
        ((modLSystem (1 / 20) hb0 hb1).transientSet α) = 3 := by
    rw [DissipativeSystem.recurrentSet_def, add_comm,
      measure_add_measure_compl (measurableSet_of_isOpen_systemDomain
        ((modLSystem (1 / 20) hb0 hb1).transientSet_isOpen α)),
      (modLSystem (1 / 20) hb0 hb1).phaseMeasure_apply, Subtype.coe_image_univ,
      (modLSystem (1 / 20) hb0 hb1).systemDomain_def, Measure.prod_prod, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, hcard3,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      mul_one, mul_one]
    norm_num
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    have hm_eq2 : m = 2 := by omega
    rw [hm_eq, hm_eq2] at hsum
    have hlt3 : (3 : ℝ≥0∞) < (2 : ℝ≥0∞) +
        (modLSystem (1 / 20) hb0 hb1).phaseMeasure
          ((modLSystem (1 / 20) hb0 hb1).transientSet α) := by
      calc (3 : ℝ≥0∞) = (2 : ℝ≥0∞) + 1 := by norm_num
        _ < (2 : ℝ≥0∞) + _ := ENNReal.add_lt_add_left (by norm_num) htr_gt1
    exact hlt3.ne hsum.symm
  rw [hm_eq1, Nat.cast_one] at hm_eq
  have htr_eq2 : (modLSystem (1 / 20) hb0 hb1).phaseMeasure
      ((modLSystem (1 / 20) hb0 hb1).transientSet α) = 2 := by
    rw [hm_eq, add_comm, show (3 : ℝ≥0∞) = 2 + 1 by norm_num] at hsum
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum
  exact ⟨by linarith, by linarith, hα_irr, hb0, by linarith, hm_eq,
    by rw [hm_eq]; norm_num, htr_eq2, by rw [htr_eq2]; norm_num⟩

end Case1Disproofs

/-! ### Sharp Repaired Theorems (`3 * α - 2 ≤ b < 2 * α - 1`) -/

section RepairedModifiedLSurface

private lemma modL_rigid_piece_image_and_mp {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {c c' : Dynamics.lShapeRegion.squares} {u v δ : ℝ}
    (hstep : ∀ y ∈ Ico u v,
      (modLSystem b hb0 hb1).dissipativeEdgeMap α (c, y) = (c', y + δ)) :
    ((modLSystem b hb0 hb1).dissipativeEdgeMap α) '' ({c} ×ˢ Ico u v) =
      {c'} ×ˢ Ico (u + δ) (v + δ) ∧
    ∀ U : Set (Dynamics.lShapeRegion.squares × ℝ), MeasurableSet U →
      ((Measure.count.prod volume).restrict ({c} ×ˢ Ico u v))
        ((modLSystem b hb0 hb1).dissipativeEdgeMap α ⁻¹' U) =
      ((Measure.count.prod volume).restrict ({c'} ×ˢ Ico (u + δ) (v + δ))) U := by
  have himg : ((modLSystem b hb0 hb1).dissipativeEdgeMap α) '' ({c} ×ˢ Ico u v) =
      {c'} ×ˢ Ico (u + δ) (v + δ) := by
    ext ⟨d, z⟩
    simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff, mem_Ico]
    refine ⟨fun ⟨c₁, y, ⟨hc₁, hy1, hy2⟩, heq⟩ ↦ ?_, fun ⟨hd, hz1, hz2⟩ ↦ ?_⟩
    · rw [hc₁, hstep y ⟨hy1, hy2⟩] at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, by linarith, by linarith⟩
    · refine ⟨c, z - δ, ⟨rfl, by linarith, by linarith⟩, ?_⟩
      rw [hstep (z - δ) ⟨by linarith, by linarith⟩, hd, sub_add_cancel]
  refine ⟨himg, fun U hUm ↦ ?_⟩
  let P := modLSystem b hb0 hb1
  have hm_dom : MeasurableSet ({c} ×ˢ Ico u v) :=
    (measurableSet_singleton c).prod measurableSet_Ico
  have hm_cod : MeasurableSet ({c'} ×ˢ Ico (u + δ) (v + δ)) :=
    (measurableSet_singleton c').prod measurableSet_Ico
  rw [Measure.restrict_apply (hUm.preimage (measurable_dissipativeEdgeMap P α)),
    Measure.restrict_apply hUm,
    Measure.prod_apply ((hUm.preimage (measurable_dissipativeEdgeMap P α)).inter hm_dom),
    Measure.prod_apply (hUm.inter hm_cod),
    lintegral_count, lintegral_count,
    tsum_eq_single c (fun d hd ↦ by
      have hemp : Prod.mk d ⁻¹' (P.dissipativeEdgeMap α ⁻¹' U ∩ ({c} ×ˢ Ico u v)) = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hd hy.2.1
      rw [hemp, measure_empty]),
    tsum_eq_single c' (fun d hd ↦ by
      have hemp : Prod.mk d ⁻¹' (U ∩ ({c'} ×ˢ Ico (u + δ) (v + δ))) = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hd hy.2.1
      rw [hemp, measure_empty])]
  have hpre_eq : Prod.mk c ⁻¹' (P.dissipativeEdgeMap α ⁻¹' U ∩ ({c} ×ˢ Ico u v)) =
      (fun y : ℝ ↦ y + δ) ⁻¹' (Prod.mk c' ⁻¹' (U ∩ ({c'} ×ˢ Ico (u + δ) (v + δ)))) := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ico, true_and]
    refine ⟨fun ⟨hyU, hy1, hy2⟩ ↦ ?_, fun ⟨hzU, hz1, hz2⟩ ↦ ?_⟩
    · rw [show P.dissipativeEdgeMap α (c, y) = (c', y + δ) from hstep y ⟨hy1, hy2⟩] at hyU
      exact ⟨hyU, by linarith, by linarith⟩
    · have hy_mem : y ∈ Ico u v := ⟨by linarith, by linarith⟩
      rw [show P.dissipativeEdgeMap α (c, y) = (c', y + δ) from hstep y hy_mem]
      exact ⟨hzU, hy_mem.1, hy_mem.2⟩
  rw [hpre_eq, measure_preimage_add_right]

lemma modL_step_formulas {α b : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4)
    (hb_ge : 3 * α - 2 ≤ b) (hb_lt : b < 2 * α - 1) :
    let hb0 : 0 < b := by linarith
    let hb1 : b < 1 := by linarith
    let P := modLSystem b hb0 hb1
    (∀ y ∈ Ico 0 (1 - α), P.dissipativeEdgeMap α (modLSq0, y) = (modLSq1, y + α)) ∧
    (∀ y ∈ Ico (1 - α) α, P.dissipativeEdgeMap α (modLSq0, y) = (modLSq2, y + (α - 1))) ∧
    (∀ y ∈ Ico 0 (1 - α), P.dissipativeEdgeMap α (modLSq2, y) = (modLSq2, y + α)) ∧
    (∀ y ∈ Ico (1 - α) (2 * α - 1), P.dissipativeEdgeMap α (modLSq2, y) = (modLSq0, y + (α - 1))) ∧
    (∀ y ∈ Ico α 1, P.dissipativeEdgeMap α (modLSq2, y) = (modLSq1, y + (α - 1))) ∧
    (∀ y ∈ Ico (2 * α - 1) 1, P.dissipativeEdgeMap α (modLSq1, y) = (modLSq0, y + (α - 1))) := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hfl : ⌊y + α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfr : Int.fract (y + α) = y + α :=
      Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hnot : y + α ∉ Ico 0 b := fun h ↦ by linarith [hy.1, h.2]
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl, Int.toNat_zero, pow_zero,
      Equiv.Perm.one_apply, hfr, DissipativeSystem.edgeTarget_def,
      ite_eq_right fun h ↦ hnot h.2]
    exact Prod.ext modL_σa_0 rfl
  · intro y hy
    have hfl : ⌊y + α⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    have hfr : Int.fract (y + α) = y + (α - 1) := by rw [Int.fract, hfl]; push_cast; ring
    have hσb : (modLSystem b hb0 hb1).origami.σb modLSq0 = modLSq2 := modL_σb_0
    have hne : modLSq2 ≠ modLSq0 := by decide
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl,
      show (1 : ℤ).toNat = 1 from rfl, pow_one, hσb, hfr, DissipativeSystem.edgeTarget_def,
      ite_eq_right fun h ↦ hne h.1]
    exact Prod.ext modL_σa_2 rfl
  · intro y hy
    have hfl : ⌊y + α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfr : Int.fract (y + α) = y + α :=
      Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hne : modLSq2 ≠ modLSq0 := by decide
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl, Int.toNat_zero, pow_zero,
      Equiv.Perm.one_apply, hfr, DissipativeSystem.edgeTarget_def,
      ite_eq_right fun h ↦ hne h.1]
    exact Prod.ext modL_σa_2 rfl
  · intro y hy
    have hfl : ⌊y + α⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    have hfr : Int.fract (y + α) = y + (α - 1) := by rw [Int.fract, hfl]; push_cast; ring
    have hσb : (modLSystem b hb0 hb1).origami.σb modLSq2 = modLSq0 := modL_σb_2
    have hbar : y + (α - 1) ∈ Ico 0 b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl,
      show (1 : ℤ).toNat = 1 from rfl, pow_one, hσb, hfr, DissipativeSystem.edgeTarget_def,
      ite_eq_left ⟨rfl, hbar⟩]
  · intro y hy
    have hfl : ⌊y + α⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    have hfr : Int.fract (y + α) = y + (α - 1) := by rw [Int.fract, hfl]; push_cast; ring
    have hσb : (modLSystem b hb0 hb1).origami.σb modLSq2 = modLSq0 := modL_σb_2
    have hnot : y + (α - 1) ∉ Ico 0 b := fun h ↦ by linarith [hy.1, h.2]
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl,
      show (1 : ℤ).toNat = 1 from rfl, pow_one, hσb, hfr, DissipativeSystem.edgeTarget_def,
      ite_eq_right fun h ↦ hnot h.2]
    exact Prod.ext modL_σa_0 rfl
  · intro y hy
    have hfl : ⌊y + α⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    have hfr : Int.fract (y + α) = y + (α - 1) := by rw [Int.fract, hfl]; push_cast; ring
    have hσb : (modLSystem b hb0 hb1).origami.σb modLSq1 = modLSq1 := modL_σb_1
    have hne : modLSq1 ≠ modLSq0 := by decide
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, hfl,
      show (1 : ℤ).toNat = 1 from rfl, pow_one, hσb, hfr, DissipativeSystem.edgeTarget_def,
      ite_eq_right fun h ↦ hne h.1]
    exact Prod.ext modL_σa_1 rfl

/-- **Repaired Equations `(4.2)` and `(4.3)` (`paper-ids-bcy.tex:1714–1740`)**: under the sharp
condition `2 / 3 < α < 3 / 4` and `3 * α - 2 ≤ b < 2 * α - 1`, all 8 subsegment transition
identities of `(4.2)` and all 4 segment identities of `(4.3)` hold exactly for
`(modLSystem b hb0 hb1).dissipativeEdgeMap α`. -/
theorem modLSystem_eq42_and_eq43 {α b : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4)
    (hb_ge : 3 * α - 2 ≤ b) (hb_lt : b < 2 * α - 1) :
    let hb0 : 0 < b := by linarith
    let hb1 : b < 1 := by linarith
    let f := (modLSystem b hb0 hb1).dissipativeEdgeMap α
    (f '' (modLSeg11 α ∪ modLSeg12 α) = modLSeg42 α ∧
      f '' modLSeg13 α = modLSeg21 α ∧
      f '' modLSeg14 α = modLSeg22 α ∪ modLSeg23 α ∧
      f '' (modLSeg21 α ∪ modLSeg22 α) = modLSeg3 α ∧
      f '' modLSeg23 α = modLSeg11 α ∧
      f '' modLSeg3 α = modLSeg41 α ∧
      f '' modLSeg41 α = modLSeg12 α ∪ modLSeg13 α ∧
      f '' modLSeg42 α = modLSeg14 α) ∧
    (f '' modLSeg1 α = modLSeg42 α ∪ modLSeg2 α ∧
      f '' modLSeg2 α = modLSeg3 α ∪ modLSeg11 α ∧
      f '' modLSeg3 α = modLSeg41 α ∧
      f '' modLSeg4 α = modLSeg12 α ∪ modLSeg13 α ∪ modLSeg14 α) := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := modL_step_formulas hα_gt hα_lt hb_ge hb_lt
  have u11_12 : modLSeg11 α ∪ modLSeg12 α = {modLSq0} ×ˢ Ico 0 (1 - α) := by
    simp only [modLSeg11, modLSeg12, ← prod_union]
    rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have u22_23 : modLSeg22 α ∪ modLSeg23 α = {modLSq2} ×ˢ Ico (3 * α - 2) (2 * α - 1) := by
    simp only [modLSeg22, modLSeg23, ← prod_union]
    rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have u21_22 : modLSeg21 α ∪ modLSeg22 α = {modLSq2} ×ˢ Ico 0 (1 - α) := by
    simp only [modLSeg21, modLSeg22, ← prod_union]
    rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have u12_13 : modLSeg12 α ∪ modLSeg13 α = {modLSq0} ×ˢ Ico (3 * α - 2) (2 * α - 1) := by
    simp only [modLSeg12, modLSeg13, ← prod_union]
    rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have eq1 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' (modLSeg11 α ∪ modLSeg12 α) =
      modLSeg42 α := by
    rw [u11_12, (modL_rigid_piece_image_and_mp hb0 hb1 h1).1]
    simp only [modLSeg42, zero_add, sub_add_cancel]
  have eq2 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' modLSeg13 α = modLSeg21 α := by
    rw [modLSeg13, (modL_rigid_piece_image_and_mp hb0 hb1
      (fun y hy ↦ h2 y ⟨hy.1, hy.2.trans (by linarith)⟩)).1, modLSeg21]
    congr 2 <;> ring
  have eq3 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' modLSeg14 α =
      modLSeg22 α ∪ modLSeg23 α := by
    rw [modLSeg14, u22_23, (modL_rigid_piece_image_and_mp hb0 hb1
      (fun y hy ↦ h2 y ⟨(by linarith : 1 - α ≤ 2 * α - 1).trans hy.1, hy.2⟩)).1]
    congr 2 <;> ring
  have eq4 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' (modLSeg21 α ∪ modLSeg22 α) =
      modLSeg3 α := by
    rw [u21_22, (modL_rigid_piece_image_and_mp hb0 hb1 h3).1]
    simp only [modLSeg3, zero_add, sub_add_cancel]
  have eq5 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' modLSeg23 α = modLSeg11 α := by
    rw [modLSeg23, (modL_rigid_piece_image_and_mp hb0 hb1 h4).1, modLSeg11]
    congr 2 <;> ring
  have eq6 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' modLSeg3 α = modLSeg41 α := by
    rw [modLSeg3, (modL_rigid_piece_image_and_mp hb0 hb1 h5).1, modLSeg41]
    congr 2 <;> ring
  have eq7 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' modLSeg41 α =
      modLSeg12 α ∪ modLSeg13 α := by
    rw [modLSeg41, u12_13, (modL_rigid_piece_image_and_mp hb0 hb1
      (fun y hy ↦ h6 y ⟨hy.1, hy.2.trans (by linarith)⟩)).1]
    congr 2 <;> ring
  have eq8 : (modLSystem b hb0 hb1).dissipativeEdgeMap α '' modLSeg42 α = modLSeg14 α := by
    rw [modLSeg42, modLSeg14, (modL_rigid_piece_image_and_mp hb0 hb1
      (fun y hy ↦ h6 y ⟨(by linarith : 2 * α - 1 ≤ α).trans hy.1, hy.2⟩)).1]
    congr 2 <;> ring
  refine ⟨⟨eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8⟩, ?_, ?_, eq6, ?_⟩
  · rw [modLSeg1_eq_union hα_gt hα_lt, union_assoc (modLSeg11 α ∪ modLSeg12 α),
      image_union, eq1, image_union, eq2, eq3, ← union_assoc (modLSeg21 α),
      ← modLSeg2_eq_union hα_gt hα_lt]
  · rw [modLSeg2_eq_union hα_gt hα_lt, image_union, eq4, eq5]
  · rw [modLSeg4_eq_union hα_gt hα_lt, image_union, eq7, eq8]

private lemma modLVEdge_measurePreserving_and_area {α b : ℝ} (hα_gt : 2 / 3 < α)
    (hα_lt : α < 3 / 4) (hb_ge : 3 * α - 2 ≤ b) (hb_lt : b < 2 * α - 1) :
    let hb0 : 0 < b := by linarith
    let hb1 : b < 1 := by linarith
    let P := modLSystem b hb0 hb1
    MeasurableSet (modLVEdge α) ∧
    modLVEdge α ⊆ univ ×ˢ Ico 0 1 ∧
    (Measure.count.prod volume) (modLVEdge α) = 2 ∧
    MeasurePreserving (P.dissipativeEdgeMap α)
      ((Measure.count.prod volume).restrict (modLVEdge α))
      ((Measure.count.prod volume).restrict (modLVEdge α)) := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := modL_step_formulas hα_gt hα_lt hb_ge hb_lt
  let D : Fin 6 → Set (Dynamics.lShapeRegion.squares × ℝ)
    | 0 => {modLSq0} ×ˢ Ico 0 (1 - α)
    | 1 => {modLSq0} ×ˢ Ico (1 - α) α
    | 2 => {modLSq2} ×ˢ Ico 0 (1 - α)
    | 3 => {modLSq2} ×ˢ Ico (1 - α) (2 * α - 1)
    | 4 => {modLSq2} ×ˢ Ico α 1
    | 5 => {modLSq1} ×ˢ Ico (2 * α - 1) 1
  let C : Fin 6 → Set (Dynamics.lShapeRegion.squares × ℝ)
    | 0 => {modLSq1} ×ˢ Ico α 1
    | 1 => {modLSq2} ×ˢ Ico 0 (2 * α - 1)
    | 2 => {modLSq2} ×ˢ Ico α 1
    | 3 => {modLSq0} ×ˢ Ico 0 (3 * α - 2)
    | 4 => {modLSq1} ×ˢ Ico (2 * α - 1) α
    | 5 => {modLSq0} ×ˢ Ico (3 * α - 2) α
  have hD_m (i : Fin 6) : MeasurableSet (D i) := by
    fin_cases i <;> exact (measurableSet_singleton _).prod measurableSet_Ico
  have hC_m (i : Fin 6) : MeasurableSet (C i) := by
    fin_cases i <;> exact (measurableSet_singleton _).prod measurableSet_Ico
  have hD_union : (⋃ i : Fin 6, D i) = modLVEdge α := by
    ext ⟨c, y⟩
    rw [mem_iUnion, mem_modLVEdge_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        { dsimp only [D] at hi
          rcases hi with ⟨rfl, hy1, hy2⟩
          first
          | exact Or.inl ⟨rfl, by linarith, by linarith⟩
          | exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)) }
    · rintro (⟨rfl, hy1, hy2⟩ | ⟨rfl, hy1, hy2⟩ | ⟨rfl, hy1, hy2⟩ | ⟨rfl, hy1, hy2⟩)
      · exact if hlt : y < 1 - α then ⟨0, rfl, hy1, hlt⟩ else ⟨1, rfl, not_lt.mp hlt, hy2⟩
      · exact if hlt : y < 1 - α then ⟨2, rfl, hy1, hlt⟩ else ⟨3, rfl, not_lt.mp hlt, hy2⟩
      · exact ⟨4, rfl, hy1, hy2⟩
      · exact ⟨5, rfl, hy1, hy2⟩
  have hC_union : (⋃ i : Fin 6, C i) = modLVEdge α := by
    ext ⟨c, y⟩
    rw [mem_iUnion, mem_modLVEdge_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        { dsimp only [C] at hi
          rcases hi with ⟨rfl, hy1, hy2⟩
          first
          | exact Or.inl ⟨rfl, by linarith, by linarith⟩
          | exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)) }
    · rintro (⟨rfl, hy1, hy2⟩ | ⟨rfl, hy1, hy2⟩ | ⟨rfl, hy1, hy2⟩ | ⟨rfl, hy1, hy2⟩)
      · exact if hlt : y < 3 * α - 2 then ⟨3, rfl, hy1, hlt⟩ else ⟨5, rfl, not_lt.mp hlt, hy2⟩
      · exact ⟨1, rfl, hy1, hy2⟩
      · exact ⟨2, rfl, hy1, hy2⟩
      · exact if hlt : y < α then ⟨4, rfl, hy1, hlt⟩ else ⟨0, rfl, not_lt.mp hlt, hy2⟩
  have h01_ne : modLSq0 ≠ modLSq1 := by decide
  have h02_ne : modLSq0 ≠ modLSq2 := by decide
  have h12_ne : modLSq1 ≠ modLSq2 := by decide
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun i j hij ↦ by
    refine disjoint_left.mpr fun ⟨c, y⟩ hi hj ↦ ?_
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    all_goals
      dsimp only [D] at hi hj
      rcases hi with ⟨hc1, hy1a, hy1b⟩
      rcases hj with ⟨hc2, hy2a, hy2b⟩
      first
      | exact h01_ne (hc1.symm.trans hc2)
      | exact h01_ne.symm (hc1.symm.trans hc2)
      | exact h02_ne (hc1.symm.trans hc2)
      | exact h02_ne.symm (hc1.symm.trans hc2)
      | exact h12_ne (hc1.symm.trans hc2)
      | exact h12_ne.symm (hc1.symm.trans hc2)
      | linarith
  have hC_disj : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦ by
    refine disjoint_left.mpr fun ⟨c, y⟩ hi hj ↦ ?_
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    all_goals
      dsimp only [C] at hi hj
      rcases hi with ⟨hc1, hy1a, hy1b⟩
      rcases hj with ⟨hc2, hy2a, hy2b⟩
      first
      | exact h01_ne (hc1.symm.trans hc2)
      | exact h01_ne.symm (hc1.symm.trans hc2)
      | exact h02_ne (hc1.symm.trans hc2)
      | exact h02_ne.symm (hc1.symm.trans hc2)
      | exact h12_ne (hc1.symm.trans hc2)
      | exact h12_ne.symm (hc1.symm.trans hc2)
      | linarith
  have hpiece_mp (i : Fin 6) (U : Set (Dynamics.lShapeRegion.squares × ℝ)) (hUm : MeasurableSet U) :
      ((Measure.count.prod volume).restrict (D i))
        ((modLSystem b hb0 hb1).dissipativeEdgeMap α ⁻¹' U) =
      ((Measure.count.prod volume).restrict (C i)) U := by
    fin_cases i
    · have hp := (modL_rigid_piece_image_and_mp hb0 hb1 h1).2 U hUm
      dsimp only [D, C]; simpa only [zero_add, sub_add_cancel] using hp
    · have hp := (modL_rigid_piece_image_and_mp hb0 hb1 h2).2 U hUm
      dsimp only [D, C]
      rw [show (1 - α) + (α - 1) = 0 by ring, show α + (α - 1) = 2 * α - 1 by ring] at hp
      exact hp
    · have hp := (modL_rigid_piece_image_and_mp hb0 hb1 h3).2 U hUm
      dsimp only [D, C]; simpa only [zero_add, sub_add_cancel] using hp
    · have hp := (modL_rigid_piece_image_and_mp hb0 hb1 h4).2 U hUm
      dsimp only [D, C]
      rw [show (1 - α) + (α - 1) = 0 by ring, show (2 * α - 1) + (α - 1) = 3 * α - 2 by ring] at hp
      exact hp
    · have hp := (modL_rigid_piece_image_and_mp hb0 hb1 h5).2 U hUm
      dsimp only [D, C]
      rw [show α + (α - 1) = 2 * α - 1 by ring, show 1 + (α - 1) = α by ring] at hp
      exact hp
    · have hp := (modL_rigid_piece_image_and_mp hb0 hb1 h6).2 U hUm
      dsimp only [D, C]
      rw [show (2 * α - 1) + (α - 1) = 3 * α - 2 by ring, show 1 + (α - 1) = α by ring] at hp
      exact hp
  have hmV : MeasurableSet (modLVEdge α) := hD_union ▸ MeasurableSet.iUnion hD_m
  have hsubV : modLVEdge α ⊆ univ ×ˢ Ico 0 1 := by
    rw [← hD_union]
    refine iUnion_subset fun i ⟨c, y⟩ h ↦ ⟨trivial, ?_⟩
    fin_cases i <;>
      { dsimp only [D] at h
        exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩ }
  have harea : (Measure.count.prod volume) (modLVEdge α) = 2 := by
    rw [← hD_union, measure_iUnion hD_disj hD_m, tsum_fintype, Fin.sum_univ_six]
    dsimp only [D]
    simp only [Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ico]
    have hsum1 : ENNReal.ofReal (1 - α - 0) + ENNReal.ofReal (α - (1 - α)) +
        ENNReal.ofReal (1 - α - 0) + ENNReal.ofReal (2 * α - 1 - (1 - α)) +
        ENNReal.ofReal (1 - α) + ENNReal.ofReal (1 - (2 * α - 1)) = ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    rw [hsum1]; norm_num
  refine ⟨hmV, hsubV, harea, measurable_dissipativeEdgeMap _ α, Measure.ext fun U hUm ↦ ?_⟩
  have hfm := measurable_dissipativeEdgeMap (modLSystem b hb0 hb1) α
  have hlhs : ((Measure.count.prod volume).restrict (modLVEdge α)).map
      ((modLSystem b hb0 hb1).dissipativeEdgeMap α) U =
      ∑' i : Fin 6, ((Measure.count.prod volume).restrict (D i))
        ((modLSystem b hb0 hb1).dissipativeEdgeMap α ⁻¹' U) := by
    rw [Measure.map_apply hfm hUm, Measure.restrict_apply (hUm.preimage hfm),
      ← hD_union, inter_iUnion,
      measure_iUnion (fun i j hij ↦ (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun i ↦ (hUm.preimage hfm).inter (hD_m i))]
    exact tsum_congr fun i ↦ (Measure.restrict_apply (hUm.preimage hfm)).symm
  have hrhs : ((Measure.count.prod volume).restrict (modLVEdge α)) U =
      ∑' i : Fin 6, ((Measure.count.prod volume).restrict (C i)) U := by
    rw [Measure.restrict_apply hUm, ← hC_union, inter_iUnion,
      measure_iUnion (fun i j hij ↦ (hC_disj hij).mono inter_subset_right inter_subset_right)
        (fun i ↦ hUm.inter (hC_m i))]
    exact tsum_congr fun i ↦ (Measure.restrict_apply hUm).symm
  rw [hlhs, hrhs]
  exact tsum_congr fun i ↦ hpiece_mp i U hUm

/-- **Repaired Areas and Recurrent-Set Identification (`paper-ids-bcy.tex:1656, 1799`)**: for
`2 / 3 < α < 3 / 4`, `Irrational α`, and `3 * α - 2 ≤ b < 2 * α - 1`, the modified L-surface
`modLSystem b hb0 hb1` satisfies `phaseMeasure (recurrentSet α) = 2`,
`phaseMeasure (transientSet α) = 1`, and `recurrentSet α =ᵐ[phaseMeasure] { p |
origamiBackwardStep origami α p.1 ∈ modLVEdge α }`. -/
theorem modLSystem_repaired_areas {α b : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4)
    (hα_irr : Irrational α) (hb_ge : 3 * α - 2 ≤ b) (hb_lt : b < 2 * α - 1) :
    let hb0 : 0 < b := by linarith
    let hb1 : b < 1 := by linarith
    let P := modLSystem b hb0 hb1
    P.phaseMeasure (P.recurrentSet α) = 2 ∧
    P.phaseMeasure (P.transientSet α) = 1 ∧
    P.recurrentSet α =ᵐ[P.phaseMeasure]
      { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ modLVEdge α } := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hne := modLSystem_openBarrierSet_nonempty hb0 hb1
  obtain ⟨hmV, hsubV, hareaV, hmpV⟩ := modLVEdge_measurePreserving_and_area hα_gt hα_lt hb_ge hb_lt
  let R_poly : Set (modLSystem b hb0 hb1).SystemDomain :=
    { p | origamiBackwardStep (modLSystem b hb0 hb1).origami α p.1 ∈ modLVEdge α }
  have hR_eq : R_poly = flowCoord (modLSystem b hb0 hb1) α ⁻¹' (modLVEdge α ×ˢ univ) := by
    ext p
    rw [mem_preimage, mem_prod, flowCoord_def]
    exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
  have hR_m : MeasurableSet R_poly := by
    rw [hR_eq]
    exact (hmV.prod MeasurableSet.univ).preimage
      (measurable_flowCoord (modLSystem b hb0 hb1) α)
  have hR_area : (modLSystem b hb0 hb1).phaseMeasure R_poly = 2 := by
    rw [hR_eq,
      (measurePreserving_flowCoord (modLSystem b hb0 hb1) hα0.le).measure_preimage
        (hmV.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      mul_one, ← count_prod_eq_restrict_Ico hmV hsubV, hareaV]
  have hR_mp : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      MeasurePreserving ((modLSystem b hb0 hb1).dissipativeFlowDom α t ht)
        ((modLSystem b hb0 hb1).phaseMeasure.restrict R_poly)
        ((modLSystem b hb0 hb1).phaseMeasure.restrict R_poly) :=
    fun t ht ↦ measurePreserving_dissipativeFlowDom_backwardPreimage
      (modLSystem b hb0 hb1) hα0 ht hmV hsubV hmpV
  have hR_le_rec : R_poly ≤ᵐ[(modLSystem b hb0 hb1).phaseMeasure]
      (modLSystem b hb0 hb1).recurrentSet α := by
    have hae := ae_mem_recurrentSet_of_flow_invariant_measurePreserving
      (modLSystem b hb0 hb1) hα0.le hR_m hR_mp
    rwa [ae_restrict_iff' hR_m] at hae
  obtain ⟨m, _, hmlt, hm_eq⟩ :=
    recurrentSet_phaseMeasure_card_bounds (modLSystem b hb0 hb1) hα0 hα_irr hne
  have hcard3 : Fintype.card Dynamics.lShapeRegion.squares = 3 := by
    rw [Fintype.card_coe]; decide
  rw [hcard3] at hmlt
  have hge2 : (2 : ℝ≥0∞) ≤
      (modLSystem b hb0 hb1).phaseMeasure ((modLSystem b hb0 hb1).recurrentSet α) :=
    hR_area ▸ measure_mono_ae hR_le_rec
  have hm_eq2 : m = 2 := by
    rw [hm_eq] at hge2
    have hge_nat : 2 ≤ m := by exact_mod_cast hge2
    omega
  rw [hm_eq2, Nat.cast_two] at hm_eq
  have hrec_ae : (modLSystem b hb0 hb1).recurrentSet α =ᵐ[(modLSystem b hb0 hb1).phaseMeasure]
      R_poly := by
    have hsub0 : (modLSystem b hb0 hb1).phaseMeasure
        (R_poly \ (modLSystem b hb0 hb1).recurrentSet α) = 0 := by
      have h0 : (modLSystem b hb0 hb1).phaseMeasure
          { p | ¬ (p ∈ R_poly → p ∈ (modLSystem b hb0 hb1).recurrentSet α) } = 0 :=
        ae_iff.mp hR_le_rec
      convert h0 using 2
      ext p
      exact ⟨fun ⟨hp, hnr⟩ h ↦ hnr (h hp),
        fun hn ↦ ⟨by_contra fun hp ↦ hn (fun h ↦ (hp h).elim), fun hr ↦ hn fun _ ↦ hr⟩⟩
    have hdiff0 : (modLSystem b hb0 hb1).phaseMeasure
        ((modLSystem b hb0 hb1).recurrentSet α \ R_poly) = 0 := by
      have hr_m : MeasurableSet ((modLSystem b hb0 hb1).recurrentSet α) := by
        rw [DissipativeSystem.recurrentSet_def]
        exact (measurableSet_of_isOpen_systemDomain
          ((modLSystem b hb0 hb1).transientSet_isOpen α)).compl
      have h1 : (modLSystem b hb0 hb1).phaseMeasure
          ((modLSystem b hb0 hb1).recurrentSet α ∩ R_poly) = 2 := by
        have hsp := measure_inter_add_sdiff (μ := (modLSystem b hb0 hb1).phaseMeasure) R_poly hr_m
        rw [hsub0, add_zero, hR_area, inter_comm] at hsp
        exact hsp
      have hsp2 := measure_inter_add_sdiff (μ := (modLSystem b hb0 hb1).phaseMeasure)
        ((modLSystem b hb0 hb1).recurrentSet α) hR_m
      rw [h1, hm_eq] at hsp2
      exact (ENNReal.add_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
        (hsp2.trans (add_zero 2).symm)
    exact measure_symmDiff_eq_zero_iff.mp (by
      rw [Set.symmDiff_def]; exact measure_union_null hdiff0 hsub0)
  have htr_eq1 : (modLSystem b hb0 hb1).phaseMeasure
      ((modLSystem b hb0 hb1).transientSet α) = 1 := by
    have hsum : (modLSystem b hb0 hb1).phaseMeasure ((modLSystem b hb0 hb1).recurrentSet α) +
        (modLSystem b hb0 hb1).phaseMeasure ((modLSystem b hb0 hb1).transientSet α) = 3 := by
      rw [DissipativeSystem.recurrentSet_def, add_comm,
        measure_add_measure_compl
          (measurableSet_of_isOpen_systemDomain ((modLSystem b hb0 hb1).transientSet_isOpen α)),
        (modLSystem b hb0 hb1).phaseMeasure_apply, Subtype.coe_image_univ,
        (modLSystem b hb0 hb1).systemDomain_def, Measure.prod_prod, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, hcard3,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
        mul_one, mul_one]
      norm_num
    rw [hm_eq, show (3 : ℝ≥0∞) = 2 + 1 by norm_num] at hsum
    exact (ENNReal.add_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp hsum
  exact ⟨hm_eq, htr_eq1, hrec_ae⟩

/-- **Remark Per-Square Recurrent Areas (`paper-ids-bcy.tex:1806–1816`)**: under the sharp
condition `2 / 3 < α < 3 / 4`, `Irrational α`, and `3 * α - 2 ≤ b < 2 * α - 1`, the recurrent set
has area `2 - 2 * α` in bottom-right square `(1, 0)`, area `2 - α⁻¹` in top-left square `(0, 1)`,
and area `2 * α + α⁻¹ - 2` in bottom-left square `(0, 0)`. -/
theorem modLSystem_remark_square_areas {α b : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4)
    (hα_irr : Irrational α) (hb_ge : 3 * α - 2 ≤ b) (hb_lt : b < 2 * α - 1) :
    let hb0 : 0 < b := by linarith
    let hb1 : b < 1 := by linarith
    let P := modLSystem b hb0 hb1
    P.phaseMeasure { p ∈ P.recurrentSet α | p.1.1 = modLSq1 } = ENNReal.ofReal (2 - 2 * α) ∧
    P.phaseMeasure { p ∈ P.recurrentSet α | p.1.1 = modLSq2 } = ENNReal.ofReal (2 - α⁻¹) ∧
    P.phaseMeasure { p ∈ P.recurrentSet α | p.1.1 = modLSq0 } =
      ENNReal.ofReal (2 * α + α⁻¹ - 2) := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hα0 : 0 < α := by linarith
  obtain ⟨hrec2, _, hrec_ae⟩ := modLSystem_repaired_areas hα_gt hα_lt hα_irr hb_ge hb_lt
  let P := modLSystem b hb0 hb1
  let R_poly : Set P.SystemDomain :=
    { p | origamiBackwardStep P.origami α p.1 ∈ modLVEdge α }
  let SqSet (c : Dynamics.lShapeRegion.squares) : Set P.SystemDomain := { p | p.1.1 = c }
  have hSq_m (c : Dynamics.lShapeRegion.squares) : MeasurableSet (SqSet c) :=
    (measurableSet_singleton c).preimage (measurable_fst.comp measurable_subtype_coe)
  have hSq_area (c : Dynamics.lShapeRegion.squares) : P.phaseMeasure (SqSet c) = 1 := by
    rw [P.phaseMeasure_apply]
    have himg : Subtype.val '' SqSet c = {c} ×ˢ (Ico 0 1 ×ˢ Ico 0 1) := by
      ext ⟨d, x, y⟩
      simp only [SqSet, mem_image, Subtype.exists, DissipativeSystem.mem_systemDomain_iff,
        mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_Ico]
      exact ⟨fun ⟨_, hdom, hc, heq⟩ ↦ by
          rcases Prod.mk.inj heq with ⟨rfl, hxy⟩
          rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
          exact ⟨hc, ⟨hdom.1, hdom.2.1⟩, ⟨hdom.2.2.1, hdom.2.2.2⟩⟩,
        fun ⟨hc, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨(d, x, y), ⟨hx0, hx1, hy0, hy1⟩, hc, rfl⟩⟩
    rw [himg, Measure.prod_prod, Measure.count_singleton, one_mul, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
  have hcongr_sq (c : Dynamics.lShapeRegion.squares) :
      P.phaseMeasure { p ∈ P.recurrentSet α | p.1.1 = c } = P.phaseMeasure (R_poly ∩ SqSet c) := by
    change P.phaseMeasure (P.recurrentSet α ∩ SqSet c) = P.phaseMeasure (R_poly ∩ SqSet c)
    exact measure_congr (hrec_ae.inter .rfl)
  have hp_sq_iff (p : P.SystemDomain) :
      p.1.1 = (P.origami.σb ^
        ⌊(flowCoord P α p).1.2 + α * (flowCoord P α p).2⌋.toNat) (flowCoord P α p).1.1 := by
    have hu := flowUnstraighten_flowCoord P α p
    rw [flowUnstraighten_def] at hu
    exact (congrArg Prod.fst hu).symm
  have hsq1 : P.phaseMeasure (R_poly ∩ SqSet modLSq1) = ENNReal.ofReal (2 - 2 * α) := by
    have hσb1_pow (k : ℕ) : (P.origami.σb ^ k) modLSq1 = modLSq1 := by
      induction k with
      | zero => rw [pow_zero, Equiv.Perm.one_apply]
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact modL_σb_1
    have hσb_eq_sq1 (c : Dynamics.lShapeRegion.squares) (k : ℕ) :
        (P.origami.σb ^ k) c = modLSq1 ↔ c = modLSq1 :=
      ⟨fun h ↦ (P.origami.σb ^ k).injective (h.trans (hσb1_pow k).symm),
       fun h ↦ h ▸ hσb1_pow k⟩
    have hpre1 : R_poly ∩ SqSet modLSq1 =
        flowCoord P α ⁻¹' (({modLSq1} ×ˢ Ico (2 * α - 1) 1) ×ˢ univ) := by
      ext p
      simp only [mem_inter_iff, R_poly, SqSet, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ,
        and_true]
      rw [hp_sq_iff p, hσb_eq_sq1, flowCoord_def]
      dsimp only
      constructor
      · rintro ⟨hV, hc1⟩
        refine ⟨hc1, ?_⟩
        rcases hV with ((h1 | h2) | h3) | h4
        · exact absurd (hc1.symm.trans h1.1) (by decide)
        · exact absurd (hc1.symm.trans h2.1) (by decide)
        · exact absurd (hc1.symm.trans h3.1) (by decide)
        · exact h4.2
      · rintro ⟨hc1, hy⟩
        exact ⟨Or.inr ⟨hc1, hy⟩, hc1⟩
    have hm1 : MeasurableSet (({modLSq1} ×ˢ Ico (2 * α - 1) 1) ×ˢ (univ : Set ℝ)) :=
      ((measurableSet_singleton modLSq1).prod measurableSet_Ico).prod MeasurableSet.univ
    have hsub1 : Ico (2 * α - 1) 1 ⊆ Ico (0 : ℝ) 1 :=
      fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
    rw [hpre1, (measurePreserving_flowCoord P hα0.le).measure_preimage hm1.nullMeasurableSet,
      Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      mul_one, Measure.prod_prod, Measure.count_singleton, one_mul,
      Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub1, Real.volume_Ico]
    congr 1; ring
  have hsq2 : P.phaseMeasure (R_poly ∩ SqSet modLSq2) = ENNReal.ofReal (2 - α⁻¹) := by
    let U2_0 : Set ((Dynamics.lShapeRegion.squares × ℝ) × ℝ) :=
      { q | q.1.1 = modLSq0 ∧ q.1.2 ∈ Ico α 1 ∧ (1 - q.1.2) / α ≤ q.2 }
    let U2_2 : Set ((Dynamics.lShapeRegion.squares × ℝ) × ℝ) :=
      { q | q.1.1 = modLSq2 ∧ q.1.2 ∈ Ico (2 * α - 1) α ∧ q.2 < (1 - q.1.2) / α }
    have hU2_0_m : MeasurableSet U2_0 := by
      have h1 : MeasurableSet { q : (Dynamics.lShapeRegion.squares × ℝ) × ℝ | q.1.1 = modLSq0 } :=
        (measurableSet_singleton modLSq0).preimage (measurable_fst.comp measurable_fst)
      have h2 : MeasurableSet { q : (Dynamics.lShapeRegion.squares × ℝ) × ℝ | q.1.2 ∈ Ico α 1 } :=
        measurableSet_Ico.preimage (measurable_snd.comp measurable_fst)
      have h3 : MeasurableSet { q : (Dynamics.lShapeRegion.squares × ℝ) × ℝ |
          (1 - q.1.2) / α ≤ q.2 } :=
        measurableSet_le ((measurable_const.sub (measurable_snd.comp measurable_fst)).div_const α)
          measurable_snd
      exact h1.inter (h2.inter h3)
    have hU2_2_m : MeasurableSet U2_2 := by
      have h1 : MeasurableSet { q : (Dynamics.lShapeRegion.squares × ℝ) × ℝ | q.1.1 = modLSq2 } :=
        (measurableSet_singleton modLSq2).preimage (measurable_fst.comp measurable_fst)
      have h2 : MeasurableSet { q : (Dynamics.lShapeRegion.squares × ℝ) × ℝ |
          q.1.2 ∈ Ico (2 * α - 1) α } :=
        measurableSet_Ico.preimage (measurable_snd.comp measurable_fst)
      have h3 : MeasurableSet { q : (Dynamics.lShapeRegion.squares × ℝ) × ℝ |
          q.2 < (1 - q.1.2) / α } :=
        measurableSet_lt measurable_snd
          ((measurable_const.sub (measurable_snd.comp measurable_fst)).div_const α)
      exact h1.inter (h2.inter h3)
    have h01_ne : modLSq0 ≠ modLSq1 := by decide
    have h02_ne : modLSq0 ≠ modLSq2 := by decide
    have h12_ne : modLSq1 ≠ modLSq2 := by decide
    have hdisj_U : Disjoint U2_0 U2_2 := disjoint_left.mpr fun q h0 h2 ↦
      h02_ne (h0.1.symm.trans h2.1)
    have hcompl_eq : SqSet modLSq2 \ R_poly = flowCoord P α ⁻¹' (U2_0 ∪ U2_2) := by
      ext p
      have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
      have hfc_y : (flowCoord P α p).1.2 ∈ Ico 0 1 := by
        rw [flowCoord_def, origamiBackwardStep_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hfc_x : (flowCoord P α p).2 ∈ Ico 0 1 := by
        rw [flowCoord_def]; exact ⟨hp_dom.1, hp_dom.2.1⟩
      have hsum_range : 0 ≤ (flowCoord P α p).1.2 + α * (flowCoord P α p).2 ∧
          (flowCoord P α p).1.2 + α * (flowCoord P α p).2 < 2 :=
        ⟨by nlinarith [hfc_y.1, hfc_x.1], by nlinarith [hfc_y.2, hfc_x.2]⟩
      dsimp only [SqSet, R_poly]
      simp only [Set.mem_sdiff, mem_ofPred_eq, mem_preimage, mem_union]
      rw [hp_sq_iff p,
        show origamiBackwardStep P.origami α p.1 = (flowCoord P α p).1 by rw [flowCoord_def]]
      set q := flowCoord P α p
      rcases modL_cases q.1.1 with hc | hc | hc
      · rw [hc]
        have hfl_cases : ⌊q.1.2 + α * q.2⌋.toNat = 1 ↔ 1 ≤ q.1.2 + α * q.2 := by
          by_cases hge1 : 1 ≤ q.1.2 + α * q.2
          · have hfl1 : ⌊q.1.2 + α * q.2⌋ = 1 :=
              Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [hsum_range.2]⟩
            simp [hfl1, hge1]
          · have hfl0 : ⌊q.1.2 + α * q.2⌋ = 0 :=
              Int.floor_eq_zero_iff.mpr ⟨hsum_range.1, not_le.mp hge1⟩
            simp [hfl0, hge1]
        have hσb_sq2 : (P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) modLSq0 = modLSq2 ↔
            1 ≤ q.1.2 + α * q.2 := by
          rw [← hfl_cases]
          by_cases h1 : ⌊q.1.2 + α * q.2⌋.toNat = 1
          · rw [h1, pow_one]; exact ⟨fun _ ↦ rfl, fun _ ↦ modL_σb_0⟩
          · have h0 : ⌊q.1.2 + α * q.2⌋.toNat = 0 := by
              have hle1 : ⌊q.1.2 + α * q.2⌋ ≤ 1 :=
                Int.le_of_lt_add_one (Int.floor_lt.mpr (by norm_num; linarith [hsum_range.2]))
              omega
            rw [h0, pow_zero, Equiv.Perm.one_apply]
            exact ⟨fun h ↦ absurd h h02_ne, fun h ↦ absurd h (by omega)⟩
        have hnotV : (modLSq0, q.1.2) ∉ modLVEdge α ↔ q.1.2 ∈ Ico α 1 := by
          rw [mem_modLVEdge_iff]
          simp only [h01_ne, h02_ne, false_and, or_false, true_and, mem_Ico, not_and, not_lt]
          exact ⟨fun h ↦ ⟨h hfc_y.1, hfc_y.2⟩, fun h _ ↦ h.1⟩
        rw [show (q.1 ∈ modLVEdge α) ↔ ((modLSq0, q.1.2) ∈ modLVEdge α) by
          rw [← hc, Prod.eta], hσb_sq2, hnotV]
        have hdiv_iff : 1 ≤ q.1.2 + α * q.2 ↔ (1 - q.1.2) / α ≤ q.2 := by
          rw [div_le_iff₀ hα0, mul_comm]; constructor <;> intro h <;> linarith
        rw [hdiv_iff]
        exact ⟨fun ⟨hdiv, hy⟩ ↦ Or.inl ⟨hc, hy, hdiv⟩,
          fun h ↦ h.elim (fun ⟨_, hy, hdiv⟩ ↦ ⟨hdiv, hy⟩)
            (fun ⟨hc2, _⟩ ↦ (h02_ne (hc.symm.trans hc2)).elim)⟩
      · rw [hc]
        have hσb1_pow (k : ℕ) : (P.origami.σb ^ k) modLSq1 = modLSq1 := by
          induction k with
          | zero => rw [pow_zero, Equiv.Perm.one_apply]
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact modL_σb_1
        rw [hσb1_pow]
        exact ⟨fun ⟨h, _⟩ ↦ (h12_ne h).elim,
          fun h ↦ h.elim (fun ⟨hc0, _⟩ ↦ (h01_ne (hc0.symm.trans hc)).elim)
            (fun ⟨hc2, _⟩ ↦ (h12_ne (hc.symm.trans hc2)).elim)⟩
      · rw [hc]
        have hσb_sq2 : (P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) modLSq2 = modLSq2 ↔
            q.1.2 + α * q.2 < 1 := by
          by_cases hlt1 : q.1.2 + α * q.2 < 1
          · have hfl0 : ⌊q.1.2 + α * q.2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hsum_range.1, hlt1⟩
            rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply]
            exact ⟨fun _ ↦ hlt1, fun _ ↦ rfl⟩
          · have hfl1 : ⌊q.1.2 + α * q.2⌋ = 1 := Int.floor_eq_iff.mpr
              ⟨by norm_num; linarith, by norm_num; linarith [hsum_range.2]⟩
            rw [hfl1, show (1 : ℤ).toNat = 1 from rfl, pow_one]
            have heq0 : P.origami.σb modLSq2 = modLSq0 := modL_σb_2
            rw [heq0]
            exact ⟨fun h ↦ absurd h h02_ne, fun h ↦ (hlt1 h).elim⟩
        have hnotV : (modLSq2, q.1.2) ∉ modLVEdge α ↔ q.1.2 ∈ Ico (2 * α - 1) α := by
          rw [mem_modLVEdge_iff]
          simp only [h02_ne.symm, h12_ne.symm, false_and, or_false, false_or, true_and, mem_Ico,
            not_or, not_and, not_lt]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 hfc_y.1, by_contra fun hge ↦
              (not_le.mpr hfc_y.2) (h2 (not_lt.mp hge))⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, fun hge ↦ (not_lt.mpr hge h2).elim⟩⟩
        rw [show (q.1 ∈ modLVEdge α) ↔ ((modLSq2, q.1.2) ∈ modLVEdge α) by
          rw [← hc, Prod.eta], hσb_sq2, hnotV]
        have hdiv_iff : q.1.2 + α * q.2 < 1 ↔ q.2 < (1 - q.1.2) / α := by
          rw [lt_div_iff₀ hα0, mul_comm]; constructor <;> intro h <;> linarith
        rw [hdiv_iff]
        exact ⟨fun ⟨hdiv, hy⟩ ↦ Or.inr ⟨hc, hy, hdiv⟩,
          fun h ↦ h.elim (fun ⟨hc0, _⟩ ↦ (h02_ne (hc0.symm.trans hc)).elim)
            (fun ⟨_, hy, hdiv⟩ ↦ ⟨hdiv, hy⟩)⟩
    let μI := volume.restrict (Ico (0 : ℝ) 1)
    let μC := ((Measure.count : Measure Dynamics.lShapeRegion.squares).prod μI).prod μI
    have hmeas_U0 : μC U2_0 =
        ∫⁻ y in Ico α 1, ENNReal.ofReal (1 - (1 - y) / α) ∂volume := by
      dsimp only [μC]
      rw [Measure.prod_apply hU2_0_m,
        lintegral_prod _ (measurable_measure_prodMk_left hU2_0_m).aemeasurable,
        lintegral_count, tsum_eq_single modLSq0 (fun c hc ↦ by
          have h0 : ∀ y : ℝ, μI (Prod.mk (c, y) ⁻¹' U2_0) = 0 := fun y ↦ by
            rw [show Prod.mk (c, y) ⁻¹' U2_0 = ∅ from
              eq_empty_of_forall_notMem fun x hx ↦ hc hx.1, measure_empty]
          simp_rw [h0]; exact lintegral_zero)]
      have hrestrict : ∫⁻ y, μI (Prod.mk (modLSq0, y) ⁻¹' U2_0) ∂μI =
          ∫⁻ y in Ico α 1, ENNReal.ofReal (1 - (1 - y) / α) ∂volume := by
        have hsub : Ico α 1 ⊆ Ico (0 : ℝ) 1 := fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
        rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ico α 1
        · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy]
          have hslice : Prod.mk (modLSq0, y) ⁻¹' U2_0 ∩ Ico 0 1 = Ico ((1 - y) / α) 1 := by
            ext x; simp only [U2_0, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ico, true_and]
            have hnn : 0 ≤ (1 - y) / α := div_nonneg (by linarith [hy.2]) hα0.le
            exact ⟨fun ⟨⟨_, hle⟩, _, hx1⟩ ↦ ⟨hle, hx1⟩,
              fun ⟨hle, hx1⟩ ↦ ⟨⟨hy, hle⟩, hnn.trans hle, hx1⟩⟩
          dsimp only [μI]
          rw [Measure.restrict_apply (measurable_prodMk_left hU2_0_m), hslice, Real.volume_Ico]
        · by_cases hy01 : y ∈ Ico (0 : ℝ) 1
          · rw [Set.indicator_of_mem hy01, Set.indicator_of_notMem hy]
            have hemp : Prod.mk (modLSq0, y) ⁻¹' U2_0 = ∅ :=
              eq_empty_of_forall_notMem fun x hx ↦ hy hx.2.1
            rw [hemp, measure_empty]
          · rw [Set.indicator_of_notMem hy01, Set.indicator_of_notMem hy]
      exact hrestrict
    have hmeas_U2 : μC U2_2 =
        ∫⁻ y in Ico (2 * α - 1) α, ENNReal.ofReal ((1 - y) / α) ∂volume := by
      dsimp only [μC]
      rw [Measure.prod_apply hU2_2_m,
        lintegral_prod _ (measurable_measure_prodMk_left hU2_2_m).aemeasurable,
        lintegral_count, tsum_eq_single modLSq2 (fun c hc ↦ by
          have h0 : ∀ y : ℝ, μI (Prod.mk (c, y) ⁻¹' U2_2) = 0 := fun y ↦ by
            rw [show Prod.mk (c, y) ⁻¹' U2_2 = ∅ from
              eq_empty_of_forall_notMem fun x hx ↦ hc hx.1, measure_empty]
          simp_rw [h0]; exact lintegral_zero)]
      have hsub : Ico (2 * α - 1) α ⊆ Ico (0 : ℝ) 1 :=
        fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Ico (2 * α - 1) α
      · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy]
        have hlt1 : (1 - y) / α < 1 := (div_lt_one hα0).mpr (by linarith [hy.1])
        have hslice : Prod.mk (modLSq2, y) ⁻¹' U2_2 ∩ Ico 0 1 = Ico 0 ((1 - y) / α) := by
          ext x; simp only [U2_2, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ico, true_and]
          exact ⟨fun ⟨⟨_, hlt⟩, hx0, _⟩ ↦ ⟨hx0, hlt⟩,
            fun ⟨hx0, hlt⟩ ↦ ⟨⟨hy, hlt⟩, hx0, hlt.trans hlt1⟩⟩
        dsimp only [μI]
        rw [Measure.restrict_apply (measurable_prodMk_left hU2_2_m), hslice, Real.volume_Ico,
          sub_zero]
      · by_cases hy01 : y ∈ Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem hy01, Set.indicator_of_notMem hy]
          have hemp : Prod.mk (modLSq2, y) ⁻¹' U2_2 = ∅ :=
            eq_empty_of_forall_notMem fun x hx ↦ hy hx.2.1
          rw [hemp, measure_empty]
        · rw [Set.indicator_of_notMem hy01, Set.indicator_of_notMem hy]
    have hshift_U0 : ∫⁻ y in Ico α 1, ENNReal.ofReal (1 - (1 - y) / α) ∂volume =
        ∫⁻ t in Ico (2 * α - 1) α, ENNReal.ofReal (t / α) ∂volume := by
      let g : ℝ → ℝ≥0∞ := (Ico α 1).indicator fun y ↦ ENNReal.ofReal (1 - (1 - y) / α)
      have hg_m : Measurable g :=
        (ENNReal.measurable_ofReal.comp
          (measurable_const.sub ((measurable_const.sub measurable_id).div_const α))).indicator
          measurableSet_Ico
      have hm_add : Measurable (fun t : ℝ ↦ t + (1 - α)) := measurable_id.add_const _
      have hmp_add : MeasurePreserving (fun t : ℝ ↦ t + (1 - α)) volume volume :=
        ⟨hm_add, Measure.ext fun s hs ↦ by
          rw [Measure.map_apply hm_add hs, measure_preimage_add_right]⟩
      rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
        ← hmp_add.lintegral_comp hg_m]
      refine lintegral_congr fun t ↦ ?_
      dsimp only [g, Function.comp_apply]
      by_cases ht : t ∈ Ico (2 * α - 1) α
      · have hy : t + (1 - α) ∈ Ico α 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem ht]
        congr 1; field_simp [hα0.ne']; ring
      · have hy : t + (1 - α) ∉ Ico α 1 := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem ht]
    have hsum_W2 : P.phaseMeasure (SqSet modLSq2 \ R_poly) = ENNReal.ofReal (α⁻¹ - 1) := by
      have hf_m : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t / α)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.div_const α)
      rw [hcompl_eq,
        (measurePreserving_flowCoord P hα0.le).measure_preimage
          (hU2_0_m.union hU2_2_m).nullMeasurableSet,
        measure_union hdisj_U hU2_2_m]
      change μC U2_0 + μC U2_2 = _
      rw [hmeas_U0, hshift_U0, hmeas_U2, ← lintegral_add_left hf_m]
      have hcongr_const : ∫⁻ t in Ico (2 * α - 1) α,
          (ENNReal.ofReal (t / α) + ENNReal.ofReal ((1 - t) / α)) ∂volume =
          ∫⁻ _ in Ico (2 * α - 1) α, ENNReal.ofReal α⁻¹ ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
        rw [← ENNReal.ofReal_add (div_nonneg (by linarith [ht.1]) hα0.le)
          (div_nonneg (by linarith [ht.2]) hα0.le)]
        congr 1; field_simp [hα0.ne']; ring
      rw [hcongr_const, setLIntegral_const, Real.volume_Ico,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hα0.le)]
      congr 1; field_simp [hα0.ne']; ring
    have hR_m : MeasurableSet R_poly := by
      have hmV := (modLVEdge_measurePreserving_and_area hα_gt hα_lt hb_ge hb_lt).1
      rw [show R_poly = flowCoord P α ⁻¹' (modLVEdge α ×ˢ univ) from by
        ext p; rw [mem_preimage, mem_prod, flowCoord_def]
        exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩]
      exact (hmV.prod MeasurableSet.univ).preimage (measurable_flowCoord P α)
    have hsp := measure_inter_add_sdiff (μ := P.phaseMeasure) (SqSet modLSq2) hR_m
    rw [inter_comm, hSq_area modLSq2, hsum_W2] at hsp
    have h1_split : (1 : ℝ≥0∞) = ENNReal.ofReal (2 - α⁻¹) + ENNReal.ofReal (α⁻¹ - 1) := by
      have hα_inv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr (by linarith)
      have hα_inv_lt2 : α⁻¹ < 2 := (inv_lt_comm₀ hα0 two_pos).mpr (by linarith)
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        show (2 - α⁻¹) + (α⁻¹ - 1) = (1 : ℝ) by ring, ENNReal.ofReal_one]
    rw [h1_split] at hsp
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsp
  rw [hcongr_sq modLSq1, hcongr_sq modLSq2, hcongr_sq modLSq0, hsq1, hsq2]
  refine ⟨rfl, rfl, ?_⟩
  have h01_ne : modLSq0 ≠ modLSq1 := by decide
  have h02_ne : modLSq0 ≠ modLSq2 := by decide
  have h12_ne : modLSq1 ≠ modLSq2 := by decide
  have hpart : R_poly = (R_poly ∩ SqSet modLSq0) ∪ (R_poly ∩ SqSet modLSq1) ∪
      (R_poly ∩ SqSet modLSq2) := by
    ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ by rcases hp with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    rcases modL_cases p.1.1 with h | h | h
    · exact Or.inl (Or.inl ⟨hp, h⟩)
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr ⟨hp, h⟩
  have hd01 : Disjoint (R_poly ∩ SqSet modLSq0) (R_poly ∩ SqSet modLSq1) :=
    disjoint_left.mpr fun p h0 h1 ↦ h01_ne (h0.2.symm.trans h1.2)
  have hd01_2 : Disjoint ((R_poly ∩ SqSet modLSq0) ∪ (R_poly ∩ SqSet modLSq1))
      (R_poly ∩ SqSet modLSq2) :=
    disjoint_left.mpr fun p h01 h2 ↦ by
      rcases h01 with h0 | h1
      · exact h02_ne (h0.2.symm.trans h2.2)
      · exact h12_ne (h1.2.symm.trans h2.2)
  have hR_m : MeasurableSet R_poly := by
    have hmV := (modLVEdge_measurePreserving_and_area hα_gt hα_lt hb_ge hb_lt).1
    rw [show R_poly = flowCoord P α ⁻¹' (modLVEdge α ×ˢ univ) from by
      ext p; rw [mem_preimage, mem_prod, flowCoord_def]
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩]
    exact (hmV.prod MeasurableSet.univ).preimage (measurable_flowCoord P α)
  have htot : P.phaseMeasure R_poly = 2 := (measure_congr hrec_ae.symm).trans hrec2
  rw [hpart, measure_union hd01_2 (hR_m.inter (hSq_m modLSq2)),
    measure_union hd01 (hR_m.inter (hSq_m modLSq1)), hsq1, hsq2] at htot
  have hα_inv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr (by linarith)
  have hα_inv_lt2 : α⁻¹ < 2 := (inv_lt_comm₀ hα0 two_pos).mpr (by linarith)
  have h0_pos : 0 ≤ 2 * α + α⁻¹ - 2 := by
    have : 0 < 2 * α ^ 2 - 2 * α + 1 := by nlinarith
    have hdiv : 0 ≤ (2 * α ^ 2 - 2 * α + 1) / α := div_nonneg this.le hα0.le
    convert hdiv using 1; field_simp [hα0.ne']; ring
  have h2_split : (2 : ℝ≥0∞) = ENNReal.ofReal (2 * α + α⁻¹ - 2) +
      ENNReal.ofReal (2 - 2 * α) + ENNReal.ofReal (2 - α⁻¹) := by
    rw [← ENNReal.ofReal_add h0_pos (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show 2 * α + α⁻¹ - 2 + (2 - 2 * α) + (2 - α⁻¹) = (2 : ℝ) by ring]
    norm_num
  rw [h2_split, add_assoc, add_assoc] at htot
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp htot

end RepairedModifiedLSurface

end Papers.arxiv_2404_00078
