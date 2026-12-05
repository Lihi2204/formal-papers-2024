module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2402_18323.CoveringEnvironments
public import Papers.arxiv_2402_18323.LocalBranchingDegree

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Figure-8 vs Double-Bridge Obstruction to Common Covering Spaces (`ex:ApplicationToTop`)

Formalizes `LeftFig8Bridge` and `RightFig8Bridges` (`fig:AppToT`, `csr5.png`) and proves via local
branching degrees and path lifting that they have neither a common covering space nor a common
covered quotient (`main.tex` L1755–1772, `arXiv:2402.18323v1`) under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

universe u₁

/-- Left 1-complex `LeftFig8Bridge` (`fig:AppToT`, `csr5.png`). -/
def leftFig8BridgeSet : Set (ℝ × ℝ) :=
  unitCircleAt (-1) ∪ unitCircleAt 1 ∪ segAt 2 3 ∪ unitCircleAt 4
/-- Carrier subtype of `leftFig8BridgeSet`. -/
abbrev LeftFig8Bridge : Type := ↥leftFig8BridgeSet
/-- Figure-8 junction `(0, 0)` of `LeftFig8Bridge`. -/
def leftOrigin : LeftFig8Bridge := ⟨(0, 0), Or.inl <| Or.inl <| Or.inl <| by norm_num⟩
@[simp] theorem leftOrigin_val : leftOrigin.1 = (0, 0) := by rfl

/-- Right 1-complex `RightFig8Bridges` (`fig:AppToT`, `csr5.png`). -/
def rightFig8BridgesSet : Set (ℝ × ℝ) :=
  unitCircleAt (-4) ∪ segAt (-3) (-2) ∪ leftFig8BridgeSet
/-- Carrier subtype of `rightFig8BridgesSet`. -/
abbrev RightFig8Bridges : Type := ↥rightFig8BridgesSet
/-- Unique degree-4 figure-8 junction `(0, 0)` of `RightFig8Bridges`. -/
def rightOrigin : RightFig8Bridges := ⟨(0, 0), Or.inr leftOrigin.2⟩
@[simp] theorem rightOrigin_val : rightOrigin.1 = (0, 0) := by rfl


instance instPolishSpaceLeftFig8Bridge : PolishSpace LeftFig8Bridge :=
  ((((isClosed_unitCircleAt (-1)).union (isClosed_unitCircleAt 1)).union
    (isClosed_segAt 2 3)).union (isClosed_unitCircleAt 4)).polishSpace

instance instPolishSpaceRightFig8Bridges : PolishSpace RightFig8Bridges :=
  (((isClosed_unitCircleAt (-4)).union (isClosed_segAt (-3) (-2))).union
    ((((isClosed_unitCircleAt (-1)).union (isClosed_unitCircleAt 1)).union
      (isClosed_segAt 2 3)).union (isClosed_unitCircleAt 4))).polishSpace


private lemma mem_seg {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ segAt a b ↔ p.1 ∈ Set.Icc a b ∧ p.2 = 0 := mem_segAt_iff a b p

private lemma isPathConnected_leftFig8BridgeSet : IsPathConnected leftFig8BridgeSet :=
  ((((isPathConnected_unitCircleAt (-1)).union (isPathConnected_unitCircleAt 1)
      ⟨(0, 0), by norm_num, by norm_num⟩).union (isPathConnected_segAt (by norm_num))
      ⟨(2, 0), Or.inr (by norm_num), by norm_num⟩).union (isPathConnected_unitCircleAt 4)
      ⟨(3, 0), Or.inr (mem_seg.2 ⟨⟨by norm_num, le_rfl⟩, rfl⟩), by norm_num⟩)

instance instPathConnectedSpaceLeftFig8Bridge : PathConnectedSpace LeftFig8Bridge :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_leftFig8BridgeSet

instance instPathConnectedSpaceRightFig8Bridges : PathConnectedSpace RightFig8Bridges :=
  isPathConnected_iff_pathConnectedSpace.1
    (((isPathConnected_unitCircleAt (-4)).union (isPathConnected_segAt (by norm_num))
        ⟨(-3, 0), by norm_num, by norm_num⟩).union isPathConnected_leftFig8BridgeSet
        ⟨(-2, 0), Or.inr (by norm_num), Or.inl <| Or.inl <| Or.inl <| by norm_num⟩)


private lemma starVec_zero_or_zero {d : ℕ} (v : ↥(StarVec d)) {a b : Fin d} (hab : a ≠ b) :
    v.1 a = 0 ∨ v.1 b = 0 := by
  by_contra h; push Not at h; exact hab (v.2.2 a b h.1 h.2)

private lemma starVec_sub_sq_lt {d : ℕ} (v : ↥(StarVec d)) (hlt : ∀ i, v.1 i < 1) {a b : Fin d}
    (hab : a ≠ b) : (v.1 a - v.1 b) ^ 2 < 1 := by
  rcases starVec_zero_or_zero v hab with h | h <;> nlinarith [v.2.1 a, v.2.1 b, hlt a, hlt b]

private lemma sqrt_one_sub_sq_mem {t : ℝ} (ht : t ^ 2 < 1) :
    0 < √(1 - t ^ 2) ∧ √(1 - t ^ 2) ≤ 1 ∧ √(1 - t ^ 2) ^ 2 + t ^ 2 = 1 :=
  ⟨Real.sqrt_pos.2 (sub_pos.2 ht), Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _)),
    by rw [Real.sq_sqrt (sub_nonneg.2 ht.le)]; ring⟩

private lemma starVec4_split (v : ↥(StarVec 4)) :
    (v.1 2 = 0 ∧ v.1 3 = 0) ∨ (v.1 0 = 0 ∧ v.1 1 = 0) := by
  by_cases h2 : v.1 2 = 0 <;> by_cases h3 : v.1 3 = 0
  · exact Or.inl ⟨h2, h3⟩
  · exact Or.inr ⟨(starVec_zero_or_zero v (by decide : (0 : Fin 4) ≠ 3)).resolve_right h3,
      (starVec_zero_or_zero v (by decide : (1 : Fin 4) ≠ 3)).resolve_right h3⟩
  · exact Or.inr ⟨(starVec_zero_or_zero v (by decide : (0 : Fin 4) ≠ 2)).resolve_right h2,
      (starVec_zero_or_zero v (by decide : (1 : Fin 4) ≠ 2)).resolve_right h2⟩
  · exact absurd (v.2.2 2 3 h2 h3) (by decide)

private def star4Dom : Set (ℝ × ℝ) :=
  (unitCircleAt (-1) ∪ unitCircleAt 1) ∩ {p | -1 < p.1 ∧ p.1 < 1}
private def star3Dom : Set (ℝ × ℝ) :=
  (unitCircleAt 1 ∪ segAt 2 3) ∩ {p | 1 < p.1 ∧ p.1 < 3}

private noncomputable def star4Chart :
    ↥star4Dom ≃ₜ ↥{v : ↥(StarVec 4) | ∀ i, v.1 i < 1} where
  toFun p := ⟨⟨if 0 ≤ p.1.1 then ![signedPair p.1.2 0, signedPair p.1.2 1, 0, 0]
    else ![0, 0, signedPair p.1.2 0, signedPair p.1.2 1],
    fun i ↦ by split_ifs <;> fin_cases i <;> simp [signedPair_nonneg],
    fun i j hi hj ↦ by
      rcases signedPair_orth p.1.2 with h | h <;> split_ifs at hi hj <;>
        fin_cases i <;> fin_cases j <;> simp_all⟩, by
    have hy2 : p.1.2 ^ 2 < 1 := by
      rcases p.2.1 with h | h <;> rw [mem_unitCircleAt_iff] at h <;> nlinarith [p.2.2.1, p.2.2.2]
    rcases abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hy2) with ⟨hlo, hhi⟩
    intro i; split_ifs <;> fin_cases i <;> simp [signedPair_apply_zero, signedPair_apply_one] <;>
      linarith⟩
  invFun v := ⟨(√(1 - (v.1.1 2 - v.1.1 3) ^ 2) - √(1 - (v.1.1 0 - v.1.1 1) ^ 2),
      v.1.1 0 - v.1.1 1 + (v.1.1 2 - v.1.1 3)), by
    obtain ⟨hp01, hl01, hs01⟩ :=
      sqrt_one_sub_sq_mem (starVec_sub_sq_lt v.1 v.2 (by decide : (0 : Fin 4) ≠ 1))
    obtain ⟨hp23, hl23, hs23⟩ :=
      sqrt_one_sub_sq_mem (starVec_sub_sq_lt v.1 v.2 (by decide : (2 : Fin 4) ≠ 3))
    have hsqrt1 : √(1 - (0 - 0 : ℝ) ^ 2) = 1 := by
      rw [sub_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
    rcases starVec4_split v.1 with ⟨h2, h3⟩ | ⟨h0, h1⟩
    · refine ⟨Or.inr ?_, by rw [h2, h3, hsqrt1]; linarith, by rw [h2, h3, hsqrt1]; linarith⟩
      rw [mem_unitCircleAt_iff, h2, h3, hsqrt1]; linarith
    · refine ⟨Or.inl ?_, by rw [h0, h1, hsqrt1]; linarith, by rw [h0, h1, hsqrt1]; linarith⟩
      rw [mem_unitCircleAt_iff, h0, h1, hsqrt1]; linarith⟩
  left_inv p := by
    ext <;> dsimp
    · by_cases hx : 0 ≤ p.1.1
      · have hp1 : p.1 ∈ unitCircleAt 1 := p.2.1.elim (fun h ↦ by
          rw [mem_unitCircleAt_iff] at h; have hy0 : p.1.2 ^ 2 = 0 := by nlinarith [p.2.2.1]
          have hx0 : p.1.1 = 0 := by nlinarith
          simp [hx0, sq_eq_zero_iff.1 hy0]) id
        rw [mem_unitCircleAt_iff] at hp1
        simp only [hx, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [signedPair_sub, show 1 - p.1.2 ^ 2 = (1 - p.1.1) ^ 2 by linarith,
          Real.sqrt_sq (by linarith [p.2.2.2])]; norm_num
      · have hp1 : p.1 ∈ unitCircleAt (-1) := p.2.1.elim id fun h ↦ by
          rw [mem_unitCircleAt_iff] at h; exfalso; nlinarith [sq_nonneg p.1.2, not_le.1 hx]
        rw [mem_unitCircleAt_iff] at hp1
        simp only [hx, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [signedPair_sub, show 1 - p.1.2 ^ 2 = (p.1.1 + 1) ^ 2 by linarith,
          Real.sqrt_sq (by linarith [p.2.2.1])]; norm_num
    · split_ifs <;> simp [signedPair_sub]
  right_inv v := by
    have hv0 := v.1.2.1; ext i; dsimp
    have hsqrt1 : √(1 - (0 - 0 : ℝ) ^ 2) = 1 := by
      rw [sub_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
    rcases starVec4_split v.1 with ⟨h2, h3⟩ | ⟨h0, h1⟩
    · have hpos : 0 ≤ √(1 - (v.1.1 2 - v.1.1 3) ^ 2) - √(1 - (v.1.1 0 - v.1.1 1) ^ 2) := by
        rw [h2, h3, hsqrt1]
        linarith [Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg (v.1.1 0 - v.1.1 1)))]
      have hs := signedPair_recover (hv0 0) (hv0 1)
        (starVec_zero_or_zero v.1 (by decide : (0 : Fin 4) ≠ 1))
      simp only [hpos, ↓reduceIte]
      rw [h2, h3, sub_zero, add_zero, hs]; fin_cases i <;> simp [h2, h3]
    · by_cases hz : v.1.1 2 = 0 ∧ v.1.1 3 = 0
      · have hzero : 0 ≤ √(1 - (v.1.1 2 - v.1.1 3) ^ 2) - √(1 - (v.1.1 0 - v.1.1 1) ^ 2) := by
          simp [h0, h1, hz.1, hz.2]
        simp only [hzero, ↓reduceIte]
        fin_cases i <;> simp [h0, h1, hz.1, hz.2]
      · have hsq : 0 < (v.1.1 2 - v.1.1 3) ^ 2 := sq_pos_iff.2 fun hsub ↦ hz <| by
          rcases starVec_zero_or_zero v.1 (by decide : (2 : Fin 4) ≠ 3) with h2 | h3 <;>
            [exact ⟨h2, by linarith⟩; exact ⟨by linarith, h3⟩]
        have hneg : ¬ (0 ≤ √(1 - (v.1.1 2 - v.1.1 3) ^ 2) - √(1 - (v.1.1 0 - v.1.1 1) ^ 2)) := by
          rw [h0, h1, hsqrt1]; exact not_le.2 (sub_lt_zero.2
            ((Real.sqrt_lt' zero_lt_one).2 (by linarith)))
        have hs := signedPair_recover (hv0 2) (hv0 3)
          (starVec_zero_or_zero v.1 (by decide : (2 : Fin 4) ≠ 3))
        simp only [hneg, ↓reduceIte]
        rw [h0, h1, sub_zero, zero_add, hs]; fin_cases i <;> simp [h0, h1]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hfst : Continuous (fun p : ↥star4Dom ↦ p.1.1) := continuous_fst.comp continuous_subtype_val
    have hsp : Continuous (fun p : ↥star4Dom ↦ signedPair p.1.2) :=
      continuous_signedPair (continuous_snd.comp continuous_subtype_val)
    apply Continuous.if_le
    · exact continuous_pi fun i ↦ by
        fin_cases i <;> dsimp <;>
          first | exact (continuous_apply 0).comp hsp | exact (continuous_apply 1).comp hsp
                | exact continuous_const
    · exact continuous_pi fun i ↦ by
        fin_cases i <;> dsimp <;>
          first | exact continuous_const | exact (continuous_apply 0).comp hsp
                | exact (continuous_apply 1).comp hsp
    · exact continuous_const
    · exact hfst
    · intro p hp
      have hy0 : p.1.2 = 0 := by
        rcases p.2.1 with h | h <;> rw [mem_unitCircleAt_iff, ← hp] at h <;>
          exact sq_eq_zero_iff.1 (by nlinarith)
      ext i; fin_cases i <;> simp [hy0]
  continuous_invFun := by
    have hc : ∀ i : Fin 4, Continuous (fun v : ↥{v : ↥(StarVec 4) | ∀ i, v.1 i < 1} ↦ v.1.1 i) :=
      fun i ↦ (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.subtype_mk
      (Continuous.prodMk ?_ (((hc 0).sub (hc 1)).add ((hc 2).sub (hc 3)))) _
    exact (Real.continuous_sqrt.comp (continuous_const.sub (((hc 2).sub (hc 3)).pow 2))).sub
      (Real.continuous_sqrt.comp (continuous_const.sub (((hc 0).sub (hc 1)).pow 2)))

private noncomputable def star3Chart :
    ↥star3Dom ≃ₜ ↥{v : ↥(StarVec 3) | ∀ i, v.1 i < 1} where
  toFun p := ⟨⟨if p.1.1 ≤ 2 then ![signedPair p.1.2 0, signedPair p.1.2 1, 0]
    else ![0, 0, p.1.1 - 2],
    fun i ↦ by
      split_ifs with h
      · fin_cases i <;> simp [signedPair_nonneg]
      · fin_cases i <;> [exact le_rfl; exact le_rfl; exact by dsimp; linarith],
    fun i j hi hj ↦ by
      rcases signedPair_orth p.1.2 with h | h <;> split_ifs at hi hj <;>
        fin_cases i <;> fin_cases j <;> simp_all⟩, by
    have hy2 : p.1.2 ^ 2 < 1 := p.2.1.elim
      (fun h ↦ by rw [mem_unitCircleAt_iff] at h; nlinarith [p.2.2.1])
      (fun h ↦ by rw [mem_segAt_iff] at h; simp [h.2])
    rcases abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hy2) with ⟨hlo, hhi⟩
    intro i; split_ifs with h
    · fin_cases i <;> simp [signedPair_apply_zero, signedPair_apply_one] <;> linarith
    · fin_cases i <;> [exact zero_lt_one; exact zero_lt_one; exact by dsimp; linarith [p.2.2.2]]⟩
  invFun v := ⟨(1 + √(1 - (v.1.1 0 - v.1.1 1) ^ 2) + v.1.1 2, v.1.1 0 - v.1.1 1), by
    have hv0 := v.1.2.1; have hlt := v.2
    by_cases h2 : v.1.1 2 = 0
    · obtain ⟨hp, hle, hsq⟩ :=
        sqrt_one_sub_sq_mem (starVec_sub_sq_lt v.1 hlt (by decide : (0 : Fin 3) ≠ 1))
      refine ⟨Or.inl ?_, by rw [h2]; linarith, by rw [h2]; linarith⟩
      rw [mem_unitCircleAt_iff, h2, add_zero, add_sub_cancel_left]; exact hsq
    · have h0 := (starVec_zero_or_zero v.1 (by decide : (0 : Fin 3) ≠ 2)).resolve_right h2
      have h1 := (starVec_zero_or_zero v.1 (by decide : (1 : Fin 3) ≠ 2)).resolve_right h2
      refine ⟨Or.inr ?_, by rw [h0, h1]; norm_num; linarith [hv0 2],
        by rw [h0, h1]; norm_num; linarith [hlt 2]⟩
      rw [mem_segAt_iff, h0, h1]; simp; constructor <;> linarith [hv0 2, hlt 2]⟩
  left_inv p := by
    ext <;> dsimp
    · by_cases hx : p.1.1 ≤ 2
      · have hp1 : p.1 ∈ unitCircleAt 1 := p.2.1.elim id fun h ↦ by
          rw [mem_segAt_iff] at h; rw [mem_unitCircleAt_iff, le_antisymm hx h.1.1, h.2]; norm_num
        rw [mem_unitCircleAt_iff] at hp1
        simp only [hx, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [signedPair_sub, show 1 - p.1.2 ^ 2 = (p.1.1 - 1) ^ 2 by linarith,
          Real.sqrt_sq (by linarith [p.2.2.1])]; ring
      · have hp2 : p.1 ∈ segAt 2 3 := p.2.1.elim (fun h ↦ by
          rw [mem_unitCircleAt_iff] at h; exfalso; nlinarith [sq_nonneg p.1.2]) id
        simp [hx]; ring
    · by_cases hx : p.1.1 ≤ 2
      · simp [hx, signedPair_sub]
      · have hp2 : p.1 ∈ segAt 2 3 := p.2.1.elim (fun h ↦ by
          rw [mem_unitCircleAt_iff] at h; exfalso; nlinarith [sq_nonneg p.1.2]) id
        simp [hx, (mem_seg.1 hp2).2]
  right_inv v := by
    have hv0 := v.1.2.1; ext i; dsimp
    by_cases h2 : v.1.1 2 = 0
    · have hle : 1 + √(1 - (v.1.1 0 - v.1.1 1) ^ 2) + v.1.1 2 ≤ 2 := by
        rw [h2, add_zero]
        linarith [Real.sqrt_le_one.2 (sub_le_self 1 (sq_nonneg (v.1.1 0 - v.1.1 1)))]
      have hs := signedPair_recover (hv0 0) (hv0 1)
        (starVec_zero_or_zero v.1 (by decide : (0 : Fin 3) ≠ 1))
      simp only [hle, ↓reduceIte]; rw [hs]; fin_cases i <;> simp [h2]
    · have h0 := (starVec_zero_or_zero v.1 (by decide : (0 : Fin 3) ≠ 2)).resolve_right h2
      have h1 := (starVec_zero_or_zero v.1 (by decide : (1 : Fin 3) ≠ 2)).resolve_right h2
      have hgt : ¬ (1 + √(1 - (v.1.1 0 - v.1.1 1) ^ 2) + v.1.1 2 ≤ 2) := by
        rw [h0, h1, sub_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
        linarith [lt_of_le_of_ne (hv0 2) (Ne.symm h2)]
      simp only [hgt, ↓reduceIte]; fin_cases i <;> simp [h0, h1]; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hfst : Continuous (fun p : ↥star3Dom ↦ p.1.1) := continuous_fst.comp continuous_subtype_val
    have hsp : Continuous (fun p : ↥star3Dom ↦ signedPair p.1.2) :=
      continuous_signedPair (continuous_snd.comp continuous_subtype_val)
    apply Continuous.if_le
    · exact continuous_pi fun i ↦ by
        fin_cases i <;> dsimp <;>
          first | exact (continuous_apply 0).comp hsp | exact (continuous_apply 1).comp hsp
                | exact continuous_const
    · exact continuous_pi fun i ↦ by
        fin_cases i <;> dsimp <;> first | exact continuous_const | exact hfst.sub continuous_const
    · exact hfst
    · exact continuous_const
    · intro p hp
      have hy0 : p.1.2 = 0 := p.2.1.elim
        (fun h ↦ by rw [mem_unitCircleAt_iff, hp] at h; exact sq_eq_zero_iff.1 (by nlinarith))
        (fun h ↦ (mem_seg.1 h).2)
      ext i; fin_cases i <;> simp [hp, hy0]
  continuous_invFun := by
    have hc : ∀ i : Fin 3, Continuous (fun v : ↥{v : ↥(StarVec 3) | ∀ i, v.1 i < 1} ↦ v.1.1 i) :=
      fun i ↦ (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ((hc 0).sub (hc 1))) _
    exact (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.sub (((hc 0).sub (hc 1)).pow 2)))).add (hc 2)

private lemma unitCircleAt_x_bounds {c : ℝ} {p : ℝ × ℝ} (h : p ∈ unitCircleAt c) :
    c - 1 ≤ p.1 ∧ p.1 ≤ c + 1 := by
  rw [mem_unitCircleAt_iff] at h; constructor <;> nlinarith [sq_nonneg p.2]

private lemma leftFig8Bridge_mem_cases {p : ℝ × ℝ} (hp : p ∈ leftFig8BridgeSet) :
    (p ∈ unitCircleAt (-1) ∧ -2 ≤ p.1 ∧ p.1 ≤ 0) ∨ (p ∈ unitCircleAt 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2) ∨
    (p ∈ segAt 2 3 ∧ 2 ≤ p.1 ∧ p.1 ≤ 3) ∨ (p ∈ unitCircleAt 4 ∧ 3 ≤ p.1 ∧ p.1 ≤ 5) := by
  rcases hp with ((h | h) | h) | h
  · have := unitCircleAt_x_bounds h; exact Or.inl ⟨h, by linarith, by linarith⟩
  · have := unitCircleAt_x_bounds h; exact Or.inr (Or.inl ⟨h, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, (mem_seg.1 h).1.1, (mem_seg.1 h).1.2⟩))
  · have := unitCircleAt_x_bounds h; exact Or.inr (Or.inr (Or.inr ⟨h, by linarith, by linarith⟩))

private lemma rightFig8Bridges_mem_cases {p : ℝ × ℝ} (hp : p ∈ rightFig8BridgesSet) :
    (p ∈ unitCircleAt (-4) ∧ p.1 ≤ -3) ∨ (p ∈ segAt (-3) (-2) ∧ -3 ≤ p.1 ∧ p.1 ≤ -2) ∨
    (p ∈ unitCircleAt (-1) ∧ -2 ≤ p.1 ∧ p.1 ≤ 0) ∨ (p ∈ unitCircleAt 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2) ∨
    (p ∈ segAt 2 3 ∧ 2 ≤ p.1 ∧ p.1 ≤ 3) ∨ (p ∈ unitCircleAt 4 ∧ 3 ≤ p.1) := by
  rcases hp with (h | h) | h
  · exact Or.inl ⟨h, by have := (unitCircleAt_x_bounds h).2; linarith⟩
  · exact Or.inr (Or.inl ⟨h, (mem_seg.1 h).1.1, (mem_seg.1 h).1.2⟩)
  · rcases leftFig8Bridge_mem_cases h with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.1, h1.2.1⟩))))

theorem hasLocalDegree_leftOrigin (k : ℕ) :
    HasLocalDegree LeftFig8Bridge leftOrigin k ↔ k = 4 := by
  have heq : leftFig8BridgeSet ∩ (Prod.fst ⁻¹' Set.Ioo (-1) 1) =
      star4Dom ∩ (Prod.fst ⁻¹' Set.Ioo (-1) 1) := by
    ext p; refine ⟨fun ⟨hp, h1⟩ ↦ ?_, fun ⟨⟨hp, _⟩, h1⟩ ↦ ⟨Or.inl (Or.inl hp), h1⟩⟩
    rcases leftFig8Bridge_mem_cases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact ⟨⟨Or.inl h, h1⟩, h1⟩ | exact ⟨⟨Or.inr h, h1⟩, h1⟩ | linarith [h1.1, h1.2]
  have hst := hasLocalDegree_starVec_lt 4 k
  have h0 : star4Chart ⟨(0, 0), Or.inl (by norm_num), by norm_num, by norm_num⟩ =
      ⟨starOrigin 4, fun _ ↦ zero_lt_one⟩ := by
    ext i; fin_cases i <;> simp [star4Chart]
  rw [← h0, HasLocalDegree.iff_of_isLocalHomeomorph star4Chart.isOpenEmbedding.isLocalHomeomorph]
    at hst
  change HasLocalDegree LeftFig8Bridge ⟨(0, 0), leftOrigin.2⟩ k ↔ k = 4
  exact (hasLocalDegree_of_inter_eq (isOpen_Ioo.preimage continuous_fst) heq
    (by change (0 : ℝ) ∈ Set.Ioo (-1) 1; norm_num) leftOrigin.2
    ⟨Or.inl (by norm_num), by norm_num, by norm_num⟩ k).trans hst

theorem not_hasLocalDegree_leftCircle_three (p : LeftFig8Bridge) (hp : p.1.1 ≤ 0) :
    ¬ HasLocalDegree LeftFig8Bridge p 3 := by
  rcases eq_or_lt_of_le hp with hx0 | hxneg
  · have hp0 : p = leftOrigin := by
      rcases leftFig8Bridge_mem_cases p.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        [rw [mem_unitCircleAt_iff, hx0] at h; rw [mem_unitCircleAt_iff, hx0] at h;
          linarith; linarith] <;>
        exact Subtype.ext (Prod.ext hx0 (sq_eq_zero_iff.1 (by nlinarith)) |>.trans
          leftOrigin_val.symm)
    rw [hp0, hasLocalDegree_leftOrigin]; decide
  · have heq : leftFig8BridgeSet ∩ {q | q.1 < 0} = unitCircleAt (-1) ∩ {q | q.1 < 0} := by
      ext q; refine ⟨fun ⟨hq, hq0⟩ ↦ ?_, fun ⟨hq, hq0⟩ ↦ ⟨Or.inl (Or.inl (Or.inl hq)), hq0⟩⟩
      change q.1 < 0 at hq0
      rcases leftFig8Bridge_mem_cases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        [exact ⟨h, hq0⟩; linarith; linarith; linarith]
    have hc : p.1 ∈ unitCircleAt (-1) := (heq ▸ Set.mem_inter p.2 hxneg).1
    rw [hasLocalDegree_of_inter_eq (isOpen_lt continuous_fst continuous_const) heq hxneg p.2 hc 3,
      hasLocalDegree_unitCircleAt]; decide

theorem hasLocalDegree_rightOrigin (k : ℕ) :
    HasLocalDegree RightFig8Bridges rightOrigin k ↔ k = 4 := by
  have heq : rightFig8BridgesSet ∩ (Prod.fst ⁻¹' Set.Ioo (-1) 1) =
      leftFig8BridgeSet ∩ (Prod.fst ⁻¹' Set.Ioo (-1) 1) := by
    ext p; refine ⟨fun ⟨hp, h1⟩ ↦ ?_, fun ⟨hp, h1⟩ ↦ ⟨Or.inr hp, h1⟩⟩
    rcases rightFig8Bridges_mem_cases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · linarith [h1.1]
    · linarith [h1.1]
    · exact ⟨Or.inl (Or.inl (Or.inl h)), h1⟩
    · exact ⟨Or.inl (Or.inl (Or.inr h)), h1⟩
    · linarith [h1.2]
    · linarith [h1.2]
  change HasLocalDegree RightFig8Bridges ⟨(0, 0), rightOrigin.2⟩ k ↔ k = 4
  refine (hasLocalDegree_of_inter_eq (isOpen_Ioo.preimage continuous_fst) heq
    (by change (0 : ℝ) ∈ Set.Ioo (-1) 1; norm_num) rightOrigin.2 leftOrigin.2 k).trans ?_
  change HasLocalDegree LeftFig8Bridge leftOrigin k ↔ k = 4
  exact hasLocalDegree_leftOrigin k

private lemma mem_rightFig8Bridges_negX {p : ℝ × ℝ} (hp : p ∈ rightFig8BridgesSet) :
    (-p.1, p.2) ∈ rightFig8BridgesSet := by
  rcases rightFig8Bridges_mem_cases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inr (Or.inr (by rw [mem_unitCircleAt_iff] at h ⊢; linarith))
  · exact Or.inr (Or.inl (Or.inr (mem_seg.2 ⟨⟨by linarith [(mem_seg.1 h).1.1],
      by linarith [(mem_seg.1 h).1.2]⟩, (mem_seg.1 h).2⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (by rw [mem_unitCircleAt_iff] at h ⊢; linarith))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (by rw [mem_unitCircleAt_iff] at h ⊢; linarith))))
  · exact Or.inl (Or.inr (mem_seg.2 ⟨⟨by linarith [(mem_seg.1 h).1.1],
      by linarith [(mem_seg.1 h).1.2]⟩, (mem_seg.1 h).2⟩))
  · exact Or.inl (Or.inl (by rw [mem_unitCircleAt_iff] at h ⊢; linarith))

private def negXRight : RightFig8Bridges ≃ₜ RightFig8Bridges :=
  ⟨⟨fun p ↦ ⟨(-p.1.1, p.1.2), mem_rightFig8Bridges_negX p.2⟩,
    fun p ↦ ⟨(-p.1.1, p.1.2), mem_rightFig8Bridges_negX p.2⟩,
    fun _ ↦ Subtype.ext (Prod.ext (neg_neg _) rfl),
    fun _ ↦ Subtype.ext (Prod.ext (neg_neg _) rfl)⟩,
    ((continuous_fst.comp continuous_subtype_val).neg.prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _,
    ((continuous_fst.comp continuous_subtype_val).neg.prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem rightFig8Bridges_hasLocalDegree_iff (p : RightFig8Bridges) (k : ℕ) :
    HasLocalDegree RightFig8Bridges p k ↔
      (p.1 = (0, 0) ∧ k = 4) ∨
      ((p.1 = (-3, 0) ∨ p.1 = (-2, 0) ∨ p.1 = (2, 0) ∨ p.1 = (3, 0)) ∧ k = 3) ∨
      (p.1 ≠ (0, 0) ∧ p.1 ≠ (-3, 0) ∧ p.1 ≠ (-2, 0) ∧ p.1 ≠ (2, 0) ∧ p.1 ≠ (3, 0) ∧ k = 2) := by
  have hnonneg : ∀ q : RightFig8Bridges, 0 ≤ q.1.1 → (HasLocalDegree RightFig8Bridges q k ↔
      (q.1 = (0, 0) ∧ k = 4) ∨ ((q.1 = (2, 0) ∨ q.1 = (3, 0)) ∧ k = 3) ∨
      (q.1 ≠ (0, 0) ∧ q.1 ≠ (2, 0) ∧ q.1 ≠ (3, 0) ∧ k = 2)) := by
    intro q hq0
    have hq2m : (2, 0) ∈ rightFig8BridgesSet :=
      Or.inr (Or.inl (Or.inr (mem_seg.2 ⟨⟨le_rfl, by norm_num⟩, rfl⟩)))
    have hstar3 : HasLocalDegree RightFig8Bridges ⟨(2, 0), hq2m⟩ k ↔ k = 3 := by
      have heq : rightFig8BridgesSet ∩ (Prod.fst ⁻¹' Set.Ioo 1 3) =
          star3Dom ∩ (Prod.fst ⁻¹' Set.Ioo 1 3) := by
        ext r; refine ⟨fun ⟨hr, h1⟩ ↦ ?_, fun ⟨⟨hr, _⟩, h1⟩ ↦ ?_⟩
        · rcases rightFig8Bridges_mem_cases hr with
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> try linarith [h1.1, h1.2]
          · exact ⟨⟨Or.inl h, h1⟩, h1⟩
          · exact ⟨⟨Or.inr h, h1⟩, h1⟩
        · exact hr.elim (fun h ↦ ⟨Or.inr (Or.inl (Or.inl (Or.inr h))), h1⟩)
            fun h ↦ ⟨Or.inr (Or.inl (Or.inr h)), h1⟩
      have hst := hasLocalDegree_starVec_lt 3 k
      have h20 : star3Chart ⟨(2, 0), Or.inr (mem_seg.2 ⟨⟨le_rfl, by norm_num⟩, rfl⟩),
          by norm_num, by norm_num⟩ = ⟨starOrigin 3, fun _ ↦ zero_lt_one⟩ := by
        ext i; fin_cases i <;> simp [star3Chart]
      rw [← h20,
        HasLocalDegree.iff_of_isLocalHomeomorph star3Chart.isOpenEmbedding.isLocalHomeomorph]
        at hst
      exact (hasLocalDegree_of_inter_eq (isOpen_Ioo.preimage continuous_fst) heq
        (by change (2 : ℝ) ∈ Set.Ioo 1 3; norm_num) hq2m
        ⟨Or.inr (mem_seg.2 ⟨⟨le_rfl, by norm_num⟩, rfl⟩), by norm_num, by norm_num⟩ k).trans
          hst
    have hdeg2 : ∀ {U B : Set (ℝ × ℝ)}, IsOpen U → q.1 ∈ U →
        rightFig8BridgesSet ∩ U = B ∩ U → (∀ hqB : q.1 ∈ B, HasLocalDegree ↥B ⟨q.1, hqB⟩ k ↔
          k = 2) → q.1 ≠ (0, 0) → q.1 ≠ (2, 0) → q.1 ≠ (3, 0) →
        (HasLocalDegree RightFig8Bridges q k ↔ (q.1 = (0, 0) ∧ k = 4) ∨
          ((q.1 = (2, 0) ∨ q.1 = (3, 0)) ∧ k = 3) ∨
          (q.1 ≠ (0, 0) ∧ q.1 ≠ (2, 0) ∧ q.1 ≠ (3, 0) ∧ k = 2)) := by
      intro U B hUo hqU heq hB h0 h2 h3
      have hqB : q.1 ∈ B := (heq ▸ Set.mem_inter q.2 hqU).1
      rw [hasLocalDegree_of_inter_eq hUo heq hqU q.2 hqB k, hB hqB]
      simp [h0, h2, h3]
    rcases eq_or_lt_of_le hq0 with h0 | hpos
    · have hq00 : q = rightOrigin := by
        rcases rightFig8Bridges_mem_cases q.2 with
            ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> try linarith
        · rw [mem_unitCircleAt_iff, ← h0] at h
          exact Subtype.ext (Prod.ext h0.symm (sq_eq_zero_iff.1 (by nlinarith)) |>.trans
            rightOrigin_val.symm)
        · rw [mem_unitCircleAt_iff, ← h0] at h
          exact Subtype.ext (Prod.ext h0.symm (sq_eq_zero_iff.1 (by nlinarith)) |>.trans
            rightOrigin_val.symm)
      rw [hq00, hasLocalDegree_rightOrigin]; simp
    · rcases lt_trichotomy q.1.1 2 with hlt2 | heq2 | hgt2
      · refine hdeg2 (isOpen_Ioo.preimage continuous_fst) ⟨hpos, hlt2⟩ ?_
          (fun hqB ↦ hasLocalDegree_unitCircleAt 1 ⟨q.1, hqB⟩ k)
          (fun h ↦ by rw [h] at hpos; norm_num at hpos)
          (fun h ↦ by rw [h] at hlt2; norm_num at hlt2)
          (fun h ↦ by rw [h] at hlt2; norm_num at hlt2)
        ext r; refine ⟨fun ⟨hr, h0⟩ ↦ ?_, fun ⟨hr, h0⟩ ↦ ⟨Or.inr (Or.inl (Or.inl (Or.inr hr))), h0⟩⟩
        rcases rightFig8Bridges_mem_cases hr with
            ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> try linarith [h0.1, h0.2]
        exact ⟨h, h0⟩
      · have hq2 : q = ⟨(2, 0), hq2m⟩ := Subtype.ext (by
          rcases rightFig8Bridges_mem_cases q.2 with
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> try linarith
          · rw [mem_unitCircleAt_iff, heq2] at h
            exact Prod.ext heq2 (sq_eq_zero_iff.1 (by nlinarith))
          · exact Prod.ext heq2 (mem_seg.1 h).2)
        rw [hq2, hstar3]; simp
      · rcases lt_trichotomy q.1.1 3 with hlt3 | heq3 | hgt3
        · refine hdeg2 (isOpen_Ioo.preimage continuous_fst) ⟨hgt2, hlt3⟩ ?_
            (fun hqB ↦ hasLocalDegree_segAt ⟨q.1, hqB⟩ hgt2 hlt3 k)
            (fun h ↦ by rw [h] at hpos; norm_num at hpos)
            (fun h ↦ by rw [h] at hgt2; norm_num at hgt2)
            (fun h ↦ by rw [h] at hlt3; norm_num at hlt3)
          ext r; refine ⟨fun ⟨hr, h2⟩ ↦ ?_, fun ⟨hr, h2⟩ ↦ ⟨Or.inr (Or.inl (Or.inr hr)), h2⟩⟩
          rcases rightFig8Bridges_mem_cases hr with
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> try linarith [h2.1, h2.2]
          exact ⟨h, h2⟩
        · have hq3 : q.1 = (3, 0) := by
            rcases rightFig8Bridges_mem_cases q.2 with
                ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try linarith
            · exact Prod.ext heq3 (mem_seg.1 h).2
            · rw [mem_unitCircleAt_iff, heq3] at h
              exact Prod.ext heq3 (sq_eq_zero_iff.1 (by nlinarith))
          have hflip : ∀ r ∈ rightFig8BridgesSet ∩ Prod.fst ⁻¹' Set.Ioo 1 4,
              (5 - r.1, r.2) ∈ rightFig8BridgesSet ∩ Prod.fst ⁻¹' Set.Ioo 1 4 := by
            rintro r ⟨hr, hr1, hr4⟩; refine ⟨?_, by linarith, by linarith⟩
            rcases rightFig8Bridges_mem_cases hr with
                ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hc, _⟩ | ⟨hs, _⟩ | ⟨hc, _⟩ <;> try linarith
            · exact Or.inr (Or.inr (by rw [mem_unitCircleAt_iff] at hc ⊢; dsimp; linarith))
            · exact Or.inr (Or.inl (Or.inr (mem_seg.2 ⟨⟨by linarith, by linarith⟩,
                (mem_seg.1 hs).2⟩)))
            · exact Or.inr (Or.inl (Or.inl (Or.inr (by
                rw [mem_unitCircleAt_iff] at hc ⊢; dsimp; linarith))))
          have hdeg := hasLocalDegree_of_open_equiv (isOpen_Ioo.preimage continuous_fst)
            (isOpen_Ioo.preimage continuous_fst) (fun r ↦ (5 - r.1, r.2))
            (fun r ↦ (5 - r.1, r.2)) ((continuous_const.sub continuous_fst).prodMk continuous_snd)
            ((continuous_const.sub continuous_fst).prodMk continuous_snd) hflip hflip
            (fun r _ ↦ Prod.ext (by ring) rfl) (fun r _ ↦ Prod.ext (by ring) rfl)
            (by change q.1.1 ∈ Set.Ioo 1 4; rw [hq3]; norm_num) q.2
            (hpB := (hflip q.1 ⟨q.2, by change q.1.1 ∈ Set.Ioo 1 4; rw [hq3]; norm_num⟩).1) k
          have h2eq : (⟨(5 - q.1.1, q.1.2), (hflip q.1 ⟨q.2,
              by change q.1.1 ∈ Set.Ioo 1 4; rw [hq3]; norm_num⟩).1⟩ : RightFig8Bridges) =
              ⟨(2, 0), hq2m⟩ := by ext <;> simp [hq3]; norm_num
          rw [hdeg, h2eq, hstar3]; simp [hq3]
        · refine hdeg2 (isOpen_lt continuous_const continuous_fst) hgt3 ?_
            (fun hqB ↦ hasLocalDegree_unitCircleAt 4 ⟨q.1, hqB⟩ k)
            (fun h ↦ by rw [h] at hpos; norm_num at hpos)
            (fun h ↦ by rw [h] at hgt3; norm_num at hgt3)
            (fun h ↦ by rw [h] at hgt3; norm_num at hgt3)
          ext r; refine ⟨fun ⟨hr, h3⟩ ↦ ?_, fun ⟨hr, h3⟩ ↦ ⟨Or.inr (Or.inr hr), h3⟩⟩
          change 3 < r.1 at h3
          rcases rightFig8Bridges_mem_cases hr with
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> try linarith
          exact ⟨h, h3⟩
  rcases le_total 0 p.1.1 with hp0 | hp0
  · refine (hnonneg p hp0).trans ?_
    have hn : p.1 ≠ (-3, 0) ∧ p.1 ≠ (-2, 0) :=
      ⟨fun h ↦ by rw [h] at hp0; norm_num at hp0, fun h ↦ by rw [h] at hp0; norm_num at hp0⟩
    simp [hn]
  · rw [← HasLocalDegree.iff_of_isLocalHomeomorph negXRight.isOpenEmbedding.isLocalHomeomorph p k,
      hnonneg (negXRight p) (neg_nonneg.2 hp0)]
    have hneg : ∀ a b : ℝ, (negXRight p).1 = (a, b) ↔ p.1 = (-a, b) := fun a b ↦ by
      simp [negXRight, Prod.ext_iff, neg_eq_iff_eq_neg]
    have hppos : p.1 ≠ (2, 0) ∧ p.1 ≠ (3, 0) :=
      ⟨fun h ↦ by rw [h] at hp0; norm_num at hp0, fun h ↦ by rw [h] at hp0; norm_num at hp0⟩
    simp only [hneg, neg_zero, hppos, or_false, ne_eq, not_false_eq_true, true_and]; tauto

theorem rightFig8Bridges_hasLocalDegree_four_iff (p : RightFig8Bridges) :
    HasLocalDegree RightFig8Bridges p 4 ↔ p = rightOrigin := by
  rw [rightFig8Bridges_hasLocalDegree_iff]; constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩) <;>
      first | exact Subtype.ext (h.trans rightOrigin_val.symm) | norm_num at h
  · rintro rfl; exact Or.inl ⟨rightOrigin_val, rfl⟩

theorem rightFig8Bridges_hasLocalDegree_three_iff (p : RightFig8Bridges) :
    HasLocalDegree RightFig8Bridges p 3 ↔
      p.1 = (-3, 0) ∨ p.1 = (-2, 0) ∨ p.1 = (2, 0) ∨ p.1 = (3, 0) := by
  rw [rightFig8Bridges_hasLocalDegree_iff]; constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, h⟩) <;> first | exact h | norm_num at h
  · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)


/-- Unbounded locally injective branch on the leftmost loop of `LeftFig8Bridge`. -/
noncomputable def gammaLeftPath (t : ℝ≥0) : LeftFig8Bridge :=
  ⟨(-1 + Real.cos t, Real.sin t), Or.inl <| Or.inl <| Or.inl <| by
    rw [mem_unitCircleAt_iff]; nlinarith [Real.sin_sq_add_cos_sq (t : ℝ)]⟩

theorem gammaLeftPath_locallyInjective : LocallyInjectivePath gammaLeftPath := by
  rw [locallyInjectivePath_iff]
  refine ⟨Continuous.subtype_mk ((continuous_const.add (Real.continuous_cos.comp
    NNReal.continuous_coe)).prodMk (Real.continuous_sin.comp NNReal.continuous_coe)) _, fun t ↦ ?_⟩
  refine ⟨Metric.ball t 1, Metric.ball_mem_nhds t one_pos, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_⟩
  have hlt : |(t₁ : ℝ) - t₂| < Real.pi := by
    rw [Metric.mem_ball] at ht₁; rw [Metric.mem_ball, dist_comm] at ht₂
    have h2 : dist t₁ t₂ < 2 := (dist_triangle t₁ t t₂).trans_lt (by linarith)
    rw [NNReal.dist_eq] at h2; linarith [Real.pi_gt_three]
  have hc : Real.cos t₁ = Real.cos t₂ := by
    have := congrArg (fun p : LeftFig8Bridge ↦ p.1.1) heq; dsimp [gammaLeftPath] at this; linarith
  have hs : Real.sin t₁ = Real.sin t₂ := congrArg (fun p : LeftFig8Bridge ↦ p.1.2) heq
  have hcos1 : Real.cos |(t₁ : ℝ) - t₂| = Real.cos 0 := by
    rw [Real.cos_abs, Real.cos_sub, hc, hs, Real.cos_zero]
    nlinarith [Real.sin_sq_add_cos_sq (t₂ : ℝ)]
  exact Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 (Real.strictAntiOn_cos.injOn
    ⟨abs_nonneg _, hlt.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ hcos1)))

theorem gammaLeftPath_hits_origin (k : ℕ) :
    gammaLeftPath ⟨2 * Real.pi * k, by positivity⟩ = leftOrigin := by
  ext
  · change -1 + Real.cos (2 * Real.pi * k) = leftOrigin.1.1
    rw [leftOrigin_val, show (2 * Real.pi * k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]; norm_num
  · change Real.sin (2 * Real.pi * k) = leftOrigin.1.2
    rw [leftOrigin_val, show (2 * Real.pi * k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]

theorem gammaLeftPath_avoids_three (t : ℝ≥0) :
    ¬ HasLocalDegree LeftFig8Bridge (gammaLeftPath t) 3 :=
  not_hasLocalDegree_leftCircle_three _ (by
    dsimp [gammaLeftPath]; linarith [Real.cos_le_one (t : ℝ)])

theorem gammaLeftPath_length_unbounded (L : ℝ) :
    ∃ T : ℝ≥0, ENNReal.ofReal L < planeBranchLength gammaLeftPath T := by
  let n : ℕ := Nat.floor (max L 0) + 1
  let T : ℝ≥0 := ⟨n * (Real.pi / 2), by positivity⟩
  refine ⟨T, ?_⟩
  let u : ℕ → ℝ≥0 := fun i ↦ ⟨min i n * (Real.pi / 2), by positivity⟩
  have hu : Monotone u := fun i j hij ↦ Subtype.coe_le_coe.1 <| by dsimp [u]; gcongr
  have hus : ∀ i, u i ∈ Set.Icc 0 T := fun i ↦ ⟨bot_le, Subtype.coe_le_coe.1 <| by
    dsimp [u, T]; gcongr; exact min_le_right _ _⟩
  have hsum : (n : ℝ≥0∞) ≤ planeBranchLength gammaLeftPath T := by
    rw [planeBranchLength_def]
    refine le_trans ?_ (eVariationOn.sum_le (f := fun t : ℝ≥0 ↦
      (⟨(gammaLeftPath t).1.1, (gammaLeftPath t).1.2⟩ : ℂ)) (n := n) hu hus)
    have h1 : ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range n, edist
        (⟨(gammaLeftPath (u (i + 1))).1.1, (gammaLeftPath (u (i + 1))).1.2⟩ : ℂ)
        (⟨(gammaLeftPath (u i)).1.1, (gammaLeftPath (u i)).1.2⟩ : ℂ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [edist_dist, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal; rw [Complex.dist_eq_re_im]
      have hmi : (u i : ℝ) = i * (Real.pi / 2) := by
        dsimp [u]; exact congrArg (· * (Real.pi / 2)) (congrArg Nat.cast (min_eq_left hi.le))
      have hmi1 : (u (i + 1) : ℝ) = i * (Real.pi / 2) + Real.pi / 2 := by
        change ((min (i + 1) n : ℕ) : ℝ) * (Real.pi / 2) = _
        rw [min_eq_left hi]; push_cast; ring
      dsimp [gammaLeftPath]; rw [hmi, hmi1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      have hsq : (-1 + -Real.sin (i * (Real.pi / 2)) -
          (-1 + Real.cos (i * (Real.pi / 2)))) ^ 2 +
          (Real.cos (i * (Real.pi / 2)) - Real.sin (i * (Real.pi / 2))) ^ 2 = 2 := by
        nlinarith [Real.sin_sq_add_cos_sq ((i : ℝ) * (Real.pi / 2))]
      rw [hsq, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    simpa using h1
  have hLn : L < (n : ℝ) := lt_of_le_of_lt (le_max_left L 0)
    (by dsimp [n]; push_cast; exact Nat.lt_floor_add_one (max L 0))
  calc ENNReal.ofReal L < ENNReal.ofReal (n : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.2 (Nat.succ_pos _))).2 hLn
    _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
    _ ≤ planeBranchLength gammaLeftPath T := hsum

/-- Unit-speed loop on the leftmost loop of `LeftFig8Bridge` based at `leftOrigin`. -/
noncomputable def gammaLeftLoop : C(I, LeftFig8Bridge) :=
  ⟨fun s ↦ gammaLeftPath
      ⟨2 * Real.pi * s, mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) s.2.1⟩,
    gammaLeftPath_locallyInjective.continuous.comp
      (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)⟩

theorem gammaLeftLoop_zero : gammaLeftLoop 0 = leftOrigin := by
  simpa [gammaLeftLoop] using gammaLeftPath_hits_origin 0
theorem gammaLeftLoop_one : gammaLeftLoop 1 = leftOrigin := by
  simpa [gammaLeftLoop] using gammaLeftPath_hits_origin 1
theorem gammaLeftLoop_locallyInjective : LocallyInjectiveUnitPath gammaLeftLoop := by
  rw [locallyInjectiveUnitPath_iff]; intro s
  let φ : I → ℝ≥0 := fun t ↦
    ⟨2 * Real.pi * t, mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) t.2.1⟩
  obtain ⟨U, hU, hUinj⟩ := gammaLeftPath_locallyInjective.injOn (φ s)
  refine ⟨φ ⁻¹' U, (Continuous.subtype_mk (continuous_const.mul
    continuous_subtype_val) _).continuousAt.preimage_mem_nhds hU, fun a ha b hb hab ↦ ?_⟩
  exact Subtype.ext (mul_left_cancel₀ (by positivity) (congrArg NNReal.toReal (hUinj ha hb hab)))
theorem gammaLeftLoop_avoids_three (s : I) :
    ¬ HasLocalDegree LeftFig8Bridge (gammaLeftLoop s) 3 := gammaLeftPath_avoids_three _

private lemma rightFig8Bridges_avoids_three_bounds {γ : C(I, RightFig8Bridges)}
    (h0 : γ 0 = rightOrigin) (hno : ∀ s : I, ¬ HasLocalDegree RightFig8Bridges (γ s) 3)
    (s : I) : -2 < (γ s).1.1 ∧ (γ s).1.1 < 2 := by
  let S : Set I := {t | -2 < (γ t).1.1 ∧ (γ t).1.1 < 2}
  have hfx : Continuous fun t : I ↦ (γ t).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
  have hne : ∀ t : I, (γ t).1.1 ≠ -2 ∧ (γ t).1.1 ≠ 2 := fun t ↦ by
    have hn3 := hno t; rw [rightFig8Bridges_hasLocalDegree_three_iff] at hn3
    rcases rightFig8Bridges_mem_cases (γ t).2 with
        ⟨_, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;>
      constructor <;> intro heq <;> apply hn3 <;> try (exfalso; linarith)
    · exact Or.inr (Or.inl (Prod.ext heq (mem_seg.1 h).2))
    · rw [mem_unitCircleAt_iff, heq] at h
      exact Or.inr (Or.inl (Prod.ext heq (sq_eq_zero_iff.1 (by nlinarith))))
    · rw [mem_unitCircleAt_iff, heq] at h
      exact Or.inr (Or.inr (Or.inl (Prod.ext heq (sq_eq_zero_iff.1 (by nlinarith)))))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext heq (mem_seg.1 h).2)))
  have hSc : IsClopen S := by
    refine ⟨isOpen_compl_iff.1 ?_,
      (isOpen_lt continuous_const hfx).inter (isOpen_lt hfx continuous_const)⟩
    have hcomp : Sᶜ = {t : I | (γ t).1.1 < -2 ∨ 2 < (γ t).1.1} := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, not_and, not_lt]
      refine ⟨fun h ↦ ?_, fun h h2 ↦ h.elim (fun h1 ↦ (lt_asymm h1 h2).elim) le_of_lt⟩
      rcases le_total (γ t).1.1 (-2) with h2 | h2
      · exact Or.inl (lt_of_le_of_ne h2 (hne t).1)
      · exact Or.inr (lt_of_le_of_ne (h (lt_of_le_of_ne h2 (hne t).1.symm)) (hne t).2.symm)
    rw [hcomp]; exact (isOpen_lt hfx continuous_const).union (isOpen_lt continuous_const hfx)
  have hS0 : (0 : I) ∈ S := by simp [S, h0, rightOrigin]
  have hSu : S = Set.univ := hSc.eq_univ ⟨0, hS0⟩
  have hs : s ∈ S := hSu ▸ Set.mem_univ s
  exact hs

private lemma rightFig8Bridges_eq_of_x_eq_y_sign {p q : RightFig8Bridges}
    (hp : -2 < p.1.1 ∧ p.1.1 < 2) (hq : -2 < q.1.1 ∧ q.1.1 < 2)
    (hx : p.1.1 = q.1.1) (hy : 0 < p.1.2 * q.1.2 ∨ (p.1.1 = 0 ∧ q.1.1 = 0)) : p = q := by
  have hcirc : ∀ r : RightFig8Bridges, -2 < r.1.1 ∧ r.1.1 < 2 →
      (0 ≤ r.1.1 → r.1 ∈ unitCircleAt 1) ∧ (r.1.1 ≤ 0 → r.1 ∈ unitCircleAt (-1)) := by
    intro r ⟨h1, h2⟩; constructor <;> intro hr <;>
      rcases rightFig8Bridges_mem_cases r.2 with
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try linarith
    · rw [mem_unitCircleAt_iff] at h ⊢; have : r.1.1 = 0 := by linarith
      rw [this] at h ⊢; nlinarith
    · exact h
    · exact h
    · rw [mem_unitCircleAt_iff] at h ⊢; have : r.1.1 = 0 := by linarith
      rw [this] at h ⊢; nlinarith
  rcases hy with hy | ⟨hx0, _⟩
  · have hysq : p.1.2 ^ 2 = q.1.2 ^ 2 := by
      rcases le_total 0 p.1.1 with hp0 | hp0
      · have hp1 := (hcirc p hp).1 hp0; have hq1 := (hcirc q hq).1 (hx ▸ hp0)
        rw [mem_unitCircleAt_iff] at hp1 hq1; rw [hx] at hp1; linarith
      · have hp1 := (hcirc p hp).2 hp0; have hq1 := (hcirc q hq).2 (hx ▸ hp0)
        rw [mem_unitCircleAt_iff] at hp1 hq1; rw [hx] at hp1; linarith
    rcases mul_self_eq_mul_self_iff.1
        (by nlinarith [sq p.1.2, sq q.1.2] : p.1.2 * p.1.2 = q.1.2 * q.1.2) with heq | heq
    · exact Subtype.ext (Prod.ext hx heq)
    · exfalso; rw [heq] at hy; nlinarith [sq_nonneg q.1.2]
  · have hp0 := (hcirc p hp).1 (le_of_eq hx0.symm)
    have hq0 := (hcirc q hq).1 (le_of_eq (hx ▸ hx0).symm)
    rw [mem_unitCircleAt_iff, hx0] at hp0; rw [mem_unitCircleAt_iff, ← hx, hx0] at hq0
    exact Subtype.ext (Prod.ext (by linarith) (by
      rw [sq_eq_zero_iff.1 (by nlinarith : p.1.2 ^ 2 = 0),
        sq_eq_zero_iff.1 (by nlinarith : q.1.2 ^ 2 = 0)]))

private lemma rightFig8Bridges_no_pos_localMax_posX {γ : C(I, RightFig8Bridges)}
    (hloc : LocallyInjectiveUnitPath γ) (hbnd : ∀ s : I, -2 < (γ s).1.1 ∧ (γ s).1.1 < 2)
    {s₀ : I} (hs0 : (s₀ : ℝ) ≠ 0) (hs1 : (s₀ : ℝ) ≠ 1) (hxpos : 0 < (γ s₀).1.1)
    {U : Set I} (hU : U ∈ 𝓝 s₀) (hmax : ∀ s ∈ U, |(γ s).1.1| ≤ |(γ s₀).1.1|) : False := by
  have hy0 : (γ s₀).1.2 ≠ 0 := by
    rcases rightFig8Bridges_mem_cases (γ s₀).2 with
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hc, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      try linarith [(hbnd s₀).1, (hbnd s₀).2]
    rw [mem_unitCircleAt_iff] at hc; intro hy; rw [hy] at hc
    rcases mul_self_eq_mul_self_iff.1
        (by nlinarith : ((γ s₀).1.1 - 1) * ((γ s₀).1.1 - 1) = 1 * 1) with h | h <;>
      linarith [(hbnd s₀).2]
  obtain ⟨W, hW, hWinj⟩ := hloc.injOn s₀
  let V : Set I := {s | 0 < (γ s).1.1 ∧ 0 < (γ s).1.2 * (γ s₀).1.2}
  have hVo : IsOpen V := (isOpen_lt continuous_const
    (continuous_fst.comp (continuous_subtype_val.comp γ.continuous))).inter
    (isOpen_lt continuous_const
      ((continuous_snd.comp (continuous_subtype_val.comp γ.continuous)).mul continuous_const))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hU hW) (hVo.mem_nhds ⟨hxpos, mul_self_pos.2 hy0⟩))
  let r : ℝ := min (δ / 2) (min (s₀ : ℝ) (1 - s₀) / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos (lt_min (lt_of_le_of_ne s₀.2.1 hs0.symm)
    (sub_pos.2 (lt_of_le_of_ne s₀.2.2 hs1))))
  have hr_le : r ≤ min (s₀ : ℝ) (1 - s₀) / 2 := min_le_right _ _
  let a : I := ⟨(s₀ : ℝ) - r, by linarith [min_le_left (s₀ : ℝ) (1 - s₀)], by linarith [s₀.2.2]⟩
  let b : I := ⟨(s₀ : ℝ) + r, by linarith [s₀.2.1], by linarith [min_le_right (s₀ : ℝ) (1 - s₀)]⟩
  have has : a ≤ s₀ := Subtype.coe_le_coe.1 (by simp [a, hr.le])
  have hsb : s₀ ≤ b := Subtype.coe_le_coe.1 (by simp [b, hr.le])
  have hsub : ∀ s ∈ Set.Icc a b, s ∈ U ∩ W ∩ V := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (a : ℝ) ≤ s := hs.1; have h2 : (s : ℝ) ≤ b := hs.2
    have hrδ : r ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith
  have hle : ∀ s ∈ Set.Icc a b, (γ s).1.1 ≤ (γ s₀).1.1 := fun s hs ↦ by
    have hsm := hmax s (hsub s hs).1.1
    rwa [abs_of_pos (hsub s hs).2.1, abs_of_pos hxpos] at hsm
  have ha_lt : (γ a).1.1 < (γ s₀).1.1 :=
    lt_of_le_of_ne (hle a ⟨le_rfl, has.trans hsb⟩) fun heq ↦ by
      have ha_eq := hWinj (hsub a ⟨le_rfl, has.trans hsb⟩).1.2 (hsub s₀ ⟨has, hsb⟩).1.2
        (rightFig8Bridges_eq_of_x_eq_y_sign (hbnd a) (hbnd s₀) heq
          (Or.inl (hsub a ⟨le_rfl, has.trans hsb⟩).2.2))
      linarith [congrArg Subtype.val ha_eq]
  have hb_lt : (γ b).1.1 < (γ s₀).1.1 :=
    lt_of_le_of_ne (hle b ⟨has.trans hsb, le_rfl⟩) fun heq ↦ by
      have hb_eq := hWinj (hsub b ⟨has.trans hsb, le_rfl⟩).1.2 (hsub s₀ ⟨has, hsb⟩).1.2
        (rightFig8Bridges_eq_of_x_eq_y_sign (hbnd b) (hbnd s₀) heq
          (Or.inl (hsub b ⟨has.trans hsb, le_rfl⟩).2.2))
      linarith [congrArg Subtype.val hb_eq]
  have hfx : Continuous fun s : I ↦ (γ s).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
  obtain ⟨s₁, hs₁, hm₁⟩ := intermediate_value_Icc has hfx.continuousOn
    ⟨le_max_left _ _, max_le ha_lt.le hb_lt.le⟩
  obtain ⟨s₂, hs₂, hm₂⟩ := intermediate_value_Icc' hsb hfx.continuousOn
    ⟨le_max_right _ _, max_le ha_lt.le hb_lt.le⟩
  have hs₁_lt : s₁ < s₀ :=
    lt_of_le_of_ne hs₁.2 fun h ↦ by rw [h] at hm₁; linarith [max_lt ha_lt hb_lt]
  have hs₂_gt : s₀ < s₂ :=
    lt_of_le_of_ne hs₂.1 fun h ↦ by rw [← h] at hm₂; linarith [max_lt ha_lt hb_lt]
  have hγ12 := rightFig8Bridges_eq_of_x_eq_y_sign (hbnd s₁) (hbnd s₂) (hm₁.trans hm₂.symm)
    (Or.inl (by nlinarith [(hsub s₁ ⟨hs₁.1, hs₁.2.trans hsb⟩).2.2,
      (hsub s₂ ⟨has.trans hs₂.1, hs₂.2⟩).2.2, sq_pos_iff.2 hy0]))
  exact (hs₁_lt.trans hs₂_gt).ne (hWinj (hsub s₁ ⟨hs₁.1, hs₁.2.trans hsb⟩).1.2
    (hsub s₂ ⟨has.trans hs₂.1, hs₂.2⟩).1.2 hγ12)

private lemma rightFig8Bridges_no_pos_localMax_absX {γ : C(I, RightFig8Bridges)}
    (hloc : LocallyInjectiveUnitPath γ) (hbnd : ∀ s : I, -2 < (γ s).1.1 ∧ (γ s).1.1 < 2)
    {s₀ : I} (hs0 : (s₀ : ℝ) ≠ 0) (hs1 : (s₀ : ℝ) ≠ 1) (hx0 : (γ s₀).1.1 ≠ 0)
    {U : Set I} (hU : U ∈ 𝓝 s₀) (hmax : ∀ s ∈ U, |(γ s).1.1| ≤ |(γ s₀).1.1|) : False := by
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · exact rightFig8Bridges_no_pos_localMax_posX (γ := ⟨negXRight ∘ γ,
      negXRight.continuous.comp γ.continuous⟩) (locallyInjectiveUnitPath_comp_isLocalHomeomorph
        negXRight.isOpenEmbedding.isLocalHomeomorph hloc)
      (fun s ↦ by simpa [negXRight] using ⟨by linarith [(hbnd s).2], by linarith [(hbnd s).1]⟩)
      hs0 hs1 (by simpa [negXRight] using neg_pos.2 hxneg) hU
      (fun s hs ↦ by simpa [negXRight] using hmax s hs)
  · exact rightFig8Bridges_no_pos_localMax_posX hloc hbnd hs0 hs1 hxpos hU hmax

theorem rightFig8Bridges_exists_degreeThree_of_loop {γ : C(I, RightFig8Bridges)}
    (hloc : LocallyInjectiveUnitPath γ) (h0 : γ 0 = rightOrigin) (h1 : γ 1 = rightOrigin) :
    ∃ s : I, HasLocalDegree RightFig8Bridges (γ s) 3 := by
  by_contra hno; push Not at hno
  have hbnd := rightFig8Bridges_avoids_three_bounds h0 hno
  let f : I → ℝ := fun s ↦ |(γ s).1.1|
  have hfc : Continuous f := (continuous_fst.comp (continuous_subtype_val.comp γ.continuous)).abs
  obtain ⟨s₀, _, hs₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hfc.continuousOn
  have hpos : 0 < f s₀ := by
    by_contra hle
    have hz : ∀ s : I, (γ s).1.1 = 0 := fun s ↦
      abs_nonpos_iff.1 ((hs₀max trivial).trans (not_lt.1 hle))
    have hconst : ∀ s : I, γ s = rightOrigin := fun s ↦ rightFig8Bridges_eq_of_x_eq_y_sign
      (hbnd s) (by simp [rightOrigin]) (hz s) (Or.inr ⟨hz s, rfl⟩)
    obtain ⟨U, hU, hUinj⟩ := hloc.injOn 0
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    let t : I := ⟨min (δ / 2) 1, le_min (half_pos hδ).le zero_le_one, min_le_right _ _⟩
    have ht0 : t ≠ 0 := fun h ↦ by
      have := congrArg Subtype.val h; dsimp [t] at this
      linarith [lt_min (half_pos hδ) zero_lt_one]
    have htmem : t ∈ U := hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; dsimp [t]
      rw [sub_zero, abs_of_nonneg (le_min (half_pos hδ).le zero_le_one)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    exact ht0 (hUinj htmem (mem_of_mem_nhds hU) ((hconst t).trans (hconst 0).symm))
  have hs00 : (s₀ : ℝ) ≠ 0 := fun h ↦ by
    have : s₀ = 0 := Subtype.ext h; rw [this] at hpos; simp [f, h0, rightOrigin] at hpos
  have hs01 : (s₀ : ℝ) ≠ 1 := fun h ↦ by
    have : s₀ = 1 := Subtype.ext h; rw [this] at hpos; simp [f, h1, rightOrigin] at hpos
  exact rightFig8Bridges_no_pos_localMax_absX hloc hbnd hs00 hs01 (abs_pos.1 hpos)
    Filter.univ_mem fun s _ ↦ hs₀max trivial

private lemma constant_sign_on_Ioc {f : I → ℝ} (hf : Continuous f)
    (hnz : ∀ s : I, (s : ℝ) ≠ 0 → f s ≠ 0) (h0 : f 0 = 0) :
    (∀ s : I, 0 ≤ f s) ∨ (∀ s : I, f s ≤ 0) := by
  by_cases hp : ∃ s : I, 0 < f s
  · refine Or.inl fun s ↦ ?_; by_contra hs; push Not at hs
    have hs0 : (s : ℝ) ≠ 0 := fun h ↦ by
      have h' : s = 0 := Subtype.ext h; rw [h', h0] at hs; linarith
    obtain ⟨t, ht⟩ := hp
    have ht0 : (t : ℝ) ≠ 0 := fun h ↦ by
      have h' : t = 0 := Subtype.ext h; rw [h', h0] at ht; linarith
    rcases le_total s t with hst | hts
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hst hf.continuousOn ⟨hs.le, ht.le⟩
      exact hnz u (fun h ↦ by
        have h' : u = 0 := Subtype.ext h; rw [h'] at hu
        exact hs0 (congrArg Subtype.val (le_antisymm hu.1 s.2.1))) hu0
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hts hf.continuousOn ⟨hs.le, ht.le⟩
      exact hnz u (fun h ↦ by
        have h' : u = 0 := Subtype.ext h; rw [h'] at hu
        exact ht0 (congrArg Subtype.val (le_antisymm hu.1 t.2.1))) hu0
  · push Not at hp; exact Or.inr hp

theorem rightFig8Bridges_length_le_of_avoids_degreeThree {γ : C(I, RightFig8Bridges)}
    (hloc : LocallyInjectiveUnitPath γ) (h0 : γ 0 = rightOrigin)
    (hno : ∀ s : I, ¬ HasLocalDegree RightFig8Bridges (γ s) 3) :
    planePathLength γ ≤ ENNReal.ofReal 4 := by
  have hbnd := rightFig8Bridges_avoids_three_bounds h0 hno
  have hnz : ∀ s : I, (s : ℝ) ≠ 0 → (γ s).1.1 ≠ 0 := fun s hs0 hx ↦ by
    have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 hs0.symm
    let φ : I → I :=
      fun t ↦ ⟨s.1 * t.1, mul_nonneg s.2.1 t.2.1, (mul_le_of_le_one_right s.2.1 t.2.2).trans s.2.2⟩
    let γ' : C(I, RightFig8Bridges) := ⟨γ ∘ φ, γ.continuous.comp
      (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)⟩
    have hloc' : LocallyInjectiveUnitPath γ' := (locallyInjectiveUnitPath_iff γ').2 fun t ↦ by
      obtain ⟨U, hU, hUinj⟩ := hloc.injOn (φ t)
      refine ⟨φ ⁻¹' U, (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val)
        _).continuousAt.preimage_mem_nhds hU, fun a ha b hb hab ↦ ?_⟩
      exact Subtype.ext (mul_left_cancel₀ hs_pos.ne' (congrArg Subtype.val (hUinj ha hb hab)))
    have h1' : γ' 1 = rightOrigin := rightFig8Bridges_eq_of_x_eq_y_sign
      (by simpa [γ', φ] using hbnd s) (by simp [rightOrigin])
      (by simpa [γ', φ, rightOrigin] using hx) (Or.inr ⟨by simpa [γ', φ] using hx, rfl⟩)
    obtain ⟨t, ht⟩ := rightFig8Bridges_exists_degreeThree_of_loop hloc' (by simp [γ', φ, h0]) h1'
    exact hno _ ht
  have hmono : Monotone fun s : I ↦ |(γ s).1.1| := by
    intro a b hab; by_contra hlt; push Not at hlt
    let f : I → ℝ := fun s ↦ |(γ s).1.1|
    have hfc : Continuous f := (continuous_fst.comp (continuous_subtype_val.comp γ.continuous)).abs
    obtain ⟨s₀, hs₀mem, hs₀max⟩ := (isCompact_Icc (a := (0 : I)) (b := b)).exists_isMaxOn
      ⟨0, le_rfl, b.2.1⟩ hfc.continuousOn
    have hb_gt : 0 < (b : ℝ) := lt_of_le_of_lt a.2.1
      (lt_of_le_of_ne hab fun h ↦ by rw [Subtype.ext h] at hlt; exact lt_irrefl _ hlt)
    have hs₀_gt : 0 < f s₀ := lt_of_lt_of_le (abs_pos.2 (hnz b hb_gt.ne'))
      (lt_of_lt_of_le hlt (hs₀max ⟨a.2.1, hab⟩)).le
    have hs₀0 : (s₀ : ℝ) ≠ 0 := fun h ↦ by
      have hs' : s₀ = 0 := Subtype.ext h; rw [hs'] at hs₀_gt; simp [f, h0, rightOrigin] at hs₀_gt
    have hs₀b : s₀ < b := lt_of_le_of_ne hs₀mem.2 fun h ↦
      not_lt_of_ge (h ▸ hs₀max ⟨a.2.1, hab⟩) hlt
    exact rightFig8Bridges_no_pos_localMax_absX hloc hbnd hs₀0
      (ne_of_lt (lt_of_lt_of_le hs₀b b.2.2)) (abs_pos.1 hs₀_gt) (Iio_mem_nhds hs₀b)
      fun s hs ↦ hs₀max ⟨s.2.1, hs.le⟩
  have hcirc_id : ∀ s : I, (|(γ s).1.1| - 1) ^ 2 + |(γ s).1.2| ^ 2 = 1 := fun s ↦ by
    rcases rightFig8Bridges_mem_cases (γ s).2 with
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      try linarith [(hbnd s).1, (hbnd s).2]
    · rw [mem_unitCircleAt_iff] at hc
      rw [abs_of_nonpos (by linarith [sq_nonneg (γ s).1.2]), sq_abs]; nlinarith
    · rw [mem_unitCircleAt_iff] at hc
      rw [abs_of_nonneg (by linarith [sq_nonneg (γ s).1.2]), sq_abs]; nlinarith
  have hy_nz : ∀ s : I, (s : ℝ) ≠ 0 → (γ s).1.2 ≠ 0 := fun s hs0 hy ↦ by
    have hsq := hcirc_id s; rw [hy, abs_zero, zero_pow two_ne_zero, add_zero] at hsq
    rcases mul_self_eq_mul_self_iff.1
        (by nlinarith : (|(γ s).1.1| - 1) * (|(γ s).1.1| - 1) = 1 * 1) with h | h
    · linarith [abs_lt.2 (hbnd s)]
    · exact hnz s hs0 (abs_eq_zero.1 (by linarith))
  have hx_sign := constant_sign_on_Ioc
    (continuous_fst.comp (continuous_subtype_val.comp γ.continuous)) hnz (by simp [h0, rightOrigin])
  have hy_sign := constant_sign_on_Ioc
    (continuous_snd.comp (continuous_subtype_val.comp γ.continuous))
    hy_nz (by simp [h0, rightOrigin])
  rw [planePathLength_def]; refine iSup_le ?_; rintro ⟨n, u, hu⟩
  let a : ℕ → ℝ := fun i ↦ |(γ (u i)).1.1|
  let b : ℕ → ℝ := fun i ↦ |(γ (u i)).1.2|
  let φ : ℕ → ℝ := fun i ↦ if a i ≤ 1 then b i else 2 - b i
  have hamono : Monotone a := fun i j hij ↦ hmono (hu.1 hij)
  have hb_le1 : ∀ i, b i ≤ 1 := fun i ↦ by have h := hcirc_id (u i); nlinarith [sq_nonneg (a i - 1)]
  have hsum_real : ∑ i ∈ Finset.range n,
      dist (⟨(γ (u (i + 1))).1.1, (γ (u (i + 1))).1.2⟩ : ℂ)
        (⟨(γ (u i)).1.1, (γ (u i)).1.2⟩ : ℂ) ≤ 4 := by
    have hxsum : ∑ i ∈ Finset.range n, |(γ (u (i + 1))).1.1 - (γ (u i)).1.1| ≤ 2 := by
      have hterm : ∀ i, |(γ (u (i + 1))).1.1 - (γ (u i)).1.1| = a (i + 1) - a i := fun i ↦ by
        have hle : a i ≤ a (i + 1) := hamono (Nat.le_succ i)
        rcases hx_sign with hs | hs
        · have h1 : 0 ≤ (γ (u i)).1.1 := hs _
          have h2 : 0 ≤ (γ (u (i + 1))).1.1 := hs _
          dsimp [a] at hle ⊢
          rw [abs_of_nonneg h1, abs_of_nonneg h2] at hle
          rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg h2, abs_of_nonneg h1]
        · have h1 : (γ (u i)).1.1 ≤ 0 := hs _
          have h2 : (γ (u (i + 1))).1.1 ≤ 0 := hs _
          dsimp [a] at hle ⊢
          rw [abs_of_nonpos h1, abs_of_nonpos h2] at hle
          rw [abs_of_nonpos (by linarith), abs_of_nonpos h2, abs_of_nonpos h1]; ring
      simp_rw [hterm, Finset.sum_range_sub a n]
      linarith [abs_lt.2 (hbnd (u n)), abs_nonneg (γ (u 0)).1.1]
    have hysum : ∑ i ∈ Finset.range n, |(γ (u (i + 1))).1.2 - (γ (u i)).1.2| ≤ 2 := by
      have hterm : ∀ i, |(γ (u (i + 1))).1.2 - (γ (u i)).1.2| ≤ φ (i + 1) - φ i := fun i ↦ by
        have heq : |(γ (u (i + 1))).1.2 - (γ (u i)).1.2| = |b (i + 1) - b i| := by
          rcases hy_sign with hs | hs
          · have h1 : 0 ≤ (γ (u i)).1.2 := hs _
            have h2 : 0 ≤ (γ (u (i + 1))).1.2 := hs _
            dsimp [b]; rw [abs_of_nonneg h2, abs_of_nonneg h1]
          · have h1 : (γ (u i)).1.2 ≤ 0 := hs _
            have h2 : (γ (u (i + 1))).1.2 ≤ 0 := hs _
            dsimp [b]; rw [abs_of_nonpos h2, abs_of_nonpos h1, ← abs_neg]; congr 1; ring
        rw [heq]; have hm := hamono (Nat.le_succ i)
        have hc1 := hcirc_id (u i); have hc2 := hcirc_id (u (i + 1))
        by_cases h1 : a (i + 1) ≤ 1 <;> by_cases h2 : a i ≤ 1 <;>
          simp only [φ, h1, h2, ↓reduceIte]
        · have : b i ≤ b (i + 1) := by
            have : b i ^ 2 ≤ b (i + 1) ^ 2 := by nlinarith
            nlinarith [abs_nonneg (γ (u i)).1.2, abs_nonneg (γ (u (i + 1))).1.2]
          rw [abs_of_nonneg (sub_nonneg.2 this)]
        · exact absurd (hm.trans h1) h2
        · rcases le_total (b i) (b (i + 1)) with hle | hle
          · rw [abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hb_le1 (i + 1)]
          · rw [abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hb_le1 i]
        · have : b (i + 1) ≤ b i := by
            have : b (i + 1) ^ 2 ≤ b i ^ 2 := by nlinarith
            nlinarith [abs_nonneg (γ (u i)).1.2, abs_nonneg (γ (u (i + 1))).1.2]
          rw [abs_of_nonpos (sub_nonpos.2 this)]; linarith
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [Finset.sum_range_sub φ n]
      dsimp only [φ]; split_ifs <;> linarith [hb_le1 n, hb_le1 0, abs_nonneg (γ (u n)).1.2,
        abs_nonneg (γ (u 0)).1.2]
    have hdist : ∀ i, dist (⟨(γ (u (i + 1))).1.1, (γ (u (i + 1))).1.2⟩ : ℂ)
        (⟨(γ (u i)).1.1, (γ (u i)).1.2⟩ : ℂ) ≤
        |(γ (u (i + 1))).1.1 - (γ (u i)).1.1| + |(γ (u (i + 1))).1.2 - (γ (u i)).1.2| := fun i ↦ by
      rw [Complex.dist_eq_re_im, Real.sqrt_le_iff]
      refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
      nlinarith [sq_abs ((γ (u (i + 1))).1.1 - (γ (u i)).1.1),
        sq_abs ((γ (u (i + 1))).1.2 - (γ (u i)).1.2),
        mul_nonneg (abs_nonneg ((γ (u (i + 1))).1.1 - (γ (u i)).1.1))
          (abs_nonneg ((γ (u (i + 1))).1.2 - (γ (u i)).1.2))]
    calc ∑ i ∈ Finset.range n, _ ≤ ∑ i ∈ Finset.range n,
          (|(γ (u (i + 1))).1.1 - (γ (u i)).1.1| + |(γ (u (i + 1))).1.2 - (γ (u i)).1.2|) :=
        Finset.sum_le_sum fun i _ ↦ hdist i
      _ = _ + _ := Finset.sum_add_distrib
      _ ≤ 4 := by linarith
  simp_rw [edist_dist]; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
  exact ENNReal.ofReal_le_ofReal hsum_real

theorem rightFig8Bridges_visits_degreeThree_of_length_gt_two_pi {γ : C(I, RightFig8Bridges)}
    (hloc : LocallyInjectiveUnitPath γ) (h0 : γ 0 = rightOrigin)
    (hlen : ENNReal.ofReal (2 * Real.pi) < planePathLength γ) :
    ∃ s : I, HasLocalDegree RightFig8Bridges (γ s) 3 := by
  by_contra hno; push Not at hno
  exact not_lt_of_ge ((rightFig8Bridges_length_le_of_avoids_degreeThree hloc h0 hno).trans
    (ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three]))) hlen

/-- No common covering space `(X̃, x̃₀)` exists for `LeftFig8Bridge` and `RightFig8Bridges`
(`ex:ApplicationToTop`). -/
theorem no_common_covering_appToT (x₀ : LeftFig8Bridge) (x'₀ : RightFig8Bridges) :
    ¬ ∃ (Xtilde : Type u₁) (_ : TopologicalSpace Xtilde) (xtilde₀ : Xtilde)
      (f : Xtilde → LeftFig8Bridge) (f' : Xtilde → RightFig8Bridges),
      IsPointedCoveringMap f xtilde₀ x₀ ∧ IsPointedCoveringMap f' xtilde₀ x'₀ := by
  rintro ⟨Xtilde, _, xtilde₀, f, f', hf, hf'⟩
  let α : Path x₀ leftOrigin := PathConnectedSpace.somePath x₀ leftOrigin
  obtain ⟨αtilde, hαcomp, hα0⟩ :=
    hf.isCoveringMap.exists_path_lifts α.toContinuousMap xtilde₀ (by simp [α, hf.map_init])
  let y₀ : Xtilde := αtilde 1
  have hy0L : f y₀ = leftOrigin := by simpa [y₀, α] using congrFun hαcomp 1
  have hy0R : f' y₀ = rightOrigin := by
    rw [← rightFig8Bridges_hasLocalDegree_four_iff,
      HasLocalDegree.iff_of_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph y₀ 4,
      ← HasLocalDegree.iff_of_isLocalHomeomorph hf.isCoveringMap.isLocalHomeomorph y₀ 4, hy0L]
    exact (hasLocalDegree_leftOrigin 4).2 rfl
  obtain ⟨γtilde, hγcomp, hγ0⟩ :=
    hf.isCoveringMap.exists_path_lifts gammaLeftLoop y₀ (by rw [gammaLeftLoop_zero, hy0L])
  let γR : C(I, RightFig8Bridges) :=
    ⟨f' ∘ γtilde, hf'.isCoveringMap.continuous.comp γtilde.continuous⟩
  have hγR1 : γR 1 = rightOrigin := by
    rw [← rightFig8Bridges_hasLocalDegree_four_iff]
    change HasLocalDegree RightFig8Bridges (f' (γtilde 1)) 4
    rw [HasLocalDegree.iff_of_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph (γtilde 1) 4,
      ← HasLocalDegree.iff_of_isLocalHomeomorph hf.isCoveringMap.isLocalHomeomorph (γtilde 1) 4]
    have hγ1 : f (γtilde 1) = gammaLeftLoop 1 := congrFun hγcomp 1
    rw [hγ1, gammaLeftLoop_one]; exact (hasLocalDegree_leftOrigin 4).2 rfl
  obtain ⟨s, hs3⟩ := rightFig8Bridges_exists_degreeThree_of_loop
    (locallyInjectiveUnitPath_comp_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph
      (locallyInjectiveUnitPath_of_comp hγcomp gammaLeftLoop_locallyInjective))
    (by simp [hγ0, hy0R]) hγR1
  have hs3L : HasLocalDegree LeftFig8Bridge (gammaLeftLoop s) 3 := by
    have hγs : f (γtilde s) = gammaLeftLoop s := congrFun hγcomp s
    rw [← hγs, HasLocalDegree.iff_of_isLocalHomeomorph hf.isCoveringMap.isLocalHomeomorph _ 3,
      ← HasLocalDegree.iff_of_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph _ 3]
    exact hs3
  exact gammaLeftLoop_avoids_three s hs3L

/-- No common covered quotient `(X̂, x̂₀)` exists for `LeftFig8Bridge` and `RightFig8Bridges`
(`ex:ApplicationToTop`). -/
theorem no_common_quotient_appToT (x₀ : LeftFig8Bridge) (x'₀ : RightFig8Bridges) :
    ¬ ∃ (Xhat : Type u₁) (_ : TopologicalSpace Xhat) (xhat₀ : Xhat)
      (f : LeftFig8Bridge → Xhat) (f' : RightFig8Bridges → Xhat),
      IsPointedCoveringMap f x₀ xhat₀ ∧ IsPointedCoveringMap f' x'₀ xhat₀ := by
  rintro ⟨Xhat, _, xhat₀, f, f', hf, hf'⟩
  let α : Path x₀ leftOrigin := PathConnectedSpace.somePath x₀ leftOrigin
  let fα : C(I, Xhat) := ⟨f ∘ α, hf.isCoveringMap.continuous.comp α.continuous⟩
  obtain ⟨α', hαcomp, hα0⟩ := hf'.isCoveringMap.exists_path_lifts fα x'₀
    (by simp [fα, α, hf.map_init, hf'.map_init])
  have hw0 : α' 1 = rightOrigin := by
    have hα1 : f' (α' 1) = fα 1 := congrFun hαcomp 1
    rw [← rightFig8Bridges_hasLocalDegree_four_iff,
      ← HasLocalDegree.iff_of_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph (α' 1) 4, hα1]
    change HasLocalDegree Xhat (f (α 1)) 4
    rw [α.target,
      HasLocalDegree.iff_of_isLocalHomeomorph hf.isCoveringMap.isLocalHomeomorph leftOrigin 4]
    exact (hasLocalDegree_leftOrigin 4).2 rfl
  have hfeq : f leftOrigin = f' rightOrigin := by
    have hα1 : f' (α' 1) = fα 1 := congrFun hαcomp 1
    rw [← hw0, hα1]; simp [fα, α]
  let γhat : C(I, Xhat) :=
    ⟨f ∘ gammaLeftLoop, hf.isCoveringMap.continuous.comp gammaLeftLoop.continuous⟩
  obtain ⟨γR, hγcomp, hγ0⟩ := hf'.isCoveringMap.exists_path_lifts γhat rightOrigin
    (by simp [γhat, gammaLeftLoop_zero, hfeq])
  have hγR1 : γR 1 = rightOrigin := by
    have hγ1 : f' (γR 1) = γhat 1 := congrFun hγcomp 1
    rw [← rightFig8Bridges_hasLocalDegree_four_iff,
      ← HasLocalDegree.iff_of_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph (γR 1) 4, hγ1]
    change HasLocalDegree Xhat (f (gammaLeftLoop 1)) 4
    rw [gammaLeftLoop_one,
      HasLocalDegree.iff_of_isLocalHomeomorph hf.isCoveringMap.isLocalHomeomorph leftOrigin 4]
    exact (hasLocalDegree_leftOrigin 4).2 rfl
  obtain ⟨s, hs3⟩ := rightFig8Bridges_exists_degreeThree_of_loop
    (locallyInjectiveUnitPath_of_comp hγcomp (locallyInjectiveUnitPath_comp_isLocalHomeomorph
      hf.isCoveringMap.isLocalHomeomorph gammaLeftLoop_locallyInjective)) hγ0 hγR1
  have hs3L : HasLocalDegree LeftFig8Bridge (gammaLeftLoop s) 3 := by
    rw [← HasLocalDegree.iff_of_isLocalHomeomorph hf.isCoveringMap.isLocalHomeomorph _ 3]
    change HasLocalDegree Xhat (γhat s) 3
    have hγs : f' (γR s) = γhat s := congrFun hγcomp s
    rw [← hγs, HasLocalDegree.iff_of_isLocalHomeomorph hf'.isCoveringMap.isLocalHomeomorph _ 3]
    exact hs3
  exact gammaLeftLoop_avoids_three s hs3L

end Papers.arxiv_2402_18323
