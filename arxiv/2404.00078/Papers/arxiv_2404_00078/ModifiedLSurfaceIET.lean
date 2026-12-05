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

public import Papers.arxiv_2404_00078.ModifiedLSurface
public import Papers.arxiv_2404_00078.SheetIETErgodicity
public import Papers.arxiv_2404_00078.TwoSquare

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Modified L-Surface 10-Interval Exchange Ergodicity and `b = 4 / 5` Strict Inclusion

This module completes Section 4 (`paper-ids-bcy.tex:1744–1979`) of `arXiv:2404.00078`
(*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **`modLIET`, `modLEdgeToInterval`, and `modLSystem_iet_ergodic` (`paper-ids-bcy.tex:1744–1798`)**:
  explicit 10-interval exchange transformation on `[0, 2)` bijectively conjugate via
  `modLEdgeToInterval α` to `(modLSystem b hb0 hb1).dissipativeEdgeMap α` on `modLVEdge α` under
  `2 / 3 < α < 3 / 4` (`Irrational α`) and `3 * α - 2 ≤ b < 2 * α - 1`, proved ergodic and uniquely
  ergodic with unique invariant probability measure `2⁻¹ • volume` via Lemma 4.1.
- **`modLSystem_four_fifths_strict_inclusion` (`paper-ids-bcy.tex:1901–1979`, Figures 23–25)**:
  at `b = 4 / 5` and `α = 1 / √2`, `reverseFlowZone α ⊂ transientSet α`,
  `recurrentSet α ⊂ reverseFlowComplement α`, `phaseMeasure (recurrentSet α) = 1`, and
  `phaseMeasure (transientSet α) = 2`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-! ### 10-Interval Exchange Conjugacy and Unique Ergodicity (`paper-ids-bcy.tex:1744–1798`) -/

section ModifiedLSurfaceIET

/-- Explicit 10-interval exchange transformation on `[0, 2)` representing the repaired modified
L-surface edge map on `modLVEdge α` (`paper-ids-bcy.tex:1744–1798`), ordered sheet-by-sheet as
`L_{1,1}, L_{1,2}, L_{1,3}, L_{1,4}, L_{4,2}` on `[0, 1)` and
`L_{2,1}, L_{2,2}, L_{2,3}, L_{4,1}, L_3` on `[1, 2)`. -/
@[expose]
noncomputable def modLIET (α : ℝ) (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4) :
    Dynamics.IntervalExchange 10 where
  one_le := by omega
  length := ![3 * α - 2, 3 - 4 * α, 3 * α - 2, 1 - α, 1 - α,
    3 * α - 2, 3 - 4 * α, 3 * α - 2, 1 - α, 1 - α]
  length_pos i := by fin_cases i <;> dsimp <;> linarith
  perm := ⟨![3, 4, 5, 6, 2, 8, 9, 0, 1, 7], ![7, 8, 4, 0, 1, 2, 3, 9, 5, 6],
    by decide, by decide⟩

/-- Explicit coordinate chart identifying `modLVEdge α` bijectively with `[0, 2)`. -/
@[expose]
noncomputable def modLEdgeToInterval (α : ℝ) (q : Dynamics.lShapeRegion.squares × ℝ) : ℝ :=
  if q.1 = modLSq0 then q.2
  else if q.1 = modLSq1 then (if q.2 < α then q.2 + 1 else q.2)
  else q.2 + 1

private lemma fin10_sum {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  abel

/-- **Exact Conjugacy and Unique Ergodicity of the 10-Interval Exchange
(`paper-ids-bcy.tex:1744–1798`)**: for `2 / 3 < α < 3 / 4` (`Irrational α`) and
`3 * α - 2 ≤ b < 2 * α - 1`, `modLEdgeToInterval α` maps `modLVEdge α` bijectively onto `[0, 2)`
and conjugates `(modLSystem b hb0 hb1).dissipativeEdgeMap α` to `T := modLIET α hα_gt hα_lt`, whose
overlapping graph `ietOverlappingGraph α 3 2 T` is connected and which is both ergodic and uniquely
ergodic with unique invariant probability measure `(2⁻¹) • volume` on `[0, 2)`. -/
theorem modLSystem_iet_ergodic {α b : ℝ} (hα_gt : 2 / 3 < α) (hα_lt : α < 3 / 4)
    (hα_irr : Irrational α) (hb_ge : 3 * α - 2 ≤ b) (hb_lt : b < 2 * α - 1) :
    let hb0 : 0 < b := by linarith
    let hb1 : b < 1 := by linarith
    let T := modLIET α hα_gt hα_lt
    BijOn (modLEdgeToInterval α) (modLVEdge α) T.domain ∧
    (∀ q ∈ modLVEdge α,
      modLEdgeToInterval α ((modLSystem b hb0 hb1).dissipativeEdgeMap α q) =
        T (modLEdgeToInterval α q)) ∧
    T.totalLength = (2 : ℕ) ∧
    (∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α 3) ∧
    (∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α)) ∧
    (ietOverlappingGraph α 3 2 T).Connected ∧
    Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) ∧
    Ergodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain) (volume.comap Subtype.val) ∧
    ∃ hUE : IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain),
      hUE.uniqueErgodicMeasure =
        ((2 : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ)) := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  let T := modLIET α hα_gt hα_lt
  have hlen : T.totalLength = (2 : ℕ) := by
    rw [T.totalLength_def, fin10_sum]
    dsimp [T, modLIET]; ring
  have hdom_eq : T.domain = Ico (0 : ℝ) 2 := by
    rw [T.domain_def, hlen]; norm_num
  have hp : ∀ j : Fin 11, T.partEndpoint j =
      ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1,
        3 * α - 1, 2 - α, 2 * α, 1 + α, 2] j := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact T.partEndpoint_zero
    | succ i ih => rw [T.partEndpoint_succ, ih]; fin_cases i <;> (dsimp [T, modLIET]; ring)
  have htrans : ∀ i : Fin 10, T.translation i =
      ![α, α, α, α, α - 1, α, α, α - 2, α - 2, α - 1] i := fun i ↦ by
    rw [T.translation_def]
    simp only [Finset.sum_filter, fin10_sum]
    fin_cases i <;> simp [T, modLIET, Fin.lt_def] <;> ring
  have hbij : BijOn (modLEdgeToInterval α) (modLVEdge α) T.domain := by
    rw [hdom_eq]
    have h01 : modLSq0 ≠ modLSq1 := by decide
    have h02 : modLSq0 ≠ modLSq2 := by decide
    have h12 : modLSq1 ≠ modLSq2 := by decide
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨c, y⟩ hV
      rw [mem_modLVEdge_iff] at hV
      rcases modL_cases c with rfl | rfl | rfl
      · simp only [h01, h02, false_and, or_false, true_and, mem_Ico] at hV
        simp only [modLEdgeToInterval, ↓reduceIte, mem_Ico]
        exact ⟨hV.1, by linarith [hV.2]⟩
      · simp only [h01.symm, h12, false_and, false_or, true_and, mem_Ico] at hV
        simp only [modLEdgeToInterval, h01.symm, ↓reduceIte, mem_Ico]
        split_ifs with hlt
        · exact ⟨by linarith [hV.1], by linarith [hlt]⟩
        · exact ⟨by linarith [not_lt.mp hlt], by linarith [hV.2]⟩
      · simp only [h02.symm, h12.symm, false_and, or_false, false_or, true_and, mem_Ico] at hV
        simp only [modLEdgeToInterval, h02.symm, h12.symm, ↓reduceIte, mem_Ico]
        rcases hV with hV | hV <;> exact ⟨by linarith [hV.1], by linarith [hV.2]⟩
    · rintro ⟨c₁, y₁⟩ h₁ ⟨c₂, y₂⟩ h₂ heq
      rw [mem_modLVEdge_iff] at h₁ h₂
      rcases modL_cases c₁ with rfl | rfl | rfl <;> rcases modL_cases c₂ with rfl | rfl | rfl
      · simp only [modLEdgeToInterval, ↓reduceIte] at heq; exact Prod.ext rfl heq
      · simp only [h01, h02, false_and, or_false, true_and, mem_Ico] at h₁
        simp only [h01.symm, h12, false_and, false_or, true_and, mem_Ico] at h₂
        simp only [modLEdgeToInterval, h01.symm, ↓reduceIte] at heq
        split_ifs at heq with hlt <;> linarith
      · simp only [h01, h02, false_and, or_false, true_and, mem_Ico] at h₁
        simp only [h02.symm, h12.symm, false_and, or_false, false_or, true_and, mem_Ico] at h₂
        simp only [modLEdgeToInterval, h02.symm, h12.symm, ↓reduceIte] at heq
        rcases h₂ with h₂ | h₂ <;> linarith
      · simp only [h01.symm, h12, false_and, false_or, true_and, mem_Ico] at h₁
        simp only [h01, h02, false_and, or_false, true_and, mem_Ico] at h₂
        simp only [modLEdgeToInterval, h01.symm, ↓reduceIte] at heq
        split_ifs at heq with hlt <;> linarith
      · simp only [h01.symm, h12, false_and, false_or, true_and, mem_Ico] at h₁ h₂
        simp only [modLEdgeToInterval, h01.symm, ↓reduceIte] at heq
        exact Prod.ext rfl (by split_ifs at heq with hlt1 hlt2 <;> linarith)
      · simp only [h01.symm, h12, false_and, false_or, true_and, mem_Ico] at h₁
        simp only [h02.symm, h12.symm, false_and, or_false, false_or, true_and, mem_Ico] at h₂
        simp only [modLEdgeToInterval, h01.symm, h02.symm, h12.symm, ↓reduceIte] at heq
        split_ifs at heq with hlt <;> rcases h₂ with h₂ | h₂ <;> linarith
      · simp only [h02.symm, h12.symm, false_and, or_false, false_or, true_and, mem_Ico] at h₁
        simp only [h01, h02, false_and, or_false, true_and, mem_Ico] at h₂
        simp only [modLEdgeToInterval, h02.symm, h12.symm, ↓reduceIte] at heq
        rcases h₁ with h₁ | h₁ <;> linarith
      · simp only [h02.symm, h12.symm, false_and, or_false, false_or, true_and, mem_Ico] at h₁
        simp only [h01.symm, h12, false_and, false_or, true_and, mem_Ico] at h₂
        simp only [modLEdgeToInterval, h01.symm, h02.symm, h12.symm, ↓reduceIte] at heq
        split_ifs at heq with hlt <;> rcases h₁ with h₁ | h₁ <;> linarith
      · simp only [modLEdgeToInterval, h02.symm, h12.symm, ↓reduceIte] at heq
        exact Prod.ext rfl (by linarith)
    · intro x hx
      have h10 : modLSq1 ≠ modLSq0 := by decide
      have h20 : modLSq2 ≠ modLSq0 := by decide
      have h21 : modLSq2 ≠ modLSq1 := by decide
      by_cases hx1 : x < α
      · exact ⟨(modLSq0, x), Or.inl (Or.inl (Or.inl ⟨rfl, hx.1, hx1⟩)),
          by simp only [modLEdgeToInterval, ↓reduceIte]⟩
      · by_cases hx2 : x < 1
        · exact ⟨(modLSq1, x), Or.inr ⟨rfl, by linarith, hx2⟩,
            by simp only [modLEdgeToInterval, h10, hx1, ↓reduceIte]⟩
        · by_cases hx3 : x < 2 * α
          · exact ⟨(modLSq2, x - 1), Or.inl (Or.inl (Or.inr ⟨rfl, by linarith, by linarith⟩)),
              by simp only [modLEdgeToInterval, h20, h21, ↓reduceIte, sub_add_cancel]⟩
          · by_cases hx4 : x < 1 + α
            · exact ⟨(modLSq1, x - 1), Or.inr ⟨rfl, by linarith, by linarith⟩, by
                have hlt : x - 1 < α := by linarith
                simp only [modLEdgeToInterval, h10, hlt, ↓reduceIte, sub_add_cancel]⟩
            · exact ⟨(modLSq2, x - 1), Or.inl (Or.inr ⟨rfl, by linarith, by linarith [hx.2]⟩),
                by simp only [modLEdgeToInterval, h20, h21, ↓reduceIte, sub_add_cancel]⟩
  have hconj : ∀ q ∈ modLVEdge α,
      modLEdgeToInterval α ((modLSystem b hb0 hb1).dissipativeEdgeMap α q) =
        T (modLEdgeToInterval α q) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := modL_step_formulas hα_gt hα_lt hb_ge hb_lt
    have h10 : modLSq1 ≠ modLSq0 := by decide
    have h20 : modLSq2 ≠ modLSq0 := by decide
    have h21 : modLSq2 ≠ modLSq1 := by decide
    have hT_sub (i : Fin 10) {x : ℝ}
        (hlo : ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1,
          3 * α - 1, 2 - α, 2 * α, 1 + α, 2] i.castSucc ≤ x)
        (hhi : x < ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1,
          3 * α - 1, 2 - α, 2 * α, 1 + α, 2] i.succ) :
        T x = x + ![α, α, α, α, α - 1, α, α, α - 2, α - 2, α - 1] i := by
      rw [T.apply_of_mem_subinterval (T.mem_subinterval_iff.mpr (by simpa [hp] using ⟨hlo, hhi⟩)),
        htrans]
    rintro ⟨c, y⟩ hV
    rcases modL_cases c with rfl | rfl | rfl
    · have hy : y ∈ Ico 0 α := by
        rcases hV with ((h | h) | h) | h
        · exact h.2
        · exact absurd h.1 h20.symm
        · exact absurd h.1 h20.symm
        · exact absurd h.1 h10.symm
      by_cases hy1 : y < 3 * α - 2
      · rw [h1 y ⟨hy.1, by linarith⟩]
        simp only [modLEdgeToInterval, h10, ↓reduceIte]
        have hge : ¬ (y + α < α) := by linarith [hy.1]
        rw [ite_eq_right hge, hT_sub 0 (by dsimp; linarith [hy.1]) (by dsimp; linarith)]
        dsimp
      · by_cases hy2 : y < 1 - α
        · rw [h1 y ⟨hy.1, hy2⟩]
          simp only [modLEdgeToInterval, h10, ↓reduceIte]
          have hge : ¬ (y + α < α) := by linarith [hy.1]
          rw [ite_eq_right hge, hT_sub 1 (by dsimp; linarith) (by dsimp; linarith)]
          dsimp
        · by_cases hy3 : y < 2 * α - 1
          · rw [h2 y ⟨not_lt.mp hy2, hy.2⟩]
            simp only [modLEdgeToInterval, h20, h21, ↓reduceIte]
            rw [hT_sub 2 (by dsimp; linarith) (by dsimp; linarith)]
            dsimp; ring
          · rw [h2 y ⟨by linarith, hy.2⟩]
            simp only [modLEdgeToInterval, h20, h21, ↓reduceIte]
            rw [hT_sub 3 (by dsimp; linarith) (by dsimp; linarith [hy.2])]
            dsimp; ring
    · have hy : y ∈ Ico (2 * α - 1) 1 := by
        rcases hV with ((h | h) | h) | h
        · exact absurd h.1 h10
        · exact absurd h.1 h21.symm
        · exact absurd h.1 h21.symm
        · exact h.2
      rw [h6 y hy]
      by_cases hy_lt : y < α
      · simp only [modLEdgeToInterval, h10, hy_lt, ↓reduceIte]
        rw [hT_sub 8 (by dsimp; linarith [hy.1]) (by dsimp; linarith)]
        dsimp; ring
      · simp only [modLEdgeToInterval, h10, hy_lt, ↓reduceIte]
        rw [hT_sub 4 (by dsimp; linarith) (by dsimp; linarith [hy.2])]
        dsimp
    · have hy_cases : y ∈ Ico 0 (2 * α - 1) ∨ y ∈ Ico α 1 := by
        rcases hV with ((h | h) | h) | h
        · exact absurd h.1 h20
        · exact Or.inl h.2
        · exact Or.inr h.2
        · exact absurd h.1 h21
      rcases hy_cases with hy | hy
      · by_cases hy1 : y < 3 * α - 2
        · rw [h3 y ⟨hy.1, by linarith⟩]
          simp only [modLEdgeToInterval, h20, h21, ↓reduceIte]
          rw [hT_sub 5 (by dsimp; linarith [hy.1]) (by dsimp; linarith)]
          dsimp; ring
        · by_cases hy2 : y < 1 - α
          · rw [h3 y ⟨hy.1, hy2⟩]
            simp only [modLEdgeToInterval, h20, h21, ↓reduceIte]
            rw [hT_sub 6 (by dsimp; linarith) (by dsimp; linarith)]
            dsimp; ring
          · rw [h4 y ⟨not_lt.mp hy2, hy.2⟩]
            simp only [modLEdgeToInterval, h20, h21, ↓reduceIte]
            rw [hT_sub 7 (by dsimp; linarith) (by dsimp; linarith [hy.2])]
            dsimp; ring
      · rw [h5 y hy]
        simp only [modLEdgeToInterval, h10, h20, h21, ↓reduceIte]
        have hlt : y + (α - 1) < α := by linarith [hy.2]
        rw [ite_eq_left hlt, hT_sub 9 (by dsimp; linarith [hy.1]) (by dsimp; linarith [hy.2])]
        dsimp; ring
  have hfr_α : Int.fract α = α := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have h_3a2 : 3 * α - 2 ∈ critPts α 3 := ⟨3, ⟨by omega, le_rfl⟩, by
    have hfl : ⌊(3 : ℝ) * α⌋ = 2 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [Int.cast_ofNat, Int.fract, hfl]; push_cast; ring⟩
  have h_1a : 1 - α ∈ critPts α 3 := ⟨-1, ⟨by omega, by omega⟩, by
    have hfl : ⌊((-1 : ℤ) : ℝ) * α⌋ = -1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, hfl]; push_cast; ring⟩
  have h_2a1 : 2 * α - 1 ∈ critPts α 3 := ⟨2, ⟨by omega, by omega⟩, by
    have hfl : ⌊(2 : ℝ) * α⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [Int.cast_ofNat, Int.fract, hfl]; push_cast; ring⟩
  have h_a : α ∈ critPts α 3 := ⟨1, ⟨by omega, by omega⟩, by simp [hfr_α]⟩
  have hdisc : ∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α 3 := by
    rintro z ⟨i, hi1, rfl⟩
    fin_cases i <;> dsimp at hi1 ⊢ <;> rw [hp] <;> dsimp
    · simp at hi1
    · rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · rwa [hfr_α]
    · rw [Int.fract_one]; exact zero_mem_critPts α 3
    · rw [show (3 * α - 1 : ℝ) = (3 * α - 2) + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact h_3a2
    · rw [show (2 - α : ℝ) = (1 - α) + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact h_1a
    · rw [show (2 * α : ℝ) = (2 * α - 1) + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact h_2a1
    · rw [show (1 + α : ℝ) = α + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast, hfr_α]
      exact h_a
  have hshift : ∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α) := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
    have ⟨k, hk⟩ : ∃ k : ℤ, T.translation i = α + (k : ℝ) := by
      fin_cases i <;> rw [htrans]
      exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩,
        ⟨-1, by push_cast; ring⟩, ⟨0, by simp⟩, ⟨0, by simp⟩,
        ⟨-2, by push_cast; ring⟩, ⟨-2, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩]
    rw [T.apply_of_mem_subinterval hxi, hk, ← add_assoc, Int.fract_add_intCast]
  have hlt_ce {a₁ b₁ : Fin 6} (h : critEndpoint α 3 a₁ < critEndpoint α 3 b₁) : a₁ < b₁ :=
    ((strictMono_critEndpoint hα_irr 3).lt_iff_lt (a := a₁) (b := b₁)).mp h
  have hce : ∀ k : Fin 6, critEndpoint α 3 k =
      ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1] k := fun k ↦ by
    obtain ⟨j₁, hj₁⟩ : ∃ j : Fin 6, critEndpoint α 3 j = 3 * α - 2 :=
      Set.mem_range.mp ((range_critEndpoint hα_irr 3).symm ▸ mem_insert_of_mem _ h_3a2)
    obtain ⟨j₂, hj₂⟩ : ∃ j : Fin 6, critEndpoint α 3 j = 1 - α :=
      Set.mem_range.mp ((range_critEndpoint hα_irr 3).symm ▸ mem_insert_of_mem _ h_1a)
    obtain ⟨j₃, hj₃⟩ : ∃ j : Fin 6, critEndpoint α 3 j = 2 * α - 1 :=
      Set.mem_range.mp ((range_critEndpoint hα_irr 3).symm ▸ mem_insert_of_mem _ h_2a1)
    obtain ⟨j₄, hj₄⟩ : ∃ j : Fin 6, critEndpoint α 3 j = α :=
      Set.mem_range.mp ((range_critEndpoint hα_irr 3).symm ▸ mem_insert_of_mem _ h_a)
    have hce0 : critEndpoint α 3 0 = 0 := critEndpoint_zero hα_irr 3
    have hce5 : critEndpoint α 3 5 = 1 := critEndpoint_last hα_irr 3
    have h01 := hlt_ce (a₁ := 0) (b₁ := j₁) (by rw [hce0, hj₁]; linarith)
    have h12 := hlt_ce (a₁ := j₁) (b₁ := j₂) (by rw [hj₁, hj₂]; linarith)
    have h23 := hlt_ce (a₁ := j₂) (b₁ := j₃) (by rw [hj₂, hj₃]; linarith)
    have h34 := hlt_ce (a₁ := j₃) (b₁ := j₄) (by rw [hj₃, hj₄]; linarith)
    have h45 := hlt_ce (a₁ := j₄) (b₁ := 5) (by rw [hj₄, hce5]; linarith)
    fin_cases k <;> simp [hce0, hce5,
      (show j₁ = 1 by omega) ▸ hj₁, (show j₂ = 2 by omega) ▸ hj₂,
      (show j₃ = 3 by omega) ▸ hj₃, (show j₄ = 4 by omega) ▸ hj₄]
  have hr_edge (u v : Fin 2 × Fin 5) (x : ℝ) (hne : u ≠ v) (i : Fin 10)
      (h : (u.1.1 : ℝ) + ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1] u.2.castSucc ≤ x ∧
        x < (u.1.1 : ℝ) + ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1] u.2.succ ∧
        ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1, 3 * α - 1, 2 - α, 2 * α, 1 + α, 2]
          i.castSucc ≤ x ∧
        x < ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1, 3 * α - 1, 2 - α, 2 * α, 1 + α, 2]
          i.succ ∧
        (v.1.1 : ℝ) + ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1] v.2.castSucc ≤
          x + ![α, α, α, α, α - 1, α, α, α - 2, α - 2, α - 1] i ∧
        x + ![α, α, α, α, α - 1, α, α, α - 2, α - 2, α - 1] i <
          (v.1.1 : ℝ) + ![0, 3 * α - 2, 1 - α, 2 * α - 1, α, 1] v.2.succ) :
      (ietOverlappingGraph α 3 2 T).Reachable u v :=
    SimpleGraph.Adj.reachable ⟨hne, Or.inl ⟨x,
      by simpa [flatCritInterval_def, hce] using ⟨h.1, h.2.1⟩,
      by
        rw [T.apply_of_mem_subinterval
          (T.mem_subinterval_iff.mpr (by simpa [hp] using ⟨h.2.2.1, h.2.2.2.1⟩))]
        simpa [flatCritInterval_def, hce, htrans] using h.2.2.2.2⟩⟩
  have hconn : (ietOverlappingGraph α 3 2 T).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have e04 := hr_edge (0, 0) (0, 4) 0 (by decide) 0
      (by dsimp; repeat' constructor <;> (norm_num; try linarith))
    have e03 := e04.trans (hr_edge (0, 4) (0, 3) α (by decide) 4
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e11 := e03.trans (hr_edge (0, 3) (1, 1) (2 * α - 1) (by decide) 3
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e12 := e03.trans (hr_edge (0, 3) (1, 2) (2 - 2 * α) (by decide) 3
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e14 := e11.trans (hr_edge (1, 1) (1, 4) (3 * α - 1) (by decide) 6
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e13 := e14.trans (hr_edge (1, 4) (1, 3) (1 + α) (by decide) 9
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e01 := e13.trans (hr_edge (1, 3) (0, 1) (2 * α) (by decide) 8
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e02 := e13.trans (hr_edge (1, 3) (0, 2) (3 - 2 * α) (by decide) 8
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have e10 := e02.trans (hr_edge (0, 2) (1, 0) (1 - α) (by decide) 2
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have hr (w : Fin 2 × Fin 5) : (ietOverlappingGraph α 3 2 T).Reachable (0, 0) w := by
      rcases w with ⟨c, k⟩
      fin_cases c <;> fin_cases k
      exacts [.refl _, e01, e02, e03, e04, e10, e11, e12, e13, e14]
    exact (hr u).symm.trans (hr v)
  have hs_real : T.totalLength = ((2 : ℕ) : ℝ) := hlen
  obtain ⟨hErg, hErgDom, hUE⟩ := lem41 T hα_irr 3 2 hs_real hdisc hshift hconn
  exact ⟨hbij, hconj, hlen, hdisc, hshift, hconn, hErg, hErgDom, hUE,
    uniqueErgodicMeasure_lem41 T hα_irr 3 2 hs_real hdisc hshift hconn⟩

end ModifiedLSurfaceIET

/-! ### Figures 23–25 Strict-Inclusion Example (`b = 4 / 5`, `α = 1 / √2`) -/

section FourFifthsExample

private lemma modL_edgeMapWith_not_barrier_output {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (z : Sq × ℝ) :
    ¬ ((edgeMapWith P.origami P.edgeTarget α z).1 = P.origami.σa P.barrierSquare ∧
        (edgeMapWith P.origami P.edgeTarget α z).2 ∈ P.barrierSet) := by
  rw [edgeMapWith_def]
  rintro ⟨hc_out, hy_out⟩
  by_cases hcb : (P.origami.σb ^ ⌊z.2 + α⌋.toNat) z.1 = P.barrierSquare
  · rw [P.edgeTarget_of_mem hcb hy_out] at hc_out; exact P.distinctVertEdge hc_out
  · rw [P.edgeTarget_of_not_and (fun ⟨hc, _⟩ ↦ hcb hc)] at hc_out
    exact hcb (P.origami.σa.injective hc_out)

/-- **Figures 23–25 Strict-Inclusion Theorem (`paper-ids-bcy.tex:1901–1979`)**: at `b = 4 / 5` and
`α = 1 / √2`, the reverse-flow no-go zone `reverseFlowZone α` is a **strict** subset of
`transientSet α` (`reverseFlowZone α ⊂ transientSet α`), its complement strictly contains
`recurrentSet α` (`recurrentSet α ⊂ reverseFlowComplement α`), `phaseMeasure (recurrentSet α) = 1`,
and `phaseMeasure (transientSet α) = 2`. -/
theorem modLSystem_four_fifths_strict_inclusion :
    let α : ℝ := 1 / Real.sqrt 2
    let hb0 : (0 : ℝ) < 4 / 5 := by norm_num
    let hb1 : (4 : ℝ) / 5 < 1 := by norm_num
    let P := modLSystem (4 / 5) hb0 hb1
    P.reverseFlowZone α ⊂ P.transientSet α ∧
    P.recurrentSet α ⊂ P.reverseFlowComplement α ∧
    P.phaseMeasure (P.recurrentSet α) = 1 ∧
    P.phaseMeasure (P.transientSet α) = 2 := by
  dsimp only
  obtain ⟨hlo_a, hhi_a, hα_irr⟩ := inv_sqrt_two_enclosure
  set α : ℝ := 1 / Real.sqrt 2
  have hb0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hb1 : (4 : ℝ) / 5 < 1 := by norm_num
  have hα0 : 0 < α := by linarith
  let P := modLSystem (4 / 5) hb0 hb1
  have hne := modLSystem_openBarrierSet_nonempty hb0 hb1
  let p_dark : P.SystemDomain :=
    ⟨(modLSq0, 1 / 10, 3 / 10 + α * (1 / 10)),
      DissipativeSystem.mem_systemDomain_iff.mpr
        ⟨by norm_num, by norm_num, by linarith, by linarith⟩⟩
  have hp_not_rfz : p_dark ∉ P.reverseFlowZone α := by
    rw [P.mem_reverseFlowZone_iff]
    rintro ⟨_, k, hk⟩
    have hbh0 : P.backwardHit α 0 p_dark.1 = (modLSq0, 3 / 10) := by
      rw [P.backwardHit_def, Function.iterate_zero_apply, origamiBackwardStep_def]
      dsimp only [p_dark]
      rw [add_sub_cancel_right]
      have hfl : ⌊(3 : ℝ) / 10⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
      have hfr : Int.fract ((3 : ℝ) / 10) = 3 / 10 :=
        Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
      rw [hfl, neg_zero, Int.toNat_zero, pow_zero, inv_one, Equiv.Perm.one_apply, hfr]
    rcases k with _ | k
    · have hc := hk.1
      rw [hbh0] at hc
      have hc' : modLSq0 = modLSq1 := hc.trans modL_σa_0
      exact absurd hc' (by decide)
    · have hj0 := (hk.2.2 0 (Nat.zero_lt_succ k)).2.2
      rw [hbh0] at hj0
      refine hj0 ⟨rfl, subset_closure ?_⟩
      change (3 : ℝ) / 10 ∈ Ico 0 (4 / 5)
      exact ⟨by norm_num, by norm_num⟩
  let D_dark : Set P.SystemDomain :=
    { q | q.1.1 = modLSq0 ∧ q.1.2.1 ∈ Ioo 0 1 ∧ q.1.2.2 ∈ Ioo 0 1 ∧
        q.1.2.2 - α * q.1.2.1 ∈ Ioo (22 / 100) (41 / 100) }
  have hp_mem_D : p_dark ∈ D_dark :=
    ⟨rfl, ⟨by norm_num, by norm_num⟩, ⟨by dsimp only [p_dark]; linarith,
      by dsimp only [p_dark]; linarith⟩, by
      dsimp only [p_dark]; rw [add_sub_cancel_right]; exact ⟨by norm_num, by norm_num⟩⟩
  have hD_open : @IsOpen P.SystemDomain (instTopologicalSpaceSystemDomain P) D_dark := by
    rw [isOpen_systemDomain_iff]
    intro q ⟨hqc, hqx, hqy, hqz⟩
    let r1 := min (min q.1.2.1 (1 - q.1.2.1)) (min q.1.2.2 (1 - q.1.2.2))
    let r2 := min ((q.1.2.2 - α * q.1.2.1) - 22 / 100) (41 / 100 - (q.1.2.2 - α * q.1.2.1))
    let r := min (r1 / 2) (r2 / (2 * (1 + α)))
    have hr1 : 0 < r1 := lt_min (lt_min hqx.1 (by linarith [hqx.2]))
      (lt_min hqy.1 (by linarith [hqy.2]))
    have hr2 : 0 < r2 := lt_min (by linarith [hqz.1]) (by linarith [hqz.2])
    have hr : 0 < r := lt_min (by positivity) (div_pos hr2 (by positivity))
    refine ⟨r, hr, fun w hw ↦ ?_⟩
    rcases hw with ⟨hwc, hdist⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _⟩
    · have hdx : |w.1.2.1 - q.1.2.1| < r := (le_max_left _ _).trans_lt hdist
      have hdy : |w.1.2.2 - q.1.2.2| < r := (le_max_right _ _).trans_lt hdist
      have hr_le1 : r ≤ r1 / 2 := min_le_left _ _
      have hr_le2 : r ≤ r2 / (2 * (1 + α)) := min_le_right _ _
      have h1a : r1 ≤ q.1.2.1 := (min_le_left _ _).trans (min_le_left _ _)
      have h1b : r1 ≤ 1 - q.1.2.1 := (min_le_left _ _).trans (min_le_right _ _)
      have h1c : r1 ≤ q.1.2.2 := (min_le_right _ _).trans (min_le_left _ _)
      have h1d : r1 ≤ 1 - q.1.2.2 := (min_le_right _ _).trans (min_le_right _ _)
      have h2a : r2 ≤ (q.1.2.2 - α * q.1.2.1) - 22 / 100 := min_le_left _ _
      have h2b : r2 ≤ 41 / 100 - (q.1.2.2 - α * q.1.2.1) := min_le_right _ _
      have hdz : |(w.1.2.2 - α * w.1.2.1) - (q.1.2.2 - α * q.1.2.1)| < r2 / 2 := by
        have hmul : (1 + α) * r ≤ r2 / 2 := by
          have := mul_le_mul_of_nonneg_left hr_le2 (by positivity : (0 : ℝ) ≤ 1 + α)
          have heq : (1 + α) * (r2 / (2 * (1 + α))) = r2 / 2 := by
            field_simp [show (1 + α : ℝ) ≠ 0 by positivity]
          linarith
        rw [show (w.1.2.2 - α * w.1.2.1) - (q.1.2.2 - α * q.1.2.1) =
          (w.1.2.2 - q.1.2.2) - α * (w.1.2.1 - q.1.2.1) by ring]
        refine (abs_sub _ _).trans_lt ?_
        rw [abs_mul, abs_of_pos hα0]
        nlinarith [(abs_lt.mp hdx).1, (abs_lt.mp hdx).2, (abs_lt.mp hdy).1, (abs_lt.mp hdy).2]
      exact ⟨hwc.trans hqc,
        ⟨by linarith [(abs_lt.mp hdx).1], by linarith [(abs_lt.mp hdx).2]⟩,
        ⟨by linarith [(abs_lt.mp hdy).1], by linarith [(abs_lt.mp hdy).2]⟩,
        ⟨by linarith [(abs_lt.mp hdz).1], by linarith [(abs_lt.mp hdz).2]⟩⟩
    · exfalso; linarith [hqy.1]
    · exfalso; linarith [hqx.1]
  have hp_tr : p_dark ∈ P.transientSet α := by
    rw [DissipativeSystem.mem_transientSet_iff, DissipativeSystem.isWanderingPoint_def]
    let sq := √(1 + α ^ 2)
    have hsq : 0 < sq := Real.sqrt_pos.mpr (by positivity)
    refine ⟨D_dark, hD_open, hp_mem_D, 5 * sq, by positivity, fun t ht ht_gt ↦ ?_⟩
    refine disjoint_left.mpr fun p' hp'D ⟨q, _, hqp'⟩ ↦ ?_
    have hqd := DissipativeSystem.mem_systemDomain_iff.mp q.2
    have hh_gt : 5 < t / sq := (lt_div_iff₀ hsq).mpr ht_gt
    have hnot_lt1 : ¬ (q.1.2.1 + t / sq < 1) := by linarith [hqd.1]
    have hfl_ge : 5 ≤ ⌊q.1.2.1 + t / sq⌋.toNat := by
      have h1 : (5 : ℤ) ≤ ⌊q.1.2.1 + t / sq⌋ := Int.le_floor.mpr (by norm_num; linarith [hqd.1])
      omega
    have hp'_val : p'.1 = flowWithHoriz P.origami P.edgeTarget α (t / sq) q.1 := by
      rw [← hqp', P.coe_dissipativeFlowDom, P.dissipativeFlow_def, flowWithTime_def]
    rw [flowWithHoriz_def, ite_eq_right hnot_lt1] at hp'_val
    let y₁_tot := q.1.2.2 + α * (1 - q.1.2.1)
    let startEdge : Dynamics.lShapeRegion.squares × ℝ :=
      (P.edgeTarget ((P.origami.σb ^ ⌊y₁_tot⌋.toNat) q.1.1) (Int.fract y₁_tot), Int.fract y₁_tot)
    let m := ⌊q.1.2.1 + t / sq⌋.toNat - 1
    have hm_ge : 4 ≤ m := by dsimp only [m]; omega
    let z_m := (edgeMapWith P.origami P.edgeTarget α)^[m] startEdge
    have hzm_Ico : z_m.2 ∈ Ico 0 1 := by
      obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
      dsimp only [z_m]; rw [hr, Function.iterate_succ_apply', edgeMapWith_def]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let x' := Int.fract (q.1.2.1 + t / sq)
    change p'.1 = ((P.origami.σb ^ ⌊z_m.2 + α * x'⌋.toNat) z_m.1, x',
      Int.fract (z_m.2 + α * x')) at hp'_val
    have hp'_back : origamiBackwardStep P.origami α p'.1 = z_m := by
      rw [hp'_val]
      have hsub : Int.fract (z_m.2 + α * x') - α * x' = z_m.2 + ((-⌊z_m.2 + α * x'⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      have hfl : ⌊Int.fract (z_m.2 + α * x') - α * x'⌋ = -⌊z_m.2 + α * x'⌋ := by
        rw [hsub, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hzm_Ico, zero_add]
      have hfr : Int.fract (Int.fract (z_m.2 + α * x') - α * x') = z_m.2 := by
        rw [hsub, Int.fract_add_intCast, Int.fract_eq_self.mpr hzm_Ico]
      rw [origamiBackwardStep_def, show (-⌊Int.fract (z_m.2 + α * x') - α * x'⌋).toNat =
        ⌊z_m.2 + α * x'⌋.toNat by rw [hfl, neg_neg], hfr]
      refine Prod.ext ?_ rfl
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have hzm_val : z_m.1 = modLSq0 ∧ z_m.2 ∈ Ioo (22 / 100) (41 / 100) := by
      rw [← hp'_back, origamiBackwardStep_def, hp'D.1]
      have hfl0 : ⌊p'.1.2.2 - α * p'.1.2.1⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith [hp'D.2.2.2.1], by linarith [hp'D.2.2.2.2]⟩
      have hfr0 : Int.fract (p'.1.2.2 - α * p'.1.2.1) = p'.1.2.2 - α * p'.1.2.1 :=
        Int.fract_eq_self.mpr ⟨by linarith [hp'D.2.2.2.1], by linarith [hp'D.2.2.2.2]⟩
      rw [hfl0, neg_zero, Int.toNat_zero, pow_zero, inv_one, Equiv.Perm.one_apply, hfr0]
      exact ⟨rfl, hp'D.2.2.2⟩
    have hit_Ico (k : ℕ) : ((edgeMapWith P.origami P.edgeTarget α)^[k] startEdge).2 ∈ Ico 0 1 := by
      cases k with
      | zero => exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      | succ r =>
        rw [Function.iterate_succ_apply', edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let w1 := (edgeMapWith P.origami P.edgeTarget α)^[m - 1] startEdge
    let w2 := (edgeMapWith P.origami P.edgeTarget α)^[m - 2] startEdge
    let w3 := (edgeMapWith P.origami P.edgeTarget α)^[m - 3] startEdge
    have hne20 : (modLSq2 : Dynamics.lShapeRegion.squares) ≠ modLSq0 := by decide
    have hne10 : (modLSq1 : Dynamics.lShapeRegion.squares) ≠ modLSq0 := by decide
    have hw1_step : edgeMapWith P.origami P.edgeTarget α w1 = z_m := by
      dsimp only [w1, z_m]
      conv_rhs => rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply']
    have hw2_step : edgeMapWith P.origami P.edgeTarget α w2 = w1 := by
      dsimp only [w2, w1]
      conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, Function.iterate_succ_apply']
    have hw3_step : edgeMapWith P.origami P.edgeTarget α w3 = w2 := by
      dsimp only [w3, w2]
      conv_rhs => rw [show m - 2 = (m - 3) + 1 by omega, Function.iterate_succ_apply']
    have hw1_Ico := hit_Ico (m - 1)
    have hw2_Ico := hit_Ico (m - 2)
    have hw3_Ico := hit_Ico (m - 3)
    have hw1_fl : ⌊w1.2 + α⌋ = 1 := by
      have hfr_eq : Int.fract (w1.2 + α) = z_m.2 := by
        rw [← hw1_step, edgeMapWith_def]
      by_cases hlt1 : w1.2 + α < 1
      · exfalso
        rw [Int.fract_eq_self.mpr ⟨by linarith [hw1_Ico.1], hlt1⟩] at hfr_eq
        linarith [hw1_Ico.1, hzm_val.2.2]
      · exact Int.floor_eq_iff.mpr
          ⟨by norm_num; linarith, by norm_num; linarith [hw1_Ico.2]⟩
    have hw1_y : w1.2 ∈ Ioo (512 / 1000) (703 / 1000) := by
      have hfr_eq : Int.fract (w1.2 + α) = z_m.2 := by rw [← hw1_step, edgeMapWith_def]
      rw [Int.fract, hw1_fl] at hfr_eq
      push_cast at hfr_eq
      exact ⟨by linarith [hzm_val.2.1], by linarith [hzm_val.2.2]⟩
    have hw1_notB : ¬ (w1.1 = modLSq1 ∧ w1.2 ∈ Ico 0 (4 / 5)) := by
      have h := modL_edgeMapWith_not_barrier_output P α w2
      rw [hw2_step] at h
      intro hw1B
      exact h ⟨hw1B.1.trans modL_σa_0.symm, hw1B.2⟩
    have hw1_c : w1.1 = modLSq2 := by
      rcases modL_cases w1.1 with hc | hc | hc
      · exfalso
        have hc_out : (edgeMapWith P.origami P.edgeTarget α w1).1 = modLSq2 := by
          rw [edgeMapWith_def, hw1_fl, show (1 : ℤ).toNat = 1 from rfl, pow_one, hc]
          have hσb : P.origami.σb modLSq0 = modLSq2 := modL_σb_0
          rw [hσb, DissipativeSystem.edgeTarget_def, ite_eq_right fun h ↦ hne20 h.1]
          exact modL_σa_2
        rw [hw1_step, hzm_val.1] at hc_out
        exact hne20 hc_out.symm
      · exact (hw1_notB ⟨hc, by linarith [hw1_y.1], by linarith [hw1_y.2]⟩).elim
      · exact hc
    have hw2_fl : ⌊w2.2 + α⌋ = 1 := by
      have hfr_eq : Int.fract (w2.2 + α) = w1.2 := by rw [← hw2_step, edgeMapWith_def]
      by_cases hlt1 : w2.2 + α < 1
      · exfalso
        rw [Int.fract_eq_self.mpr ⟨by linarith [hw2_Ico.1], hlt1⟩] at hfr_eq
        linarith [hw2_Ico.1, hw1_y.2]
      · exact Int.floor_eq_iff.mpr
          ⟨by norm_num; linarith, by norm_num; linarith [hw2_Ico.2]⟩
    have hw2_y : w2.2 ∈ Ioo (804 / 1000) (996 / 1000) := by
      have hfr_eq : Int.fract (w2.2 + α) = w1.2 := by rw [← hw2_step, edgeMapWith_def]
      rw [Int.fract, hw2_fl] at hfr_eq
      push_cast at hfr_eq
      exact ⟨by linarith [hw1_y.1], by linarith [hw1_y.2]⟩
    have hw2_c : w2.1 = modLSq0 := by
      rcases modL_cases w2.1 with hc | hc | hc
      · exact hc
      · exfalso
        have hc_out : (edgeMapWith P.origami P.edgeTarget α w2).1 = modLSq0 := by
          rw [edgeMapWith_def, hw2_fl, show (1 : ℤ).toNat = 1 from rfl, pow_one, hc]
          have hσb : P.origami.σb modLSq1 = modLSq1 := modL_σb_1
          rw [hσb, DissipativeSystem.edgeTarget_def, ite_eq_right fun h ↦ hne10 h.1]
          exact modL_σa_1
        rw [hw2_step, hw1_c] at hc_out
        exact hne20 hc_out
      · exfalso
        have hfr_eq : Int.fract (w2.2 + α) = w1.2 := by rw [← hw2_step, edgeMapWith_def]
        have hc_out : (edgeMapWith P.origami P.edgeTarget α w2).1 = modLSq0 := by
          rw [edgeMapWith_def, hw2_fl, show (1 : ℤ).toNat = 1 from rfl, pow_one, hc, hfr_eq]
          have hσb : P.origami.σb modLSq2 = modLSq0 := modL_σb_2
          have hbar : w1.2 ∈ Ico 0 (4 / 5) := ⟨by linarith [hw1_y.1], by linarith [hw1_y.2]⟩
          rw [hσb, DissipativeSystem.edgeTarget_def, ite_eq_left ⟨rfl, hbar⟩]
        rw [hw2_step, hw1_c] at hc_out
        exact hne20 hc_out
    have hw3_fl : ⌊w3.2 + α⌋ = 0 := by
      have hfr_eq : Int.fract (w3.2 + α) = w2.2 := by rw [← hw3_step, edgeMapWith_def]
      by_cases hlt1 : w3.2 + α < 1
      · exact Int.floor_eq_zero_iff.mpr ⟨by linarith [hw3_Ico.1], hlt1⟩
      · exfalso
        have hfl1 : ⌊w3.2 + α⌋ = 1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [hw3_Ico.2]⟩
        rw [Int.fract, hfl1] at hfr_eq
        push_cast at hfr_eq
        linarith [hw3_Ico.2, hw2_y.1]
    have hw3_y : w3.2 ∈ Ioo (9 / 100) (29 / 100) := by
      have hfr_eq : Int.fract (w3.2 + α) = w2.2 := by rw [← hw3_step, edgeMapWith_def]
      rw [Int.fract, hw3_fl, Int.cast_zero, sub_zero] at hfr_eq
      exact ⟨by linarith [hw2_y.1], by linarith [hw2_y.2]⟩
    have hw3_c : w3.1 = modLSq1 := by
      have hfr_eq : Int.fract (w3.2 + α) = w2.2 := by rw [← hw3_step, edgeMapWith_def]
      have hnot_bar : w2.2 ∉ Ico 0 (4 / 5) := fun h ↦ by linarith [hw2_y.1, h.2]
      have hc_eq : P.origami.σa w3.1 = modLSq0 := by
        have h1 := congrArg Prod.fst hw3_step
        rw [edgeMapWith_def, hw3_fl, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr_eq,
          DissipativeSystem.edgeTarget_def, ite_eq_right fun h ↦ hnot_bar h.2, hw2_c] at h1
        exact h1
      exact P.origami.σa.injective (hc_eq.trans modL_σa_1.symm)
    obtain ⟨r3, hr3⟩ : ∃ r3 : ℕ, m - 3 = r3 + 1 := ⟨m - 4, by omega⟩
    have hw3_eq : edgeMapWith P.origami P.edgeTarget α
        ((edgeMapWith P.origami P.edgeTarget α)^[r3] startEdge) = w3 := by
      dsimp only [w3]; rw [hr3, Function.iterate_succ_apply']
    have hnot_out := modL_edgeMapWith_not_barrier_output P α
      ((edgeMapWith P.origami P.edgeTarget α)^[r3] startEdge)
    rw [hw3_eq] at hnot_out
    exact hnot_out ⟨hw3_c.trans modL_σa_0.symm, by linarith [hw3_y.1], by linarith [hw3_y.2]⟩
  have hssub1 : P.reverseFlowZone α ⊂ P.transientSet α :=
    ⟨DissipativeSystem.reverseFlowZone_subset_transientSet P hα0.le,
      fun hsub ↦ hp_not_rfz (hsub hp_tr)⟩
  have hssub2 : P.recurrentSet α ⊂ P.reverseFlowComplement α := by
    refine ⟨DissipativeSystem.recurrentSet_subset_reverseFlowComplement P hα0.le, fun hsub ↦ ?_⟩
    have hp_rfc : p_dark ∈ P.reverseFlowComplement α := by
      rw [P.reverseFlowComplement_def]; exact hp_not_rfz
    have hp_rec : p_dark ∈ P.recurrentSet α := hsub hp_rfc
    rw [P.recurrentSet_def] at hp_rec
    exact hp_rec hp_tr
  have hstrip_gt1 : 1 < P.phaseMeasure (firstReturnStrip P α (edgeSetB P)) := by
    let E1 : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq1} ×ˢ Ioo 0 (92 / 1000)
    let E2 : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq1} ×ˢ Ioo (93 / 1000) (292 / 1000)
    let E3 : Set (Dynamics.lShapeRegion.squares × ℝ) := {modLSq1} ×ˢ Ioo (293 / 1000) (800 / 1000)
    have hEm1 : MeasurableSet E1 := (measurableSet_singleton _).prod measurableSet_Ioo
    have hEm2 : MeasurableSet E2 := (measurableSet_singleton _).prod measurableSet_Ioo
    have hEm3 : MeasurableSet E3 := (measurableSet_singleton _).prod measurableSet_Ioo
    have hE_sub : E1 ∪ E2 ∪ E3 ⊆ edgeSetB P := by
      rintro ⟨c, y⟩ ((⟨hc, hy⟩ | ⟨hc, hy⟩) | ⟨hc, hy⟩) <;>
        exact mem_edgeSetB_iff.mpr ⟨hc.trans modL_σa_0.symm, by linarith [hy.1], by linarith [hy.2]⟩
    have hd12 : Disjoint E1 E2 :=
      disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
    have hd12_3 : Disjoint (E1 ∪ E2) E3 :=
      disjoint_left.mpr fun _ h12 h3 ↦ by
        rcases h12 with h1 | h2
        · linarith [h1.2.2, h3.2.1]
        · linarith [h2.2.2, h3.2.1]
    have hret_E2 : ∀ y ∈ Ioo ((93 : ℝ) / 1000) (292 / 1000),
        3 ≤ firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (modLSq1, y) := by
      intro y hy
      let q₀ : Dynamics.lShapeRegion.squares × ℝ := (modLSq1, y)
      have s0 : ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[0] q₀).1 = modLSq1 ∧
          ((origamiEdgeMap Dynamics.lShapeRegion.toOrigami α)^[0] q₀).2 ∈
            Ioo (93 / 1000) (292 / 1000) := ⟨rfl, hy⟩
      have s1 := modL_iter_step hlo_a hhi_a modLSq0 s0 0 (by norm_num) (by norm_num)
        (lo' := 800106 / 1000000) (hi' := 999107 / 1000000) (by norm_num) (by norm_num) (by decide)
      have s2 := modL_iter_step hlo_a hhi_a modLSq2 s1 1 (by norm_num) (by norm_num)
        (lo' := 507212 / 1000000) (hi' := 706214 / 1000000) (by norm_num) (by norm_num) (by decide)
      obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα_irr hne
      have hret := hfwd q₀ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      by_contra! hlt
      have h1_le := hret.1
      have hhit := hret.2.2
      interval_cases firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q₀
      · exact modL_not_AB_of_ge hb0 hb1 s1 (by norm_num) hhit
      · exact modL_not_AB_of_sq2 hb0 hb1 s2 hhit
    obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα_irr hne
    have hsub_strip : firstReturnStrip P α (E1 ∪ E2 ∪ E3) ⊆ firstReturnStrip P α (edgeSetB P) := by
      intro p hp
      rw [mem_firstReturnStrip_iff] at hp ⊢
      obtain ⟨q, ⟨hqE, hqAB⟩, h, hh0, hhlt, hp_eq⟩ := hp
      exact ⟨q, ⟨hE_sub hqE, hqAB⟩, h, hh0, hhlt, hp_eq⟩
    have hmU : MeasurableSet (E1 ∪ E2 ∪ E3) := (hEm1.union hEm2).union hEm3
    have hlint := phaseMeasure_firstReturnStrip_eq_lintegral P hα0 hα_irr hne hmU
      (hE_sub.trans (edgeSetB_subset_edgeSetAB P))
    have hsplit : ∫⁻ q in E1 ∪ E2 ∪ E3,
        (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume) =
        (∫⁻ q in E1, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume)) +
        (∫⁻ q in E2, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume)) +
        (∫⁻ q in E3, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume)) := by
      rw [lintegral_union hEm3 hd12_3, lintegral_union hEm2 hd12]
    have hge1 : (Measure.count.prod volume) E1 ≤
        ∫⁻ q in E1, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume) := by
      rw [← one_mul ((Measure.count.prod volume) E1), ← setLIntegral_const]
      refine setLIntegral_mono' hEm1 fun q hq ↦ ?_
      exact_mod_cast (hfwd q ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1
    have hge2 : (3 : ℝ≥0∞) * (Measure.count.prod volume) E2 ≤
        ∫⁻ q in E2, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hEm2 fun ⟨c, y⟩ ⟨hc, hy⟩ ↦ ?_
      rw [show c = modLSq1 from hc]
      exact_mod_cast hret_E2 y hy
    have hge3 : (Measure.count.prod volume) E3 ≤
        ∫⁻ q in E3, (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞)
          ∂(Measure.count.prod volume) := by
      rw [← one_mul ((Measure.count.prod volume) E3), ← setLIntegral_const]
      refine setLIntegral_mono' hEm3 fun q hq ↦ ?_
      exact_mod_cast (hfwd q ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1
    have hv1 : (Measure.count.prod volume) E1 = ENNReal.ofReal (92 / 1000) := by
      rw [Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ioo]; congr 1; norm_num
    have hv2 : (Measure.count.prod volume) E2 = ENNReal.ofReal (199 / 1000) := by
      rw [Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ioo]; congr 1; norm_num
    have hv3 : (Measure.count.prod volume) E3 = ENNReal.ofReal (507 / 1000) := by
      rw [Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ioo]; congr 1; norm_num
    have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal (92 / 1000) +
        (3 : ℝ≥0∞) * ENNReal.ofReal (199 / 1000) + ENNReal.ofReal (507 / 1000) := by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    refine hgt.trans_le ?_
    calc ENNReal.ofReal (92 / 1000) + (3 : ℝ≥0∞) * ENNReal.ofReal (199 / 1000) +
            ENNReal.ofReal (507 / 1000)
        ≤ _ := add_le_add (add_le_add (hv1 ▸ hge1) (hv2 ▸ hge2)) (hv3 ▸ hge3)
      _ = P.phaseMeasure (firstReturnStrip P α (E1 ∪ E2 ∪ E3)) := by rw [hlint, hsplit]
      _ ≤ P.phaseMeasure (firstReturnStrip P α (edgeSetB P)) := measure_mono hsub_strip
  have htr_gt1 : 1 < P.phaseMeasure (P.transientSet α) := by
    rw [measure_congr (thm4 P hα0 hα_irr hne).2.1]
    exact hstrip_gt1.trans_le (measure_mono subset_union_left)
  obtain ⟨m, hm1, hmlt, hm_eq⟩ := recurrentSet_phaseMeasure_card_bounds P hα0 hα_irr hne
  have hcard3 : Fintype.card Dynamics.lShapeRegion.squares = 3 := by
    rw [Fintype.card_coe]; decide
  rw [hcard3] at hmlt
  have hsum : P.phaseMeasure (P.recurrentSet α) + P.phaseMeasure (P.transientSet α) = 3 := by
    rw [DissipativeSystem.recurrentSet_def, add_comm,
      measure_add_measure_compl
        (measurableSet_of_isOpen_systemDomain (P.transientSet_isOpen α)),
      P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      hcard3, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one, mul_one, mul_one]
    norm_num
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    have hm_eq2 : m = 2 := by omega
    rw [hm_eq, hm_eq2] at hsum
    have hlt3 : (3 : ℝ≥0∞) < (2 : ℝ≥0∞) + P.phaseMeasure (P.transientSet α) := by
      calc (3 : ℝ≥0∞) = (2 : ℝ≥0∞) + 1 := by norm_num
        _ < (2 : ℝ≥0∞) + _ := ENNReal.add_lt_add_left (by norm_num) htr_gt1
    exact hlt3.ne hsum.symm
  rw [hm_eq1, Nat.cast_one] at hm_eq
  have htr_eq2 : P.phaseMeasure (P.transientSet α) = 2 := by
    rw [hm_eq, add_comm, show (3 : ℝ≥0∞) = 2 + 1 by norm_num] at hsum
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum
  exact ⟨hssub1, hssub2, hm_eq, htr_eq2⟩

end FourFifthsExample

end Papers.arxiv_2404_00078
